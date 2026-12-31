"""Run with python3 -m unittest discover -s tests -v from the repository root."""

import hashlib
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

import amecert
from tests.cases import EXAMPLES, cases, certificate, examples


class Certificates(unittest.TestCase):
    def test_example_directory_exactly_matches_formulas(self):
        files = {x.name: x.read_bytes() for x in EXAMPLES.glob("*.cert")}
        self.assertEqual(files, {name + ".cert": data for name, _, data in examples()})

    def test_expected_verdicts(self):
        for name, verdict, data in cases():
            with self.subTest(case=name):
                status, detail = amecert.verify(data)
                self.assertEqual(status, verdict, detail)
                if status == "PASS":
                    self.assertIn(hashlib.sha256(data).hexdigest(), detail)

    def test_ghz_only_claim_changes(self):
        source = (EXAMPLES / "ghz4.cert").read_bytes()
        stronger = (EXAMPLES / "ghz4-ame.cert").read_bytes()
        self.assertEqual(source.replace(b"uniform 1", b"ame"), stronger)
        self.assertIn("4 required subsets", amecert.verify(source)[1])
        self.assertIn("2 of 4", amecert.verify(stronger)[1])
        self.assertIn("R7", amecert.verify(source.replace(b"uniform 1", b"uniform 2"))[1])

    def test_distinguishes_off_diagonal_from_unequal_weights(self):
        all_ones = certificate([2, 2], [(x, "0:1") for x in product(range(2), repeat=2)])
        unequal = certificate([2, 2], [((0, 0), "0:1"), ((1, 1), "0:2")])
        self.assertIn("Z1", amecert.verify(all_ones)[1])
        self.assertIn("Z2", amecert.verify(unequal)[1])

    def test_reject_has_priority_over_false_claim(self):
        bad = (EXAMPLES / "ghz4-ame.cert").read_bytes().replace(b"cyclotomic 1", b"cyclotomic 4")
        status, detail = amecert.verify(bad)
        self.assertEqual(status, "REJECT")
        self.assertIn("R17", detail)

    def test_zero_based_subset_selection(self):
        self.assertEqual(amecert._required_subsets([2] * 4, 2), [(0, 1), (0, 2), (0, 3)])
        self.assertEqual(amecert._required_subsets([2, 3], 1), [(0,)])
        self.assertEqual(amecert._required_subsets([3, 2], 1), [(1,)])
        self.assertEqual(amecert._required_subsets([2, 2, 2, 9], 2), [(0, 1), (0, 2), (1, 2)])
        self.assertEqual(amecert._required_subsets([2, 2, 2, 3], 2),
                         [(3,), (0, 1), (0, 2), (1, 2)])

    def test_all_small_gaussian_two_qubit_states(self):
        # Work directly with the two rows of the 2x2 amplitude matrix.
        # A row norm is its count of nonzeros. Their inner product vanishes
        # exactly when the phase differences cancel in opposite pairs.
        # -1 means absent, 0..3 are powers of i. Fix the first phase to +1.
        tokens = ["0:1", "1:1", "0:-1", "1:-1"]
        checked = 0
        for phases in product(range(-1, 4), repeat=4):
            if next((x for x in phases if x >= 0), None) != 0:
                continue
            u, v = phases[:2], phases[2:]
            diff = [(x - y) % 4 for x, y in zip(u, v) if min(x, y) >= 0]
            orthogonal = diff.count(0) == diff.count(2) and diff.count(1) == diff.count(3)
            expected = "PASS" if u.count(-1) == v.count(-1) and orthogonal else "FAIL"
            entries = [(divmod(j, 2), tokens[x]) for j, x in enumerate(phases) if x >= 0]
            m = 4 if any(x in (1, 3) for x in phases) else 1
            data = certificate([2, 2], entries, m=m)
            self.assertEqual(amecert.verify(data)[0], expected, phases)
            checked += 1
        self.assertEqual(checked, 156)


class LimitsAndFailures(unittest.TestCase):
    def setUp(self):
        self.state = (EXAMPLES / "bell-i.cert").read_bytes()

    def test_bad_arithmetic_withholds_positive_and_negative_verdicts(self):
        with patch.object(amecert, "_divmod_monic", return_value=([1, 1], [1])):
            for data in [self.state, self.state.replace(b"1:1", b"1:2")]:
                status, detail = amecert.verify(data)
                self.assertEqual(status, "PRECONDITION")
                self.assertIn("E3", detail)

    def test_resource_limits_withhold_verdict(self):
        for limit in ("_MAX_FILE_BYTES", "_MAX_SITES", "_MAX_M", "_MAX_TERMS",
                      "_MAX_SUBSETS", "_MAX_MARGINAL_DIM", "_MAX_MARGINAL_BITS",
                      "_MAX_AMPLITUDE_BITS"):
            with self.subTest(limit=limit), patch.object(amecert, limit, 1):
                self.assertEqual(amecert.verify(self.state)[0], "UNSUPPORTED")

    def test_respects_interpreter_digit_limit(self):
        saved = sys.get_int_max_str_digits()
        cap = min(saved or 5000, 5000)
        for sign in (b"", b"-"):
            bad = self.state.replace(b"1:1", b"1:" + sign + b"9" * (cap + 1))
            self.assertEqual(amecert.verify(bad)[0], "UNSUPPORTED")
        self.assertEqual(sys.get_int_max_str_digits(), saved)

    def test_api_requires_original_bytes(self):
        with self.assertRaises(TypeError):
            amecert.verify(self.state.decode("ascii"))

    def test_command_line_contract(self):
        script = EXAMPLES.parent / "amecert.py"
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "check.cert"
            for data, word, code in [
                (self.state, "PASS", 0),
                (self.state.replace(b"1:1", b"1:2"), "FAIL", 1),
                (self.state[:-1], "REJECT", 1),
                (self.state.replace(b"cyclotomic 4", b"cyclotomic 4099"), "UNSUPPORTED", 2),
                (None, "UNSUPPORTED", 2),
            ]:
                if data is None:
                    path.unlink()
                else:
                    path.write_bytes(data)
                p = subprocess.run([sys.executable, script, path], cwd=folder,
                                   capture_output=True, text=True, timeout=10)
                self.assertEqual((p.stdout.split()[0], p.returncode), (word, code))
                self.assertEqual(p.stderr, "")

    def test_exit_code_for_internal_check_failure(self):
        self.assertEqual(amecert._EXIT["PRECONDITION"], 3)


if __name__ == "__main__":
    unittest.main()
