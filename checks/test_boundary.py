"""Regression tests for the quick source check. Never edit the repository."""
import shutil
import tempfile
import unittest
from pathlib import Path

import boundary


class BoundaryTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.base = Path(temp.name)
        for name in boundary.FROZEN:
            dest = self.base / name
            dest.parent.mkdir(exist_ok=True)
            shutil.copyfile(boundary.root / name, dest)
        self.claim = self.base / 'audit/Statement.lean'
        self.proof = self.base / 'src/FormulaXVII.lean'

    def change_triangle(self, path, marker):
        prefix, body = path.read_text(encoding='utf-8').split(marker)
        self.assertEqual(body.count('then 5'), 1)
        path.write_text(prefix + marker + body.replace('then 5', 'then 4'), encoding='utf-8')

    def test_active_claim_with_original_comment(self):
        self.change_triangle(self.claim, 'def Claim : Prop :=')
        with self.assertRaisesRegex(RuntimeError, 'Changed active Claim'):
            boundary.compare(self.base)

    def test_public_theorem_only(self):
        self.change_triangle(self.proof, 'theorem finite (')
        with self.assertRaisesRegex(RuntimeError, 'Changed active Claim'):
            boundary.compare(self.base)

    def test_matching_edits_to_both_formulas(self):
        self.change_triangle(self.claim, 'def Claim : Prop :=')
        self.change_triangle(self.proof, 'theorem finite (')
        with self.assertRaisesRegex(RuntimeError, 'Changed frozen file'):
            boundary.compare(self.base)

    def test_cycle_definition(self):
        model = self.base / 'src/FiniteXVII.lean'
        text = model.read_text(encoding='utf-8')
        model.write_text(text.replace('3 ≤ m ∧', '4 ≤ m ∧'), encoding='utf-8')
        with self.assertRaisesRegex(RuntimeError, 'Changed public definitions'):
            boundary.compare(self.base)


if __name__ == '__main__':
    unittest.main()
