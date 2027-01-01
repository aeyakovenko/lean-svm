"""Regression tests for the static dependency graph helper."""
import tempfile
import unittest
from pathlib import Path

from lean_dag_dump import IMP_RE, scan_repo, topo_layers


class ImportSyntaxTests(unittest.TestCase):
    def test_import_modifiers(self):
        for declaration in (
            'import Alpha.Beta',
            'public import Alpha.Beta',
            'meta import Alpha.Beta',
            'public meta import Alpha.Beta',
            'import all Alpha.Beta',
            'public meta import all Alpha.Beta',
            '  public\timport\tAlpha.Beta',
        ):
            with self.subTest(declaration=declaration):
                match = IMP_RE.match(declaration)
                self.assertIsNotNone(match)
                self.assertEqual(match.group(1), 'Alpha.Beta')

    def test_non_imports(self):
        for line in ('-- import Alpha.Beta', 'public section', 'def imports := []'):
            with self.subTest(line=line):
                self.assertIsNone(IMP_RE.match(line))

    def test_topological_layers_and_reverse_dependencies(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp) / 'LeanSVM'
            root.mkdir()
            (root / 'Base.lean').write_text('def base := 1\n')
            (root / 'Middle.lean').write_text('module\npublic import LeanSVM.Base\n')
            (root / 'Top.lean').write_text('module\nimport all LeanSVM.Middle\n')
            mods, imports, imported_by, _, _ = scan_repo(temp, ('LeanSVM',))
            self.assertEqual(imports['LeanSVM.Middle'], ['LeanSVM.Base'])
            self.assertEqual(imports['LeanSVM.Top'], ['LeanSVM.Middle'])
            self.assertEqual(imported_by['LeanSVM.Base'], ['LeanSVM.Middle'])
            self.assertEqual(imported_by['LeanSVM.Middle'], ['LeanSVM.Top'])
            self.assertEqual(topo_layers(set(mods), imports), [
                ['LeanSVM.Base'], ['LeanSVM.Middle'], ['LeanSVM.Top'],
            ])


if __name__ == '__main__':
    unittest.main()
