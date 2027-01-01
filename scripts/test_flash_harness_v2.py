"""Regression tests for the context packager's downstream symbol search."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPT = Path(__file__).with_name("flash_harness_v2.py")


class PackTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.repo = Path(self.temp.name)

    def write(self, name, content):
        path = self.repo / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(content, encoding="utf-8")

    def pack(self, files, *symbols):
        return subprocess.check_output(
            [sys.executable, str(SCRIPT), "pack", "--repo", str(self.repo),
             "--files", *files, "--symbols", *symbols],
            text=True,
        ).split("## Downstream Call Sites", 1)[1]

    def test_lean_svm_examples_and_root_modules(self):
        self.write("LeanSVM/Defs.lean", "def demo := 0\n")
        self.write("LeanSVM/Use.lean", "def use := demo\n")
        self.write("Examples/Example.lean", "def sample := demo\n")
        self.write("Tests.lean", "#check demo\n")
        output = self.pack(["./LeanSVM/Defs.lean"], "demo")
        self.assertIn("### `demo` (3 external hits)", output)
        for path in ["LeanSVM/Use.lean", "Examples/Example.lean", "Tests.lean"]:
            self.assertIn(path + ":1:", output)
        self.assertNotIn("Defs.lean:", output)

    def test_percolator_and_literal_qualified_names(self):
        self.write("Percolator/Defs.lean", "def Foo.bar := 0\n")
        self.write("Percolator/Use.lean",
                   "#check Foo.bar\n#check FooXbar\n#check Foo.bar\n")
        output = self.pack(["Percolator/Defs.lean"], "Foo.bar")
        self.assertIn("### `Foo.bar` (2 external hits)", output)
        self.assertNotIn("FooXbar", output)

    def test_generated_files_and_non_lean_files_are_excluded(self):
        self.write("Defs.lean", "def demo := 0\n")
        for path in [".lake/Use.lean", ".git/Use.lean", "build/Use.lean",
                     "Notes.txt"]:
            self.write(path, "#check demo\n")
        output = self.pack(["Defs.lean"], "demo")
        self.assertIn("### `demo` (0 external hits)", output)

    def test_multiple_symbols_and_preview_limit(self):
        self.write("Defs.lean", "def demo := 0\n")
        self.write("Use.lean", "#check demo demo\n" * 30 + "#check demoExtra\n")
        output = self.pack([str(self.repo / "Defs.lean")], "demo", "demoExtra", "missing")
        self.assertIn("### `demo` (31 external hits)", output)
        self.assertIn("(+6 more)", output)
        self.assertIn("### `demoExtra` (1 external hits)", output)
        self.assertIn("Use.lean:31:#check demoExtra", output)
        self.assertIn("### `missing` (0 external hits)", output)
        self.assertNotIn("Use.lean:26:", output)


if __name__ == "__main__":
    unittest.main()
