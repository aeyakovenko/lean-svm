"""Exercise verify_gate.py's default file selection against real Git status output."""
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


class ChangedFilesTest(unittest.TestCase):
    def test_changed_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            repo = Path(tmp)

            def git(*args):
                subprocess.run(["git", *args], cwd=repo, check=True)

            git("init", "-q")
            for name in ["Old.lean", "Deleted.lean", "Modified.lean"]:
                (repo / name).write_text("def x := 1\n")
            git("add", ".")
            git("-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", "base")
            git("mv", "Old.lean", "New Name.lean")
            (repo / "Deleted.lean").unlink()
            (repo / "New").mkdir()
            paths = ["New/Proof.lean", "Δ.lean", "New Name.lean", "Modified.lean"]
            for name in paths:
                (repo / name).write_text("theorem t : True := by sorry\n")

            gate = Path(__file__).with_name("verify_gate.py")
            result = subprocess.run([sys.executable, gate, "--repo", repo], capture_output=True, text=True)
            self.assertEqual(result.returncode, 1, result.stderr)
            self.assertCountEqual(result.stdout.splitlines()[1:], [
                f"  - {name}:1: forbidden token 'sorry'" for name in paths
            ])


if __name__ == "__main__":
    unittest.main()
