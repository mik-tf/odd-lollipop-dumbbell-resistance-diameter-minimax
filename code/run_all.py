"""Master verification runner for odd-lollipop-dumbbell-resistance-diameter-minimax."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def main() -> int:
    c99_res = subprocess.run(["bash", str(ROOT / "code" / "run_c99.sh")], check=False)
    if c99_res.returncode != 0:
        print("FAIL: run_c99.sh failed", file=sys.stderr)
        return 1
    py_res = subprocess.run([sys.executable, "-B", str(ROOT / "code" / "verify.py")], check=False)
    if py_res.returncode != 0:
        print("FAIL: verify.py failed", file=sys.stderr)
        return 1
    print("ALL PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
