"""Re-run the finite checks in isolation from all validation logs."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent
SCRIPTS = (
    "checks/verify_sharp_centre.py",
    "checks/check_maximal_trees.py",
    "checks/check_first_inverse.py",
    "checks/check_second_inverse_sections.py",
    "checks/check_terminal_simultaneous_split.py",
    "checks/check_classification_referee.py",
    "checks/check_heavy_equality_lifts.py",
    "check_models.py",
)

if __name__ == "__main__":
    if not __debug__ or sys.flags.optimize:
        raise SystemExit("Run with Python assertions enabled.")
    for name in SCRIPTS:
        print(f"\n### {name}", flush=True)
        subprocess.run([sys.executable, "-B", "-E", "-X", "utf8", str(ROOT / name)],
                       cwd=ROOT, check=True)
    print("\nAll finite checks passed.")
