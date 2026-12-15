"""Run the exact interval arithmetic of check_intervals.py on paper/main.tex.

check_intervals.py is the verifier of the audited release, copied unchanged.
It reads the parameter table, the four rows, the coverage tables and the
printed inequalities of Sections 4-6 from the LaTeX source and rechecks them
with integer and rational arithmetic. Only the standard library is used.

Usage, from the repository root:  python3 -I scripts/check_paper.py [paper/main.tex]
"""
from hashlib import sha256
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))  # python3 -I does not add the script folder

from check_intervals import check  # noqa: E402


def main(argv):
    path = Path(argv[1]) if len(argv) > 1 else ROOT / "paper" / "main.tex"
    source = path.read_bytes()
    try:
        shown = path.resolve().relative_to(ROOT).as_posix()
    except ValueError:
        shown = path.name
    print("Checked file", shown)
    print("LaTeX SHA-256", sha256(source).hexdigest())
    check(source.decode("utf-8"))
    print("PASS. These checks only concern the finite interval template.")


if __name__ == "__main__":
    main(sys.argv)
