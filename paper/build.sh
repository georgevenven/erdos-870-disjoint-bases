#!/usr/bin/env bash
# Build paper/main.pdf from paper/main.tex with pdfLaTeX (three passes).
# Auxiliary files go to paper/build/, which git ignores. The build fails if
# the log reports a warning, an overfull or underfull box, or an undefined
# reference. pdfTeX omits creation dates and IDs, so the output is
# reproducible for a fixed TeX installation.
set -euo pipefail
cd "$(dirname "$0")"
command -v pdflatex >/dev/null || { echo "pdflatex not found" >&2; exit 1; }
mkdir -p build
for pass in 1 2 3; do
  if ! pdflatex -interaction=nonstopmode -halt-on-error -output-directory=build \
      main.tex > "build/pass$pass.txt" 2>&1; then
    tail -n 40 "build/pass$pass.txt" >&2
    echo "pdflatex failed in pass $pass" >&2
    exit 1
  fi
done
if grep -n -i -E 'warning|overfull|underfull|undefined|rerun to get' build/main.log \
    | grep -v -E 'Package: infwarerr' ; then
  echo "The LaTeX log above reports problems" >&2
  exit 1
fi
cp build/main.pdf main.pdf
pages=$(pdfinfo main.pdf 2>/dev/null | awk '/^Pages:/ {print $2}')
echo "Built paper/main.pdf (${pages:-?} pages) with a clean log"
