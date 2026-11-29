#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
pdflatex -interaction=nonstopmode -halt-on-error -output-directory english english/transversal-restriction.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory english english/transversal-restriction.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory english english/three-row-two.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory english english/three-row-two.tex
