#!/usr/bin/env bash
set -euo pipefail
proof_repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
cd -- "$proof_repo_root"
python3 tools/combine-english.py
proof_tex_build="$(mktemp -d "${TMPDIR:-/tmp}/foulkes-english.XXXXXX")"
trap 'rm -rf -- "$proof_tex_build"' EXIT
for proof_tex_pass in 1 2 3; do
  if ! lualatex -interaction=nonstopmode -halt-on-error \
      -output-directory="$proof_tex_build" english/foulkes-partial-results.tex \
      > "$proof_tex_build/compiler-output.txt" 2>&1; then
    cat "$proof_tex_build/compiler-output.txt" >&2
    exit 1
  fi
done
mkdir -p docs/validation
cp "$proof_tex_build/compiler-output.txt" docs/validation/combined-english-build.txt
cp "$proof_tex_build/foulkes-partial-results.pdf" english/foulkes-partial-results.pdf
python3 - <<'PY'
import hashlib
import json
from pathlib import Path
p=Path('english/consolidation-receipt.json')
j=json.loads(p.read_text())
j['build']={'engine':'LuaLaTeX','passes':3,'log':'docs/validation/combined-english-build.txt'}
for field,file in [('pdfSha256','english/foulkes-partial-results.pdf'),('logSha256','docs/validation/combined-english-build.txt')]:
    j['build'][field]=hashlib.sha256(Path(file).read_bytes()).hexdigest()
p.write_text(json.dumps(j,indent=2)+'\n')
PY
printf '%s\n' 'Built english/foulkes-partial-results.pdf'
