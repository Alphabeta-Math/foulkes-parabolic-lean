#!/usr/bin/env bash
set -euo pipefail

if [[ $# -gt 1 || ( $# -eq 1 && $1 != --bootstrap ) ]]; then
  echo "Usage: $0 [--bootstrap]" >&2
  exit 2
fi

proof_repo_root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)"
for proof_package in formalization-three-row formalization-branching; do
  (
    cd -- "$proof_repo_root/$proof_package"
    if [[ ${1:-} == --bootstrap ]]; then
      lake update
      lake exe cache get
    fi
    lake --try-cache build
  )
done
