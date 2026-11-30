#!/usr/bin/env python3
"""Check reviewed statements against registered declarations after closed imports."""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(repo: Path, folder: str, lock: str | None) -> dict:
    package = repo / folder
    state = json.loads((package / "state.json").read_text())
    items = state["plan"]["items"]
    missing = [item["id"] for item in items if item["id"] not in state["proved"]]
    if missing:
        raise RuntimeError(f"{folder}: still unproved: {', '.join(missing)}")
    module_root = state["input"]["moduleRoot"]
    target = repo / "docs/reviews/final-reviewed-endpoints" / folder
    target.mkdir(parents=True, exist_ok=True)
    lines = [f"import {module_root}.{item['id']}" for item in items]
    lines += ["", "set_option maxHeartbeats 2000000", ""]
    if folder == "formalization-branching":
        lines += ["attribute [local instance 100] LieRing.ofAssociativeRing", ""]
    sources = {}
    artifacts = {}
    endpoints = {}
    names = []
    for item in items:
        item_id = item["id"]
        source = package / module_root / f"{item_id}.lean"
        actual_hash = sha(source)
        if actual_hash != state["proved"][item_id]:
            raise RuntimeError(f"{folder}: registered source hash changed: {item_id}")
        sources[str(source.relative_to(repo))] = actual_hash
        artifact = package / ".lake/build/lib/lean" / module_root / f"{item_id}.olean"
        if not artifact.is_file():
            raise RuntimeError(f"{folder}: missing registered artifact: {item_id}")
        for file in artifact.parent.glob(artifact.name + "*"):
            if file.is_file():
                artifacts[str(file.relative_to(repo))] = sha(file)
        endpoint = state.get("proofStatements", {}).get(item_id) or state["translations"].get(item_id)
        if not endpoint:
            raise RuntimeError(f"{folder}: missing endpoint: {item_id}")
        endpoints[item_id] = endpoint
        name = f"FinalReviewed_{item_id}"
        names.append(name)
        if item["kind"] == "definition":
            lines += [f"theorem {name} :",
                      f"    (_root_.{item_id} : (\n{endpoint['type']}\n)) =",
                      f"      ({endpoint['value']}) := by", "  rfl"]
        else:
            lines += [f"theorem {name} : (", endpoint["type"], ") := by",
                      f"  exact _root_.{item_id}"]
        lines += [f"#print axioms {name}", ""]
    source = target / "ReviewedEndpoints.lean"
    source.write_text("\n".join(lines))
    snapshot = target / "endpoints.json"
    snapshot.write_text(json.dumps({"input": state["input"], "endpoints": endpoints,
                                    "registeredSources": sources,
                                    "registeredArtifacts": artifacts}, indent=2) + "\n")
    command = ["lake", "env", "lean", str(source)]
    if lock:
        command = ["flock", lock, *command]
    result = subprocess.run(command, cwd=package, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    log = target / "ReviewedEndpoints.log"
    log.write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"{folder}: closed endpoint compilation failed; see {log}")
    printed = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout))
    for name in re.findall(r"'([^']+)' does not depend on any axioms", result.stdout):
        printed[name] = ""
    for name in names:
        if name not in printed:
            raise RuntimeError(f"{folder}: missing axiom output for {name}")
        axioms = {part.strip() for part in printed[name].split(",") if part.strip()}
        if not axioms <= {"propext", "Classical.choice", "Quot.sound"}:
            raise RuntimeError(f"{folder}: unexpected axioms for {name}: {axioms}")
    for file, expected in {**sources, **artifacts}.items():
        if sha(repo / file) != expected:
            raise RuntimeError(f"{folder}: source changed during check: {file}")
    report = {"status": "passed", "endpointCount": len(items),
              "method": "Closed imports of registered modules; exact reviewed theorem types and definition values; standard-axiom checks.",
              "files": {path.name: sha(path) for path in (source, snapshot, log)},
              "registeredSources": sources, "registeredArtifacts": artifacts}
    (target / "receipt.json").write_text(json.dumps(report, indent=2) + "\n")
    return {"package": folder, "status": "passed", "endpointCount": len(items)}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compile-lock")
    args = parser.parse_args()
    repo = Path(__file__).resolve().parents[1]
    for folder in ("formalization-three-row", "formalization-branching"):
        print(json.dumps(check(repo, folder, args.compile_lock)), flush=True)


if __name__ == "__main__":
    main()
