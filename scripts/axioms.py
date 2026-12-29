#!/usr/bin/env python3
"""Audit all of Solution, Pairing and QXY in one Lean process after compiling the source tree.

The probe runs outside the proof library. A legacy import from stdin includes
private declarations, and collectAxioms sees transitive dependencies even
when theorem bodies are hidden by the module system.
"""
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[1]
PROBE = """
open Lean
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut found : Array Name := #[]
  let mut count : Nat := 0
  let mut mods : Nat := 0
  for j in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[j]!
    if (`Challenge).isPrefixOf mod then throwError "Problem sheet imported into proof"
    if ! ((`Pairing).isPrefixOf mod || (`QXY).isPrefixOf mod || mod == `Solution) then continue
    mods := mods + 1
    for name in env.header.moduleData[j]!.constNames do
      count := count + 1
      let axs ← collectAxioms name
      for ax in axs do
        unless allowed.contains ax do
          throwError "Forbidden axiom {ax} in {name} from {mod}"
        if ! found.contains ax then found := found.push ax
  unless mods == EXPECTED do throwError "Unexpected module count"
  logInfo m!"Checked {mods} modules and {count} declarations. Axioms {found}"
  for name in #[`AH.fermions, `AH.peierls_response, `AH.paired_phases] do
    let some (.thmInfo _) := env.find? name | throwError "Missing theorem {name}"
    logInfo m!"{name} uses {← collectAxioms name}"
"""


def audit():
    paths = sorted(p for d in ("Pairing", "QXY") for p in (ROOT / d).rglob("*.lean"))
    if not paths:
        raise SystemExit("Empty library")
    paths.append(ROOT / "Solution.lean")
    modules = [".".join(path.relative_to(ROOT).with_suffix("").parts) for path in paths]
    if not all(all(part.isidentifier() for part in name.split(".")) for name in modules):
        raise SystemExit("Invalid module path")
    imports = "".join(f"import {name}\n" for name in modules)
    probe = "import Lean\n" + imports + PROBE.replace("EXPECTED", str(len(modules)))
    subprocess.run(
        ["lake", "env", "lean", "-j1", "--stdin"],
        cwd=ROOT, input=probe, text=True, check=True,
    )


if __name__ == "__main__":
    audit()
