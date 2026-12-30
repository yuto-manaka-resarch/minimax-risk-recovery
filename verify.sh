#!/usr/bin/env bash
# Linux preflight for Theorem 2.3. No submission, commits or network writes.
# Run only on a trusted checkout: Lake builds execute project code.
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-2}"
export MATHLIB_NO_CACHE_ON_UPDATE=1
diagnostics="${1:-$PWD/.lake/verification}"
mkdir -p "$diagnostics"
diagnostics=$(cd "$diagnostics" && pwd)
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for bin in python3 lean lake; do command -v "$bin" >/dev/null; done
lean --version | tee "$diagnostics/lean-version.txt"
lake --version
if [[ ! -f lake-manifest.json ]]; then
  echo "Creating a first dependency lock. Inspect and commit it before submission."
  lake update 2>&1 | tee "$diagnostics/lake-update.log"
fi
cp lake-manifest.json "$diagnostics/lake-manifest.json"
python3 - "$work/imports.txt" <<'PY'
import json, pathlib, re, sys
P = pathlib.Path
manifest = json.loads(P("lake-manifest.json").read_text())
versions = {}
for dep in manifest["packages"]:
    if dep["type"] != "git" or not re.fullmatch(r"[a-f0-9]{40}", dep["rev"]):
        sys.exit("Expected a 40-hex Git revision for " + dep["name"])
    if not re.fullmatch(r"https://github[.]com/[a-zA-Z0-9_.-]+/[a-zA-Z0-9_.-]+", dep["url"]):
        sys.exit("Expected a public GitHub URL for " + dep["name"])
    versions[dep["name"]] = dep["rev"]
if "mathlib" not in versions:
    sys.exit("Missing mathlib dependency")
print("Pinned mathlib", versions["mathlib"])
# Fetch only the Mathlib modules used by this project's top-level Lean files.
imports = set()
for source in P(".").glob("*.lean"):
    imports.update(re.findall(r"^\s*(?:public\s+)?(?:meta\s+)?import\s+(Mathlib(?:[.]\w+)*)\b",
                              source.read_text(), re.M))
if not imports:
    sys.exit("Cannot identify the Mathlib imports")
P(sys.argv[1]).write_text("".join(m+"\n" for m in sorted(imports)))
PY
mapfile -t imports <"$work/imports.txt"
lake exe cache get "${imports[@]}" 2>&1 | tee "$diagnostics/cache.log"
cmp lean-toolchain .lake/packages/mathlib/lean-toolchain || {
  [[ "$(tr -d '[:space:]' < lean-toolchain)" == "$(tr -d '[:space:]' < .lake/packages/mathlib/lean-toolchain)" ]] ||
    { echo "The Lean toolchain differs from the one pinned by mathlib."; exit 1; }
}
# Run both builds for a useful migration log even when one of them fails.
failure=0
for target in Challenge Solution; do
  lake build "$target" 2>&1 | tee "$diagnostics/build-$target.log" || failure=1
done
if [[ "$failure" != 0 ]]; then
  echo "Fix the build errors first. Comparator did not run."
  exit 1
fi
if ! command -v bwrap >/dev/null; then
  echo "Linux with bubblewrap is required for the Comparator phase."
  exit 1
fi
prefix=$(lean --print-prefix)
for tool in leanexport leanchecker nanoda_bin con-ron; do
  [[ -x "$prefix/bin/$tool" ]] || { echo "Missing toolchain binary $tool"; exit 1; }
done
# The registry supplies these independent checkers itself. Never add this
# runtime-only field to the submitted comparator.json.
python3 - "$work/runtime.json" "$prefix/bin" <<'PY'
import json, pathlib, sys
P = pathlib.Path
c = json.loads(P("comparator.json").read_text())
if (set(c) != {"challenge_module", "solution_module", "theorem_names", "permitted_axioms"}
        or c["challenge_module"] != "Challenge" or c["solution_module"] != "Solution"
        or c["theorem_names"] != ["PaperMain.theorem_two_three"]
        or sorted(c["permitted_axioms"]) != sorted(["propext", "Quot.sound", "Classical.choice"])):
    sys.exit("Unexpected claim or permissions in comparator.json")
c["external_kernels"] = {key: [str(P(sys.argv[2]) / executable)]
                         for key, executable in [("nanoda", "nanoda_bin"), ("con-ron", "con-ron")]}
P(sys.argv[1]).write_text(json.dumps(c))
PY
lake comparator --config="$work/runtime.json" 2>&1 | tee "$diagnostics/comparator.log"
cmp "$diagnostics/lake-manifest.json" lake-manifest.json
echo "Local comparison passed. Registration still requires Palomar's own checks and the author's decision."
