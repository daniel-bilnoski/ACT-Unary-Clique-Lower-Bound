#!/usr/bin/env bash
# Rebuild the proof. With no argument, fetch the pinned library in a new folder.
# With a path argument, reuse an already built cslib-frontier checkout.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
pin=f2d8ff830bedb44659aa33ccdc7fd2be63b6feff
module=CslibFrontier.Computability.Circuit.Monotone.MatchingExponential.LowerBound
toolchain=leanprover/lean4:v4.38.0-rc2
work=$(mktemp -d "${TMPDIR:-/tmp}/unary-clique.XXXXXXXX")
work=$(cd "$work" && pwd)
echo "Build and logs in $work"
if [[ $# = 0 ]]; then
  mkdir "$work/frontier"
  cd "$work/frontier"
  git init -q
  git remote add origin https://github.com/cslib-community/cslib-frontier.git
  git fetch --depth 1 origin "$pin"
  git checkout -q --detach FETCH_HEAD
  test "$(git rev-parse HEAD)" = "$pin"
  test "$(cat lean-toolchain)" = "$toolchain"
  elan toolchain install "$toolchain"
  if [[ ${USE_MATHLIB_CACHE:-1} = 1 ]]; then
    lake exe cache get
  fi
  mapfile -t mathlib < <(awk '$1=="import" && $2~/^Mathlib[.]/ {print $2}' "$here/WorstCaseUnaryClique.lean")
  lake build "$module" "${mathlib[@]}" 2>&1 | tee "$work/build.log"
  git diff --exit-code -- lake-manifest.json lean-toolchain
elif [[ $# = 1 ]]; then
  cd "$1"
  if [[ -d .git || -f .git ]]; then
    test "$(git rev-parse HEAD)" = "$pin" || { echo "Wrong checkout revision" >&2; exit 1; }
  else
    echo "Using prebuilt archive directory. Check provenance.txt for the intended revisions."
  fi
else
  echo "Usage: bash verify.sh [built-cslib-frontier-directory]" >&2
  exit 2
fi
test "$(cat lean-toolchain)" = "$toolchain"
libpath=$(lake env printenv LEAN_PATH)
binpath=$(lake env printenv PATH)
cd "$work"
export PATH="$binpath" LEAN_PATH="$libpath:$work"
cp "$here/WorstCaseUnaryClique.lean" .
lean --version | tee version.log
grep -q 'f0762daa887268d43a6198ba4c4eed7f8e3ad59b' version.log
lean -DwarningAsError=true -o WorstCaseUnaryClique.olean WorstCaseUnaryClique.lean 2>&1 | tee verify.log
for theorem in ACT.worst_case_unary_clique ACT.power_range ACT.unary_clique_lower_bound ACT.graph_reduction Cslib.CryptoNotes.MonotoneMatching.exists_hard_graph; do
  grep -Fxq "'$theorem' depends on axioms: [propext, Classical.choice, Quot.sound]" verify.log || {
    echo "Unexpected axiom report for $theorem" >&2
    exit 1
  }
done
echo 'Source and five axiom checks passed.'
if [[ ${REPLAY:-1} = 1 ]]; then
  leanexport WorstCaseUnaryClique -- ACT.worst_case_unary_clique ACT.power_range > proof.export
  python3 "$here/audit_export.py" proof.export | tee export-audit.log
  leanchecker --from-export proof.export 2>&1 | tee replay.log
fi
