#!/usr/bin/env bash
# Verify the Lean 4 formalization and the exact interval arithmetic for
# "Disjoint Representations in Additive Bases Without Minimal Subbases".
#
#   bash lean/verify.sh            single-file check of all 35 modules (a few minutes)
#   bash lean/verify.sh --full     also: modular build, kernel replay from an empty
#                                  environment, diagnostics, regeneration of the
#                                  single-file editions and their standalone checks
#   bash lean/verify.sh --offline  never download; use an existing Mathlib build
#
# Needs elan (lean-toolchain selects Lean 4.24.0), Git, curl, Bash 4+, GNU
# coreutils and Python 3. The first run downloads the Mathlib v4.24.0 cache
# for the 13 imported modules. If LEAN_PATH already contains a Mathlib v4.24.0
# build, it is used as is. Logs are written to lean/.lake/verify/run-*/.
set -euo pipefail

here=$(cd -- "$(dirname -- "$0")" && pwd)
root=$(cd -- "$here/.." && pwd)
full=0
fetch=1
for arg in "$@"; do
  case "$arg" in
    --full) full=1 ;;
    --offline) fetch=0 ;;
    -h|--help) sed -n '2,14p' "$0"; exit 0 ;;
    *) echo "Unknown option: $arg (try --help)" >&2; exit 2 ;;
  esac
done
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=1 LC_ALL=C
cd "$here"

fail() { printf 'FAIL: %s\n' "$*" >&2; exit 1; }
step() { printf '\n== %s\n' "$*"; }
clean_log() {  # a Lean log must contain no warning, error, panic or sorry
  if grep -Eq 'warning:|error:|PANIC|sorryAx' "$1"; then tail -n 30 "$1" >&2; fail "problem reported in $1"; fi
}
std_axioms() {  # every axiom report must use only the three standard axioms
  local file=$1 count=$2
  local ok="^'[^']+' (depends on axioms: \[(propext|Classical\.choice|Quot\.sound)(, (propext|Classical\.choice|Quot\.sound))*\]|does not depend on any axioms)$"
  [[ $(grep -c . "$file") == "$count" ]] || fail "expected $count axiom reports in $file"
  if grep -Evq "$ok" "$file"; then grep -Ev "$ok" "$file" >&2; fail "nonstandard axiom in $file"; fi
}
compile() {  # compile <source> <log> [olean]
  local src=$1 log=$2
  if [[ $# -eq 3 ]]; then
    lean -j1 -t0 -DwarningAsError=true -o "$3" "$src" > "$log" 2>&1 || { tail -n 30 "$log" >&2; fail "$src did not compile"; }
  else
    lean -j1 -t0 -DwarningAsError=true "$src" > "$log" 2>&1 || { tail -n 30 "$log" >&2; fail "$src did not compile"; }
  fi
  clean_log "$log"
}

step "Toolchain"
command -v lean >/dev/null || fail "lean is not on PATH; install elan from https://github.com/leanprover/elan"
lean --version
lean --version | grep -Fq 'version 4.24.0' || fail "Lean 4.24.0 is required (see lean/lean-toolchain)"
python3 --version
start=$SECONDS

step "Integrity of the committed files"
(cd "$root" && sha256sum --quiet -c verification/SHA256SUMS) || fail "checksum mismatch against verification/SHA256SUMS"
echo "verification/SHA256SUMS: all $(grep -c . "$root/verification/SHA256SUMS") listed files match"

step "Static scan of the proof sources"
proofs=(Disjoint/*.lean Disjoint.lean StatementAudit.lean Question.lean IntegerChoice.lean Effective.lean
        StrictBox.lean StrictStage.lean StrictEffective.lean StrictDeletion.lean StrictMain.lean
        ReviewProbe.lean Robust.lean OrderCheck.lean Erdos870.lean Strict870.lean AllChecks.lean)
forbidden='sorry|admit|axiom|sorryAx|opaque|unsafe|implemented_by|skipKernelTC|native_decide|extern|ofReduceBool|run_tac|run_cmd|elab|macro|syntax|builtin_initialize|initialize|setEnv|addDecl|partial|run_meta|#eval|#reduce'
if grep -Enw "$forbidden" "${proofs[@]}"; then fail "forbidden token in a proof source"; fi
echo "${#proofs[@]} proof files: no sorry, admit, axiom, native_decide, unsafe, opaque, extern, partial or metaprogramming"

step "Mathlib v4.24.0 environment"
mapfile -t imports < <(grep '^import Mathlib\.' AllChecks.lean | cut -d ' ' -f2)
have_mathlib() {
  local dir
  IFS=: read -r -a dirs <<< "${LEAN_PATH:-}"
  for dir in "${dirs[@]}"; do [[ -n "$dir" && -f "$dir/Mathlib/Tactic/Ring.olean" ]] && return 0; done
  return 1
}
if have_mathlib; then
  echo "Using the Mathlib build already on LEAN_PATH"
else
  command -v lake >/dev/null || fail "lake is not on PATH; install elan"
  if (( fetch )); then
    echo "Fetching the Mathlib cache for the ${#imports[@]} imported modules (first run only)"
    MATHLIB_NO_CACHE_ON_UPDATE=1 lake exe cache get "${imports[@]}"
  fi
  LEAN_PATH=$(lake env printenv LEAN_PATH)
  export LEAN_PATH
  have_mathlib || fail "no Mathlib build found; run without --offline"
fi
python3 -I -c 'import json; m = json.load(open("lake-manifest.json"))["packages"]
print("Pinned Mathlib revision", next(p["rev"] for p in m if p["name"] == "mathlib"), "(lean/lake-manifest.json)")'

mkdir -p .lake/verify
out=$(mktemp -d .lake/verify/run-XXXXXXXX)
echo "Logs in lean/$out"

step "Single-file check: AllChecks.lean ($(wc -l < AllChecks.lean) lines, 35 modules, only Mathlib imports)"
t=$SECONDS
compile AllChecks.lean "$out/AllChecks.log"
grep "^'" "$out/AllChecks.log" > "$out/axioms.log" || true
std_axioms "$out/axioms.log" 97
cmp "$out/axioms.log" "$root/verification/axioms.log" || fail "axiom reports differ from verification/axioms.log"
for goal in StatementAudit.disjoint_counterexample SourceCheck.no_threshold SourceCheck.finite_fillers \
    DisjointBasis.Effective.manuscript DisjointBasis.Strict.quantitative DisjointBasis.Strict.every_rule \
    DisjointBasis.Strict.no_minimal_strict StrictReview.ent95_strict StrictReview.ent95_ordinary \
    DeletionTest.arbitrary_subsets OrderCheck.true_order; do
  grep -Fxq "'$goal' depends on axioms: [propext, Classical.choice, Quot.sound]" "$out/axioms.log" || fail "missing $goal"
done
echo "Compiled with warnings as errors in $((SECONDS - t)) s: 97 axiom reports, all within"
echo "[propext, Classical.choice, Quot.sound], identical to verification/axioms.log"

step "Exact interval arithmetic printed in paper/main.tex"
(cd "$root" && python3 -I -B scripts/check_paper.py paper/main.tex) > "$out/arithmetic.log"
cat "$out/arithmetic.log"
cmp "$out/arithmetic.log" "$root/verification/arithmetic.log" || fail "arithmetic log differs from verification/arithmetic.log"

if (( full )); then
  step "Modular build of the 35 modules into a fresh directory"
  build="$out/build"
  mkdir -p "$build/Disjoint" "$out/modules/Disjoint"
  modules=(Disjoint/{Count,Forcing,Box,Matching,Stage,Global,Rate,Conclusion,Grid,Digits,Zones,Geometry,Separation,Intervals,Low,MainRange,Middle,PackSpecial,Local,Parameters,Source,Maximal}
           Disjoint StatementAudit Question IntegerChoice Effective
           StrictBox StrictStage StrictEffective StrictDeletion StrictMain ReviewProbe Robust OrderCheck)
  base_path=$LEAN_PATH
  export LEAN_PATH="$here/$build:$base_path"
  : > "$out/modular-axioms.log"
  for m in "${modules[@]}"; do
    compile "$m.lean" "$out/modules/$m.log" "$build/$m.olean"
    grep "^'" "$out/modules/$m.log" >> "$out/modular-axioms.log" || true
    printf '  %-22s %2d axiom reports\n' "$m" "$(grep -c "^'" "$out/modules/$m.log" || true)"
  done
  std_axioms "$out/modular-axioms.log" 97
  cmp <(sort "$out/modular-axioms.log") <(sort "$out/axioms.log") || fail "modular and single-file axiom reports differ"
  echo "${#modules[@]} modules: the same 97 axiom reports as the single file"

  step "Diagnostics compared with their audited output"
  for d in Corollaries MemberProbe StrictProbe; do
    compile "checks/$d.lean" "$out/$d.log"
    cmp "$out/$d.log" "checks/$d.expected" || fail "checks/$d.lean output differs from checks/$d.expected"
    echo "  checks/$d.lean: output identical to checks/$d.expected"
  done

  step "Kernel replay of all project declarations, then of their closure from an empty environment"
  mapfile -t roots < <(printf '%s\n' "${imports[@]}" | sort -u)
  oleans=("$build"/Disjoint/*.olean "$build"/{Disjoint,StatementAudit,Question,IntegerChoice,Effective}.olean
          "$build"/{StrictBox,StrictStage,StrictEffective,StrictDeletion,StrictMain,ReviewProbe,Robust,OrderCheck}.olean)
  [[ ${#oleans[@]} == 35 ]] || fail "expected 35 compiled modules"
  lean -j1 -t0 -DwarningAsError=true --run tools/ReplayTests.lean "${roots[@]}" -- "${oleans[@]}" \
    > "$out/kernel-replay.log" 2>&1 || { tail -n 30 "$out/kernel-replay.log" >&2; fail "kernel replay failed"; }
  clean_log "$out/kernel-replay.log"
  grep -Fxq 'Read 1285 project declarations from 35 files' "$out/kernel-replay.log" || fail "unexpected declaration count"
  grep -Fq 'Empty-environment replay passed. Matched 18471 constants' "$out/kernel-replay.log" || fail "empty-environment replay"
  cmp "$out/kernel-replay.log" "$root/verification/kernel-replay.log" || fail "kernel replay log differs from verification/kernel-replay.log"
  sed -n '1,4p;$p' "$out/kernel-replay.log"
  export LEAN_PATH=$base_path

  step "Single-file editions regenerated from the modules"
  python3 -I -B tools/assemble.py "$out/assembled"
  for f in Erdos870 Strict870 AllChecks; do
    cmp "$out/assembled/$f.lean" "$f.lean" || fail "$f.lean is not the concatenation of the modules"
    echo "  $f.lean: byte-identical"
  done

  step "Standalone checks of Erdos870.lean and Strict870.lean"
  for f in Erdos870:54 Strict870:68; do
    name=${f%:*} count=${f#*:}
    compile "$name.lean" "$out/$name.log"
    grep "^'" "$out/$name.log" > "$out/$name.axioms" || true
    std_axioms "$out/$name.axioms" "$count"
    cmp "$out/$name.axioms" <(head -n "$count" "$out/axioms.log") || fail "$name.lean axiom reports differ"
    echo "  $name.lean: $count axiom reports, identical to the first $count of AllChecks.lean"
  done
fi

step "PASS ($((SECONDS - start)) s)"
if (( full )); then
  echo "All 35 modules, the kernel replay, the diagnostics, the three single-file editions and the interval arithmetic were verified."
else
  echo "AllChecks.lean (all 35 modules) and the interval arithmetic were verified. Run with --full for the modular build and kernel replay."
fi
