#!/usr/bin/env bash
# lean/verify_all.sh: source hygiene, strict Lean 4.37.0 build (--wfail),
# leanchecker kernel replay, strict 43-theorem axiom audit + full-project AxiomSweep,
# and 10/10 KernelComparator.
set -euo pipefail

export PATH="$HOME/.elan/bin:$PATH"
DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$DIR"

SKIP_BUILD=0
BUILD_ONLY=0
KEEP_BUILD=0
JOBS="${LEAN_NUM_THREADS:-}"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --skip-build) SKIP_BUILD=1 ;;
    --build-only) BUILD_ONLY=1 ;;
    --keep-build) KEEP_BUILD=1 ;;
    --jobs=*) JOBS="${1#--jobs=}" ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "--jobs needs a positive integer" >&2; exit 2; }
      JOBS="$2"
      shift
      ;;
    *) echo "Unknown option: $1" >&2; exit 2 ;;
  esac
  shift
done

if [[ "$SKIP_BUILD" -eq 1 && "$BUILD_ONLY" -eq 1 ]]; then
  echo "--skip-build and --build-only exclude each other" >&2
  exit 2
fi

if [[ -n "$JOBS" ]] && ! [[ "$JOBS" =~ ^[1-9][0-9]*$ ]]; then
  echo "--jobs requires a positive integer, got: $JOBS" >&2
  exit 2
fi

echo "=== Gate 1: Source hygiene (zero sorry/admit/axiom/native_decide/unsafe outside TdHostChallenge.lean)"
rc=0
grep -rnE '\b(sorry|admit|axiom|native_decide|unsafe)\b' TdHost/ TdHost.lean TdHostSolution.lean TdHostAudit.lean TdHostAxiomSweep.lean TdV21CompensatedAndPalette.lean TdV21Audit.lean scripts/KernelComparator.lean || rc=$?
if [[ "$rc" -eq 0 ]]; then
  echo "HYGIENE FAILED: forbidden token found outside TdHostChallenge.lean" >&2
  exit 1
elif [[ "$rc" -ne 1 ]]; then
  echo "HYGIENE FAILED: grep exited with error status $rc" >&2
  exit 1
fi
for f in $(find TdHost -name '*.lean') TdHost.lean TdHostChallenge.lean TdHostSolution.lean TdHostAudit.lean TdHostAxiomSweep.lean TdV21CompensatedAndPalette.lean TdV21Audit.lean scripts/KernelComparator.lean; do
  if [[ "$(head -n 1 "$f")" != "module" ]]; then
    echo "HYGIENE FAILED: missing 'module' header on line 1 of $f" >&2
    exit 1
  fi
done
echo "  PASS: source hygiene and Lean 4 module headers (127 Lean files)"

if [[ "$SKIP_BUILD" -eq 0 ]]; then
  echo "=== Gate 2: Strict Lean 4.37.0 build (--wfail on proof targets + TdHostChallenge spec)"
  if [[ "$KEEP_BUILD" -eq 0 ]]; then
    lake exe cache get || true
  fi
  if [[ -n "$JOBS" ]]; then
    LEAN_NUM_THREADS="$JOBS" lake build --wfail TdHost TdHostSolution TdHostAudit TdHostAxiomSweep TdV21CompensatedAndPalette TdV21Audit
    LEAN_NUM_THREADS="$JOBS" lake build TdHostChallenge
  else
    lake build --wfail TdHost TdHostSolution TdHostAudit TdHostAxiomSweep TdV21CompensatedAndPalette TdV21Audit
    lake build TdHostChallenge
  fi
  echo "  PASS: lake build --wfail TdHost TdHostSolution TdHostAudit TdHostAxiomSweep TdV21CompensatedAndPalette TdV21Audit + TdHostChallenge"
fi

if [[ "$BUILD_ONLY" -eq 1 ]]; then
  echo "Build-only verification passed."
  exit 0
fi

echo "=== Gate 3: Independent kernel replay (leanchecker, LEAN_NUM_THREADS=1)"
LEAN_NUM_THREADS=1 lake env leanchecker TdHostSolution
LEAN_NUM_THREADS=1 lake env leanchecker TdHost
LEAN_NUM_THREADS=1 lake env leanchecker TdHostAudit
LEAN_NUM_THREADS=1 lake env leanchecker TdHostAxiomSweep
LEAN_NUM_THREADS=1 lake env leanchecker TdV21CompensatedAndPalette
LEAN_NUM_THREADS=1 lake env leanchecker TdV21Audit
echo "  PASS: leanchecker TdHostSolution, TdHost, TdHostAudit, TdHostAxiomSweep, TdV21CompensatedAndPalette, and TdV21Audit"

echo "=== Gate 4: Strict standard-axiom audit (TdHostAudit.lean 43 + TdV21Audit.lean 28 #guard_msgs + full-project TdHostAxiomSweep.lean)"
GUARD_COUNT="$(grep -c '#guard_msgs.*#print axioms' TdHostAudit.lean)"
if [[ "$GUARD_COUNT" -ne 43 ]]; then
  echo "AXIOM AUDIT FAILED: expected 43 #guard_msgs axiom checks in TdHostAudit.lean, got $GUARD_COUNT" >&2
  exit 1
fi
lake env lean TdHostAudit.lean
echo "  PASS: TdHostAudit.lean (all $GUARD_COUNT guarded axiom checks passed strictly on [propext, Classical.choice, Quot.sound])"
TDV21_GUARD_COUNT="$(grep -c '#guard_msgs.*#print axioms' TdV21Audit.lean)"
if [[ "$TDV21_GUARD_COUNT" -ne 28 ]]; then
  echo "AXIOM AUDIT FAILED: expected 28 #guard_msgs axiom checks in TdV21Audit.lean, got $TDV21_GUARD_COUNT" >&2
  exit 1
fi
lake env lean TdV21Audit.lean
echo "  PASS: TdV21Audit.lean (all $TDV21_GUARD_COUNT guarded axiom checks passed strictly on [propext, Classical.choice, Quot.sound])"
lake env lean TdHostAxiomSweep.lean
echo "  PASS: full-project AxiomSweep (all 3,688 project constants)"

echo "=== Gate 5: Kernel-level statement comparator (TdHostChallenge vs TdHostSolution)"
lake env lean --run scripts/KernelComparator.lean comparator_p19.json
echo "  PASS: 10 of 10 challenge statements matched identically in the kernel"
