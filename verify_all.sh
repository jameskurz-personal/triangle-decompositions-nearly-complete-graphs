#!/usr/bin/env bash
# verify_all.sh: one-command verification of the paper scripts and Lean 4.37.0 proof.
set -euo pipefail

usage() {
  cat <<'EOF'
Usage: ./verify_all.sh [--python-only | --lean-only] [Lean options]

Part 1  Deterministic Python verification scripts:
        - `scripts/verify_paper19.py` (25,908 baseline assertions)
        - `scripts/verify_w5_sts1.py` (version 3.0 exact rational & 50-digit checks)
Part 2  The Lean 4.37.0 proof of the version 2.0 foundation: `lean/verify_all.sh`
        (hygiene, strict `lake build --wfail`, `leanchecker` kernel replay with
        LEAN_NUM_THREADS=1, strict axiom audit + full-project `TdHostAxiomSweep`,
        and 10/10 `KernelComparator`).

  --python-only   Run Part 1 only.
  --lean-only     Run Part 2 only.
  --help          Show this text.

Options for Part 2:
  --keep-build    Build incrementally.
  --skip-build    Run kernel replay, axiom audit, and comparator on an existing build.
  --build-only    Run hygiene and `lake build` only.
  --jobs N        Limit Lean build threads.
EOF
}

RUN_PYTHON=1
RUN_LEAN=1
LEAN_ARGS=()
while [[ $# -gt 0 ]]; do
  case "$1" in
    --python-only) RUN_LEAN=0 ;;
    --lean-only) RUN_PYTHON=0 ;;
    --skip-build|--keep-build|--build-only|--jobs=*) LEAN_ARGS+=("$1") ;;
    --jobs)
      [[ $# -ge 2 ]] || { echo "--jobs needs a positive integer" >&2; exit 2; }
      LEAN_ARGS+=("--jobs" "$2")
      shift
      ;;
    -h|--help) usage; exit 0 ;;
    *) echo "Unknown option: $1" >&2; usage >&2; exit 2 ;;
  esac
  shift
done
if [[ "$RUN_PYTHON" -eq 0 && "$RUN_LEAN" -eq 0 ]]; then
  echo "--python-only and --lean-only exclude each other" >&2
  exit 2
fi

DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
LEAN_VERIFY="$DIR/lean/verify_all.sh"
PYTHON="${PYTHON:-python3}"

command -v "$PYTHON" >/dev/null || { echo "$PYTHON not found. Python 3 is required." >&2; exit 1; }
if [[ "$RUN_LEAN" -eq 1 ]]; then
  [[ -x "$LEAN_VERIFY" ]] || { echo "Not found or not executable: $LEAN_VERIFY" >&2; exit 1; }
  if ! PATH="$HOME/.elan/bin:$PATH" command -v lake >/dev/null; then
    echo "lake not found. Install elan (https://github.com/leanprover/elan)," >&2
    echo "or run only the Python checks: ./verify_all.sh --python-only" >&2
    exit 1
  fi
fi

PYTHON_RESULT="not run"
LEAN_RESULT="not run"

if [[ "$RUN_PYTHON" -eq 1 ]]; then
  echo "=== Part 1: Python consistency and exact-arithmetic checks"
  unset PYTHONOPTIMIZE
  OUT="$(mktemp -d)"
  trap 'rm -rf "$OUT"' EXIT
  if ! "$PYTHON" -I -c 'import mpmath' 2>/dev/null; then
    echo "  mpmath is missing in isolated Python. Installing into a temporary venv."
    if ! { "$PYTHON" -m venv "$OUT/venv" && "$OUT/venv/bin/python" -m pip install --quiet --disable-pip-version-check mpmath; }; then
      echo "Could not install mpmath. Install mpmath and retry." >&2
      exit 1
    fi
    PYTHON="$OUT/venv/bin/python"
  fi
  if "$PYTHON" -I -W error "$DIR/scripts/verify_paper19.py" >"$OUT/verify_paper19.log" 2>&1; then
    echo "  PASS: scripts/verify_paper19.py"
  else
    echo "  FAIL: scripts/verify_paper19.py"
    cat "$OUT/verify_paper19.log"
    exit 1
  fi
  if "$PYTHON" -I -W error "$DIR/scripts/verify_w5_sts1.py" >"$OUT/verify_w5_sts1.log" 2>&1; then
    echo "  PASS: scripts/verify_w5_sts1.py"
  else
    echo "  FAIL: scripts/verify_w5_sts1.py"
    cat "$OUT/verify_w5_sts1.log"
    exit 1
  fi
  PYTHON_RESULT="PASS (baseline 25,908 assertions + v3.0 exact suite, $((SECONDS / 60))m $((SECONDS % 60))s)"
fi

if [[ "$RUN_LEAN" -eq 1 ]]; then
  echo
  echo "=== Part 2: Lean 4.37.0 proof (version 2.0 foundation)"
  LEAN_START=$SECONDS
  "$LEAN_VERIFY" ${LEAN_ARGS[@]+"${LEAN_ARGS[@]}"} || {
    echo "LEAN VERIFICATION FAILED" >&2
    exit 1
  }
  LEAN_RESULT="PASS ($(((SECONDS - LEAN_START) / 60))m $(((SECONDS - LEAN_START) % 60))s)"
fi

echo
echo "Result"
echo "  Python checks: $PYTHON_RESULT"
echo "  Lean proof:    $LEAN_RESULT"
if [[ "$RUN_PYTHON" -eq 1 && "$RUN_LEAN" -eq 1 ]]; then
  echo "EVERYTHING PASSED."
else
  echo "The requested part passed."
fi
