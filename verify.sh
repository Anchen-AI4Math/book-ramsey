#!/usr/bin/env bash
# Run in the Lean project root. Use an isolated machine for untrusted sources.
set -euo pipefail
export LEAN_NUM_THREADS=1
export REPLAY_JOBS=${REPLAY_JOBS:-6}
export REPLAY_BUDGET=${REPLAY_BUDGET:-64}
export REPLAY_TIMEOUT=${REPLAY_TIMEOUT:-10800}
# The default path compiles the closure. Only skip it for trusted incremental use.
if [[ "${1:-}" != --incremental ]]; then
  timeout -k 30 86400 lake env python3 -u verify_closure.py AuditRamseyExact
fi
lake env bash -euc '
  mkdir -p .lake/build/lib/lean
  export LEAN_PATH="$PWD/.lake/build/lib/lean:$LEAN_PATH"
  timeout 300 lean -o .lake/build/lib/lean/Challenge.olean Challenge.lean
  timeout 300 lean StatementMatch.lean
  timeout 300 lean -o .lake/build/lib/lean/LeapsInBounds/Proofs/Book310/RamseyExact.olean LeapsInBounds/Proofs/Book310/RamseyExact.lean
  timeout 300 lean AuditRamseyExact.lean
  timeout 300 leanchecker LeapsInBounds.Proofs.Book310.RamseyExact
  timeout 600 lean --run ExactDependencies.lean
  timeout 300 lean -o .lake/build/lib/lean/LeapsInBounds/Proofs/Book310/Solution.olean LeapsInBounds/Proofs/Book310/Solution.lean
  timeout 300 leanchecker LeapsInBounds.Proofs.Book310.Solution
  timeout 600 lean --run Check.lean
  timeout 600 lean -s65536 Compact109Rejects.lean
'
