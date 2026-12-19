# An unstable analytic elliptic equilibrium with linear Birkhoff normal form

Complete proof and reproducible offline verification package for **PC-4683**.

## Contents

- `PROOF.md`: Complete self-contained mathematical proof.
- `PC4683.lean`, `check_lean.sh`, `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`: Lean 4.35.0 / Mathlib formalization of key supporting lemmas (verified with `-DwarningAsError=true` and standard axioms only).
- `verify_pc4683.py`: Standalone Python 3 standard-library offline verification script.
- `outputs/verification_log.txt`: Recorded offline verification transcript.
- `AI_TRAJECTORY.md` & `trace/session_trace.jsonl`: Sanitized chronological UTC working trace (130 events across 2 sessions).
- `SHA256SUMS`: SHA-256 manifest of all repository artifacts.

## Offline Reproduction

```sh
python3 -I -B verify_pc4683.py
sh check_lean.sh
shasum -a 256 -c SHA256SUMS
```
