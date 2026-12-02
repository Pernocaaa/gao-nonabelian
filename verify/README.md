# Verification Suite (`verify/`)

Standalone verification files kept outside the `GaoNonabelian` Lake target.

## Files

| File | Purpose |
| :--- | :--- |
| `target_standalone.lean` | Mathlib-only spec (no `GaoNonabelian` imports): 8 definitions via `sInf` and 21 theorems. |
| `submission_standalone.lean` | Proofs of `target_standalone.lean` from `GaoNonabelian`. |
| `target_full.lean` | 51 main theorems across all 19 `GaoNonabelian.*` modules. |
| `submission_full.lean` | Proofs of `target_full.lean` from `GaoNonabelian`. |
| `audit_all_axioms.lean` | Checks all `GaoNonabelian.*` declarations for axioms, `sorryAx`, `Lean.ofReduceBool`, `unsafe`, and `partial`. |
| `run_verify.ps1` | Compiles specs, runs `audit_all_axioms.lean`, runs `leanchecker --fresh`, and optionally runs `SafeVerify`. |

## Usage

Run `lake build` first, then from the repository root:

```powershell
# Audit + leanchecker --fresh
.\verify\run_verify.ps1

# Include SafeVerify
.\verify\run_verify.ps1 -SafeVerifyDir C:\path\to\SafeVerify
```

On Linux / macOS:

```bash
export LEAN_PATH="$PWD/verify:$(lake env printenv LEAN_PATH)"
lean --root=verify -o verify/target_standalone.olean verify/target_standalone.lean
lean --root=verify -o verify/submission_standalone.olean verify/submission_standalone.lean
lean --root=verify -o verify/target_full.olean verify/target_full.lean
lean --root=verify -o verify/submission_full.olean verify/submission_full.lean
lean --run verify/audit_all_axioms.lean
leanchecker --fresh submission_full
```

Note: upstream `GasStationManager/SafeVerify` targets Lean `v4.27.0` and calls `CollectAxioms.collect`; on Lean `v4.36.0`, replace those two calls in `Main.lean` with `Lean.collectAxioms`.
