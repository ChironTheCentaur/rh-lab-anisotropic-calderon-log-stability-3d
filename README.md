# 3D Anisotropic Calderón Logarithmic Stability Near the Identity, Modulo Gauge (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **unconditional logarithmic stability for the 3D anisotropic Calderón problem near the identity metric, modulo diffeomorphism gauge**:

1. **`anisotropic_calderon_log_stability_near_identity_3d`** — For every `L > 0`, there exist `δ₁, C > 0` such that for any `C¹⁸`-small perturbation `P` (`δ ≤ δ₁`) supported in `Q_L` with `1 + P` uniformly elliptic `(1/2, 2)` and weak `H¹(Q_L)` DtN gap `≤ ε` against the identity metric `1`, there exists a `C³` diffeomorphism `(F, G)` of `Q_{L+1}` fixing the outside of `Q_{L+1/2}` such that `ε = 0 ⇒ F_*(1 + P) = 1` and `ε < 1 ⇒ ∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵`.
2. **`anisotropic_calderon_log_stability_hypotheses_nonvacuous_3d`** & **`anisotropic_calderon_log_stability_nontrivial_example_3d`** — Smooth bump perturbation witness `P = (s φ) • 1` (`P 0 ≠ 0`, `0 < ε < 1`) satisfying every hypothesis and realizing the logarithmic stability bound.

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
