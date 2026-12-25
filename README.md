# 3D Anisotropic Calderón Logarithmic Stability Near the Identity, Modulo Boundary-Fixing Gauge (Lean 4.36.0)

Standalone, axiom-clean Lean 4.36.0 + Mathlib formalization of **unconditional logarithmic stability for the 3D anisotropic Calderón problem near the identity metric, modulo diffeomorphism gauge**:

1. **`anisotropic_calderon_log_stability_boundary_fixing_gauge_3d`** (**Theorem B — Boundary-Fixing Gauge**): For every `L > 0`, there exist `δ₁, C > 0` such that for any `C¹⁸`-small perturbation `P` (`δ ≤ δ₁`) supported in `Q_L` with `1 + P` uniformly elliptic `(1/2, 2)` and weak `H¹(Q_L)` DtN gap `≤ ε` against `1`, there exists a `C³` diffeomorphism `(F, G)` of `Q_{L+1}` **fixing `∂Q_L` pointwise (`∀ x, (∃ j, L / 2 ≤ |x j|) → F x = x`, mapping `Q_L` onto itself)** such that the squared Frobenius defect `|F_*(1 + P) - 1|_F²` is Lebesgue integrable on `ℝ³`, `ε = 0 ⇒ F_*(1 + P) = 1`, and `ε < 1 ⇒ ∫ |F_*(1 + P) - 1|_F² ≤ C ε^{1/90} + C δ² / (log(1/ε))⁵`.
2. **`anisotropic_calderon_log_stability_near_identity_3d`** (**Theorem A — Linear-in-`ε` Term vs. Theorem B's `ε^{1/90}` Term**): With a gauge fixing the outside of `Q_{L+1/2}`, yields integrability of the squared Frobenius defect and the upper bound `∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵` (a linear-in-`ε` upper-bound term in contrast to Theorem B's `ε^{1/90}` term).
3. **`anisotropic_calderon_log_stability_hypotheses_nonvacuous_3d`**: For every `L > 0` and `δ > 0`, certifies an existential witness `(P, ε)` satisfying continuity and `(1/2, 2)` ellipticity of `1 + P`, `P 0 ≠ 0`, entrywise `C¹⁸` bound `MSmall 18 δ P`, vanishing outside `Q_L`, `0 < ε < 1`, and weak `H¹(Q_L)` DtN gap `≤ ε` (constructed in the proof as a smooth scalar bump `P = (s φ) • 1`).
4. **`anisotropic_calderon_log_stability_nontrivial_example_3d`**: For every `L > 0` and `0 < δ ≤ δ₁`, certifies an existential witness `(P, ε, F, G)` meeting all of the above regularity, support, ellipticity, `P 0 ≠ 0`, `0 < ε < 1`, and DtN-gap conditions together with Lebesgue integrability of `|F_*(1 + P) - 1|_F²` and the Theorem A upper bound `∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵` (again constructed in the proof from the smooth scalar bump).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
