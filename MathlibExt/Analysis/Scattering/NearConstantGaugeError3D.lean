/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
public import MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D

/-!
# The coordinate change near the identity, with an error linear in the data gap

Rung A2 toward log stability for the anisotropic Calderón problem near the identity. Let
`A = 1 + P` on the cube `Q'' = Q_{L+1}`, with `P` small and `P = 0` off `Q_L`. The Dirichlet
coordinates `Y_j` are the weak `A`-solutions on `Q''` with `Y_j - x_j ∈ H¹₀(Q'')`, and
`v_j = Y_j - x_j` is the corrector. The coordinate change will be `Φ = id + χ v`.

This file fixes the interface of the rung:

* `dirCoord`, `dirCorr`: `Y_j` and `v_j` as elements of `H¹(Q'')`.
* `GaugeRegularity`: the **named input** delivered by the regularity rung (paper §2d): near the
  cube, `v_j` has a `C⁶` representative whose `C⁶` size is `O(δ)` when `P` has `C¹⁸` size `δ`.
* `HarmonicInterior`: the **named input** for interior estimates of weakly harmonic `C⁶`
  functions (paper §2c), in the form the assembly applies it.

and proves the parts that need neither input:

* `gradNorm_dirCoord_le`: `‖∇Y_j‖_{L²(Q'')} ≤ 4 ‖∇x_j‖_{L²(Q'')}`.
* `dirCoord_harmonic`, `dirCorr_mem`: `Y_j` is an `A`-solution and `v_j ∈ H¹₀(Q'')`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology ContDiff

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeError3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D

/-- The coordinate function `x ↦ x j`. -/
def coordFn (j : Fin 3) : R3 → ℝ := fun y => y j

theorem contDiff_coordFn (j : Fin 3) {n : WithTop ℕ∞} : ContDiff ℝ n (coordFn j) :=
  (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- `0 < L + 1` from `0 < L`. -/
theorem pos_succ (hL : 0 < L) : 0 < L + 1 := by linarith

/-- The Dirichlet coordinate `Y_j ∈ H¹(Q_{L+1})`: the `(1 + P)`-solution with `Y_j - x_j ∈ H¹₀`. -/
def dirCoord (j : Fin 3) : H1Box3 (L + 1) :=
  weakAnisoDirichletLift (pos_succ hL) (by norm_num : (0 : ℝ) < 1 / 2) hPc hE
    (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j))

/-- The corrector `v_j = Y_j - x_j ∈ H¹₀(Q_{L+1})`. -/
def dirCorr (j : Fin 3) : H1Box3 (L + 1) :=
  dirCoord hL hPc hE j - embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)

theorem dirCorr_mem (j : Fin 3) : dirCorr hL hPc hE j ∈ H10Box3 (L + 1) (pos_succ hL) :=
  weakAnisoDirichletLift_sub_mem _ _ hPc hE _

theorem dirCoord_harmonic (j : Fin 3) :
    ∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun x => 1 + P x)
      (dirCoord hL hPc hE j) e = 0 :=
  weakAnisoDirichletLift_harmonic _ _ hPc hE _

/-- Paper §2a: `‖∇Y_j‖ ≤ 4 ‖∇x_j‖` on `Q_{L+1}` (ellipticity constants `1/2` and `2`). -/
theorem gradNorm_dirCoord_le (j : Fin 3) :
    Real.sqrt (h1GradNormSq (L + 1) (dirCoord hL hPc hE j)) ≤
      4 * Real.sqrt (h1GradNormSq (L + 1)
        (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j))) := by
  have h := gradNorm_lift_le (pos_succ hL) (by norm_num : (0 : ℝ) < 1 / 2) hPc hE
    (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j))
  unfold dirCoord
  linarith

/-! ### The named inputs -/

/-- **Named input (rung A2-reg, paper §2d).** Near the cube, on `Q_{L+3/4}`, the corrector
`v_j` agrees almost everywhere (value and gradient) with a `C⁶` function `w` on `ℝ³` whose
derivatives up to order `6` are bounded by `K δ`, where `δ ≤ δ₀` bounds the derivatives of `P` up
to order `18`. -/
def GaugeRegularity (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (δ : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x),
      δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
      ∀ j : Fin 3, ∃ w : R3 → ℝ, Small 6 (K * δ) w ∧
        ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
          ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x

/-- **Named input (paper §2c).** Interior estimate for weakly harmonic `C⁶` functions: on a
ball of radius `r ≤ 1` the derivatives of order `k ≤ 6` at the centre are bounded by
`C r^{-k-3/2}` times the `L²` norm on the ball. -/
def HarmonicInterior : Prop :=
  ∀ k : ℕ, k ≤ 6 → ∃ C : ℝ, 0 < C ∧ ∀ (w : R3 → ℝ) (x : R3) (r : ℝ), 0 < r → r ≤ 1 →
    ContDiff ℝ 6 w →
    (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x r →
      ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0) →
    ‖iteratedFDeriv ℝ k w x‖ ≤
      C * r ^ (-(k : ℝ) - 3 / 2) * Real.sqrt (∫ y in Metric.ball x r, w y ^ 2)

end MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
