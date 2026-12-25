/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D
public import MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
public import MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D

/-!
# The approximate Fourier identity from exponential solutions and a transfer bound

Rung A4 (paper §5a, §5b) toward log stability for the anisotropic Calderón problem near the
identity. Let `H` be a measurable matrix field supported in the ball of radius `R`, `|H| ≤ δ`.
Assume the **transfer bound** `TransferLe`: for every weak solution `u` of
`div ((1 + H) ∇u) = 0` near a compact set `K` and every harmonic `h`,

  `|∫ H∇u·∇h| ≤ B ‖u‖_{H¹(S)} ‖h‖_{H¹(S₀)}`.

(In the capstone `B` is a constant times the data gap `ε`; this is the output of the gauge rung.)
For `κ ≠ 0`, an orthonormal frame, `τ = |κ|/√2`, `ζ = τ (b₀ + i b₁)` and `η = iκ - ζ` null, take
the exponential solution `u = e^{ζ·x} (1 + φ)` of `AnisotropicCGOExistence3D.exists_cgo_aniso`
and `h = e^{η·x}`. Then

  `|η·Ĥ(κ)ζ| ≤ (4/3) K |κ|² ∫|H|² + 2 V B (1 + |κ|²) e^{2R|κ|}`,  `K = 1 + τ(2R+1)/π`,

whenever `K δ ≤ 1/4`. In the form of `NearConstantApproxFourier3D.FrameValuesLe`.

## Main results

* `TransferLe`: the transfer bound, as a property of `H`.
* `isWeakGradOn_cgo`: `u = e^{ζ·x}(1 + φ)` has weak gradient `e^{ζ·x}(ζ + G)`.
* `frameValues_of_transfer`: the frame bound above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.TwistedBoxFourier3D
open MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D
open MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- **Transfer bound.** For every open `U ⊇ Kc`, every weak solution `u` of
`div ((1 + H) ∇u) = 0` in `U` with `u, ∇u ∈ L²(S)`, and every smooth harmonic `h`,
`|∫ H ∇u·∇h| ≤ B ‖u‖_{H¹(S)} ‖h‖_{H¹(S₀)}`. -/
def TransferLe (Kc S S₀ : Set R3) (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (B : ℝ) : Prop :=
  ∀ U : Set R3, IsOpen U → Kc ⊆ U → ∀ (u : R3 → ℂ) (g : Fin 3 → R3 → ℂ),
    MemLp u 2 (volume.restrict S) → (∀ j, MemLp (g j) 2 (volume.restrict S)) →
    IsWeakGradOn U u g → IsWeakDivFreeOn U (fun i x => ∑ j, ((1 + H x) i j : ℂ) * g j x) →
    ∀ h : R3 → ℂ, ContDiff ℝ ∞ h →
      (∀ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ h y 𝐞(i)) x 𝐞(i) = 0) →
      ‖∫ x, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i)‖ ≤
        B * Real.sqrt (∫ x in S, (‖u x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2)) *
          Real.sqrt (∫ x in S₀, (‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2))

/-! ### The weak gradient of `u = e^{ζ·x} (1 + φ)` -/

theorem fderiv_ew_mul (z : Fin 3 → ℂ) {χ : R3 → ℂ} (hχ : ContDiff ℝ 1 χ) (x : R3) (i : Fin 3) :
    fderiv ℝ (fun y => ew z y * χ y) x 𝐞(i) =
      ew z x * fderiv ℝ χ x 𝐞(i) - z i * ew z x * χ x := by
  have h1 := ((contDiff_ew z).differentiable (by simp) x)
  have h2 := hχ.differentiable one_ne_zero x
  rw [fderiv_fun_mul h1 h2]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul,
    fderiv_ew]
  ring

/-- `u = e^{ζ·x} (1 + φ)` has weak gradient `e^{ζ·x} (ζ + G)` in `U` when `G - ζφ = ∇φ`. -/
theorem isWeakGradOn_cgo {U : Set R3} {ζ : Fin 3 → ℂ} {φ : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hφ : MemLp φ 2) (hG : ∀ j, MemLp (G j) 2)
    (hgrad : IsWeakGradOn U φ fun j x => G j x - ζ j * φ x) :
    IsWeakGradOn U (fun x => ew (-ζ) x * (1 + φ x))
      (fun j x => ew (-ζ) x * (ζ j + G j x)) := by
  intro χ hχ hχc hχU i
  have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by simp)
  set ψ : R3 → ℂ := fun y => ew (-ζ) y * χ y
  have hψ : ContDiff ℝ ∞ ψ := (contDiff_ew _).mul hχ
  have hψc : HasCompactSupport ψ := hχc.mul_left
  have hψU : tsupport ψ ⊆ U := (tsupport_mul_subset_right).trans hχU
  have hd := hgrad ψ hψ hψc hψU i
  have hdψ : ∀ x, fderiv ℝ ψ x 𝐞(i) = ew (-ζ) x * fderiv ℝ χ x 𝐞(i) + ζ i * ψ x := fun x => by
    simp only [ψ]; rw [fderiv_ew_mul _ hχ1]; simp; ring
  -- integrability
  have hcχ : Continuous χ := hχ.continuous
  have hcdχ : Continuous fun x => fderiv ℝ χ x 𝐞(i) :=
    (hχ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcew : Continuous (ew (-ζ)) := (contDiff_ew _).continuous
  have L1 : MemLp (fun x => ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) 2 :=
    (hcew.mul hcdχ).memLp_of_hasCompactSupport (hχc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have L2 : MemLp (fun x => ew (-ζ) x * χ x) 2 :=
    (hcew.mul hcχ).memLp_of_hasCompactSupport hχc.mul_left
  have i1 : Integrable fun x => ew (-ζ) x * fderiv ℝ χ x 𝐞(i) :=
    (hcew.mul hcdχ).integrable_of_hasCompactSupport (hχc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : Integrable fun x => φ x * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) := hφ.integrable_mul L1
  have i3 : Integrable fun x => φ x * ψ x := hφ.integrable_mul L2
  have i4 : Integrable fun x => G i x * ψ x := (hG i).integrable_mul L2
  have i5 : Integrable fun x => ψ x := (hcew.mul hcχ).integrable_of_hasCompactSupport hχc.mul_left
  have e1 : ∫ x, ew (-ζ) x * (1 + φ x) * fderiv ℝ χ x 𝐞(i) =
      (∫ x, ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) + ∫ x, φ x * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) := by
    rw [← integral_add i1 i2]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e2 : ∫ x, ew (-ζ) x * fderiv ℝ χ x 𝐞(i) = -ζ i * ∫ x, ψ x := by
    rw [integral_ew_fderiv (-ζ) hχ1 hχc i]; simp [ψ]
  have e3 : ∫ x, φ x * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) =
      (∫ x, φ x * fderiv ℝ ψ x 𝐞(i)) - ζ i * ∫ x, φ x * ψ x := by
    have i6 : Integrable fun x => φ x * fderiv ℝ ψ x 𝐞(i) := by
      have : (fun x => φ x * fderiv ℝ ψ x 𝐞(i)) =
          fun x => φ x * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) + ζ i * (φ x * ψ x) := by
        funext x; rw [hdψ]; ring
      rw [this]; exact i2.add (i3.const_mul _)
    rw [← integral_const_mul, ← integral_sub i6 (i3.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; rw [hdψ]; ring)
  have e4 : ∫ x, (G i x - ζ i * φ x) * ψ x = (∫ x, G i x * ψ x) - ζ i * ∫ x, φ x * ψ x := by
    rw [← integral_const_mul, ← integral_sub i4 (i3.const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only; ring)
  have e5 : ∫ x, ew (-ζ) x * (ζ i + G i x) * χ x = ζ i * (∫ x, ψ x) + ∫ x, G i x * ψ x := by
    rw [← integral_const_mul, ← integral_add (i5.const_mul _) i4]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [ψ]; ring)
  simp only
  rw [e1, e2, e3, hd, e4, e5]
  ring

/-! ### Pointwise bounds -/

theorem re_sum_le {η : Fin 3 → ℂ} {k : ℝ} (hk : 0 ≤ k) (hη : ∑ j, ‖η j‖ ^ 2 = k ^ 2) (x : R3) :
    ∑ j, (η j).re * x j ≤ k * ‖x‖ := by
  have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (η j).re) (fun j => x j)
  have h2 : ∑ j, (η j).re ^ 2 ≤ k ^ 2 := by
    rw [← hη]
    refine Finset.sum_le_sum fun j _ => ?_
    have := Complex.abs_re_le_norm (η j)
    nlinarith [abs_nonneg (η j).re, sq_abs (η j).re]
  have h3 : ∑ j, (x j) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
  rw [h3] at h1
  have h4 : (∑ j, (η j).re * x j) ^ 2 ≤ (k * ‖x‖) ^ 2 := by
    rw [mul_pow]; exact h1.trans (by gcongr)
  exact abs_le_of_sq_le_sq' h4 (by positivity) |>.2

/-- `|e^{η·x}| ≤ e^{k|x|}` for `|η| = k`. -/
theorem norm_ew_neg_le {η : Fin 3 → ℂ} {k : ℝ} (hk : 0 ≤ k) (hη : ∑ j, ‖η j‖ ^ 2 = k ^ 2)
    (x : R3) : ‖ew (-η) x‖ ≤ Real.exp (k * ‖x‖) := by
  rw [ew, Complex.norm_exp]
  gcongr
  have : (-∑ j, (-η) j * (x j : ℂ)).re = ∑ j, (η j).re * x j := by
    simp [Complex.mul_re]
  rw [this]; exact re_sum_le hk hη x

theorem sum_norm_sq_nullVec_le (b : OrthonormalBasis (Fin 3) ℝ R3) (τ : ℝ) :
    ∑ j, ‖nullVec b τ j‖ ^ 2 = (√2 * |τ|) ^ 2 := by
  rw [sum_norm_sq_nullVec, mul_pow, Real.sq_sqrt (by norm_num), sq_abs]

/-- `∫ |H|² ≤ δ² |B_R|`. -/
theorem integral_frobSq_le {R δ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2) :
    ∫ x, frobSq (H x) ≤ δ ^ 2 * volume.real (Metric.closedBall (0 : R3) R) := by
  have hind : Integrable ((Metric.closedBall (0 : R3) R).indicator fun _ => δ ^ 2) :=
    (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by
    simp only [Pi.zero_apply]; unfold frobSq; positivity) hind
    (Eventually.of_forall fun x => ?_)).trans_eq ?_
  · by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · rw [indicator_of_mem hx]; exact hHb x
    · rw [indicator_of_notMem hx, hHs x hx]; simp [frobSq]
  · rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]

/-- Cauchy–Schwarz for `η·H G` with `|e| = 1`, in the form `≤ k (t |H|² + t⁻¹ |G|²)/2`. -/
theorem norm_bilin_le {η : Fin 3 → ℂ} {k t : ℝ} (hk : 0 ≤ k) (ht : 0 < t)
    (hη : ∑ j, ‖η j‖ ^ 2 = k ^ 2) (M : Matrix (Fin 3) (Fin 3) ℝ) (G : Fin 3 → ℂ) {e : ℂ}
    (he : ‖e‖ = 1) :
    ‖∑ i, ∑ j, η i * ((M i j : ℂ) * (G j * e))‖ ≤
      k * (t * frobSq M + t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2 := by
  set c : Fin 3 → ℝ := fun i => ∑ j, |M i j| * ‖G j‖
  have h1 : ‖∑ i, ∑ j, η i * ((M i j : ℂ) * (G j * e))‖ ≤ ∑ i, ‖η i‖ * c i := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    refine (norm_sum_le _ _).trans ?_
    simp only [c, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [norm_mul, norm_mul, norm_mul, he, mul_one, norm_real, Real.norm_eq_abs]
  have hc : ∀ i, c i ^ 2 ≤ (∑ j, M i j ^ 2) * ∑ j, ‖G j‖ ^ 2 := fun i => by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |M i j|) (fun j => ‖G j‖)
    simpa [sq_abs] using this
  have h2 : (∑ i, ‖η i‖ * c i) ^ 2 ≤ k ^ 2 * (frobSq M * ∑ j, ‖G j‖ ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖η i‖) c
    rw [hη] at this
    refine this.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg k))
    unfold frobSq
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => hc i
  have hF : 0 ≤ frobSq M := by unfold frobSq; positivity
  have hG : 0 ≤ ∑ j, ‖G j‖ ^ 2 := by positivity
  have hs0 : 0 ≤ ∑ i, ‖η i‖ * c i := by positivity
  have h3 : frobSq M * ∑ j, ‖G j‖ ^ 2 ≤ ((t * frobSq M + t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2) ^ 2 := by
    have e : ((t * frobSq M + t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2) ^ 2 - frobSq M * ∑ j, ‖G j‖ ^ 2 =
        ((t * frobSq M - t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2) ^ 2 := by field_simp; ring
    nlinarith [sq_nonneg ((t * frobSq M - t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2)]
  have h4 : (∑ i, ‖η i‖ * c i) ^ 2 ≤ (k * ((t * frobSq M + t⁻¹ * ∑ j, ‖G j‖ ^ 2) / 2)) ^ 2 := by
    rw [mul_pow]; exact h2.trans (by gcongr)
  refine h1.trans ?_
  have := abs_le_of_sq_le_sq' h4 (by positivity)
  linarith [this.2]

/-- `|Hζ|² ≤ |H|² |ζ|²` row by row. -/
theorem norm_row_sq_le (M : Matrix (Fin 3) (Fin 3) ℝ) (ζ : Fin 3 → ℂ) (i : Fin 3) :
    ‖∑ j, (M i j : ℂ) * ζ j‖ ^ 2 ≤ frobSq M * ∑ j, ‖ζ j‖ ^ 2 := by
  have h1 : ‖∑ j, (M i j : ℂ) * ζ j‖ ≤ ∑ j, |M i j| * ‖ζ j‖ :=
    (norm_sum_le _ _).trans_eq (by simp)
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => |M i j|) (fun j => ‖ζ j‖)
  have h3 : ∑ j, |M i j| ^ 2 ≤ frobSq M := by
    unfold frobSq
    simp only [sq_abs]
    exact Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  calc _ ≤ (∑ j, |M i j| * ‖ζ j‖) ^ 2 := by gcongr
    _ ≤ _ := h2.trans (by gcongr)

theorem sq_norm_add_le (a b : ℂ) : ‖a + b‖ ^ 2 ≤ 2 * (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
  have h := norm_add_le a b
  have h0 := norm_nonneg (a + b)
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), pow_le_pow_left₀ h0 h 2]

/-- The `H¹(S)` norm of `u = e^{ζ·x}(1 + φ)`. -/
theorem setIntegral_cgo_le {S : Set R3} (hSm : MeasurableSet S) (hSfin : volume S < ⊤) {V E k : ℝ}
    (hVS : volume.real S ≤ V) {ζ : Fin 3 → ℂ} {φ : R3 → ℂ} {G : Fin 3 → R3 → ℂ}
    (hφ : MemLp φ 2) (hG : ∀ j, MemLp (G j) 2) (hζ2 : ∑ j, ‖ζ j‖ ^ 2 = k ^ 2)
    (hζb : ∀ x ∈ S, ‖ew (-ζ) x‖ ≤ E) (hφV : ∫ x, ‖φ x‖ ^ 2 ≤ 2 * V / 3)
    (hGV : ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ k ^ 2 * V / 3) :
    ∫ x in S, (‖ew (-ζ) x * (1 + φ x)‖ ^ 2 + ∑ j, ‖ew (-ζ) x * (ζ j + G j x)‖ ^ 2) ≤
      4 * V * E ^ 2 * (1 + k ^ 2) := by
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
  have hGi : ∀ j, Integrable fun x => ‖G j x‖ ^ 2 := fun j => (hG j).norm.integrable_sq
  have hφi : Integrable fun x => ‖φ x‖ ^ 2 := hφ.norm.integrable_sq
  have hFi : Integrable fun x => ‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2 :=
    hφi.add (integrable_finsetSum _ fun j _ => hGi j)
  have hpt : ∀ x ∈ S, ‖ew (-ζ) x * (1 + φ x)‖ ^ 2 + ∑ j, ‖ew (-ζ) x * (ζ j + G j x)‖ ^ 2 ≤
      2 * E ^ 2 * ((1 + k ^ 2) + (‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2)) := fun x hx => by
    have hb2 : ‖ew (-ζ) x‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hζb x hx) 2
    have h1 : ‖ew (-ζ) x * (1 + φ x)‖ ^ 2 ≤ E ^ 2 * (2 * (1 + ‖φ x‖ ^ 2)) := by
      rw [norm_mul, mul_pow]
      have := sq_norm_add_le 1 (φ x)
      rw [norm_one, one_pow] at this
      exact mul_le_mul hb2 this (by positivity) (by positivity)
    have h2 : ∀ j, ‖ew (-ζ) x * (ζ j + G j x)‖ ^ 2 ≤ E ^ 2 * (2 * (‖ζ j‖ ^ 2 + ‖G j x‖ ^ 2)) :=
      fun j => by
        rw [norm_mul, mul_pow]
        exact mul_le_mul hb2 (sq_norm_add_le _ _) (by positivity) (by positivity)
    have h3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => h2 j
    rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, hζ2] at h3
    linarith
  have hint : Integrable (fun x => 2 * E ^ 2 * ((1 + k ^ 2) + (‖φ x‖ ^ 2 +
      ∑ j, ‖G j x‖ ^ 2))) (volume.restrict S) :=
    ((integrable_const _).add hFi.restrict).const_mul _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) hint
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall hpt))).trans ?_
  rw [integral_const_mul, integral_add (integrable_const _) hFi.restrict, setIntegral_const,
    smul_eq_mul]
  have h1 : ∫ x in S, (‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) ≤ ∫ x, (‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) :=
    setIntegral_le_integral hFi (Eventually.of_forall fun x => by positivity)
  rw [integral_add hφi (integrable_finsetSum _ fun j _ => hGi j),
    integral_finsetSum _ fun j _ => hGi j] at h1
  have h2 : volume.real S * (1 + k ^ 2) ≤ V * (1 + k ^ 2) :=
    mul_le_mul_of_nonneg_right hVS (by positivity)
  have h3 : volume.real S * (1 + k ^ 2) + ∫ x in S, (‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) ≤
      2 * V * (1 + k ^ 2) := by
    have hV0 : 0 ≤ V := measureReal_nonneg.trans hVS
    have hkV : 0 ≤ k ^ 2 * V := mul_nonneg (sq_nonneg k) hV0
    have e : V * (1 + k ^ 2) = V + k ^ 2 * V := by ring
    have e2 : 2 * V * (1 + k ^ 2) = 2 * V + 2 * (k ^ 2 * V) := by ring
    have e3 : k ^ 2 * V / 3 = (k ^ 2 * V) / 3 := rfl
    rw [e2]; rw [e] at h2
    linarith
  calc 2 * E ^ 2 * (volume.real S * (1 + k ^ 2) + ∫ x in S, (‖φ x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2))
      ≤ 2 * E ^ 2 * (2 * V * (1 + k ^ 2)) := mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- The `H¹(S₀)` norm of `h = e^{η·x}`. -/
theorem setIntegral_exp_le {S₀ : Set R3} (hSm : MeasurableSet S₀) (hSfin : volume S₀ < ⊤)
    {V E k : ℝ} (hVS : volume.real S₀ ≤ V) {η : Fin 3 → ℂ} (hη : ∑ j, ‖η j‖ ^ 2 = k ^ 2)
    {h : R3 → ℂ} (hb : ∀ x ∈ S₀, ‖h x‖ ≤ E) (hdh : ∀ x i, fderiv ℝ h x 𝐞(i) = η i * h x) :
    ∫ x in S₀, (‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2) ≤ V * E ^ 2 * (1 + k ^ 2) := by
  have : IsFiniteMeasure (volume.restrict S₀) := isFiniteMeasure_restrict.2 hSfin.ne
  have hpt : ∀ x ∈ S₀, ‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2 ≤ E ^ 2 * (1 + k ^ 2) :=
    fun x hx => by
      have hb2 : ‖h x‖ ^ 2 ≤ E ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hb x hx) 2
      have e : ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2 = k ^ 2 * ‖h x‖ ^ 2 := by
        simp only [hdh, norm_mul, mul_pow]
        rw [← Finset.sum_mul, hη]
      rw [e]
      have := mul_le_mul_of_nonneg_left hb2 (sq_nonneg k)
      linarith
  refine (integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
    (integrable_const (E ^ 2 * (1 + k ^ 2)))
    ((ae_restrict_iff' hSm).2 (Eventually.of_forall hpt))).trans ?_
  rw [setIntegral_const, smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hVS (by positivity) |>.trans_eq (by ring)

/-! ### The frame bound -/

set_option maxHeartbeats 1000000 in
/-- **Approximate Fourier identity, frame form** (paper §5a + §5b). -/
theorem frameValues_of_transfer {R δ B : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hR : 0 < R) {Kc S S₀ : Set R3} (hKc : Kc ⊆ Metric.closedBall 0 R)
    (hS : S ⊆ Metric.closedBall 0 R) (hS₀ : S₀ ⊆ Metric.closedBall 0 R)
    (hSm : MeasurableSet S) (hS₀m : MeasurableSet S₀) (hB : 0 ≤ B)
    (htr : TransferLe Kc S S₀ H B) {κ : R3} (hκ : κ ≠ 0)
    (hsmall : (1 + ‖κ‖ / √2 * (2 * R + 1) / Real.pi) * δ ≤ 1 / 4) :
    FrameValuesLe (hatH H κ) κ
      (4 * (1 + ‖κ‖ / √2 * (2 * R + 1) / Real.pi) * (∫ x, frobSq (H x)) +
        2 * volume.real (Metric.closedBall (0 : R3) R) * B * (1 + ‖κ‖ ^ 2) / ‖κ‖ ^ 2 *
          Real.exp (2 * R * ‖κ‖)) := by
  intro b hnull hnorm
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set k := ‖κ‖ with hk_def
  set τ := k / √2 with hτ_def
  have hτ : 0 < τ := by positivity
  set ℓ := 2 * R + 1 with hℓ_def
  have hℓ : 0 < ℓ := by positivity
  set Kt := 1 + τ * ℓ / Real.pi with hKt_def
  have hKt : 1 ≤ Kt := by
    have : 0 ≤ τ * ℓ / Real.pi := by positivity
    linarith
  set ζ := nullVec b τ with hζ_def
  set η : Fin 3 → ℂ := fun j => (κ j : ℂ) * I - ζ j with hη_def
  set Y := ∫ x, frobSq (H x) with hY_def
  set V := volume.real (Metric.closedBall (0 : R3) R) with hV_def
  have hV : 0 ≤ V := measureReal_nonneg
  have hY0 : 0 ≤ Y := integral_nonneg fun x => by unfold frobSq; positivity
  have hYV : Y ≤ δ ^ 2 * V := integral_frobSq_le hHs hHb
  obtain ⟨φ, G, hφ, hG, -, -, hgrad, hdiv, hGb, hφb⟩ :=
    exists_cgo_aniso b hHm hHs hHb hδ hℓ hτ (by simp only [ℓ]; linarith) (by
      simpa only [hKt_def, hτ_def, hℓ_def, mul_div_assoc] using hsmall)
  set U := openBox b ℓ
  set u : R3 → ℂ := fun x => ew (-ζ) x * (1 + φ x) with hu_def
  set g : Fin 3 → R3 → ℂ := fun j x => ew (-ζ) x * (ζ j + G j x) with hg_def
  set h : R3 → ℂ := ew (-η) with hh_def
  have hζ2 : ∑ j, ‖ζ j‖ ^ 2 = k ^ 2 := by
    simp only [ζ]; rw [sum_norm_sq_nullVec]; simp only [τ]
    rw [div_pow, Real.sq_sqrt (by norm_num)]; ring
  set E := Real.exp (k * R) with hE_def
  have hE : 0 < E := Real.exp_pos _
  have hball : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖x‖ ≤ R := fun x hx => by simpa using hx
  have hζb : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖ew (-ζ) x‖ ≤ E := fun x hx =>
    (norm_ew_neg_le hk.le hζ2 x).trans (Real.exp_le_exp.2 (by gcongr; exact hball x hx))
  have hηb : ∀ x ∈ Metric.closedBall (0 : R3) R, ‖h x‖ ≤ E := fun x hx =>
    (norm_ew_neg_le hk.le hnorm x).trans (Real.exp_le_exp.2 (by gcongr; exact hball x hx))
  -- the open box contains `Kc`
  have hKU : Kc ⊆ U := fun x hx j => by
    have h1 := abs_real_inner_le_norm (b j) x
    rw [b.orthonormal.1 j, one_mul] at h1
    have := hball x (hKc hx)
    simp only [ℓ]; linarith
  have hug : IsWeakGradOn U u g := isWeakGradOn_cgo hφ hG hgrad
  have hudiv : IsWeakDivFreeOn U fun i x => ∑ j, ((1 + H x) i j : ℂ) * g j x := by
    simpa only [g, ew_neg] using hdiv
  -- `L²` on `S`
  have hcew : Continuous (ew (-ζ)) := (contDiff_ew _).continuous
  have hSfin : volume S < ⊤ := (measure_mono hS).trans_lt measure_closedBall_lt_top
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.2 hSfin.ne
  have huS : MemLp u 2 (volume.restrict S) := by
    have h1 : MemLp (fun x => 1 + φ x) 2 (volume.restrict S) := (memLp_const 1).add (hφ.restrict S)
    refine MemLp.of_le_mul (c := E) h1
      (hcew.aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hζb x (hS hx)) (norm_nonneg _)
  have hgS : ∀ j, MemLp (g j) 2 (volume.restrict S) := fun j => by
    have h1 : MemLp (fun x => ζ j + G j x) 2 (volume.restrict S) :=
      (memLp_const _).add ((hG j).restrict S)
    refine MemLp.of_le_mul (c := E) h1
      (hcew.aestronglyMeasurable.mul h1.aestronglyMeasurable) ?_
    refine (ae_restrict_iff' hSm).2 (Eventually.of_forall fun x hx => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hζb x (hS hx)) (norm_nonneg _)
  -- `h = e^{η·x}` is harmonic
  have hhs : ContDiff ℝ ∞ h := contDiff_ew _
  have hdh : ∀ x i, fderiv ℝ h x 𝐞(i) = η i * h x := fun x i => fderiv_ew_neg η x i
  have hharm : ∀ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ h y 𝐞(i)) x 𝐞(i) = 0 := fun x => by
    have e : ∀ i, (fun y => fderiv ℝ h y 𝐞(i)) = fun y => η i * ew (-η) y := fun i =>
      funext fun y => hdh y i
    simp only [e, fderiv2_ew_neg]
    rw [← Finset.sum_mul, hnull, zero_mul]
  have hT := htr U (isOpen_openBox b ℓ) hKU u g huS hgS hug hudiv h hhs hharm
  -- the left side
  set eκ : R3 → ℂ := ew (cvec 0 (-κ)) with heκ_def
  have heκ : ∀ x, ‖eκ x‖ = 1 := fun x => norm_ew_imag (-κ) x
  have hprod : ∀ x, ew (-ζ) x * h x = eκ x := fun x => by
    simp only [h, eκ]; rw [← ew_add]; congr 1; funext j
    simp only [η, cvec, Pi.add_apply, Pi.neg_apply, PiLp.zero_apply, PiLp.neg_apply]
    push_cast; ring
  have hpt : (fun x => ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i)) =
      fun x => ∑ i, ∑ j, (η i * ((H x i j : ℂ) * eκ x) * ζ j +
        η i * ((H x i j : ℂ) * (G j x * eκ x))) := by
    funext x
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hdh, ← hprod]; simp only [g]; ring
  have hHe : ∀ i j, Integrable fun x => (H x i j : ℂ) * eκ x := fun i j =>
    integrable_mul_ew (R := R) (memLp_entry hHm hHs hHb i j) (fun x hx => by simp [hHs x hx]) _
  have hHGe : ∀ i j, Integrable fun x => (H x i j : ℂ) * (G j x * eκ x) := fun i j => by
    have h1 : MemLp (fun x => (H x i j : ℂ) * eκ x) 2 :=
      memLp_mul_ew (R := R) (memLp_entry hHm hHs hHb i j) (fun x hx => by simp [hHs x hx]) _
    refine (h1.integrable_mul (hG j)).congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring
  have hsplit : ∫ x, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i) =
      (∑ i, ∑ j, η i * hatH H κ i j * ζ j) +
        ∑ i, ∑ j, η i * ∫ x, (H x i j : ℂ) * (G j x * eκ x) := by
    have hij : ∀ i j, Integrable fun x => η i * ((H x i j : ℂ) * eκ x) * ζ j +
        η i * ((H x i j : ℂ) * (G j x * eκ x)) := fun i j =>
      (((hHe i j).const_mul _).mul_const _).add ((hHGe i j).const_mul _)
    rw [hpt, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hij i j,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hij i j, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_add (((hHe i j).const_mul _).mul_const _) ((hHGe i j).const_mul _),
      integral_mul_const, integral_const_mul, integral_const_mul]
    rfl
  -- the error term
  set t := 4 * Kt * k with ht_def
  have ht : 0 < t := by positivity
  have hrow : ∀ i, ∫ x, ‖∑ j, (H x i j : ℂ) * ζ j‖ ^ 2 ≤ k ^ 2 * Y := fun i => by
    rw [hY_def, ← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity)
      ((integrable_frobSq hHm hHs hHb).const_mul _) (Eventually.of_forall fun x => ?_)
    have := norm_row_sq_le (H x) ζ i
    rw [hζ2] at this
    simp only; linarith
  have hGsq : ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ t ^ 2 / 3 * Y := by
    refine hGb.trans ?_
    have : ∑ i, ∫ x, ‖∑ j, (H x i j : ℂ) * nullVec b τ j‖ ^ 2 ≤ 3 * (k ^ 2 * Y) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hrow i
      simpa using this
    calc (4 / 3 * (1 + τ * ℓ / Real.pi)) ^ 2 * _ ≤ (4 / 3 * Kt) ^ 2 * (3 * (k ^ 2 * Y)) := by
          gcongr
      _ = t ^ 2 / 3 * Y := by simp only [t]; ring
  have hGi : ∀ j, Integrable fun x => ‖G j x‖ ^ 2 := fun j => (hG j).norm.integrable_sq
  have hE1 : ‖∑ i, ∑ j, η i * ∫ x, (H x i j : ℂ) * (G j x * eκ x)‖ ≤ k * t * Y := by
    have e1 : ∑ i, ∑ j, η i * ∫ x, (H x i j : ℂ) * (G j x * eκ x) =
        ∫ x, ∑ i, ∑ j, η i * ((H x i j : ℂ) * (G j x * eκ x)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hHGe i j).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (hHGe i j).const_mul _]
      exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    have hint : Integrable fun x => k * (t * frobSq (H x) + t⁻¹ * ∑ j, ‖G j x‖ ^ 2) / 2 :=
      ((((integrable_frobSq hHm hHs hHb).const_mul t).add
        ((integrable_finsetSum _ fun j _ => hGi j).const_mul t⁻¹)).const_mul k).div_const 2
    rw [e1]
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (Eventually.of_forall fun x => norm_nonneg _) hint
      (Eventually.of_forall fun x => norm_bilin_le hk.le ht hnorm (H x) (fun j => G j x)
        (heκ x))).trans ?_
    rw [integral_div, integral_const_mul, integral_add ((integrable_frobSq hHm hHs hHb).const_mul t)
      ((integrable_finsetSum _ fun j _ => hGi j).const_mul t⁻¹), integral_const_mul,
      integral_const_mul, integral_finsetSum _ fun j _ => hGi j]
    have : t⁻¹ * ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ t * Y := by
      calc t⁻¹ * ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ t⁻¹ * (t ^ 2 / 3 * Y) := by gcongr
        _ ≤ t * Y := by
          rw [show t⁻¹ * (t ^ 2 / 3 * Y) = t * Y / 3 by field_simp]
          nlinarith [mul_nonneg ht.le hY0]
    calc k * (t * Y + t⁻¹ * ∑ j, ∫ x, ‖G j x‖ ^ 2) / 2 ≤ k * (t * Y + t * Y) / 2 := by gcongr
      _ = k * t * Y := by ring
  -- the `H¹` norms
  have hkY : t ^ 2 / 3 * Y ≤ k ^ 2 * V / 3 := by
    have h1 : t ^ 2 / 3 * Y ≤ t ^ 2 / 3 * (δ ^ 2 * V) := by gcongr
    have h2 : (Kt * δ) ^ 2 ≤ (1 / 4) ^ 2 := by
      have : 0 ≤ Kt * δ := by positivity
      gcongr
    calc t ^ 2 / 3 * Y ≤ t ^ 2 / 3 * (δ ^ 2 * V) := h1
      _ = 16 * k ^ 2 * V / 3 * (Kt * δ) ^ 2 := by simp only [t]; ring
      _ ≤ 16 * k ^ 2 * V / 3 * (1 / 4) ^ 2 := by gcongr
      _ = k ^ 2 * V / 3 := by ring
  have hGV : ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ k ^ 2 * V / 3 := hGsq.trans hkY
  have hφV : ∫ x, ‖φ x‖ ^ 2 ≤ 2 * V / 3 := by
    refine hφb.trans ?_
    have hτ2 : (τ ^ 2)⁻¹ = 2 / k ^ 2 := by
      simp only [τ]; rw [div_pow, Real.sq_sqrt (by norm_num)]; field_simp
    rw [hτ2]
    calc 2 / k ^ 2 * ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ 2 / k ^ 2 * (k ^ 2 * V / 3) := by gcongr
      _ = 2 * V / 3 := by field_simp
  have hVS : volume.real S ≤ V :=
    measureReal_mono hS measure_closedBall_lt_top.ne
  have hVS₀ : volume.real S₀ ≤ V :=
    measureReal_mono hS₀ measure_closedBall_lt_top.ne
  have hSu := setIntegral_cgo_le hSm hSfin hVS hφ hG hζ2 (fun x hx => hζb x (hS hx)) hφV hGV
  have hSh := setIntegral_exp_le hS₀m ((measure_mono hS₀).trans_lt measure_closedBall_lt_top)
    hVS₀ hnorm (fun x hx => hηb x (hS₀ hx)) hdh
  have hsq : Real.sqrt (∫ x in S, (‖u x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2)) *
      Real.sqrt (∫ x in S₀, (‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2)) ≤
      2 * V * E ^ 2 * (1 + k ^ 2) := by
    rw [← Real.sqrt_mul' _ (integral_nonneg_of_ae (Eventually.of_forall fun x => by positivity))]
    have e : 2 * V * E ^ 2 * (1 + k ^ 2) =
        Real.sqrt ((4 * V * E ^ 2 * (1 + k ^ 2)) * (V * E ^ 2 * (1 + k ^ 2))) := by
      rw [show (4 * V * E ^ 2 * (1 + k ^ 2)) * (V * E ^ 2 * (1 + k ^ 2)) =
        (2 * V * E ^ 2 * (1 + k ^ 2)) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [e]
    refine Real.sqrt_le_sqrt ?_
    exact mul_le_mul hSu hSh (integral_nonneg_of_ae (Eventually.of_forall fun x => by positivity))
      (by positivity)
  -- combine
  have hfin : ‖∑ i, ∑ j, η i * hatH H κ i j * ζ j‖ ≤ k * t * Y + B * (2 * V * E ^ 2 * (1 + k ^ 2)) := by
    have e : ∑ i, ∑ j, η i * hatH H κ i j * ζ j =
        (∫ x, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i)) -
          ∑ i, ∑ j, η i * ∫ x, (H x i j : ℂ) * (G j x * eκ x) := by
      rw [hsplit]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖∫ x, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i)‖ ≤
        B * (2 * V * E ^ 2 * (1 + k ^ 2)) :=
      hT.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsq hB)
    linarith [h1, hE1]
  have hE2 : E ^ 2 = Real.exp (2 * R * k) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  refine hfin.trans_eq ?_
  rw [← hE2]
  simp only [t]
  field_simp

end MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
