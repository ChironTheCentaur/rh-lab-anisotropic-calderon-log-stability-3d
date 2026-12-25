/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-!
# Fourier series on a rotated box with half-shifted frequencies

Let `b` be an orthonormal basis of `ℝ³` and `T` the box of side `ℓ` aligned with `b`. The
frequencies `κₙ = (2π/ℓ)(n + b₀/2)`, `n ∈ ℤ³` (`freq b ℓ n`), are shifted by half a step along `b₀`,
and the modes `e^{-iκₙ·x} = ew (kv b ℓ n) x` form an orthogonal basis of `L²(T)`. This file gives
the three facts about this basis used to build exponential solutions with a corrector that is not
compactly supported:

* `symbol_bound`: `|z|² ≤ (1 + τℓ/π) |z·z|` for `z = ζ + iκₙ`, `ζ = τ (b₀ + i b₁)`, every `τ > 0`
  (`modeVec_symbol` in `NearConstantCorrector3D` needs `τ ≥ 1` and has a worse constant), and
  `sq_le_symbol`: `τ² ≤ |z|²`.
* `hasSum_inner_tw`: Parseval for the pairing `∫ conj f · g` of two `L²` functions on the box.
* `exists_synth`: every square-summable sequence is the coefficient sequence of an `L²` function on
  the box (Riesz–Fischer).
* `integral_ew_fderiv`: `∫ e^{-w·x} ∂ᵢχ = wᵢ ∫ e^{-w·x} χ` for a compactly supported test function.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace ComplexConjugate

namespace MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

variable (b : OrthonormalBasis (Fin 3) ℝ R3) {ℓ : ℝ}

/-! ### The modes -/

/-- `iκₙ` as a complex vector. -/
def kv (ℓ : ℝ) (n : Fin 3 → ℤ) : Fin 3 → ℂ := fun j => (freq b ℓ n j : ℂ) * I

theorem modeVec_eq (ℓ τ : ℝ) (n : Fin 3 → ℤ) : modeVec b ℓ τ n = nullVec b τ + kv b ℓ n := by
  funext j
  simp only [modeVec, nullVec, cvec, kv, PiLp.add_apply, Pi.add_apply]
  push_cast; ring

theorem ew_add (z w : Fin 3 → ℂ) (x : R3) : ew (z + w) x = ew z x * ew w x := by
  unfold ew
  rw [← Complex.exp_add]
  congr 1
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

theorem ew_neg (z : Fin 3 → ℂ) (x : R3) : ew (-z) x = (ew z x)⁻¹ := by
  unfold ew
  rw [← Complex.exp_neg]
  congr 1
  simp

theorem ew_kv (ℓ : ℝ) (n : Fin 3 → ℤ) (x : R3) :
    ew (kv b ℓ n) x = half b ℓ x * perMode b ℓ n x := by
  have h := ew_modeVec b ℓ 1 n x
  rw [modeVec_eq, ew_add, mul_assoc] at h
  exact mul_left_cancel₀ (ew_ne_zero _ x) h

theorem norm_ew_kv (ℓ : ℝ) (n : Fin 3 → ℤ) (x : R3) : ‖ew (kv b ℓ n) x‖ = 1 := by
  rw [ew_kv, norm_mul, norm_half, one_mul]
  unfold perMode
  rw [← ofReal_sum, ← ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

theorem continuous_ew (z : Fin 3 → ℂ) : Continuous (ew z) := (contDiff_ew z).continuous

theorem conj_half_mul (ℓ : ℝ) (x : R3) : conj (half b ℓ x) * half b ℓ x = 1 := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_half]; norm_num

/-! ### The symbol bound for every `τ > 0` -/

/-- `|u + iv|² ≤ (1 + τℓ/π) |(u + iv)·(u + iv)|` when `‖u‖ = τ` and `τπ/ℓ ≤ |⟪u, v⟫|`. -/
theorem norm_sq_le_symbol' {u v : R3} {τ ℓ : ℝ} (hτ : 0 < τ) (hℓ : 0 < ℓ) (hu : ‖u‖ = τ)
    (huv : τ * (Real.pi / ℓ) ≤ |⟪u, v⟫|) :
    ∑ j, ‖cvec u v j‖ ^ 2 ≤ (1 + τ * ℓ / Real.pi) * ‖∑ j, cvec u v j ^ 2‖ := by
  rw [sum_norm_sq_cvec, sum_sq_cvec, hu]
  set p : ℂ := ((τ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) + ((2 * ⟪u, v⟫ : ℝ) : ℂ) * I
  have hre : |τ ^ 2 - ‖v‖ ^ 2| ≤ ‖p‖ := by
    have := Complex.abs_re_le_norm p
    rwa [show p.re = τ ^ 2 - ‖v‖ ^ 2 by simp [p, -ofReal_pow]] at this
  have him : 2 * |⟪u, v⟫| ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p
    rwa [show p.im = 2 * ⟪u, v⟫ by simp [p, -ofReal_pow], abs_mul, abs_two] at this
  have hp0 : 0 ≤ ‖p‖ := norm_nonneg p
  have hpi := Real.pi_pos
  have hc : 0 < τ * ℓ / Real.pi := by positivity
  have h2 : 2 * τ ^ 2 ≤ τ * ℓ / Real.pi * ‖p‖ := by
    have h3 : 2 * (τ * (Real.pi / ℓ)) ≤ ‖p‖ := by linarith
    calc 2 * τ ^ 2 = τ * ℓ / Real.pi * (2 * (τ * (Real.pi / ℓ))) := by field_simp
      _ ≤ τ * ℓ / Real.pi * ‖p‖ := by gcongr
  rcases le_total (‖v‖ ^ 2) (τ ^ 2) with h | h
  · nlinarith
  · have h1 : ‖v‖ ^ 2 - τ ^ 2 ≤ ‖p‖ := (neg_sub (τ ^ 2) (‖v‖ ^ 2) ▸ neg_le_abs _).trans hre
    nlinarith

/-- **Symbol bound.** `|z|² ≤ (1 + τℓ/π) |z·z|` for `z = ζ + iκₙ` and every `τ > 0`. -/
theorem symbol_bound {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ) (n : Fin 3 → ℤ) :
    ∑ j, ‖modeVec b ℓ τ n j‖ ^ 2 ≤ (1 + τ * ℓ / Real.pi) * ‖∑ j, modeVec b ℓ τ n j ^ 2‖ := by
  refine norm_sq_le_symbol' hτ hℓ ?_ ?_
  · rw [norm_smul, b.orthonormal.1 0, mul_one, Real.norm_of_nonneg hτ.le]
  · have h01 : ⟪b 0, b 1⟫ = 0 := b.orthonormal.2 (by decide)
    rw [inner_add_right, inner_smul_left, inner_smul_left, inner_smul_right, h01, inner_freq]
    simp only [conj_trivial, mul_zero, zero_add, abs_mul, abs_of_pos hτ]
    rw [abs_of_pos (div_pos Real.pi_pos hℓ)]
    have h1 : (1 : ℝ) ≤ |2 * (n 0 : ℝ) + 1| := by
      have : (1 : ℤ) ≤ |2 * n 0 + 1| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : 0 < Real.pi / ℓ := div_pos Real.pi_pos hℓ
    nlinarith [mul_le_mul_of_nonneg_right h1 (mul_pos hτ h2).le]

/-- `τ² ≤ |z|²`. -/
theorem sq_le_symbol (ℓ τ : ℝ) (n : Fin 3 → ℤ) : τ ^ 2 ≤ ∑ j, ‖modeVec b ℓ τ n j‖ ^ 2 := by
  rw [modeVec, sum_norm_sq_cvec, norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs, sq_abs]
  nlinarith [sq_nonneg ‖τ • b 1 + freq b ℓ n‖]

/-- `z·z ≠ 0` for `τ > 0`. -/
theorem symbol_ne_zero {ℓ τ : ℝ} (hℓ : 0 < ℓ) (hτ : 0 < τ) (n : Fin 3 → ℤ) :
    ∑ j, modeVec b ℓ τ n j ^ 2 ≠ 0 := by
  intro h
  have h1 := symbol_bound b hℓ hτ n
  have h2 := sq_le_symbol b ℓ τ n
  rw [h, norm_zero, mul_zero] at h1
  nlinarith [pow_pos hτ 2]

/-! ### Parseval for the pairing -/

theorem memLp_torus (hℓ : 0 < ℓ) {F : R3 → ℂ} (hF : MemLp F 2) :
    MemLp (F ∘ torusToBoxND b ℓ) 2 (torusMeasureND 3) := by
  have h1 : MemLp F 2 (Measure.map (torusToBoxND b ℓ) (torusMeasureND 3)) := by
    rw [map_torusToBoxND_eq b hℓ]; exact (hF.restrict _).smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable
    (measurable_torusToBoxND b ℓ).aemeasurable).mp h1

theorem integral_box (hℓ : 0 < ℓ) {F : R3 → ℂ} (hF : AEStronglyMeasurable F volume)
    (hsupp : ∀ x, x ∉ boxSetND b ℓ → F x = 0) :
    ∫ t, F (torusToBoxND b ℓ t) ∂(torusMeasureND 3) = (ℓ ^ 3)⁻¹ * ∫ x, F x := by
  rw [integral_torusToBoxND b hℓ hF.restrict, Complex.real_smul,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hsupp x hx]

/-- The torus as a measure space, with the measure of `L²(UnitAddTorus (Fin 3))`. -/
local notation "L2T" => Lp ℂ 2 (torusMeasureND 3)

theorem coeff_torus (hℓ : 0 < ℓ) {F : R3 → ℂ} (hF : MemLp F 2)
    (hsupp : ∀ x, x ∉ boxSetND b ℓ → F x = 0) (P : L2T)
    (hP : (P : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3] F ∘ torusToBoxND b ℓ)
    (n : Fin 3 → ℤ) :
    UnitAddTorus.mFourierCoeff P n = (ℓ ^ 3)⁻¹ * ∫ x, F x * perMode b ℓ n x := by
  have h1 : UnitAddTorus.mFourierCoeff P n =
      ∫ t, (fun x => F x * perMode b ℓ n x) (torusToBoxND b ℓ t) ∂(torusMeasureND 3) := by
    refine integral_congr_ae (hP.mono fun t ht => ?_)
    simp only [ht, Function.comp_apply, smul_eq_mul, mFourier_neg_eq_perMode b hℓ, mul_comm]
  rw [h1, integral_box b hℓ (F := fun x => F x * perMode b ℓ n x)
    (hF.aestronglyMeasurable.mul (continuous_perMode b ℓ n).aestronglyMeasurable)
    fun x hx => by simp [hsupp x hx]]

/-- **Parseval for the pairing** in the half-shifted basis:
`Σₙ conj(∫ f e^{-iκₙ·x}) (∫ g e^{-iκₙ·x}) = ℓ³ ∫ conj(f) g` for `f, g ∈ L²` vanishing off the box. -/
theorem hasSum_inner_tw (hℓ : 0 < ℓ) {f g : R3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (hgs : ∀ x, x ∉ boxSetND b ℓ → g x = 0) :
    HasSum (fun n : Fin 3 → ℤ =>
      conj (∫ x, f x * ew (kv b ℓ n) x) * ∫ x, g x * ew (kv b ℓ n) x)
      (ℓ ^ 3 * ∫ x, conj (f x) * g x) := by
  have hhc : Continuous (half b ℓ) := by unfold half; fun_prop
  have hF : MemLp (fun x => f x * half b ℓ x) 2 :=
    hf.of_le (hf.aestronglyMeasurable.mul hhc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_half, mul_one])
  have hG : MemLp (fun x => g x * half b ℓ x) 2 :=
    hg.of_le (hg.aestronglyMeasurable.mul hhc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_half, mul_one])
  have hFs : ∀ x, x ∉ boxSetND b ℓ → f x * half b ℓ x = 0 := fun x hx => by simp [hfs x hx]
  have hGs : ∀ x, x ∉ boxSetND b ℓ → g x * half b ℓ x = 0 := fun x hx => by simp [hgs x hx]
  set P : L2T := (memLp_torus b hℓ hF).toLp _
  set Q : L2T := (memLp_torus b hℓ hG).toLp _
  have hPe : (P : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      (fun x => f x * half b ℓ x) ∘ torusToBoxND b ℓ := (memLp_torus b hℓ hF).coeFn_toLp
  have hQe : (Q : UnitAddTorus (Fin 3) → ℂ) =ᵐ[torusMeasureND 3]
      (fun x => g x * half b ℓ x) ∘ torusToBoxND b ℓ := (memLp_torus b hℓ hG).coeFn_toLp
  have hs := UnitAddTorus.hasSum_prod_mFourierCoeff P Q
  simp only [coeff_torus b hℓ hF hFs P hPe, coeff_torus b hℓ hG hGs Q hQe] at hs
  have hi : ∫ t, conj (P t) * Q t ∂(torusMeasureND 3) = (ℓ ^ 3)⁻¹ * ∫ x, conj (f x) * g x := by
    have h1 : ∫ t, conj (P t) * Q t ∂(torusMeasureND 3) =
        ∫ t, (fun x => conj (f x) * g x) (torusToBoxND b ℓ t) ∂(torusMeasureND 3) := by
      refine integral_congr_ae ((hPe.and hQe).mono fun t ht => ?_)
      simp only [ht.1, ht.2, Function.comp_apply, map_mul]
      linear_combination (conj (f (torusToBoxND b ℓ t)) * g (torusToBoxND b ℓ t)) *
        conj_half_mul b ℓ (torusToBoxND b ℓ t)
    rw [h1, integral_box b hℓ (F := fun x => conj (f x) * g x)
      (hf.aestronglyMeasurable.star.mul hg.aestronglyMeasurable)
      fun x hx => by simp [hfs x hx]]
  have hs0 : HasSum (fun n : Fin 3 → ℤ =>
      conj ((ℓ ^ 3)⁻¹ * ∫ x, f x * half b ℓ x * perMode b ℓ n x) *
        ((ℓ ^ 3)⁻¹ * ∫ x, g x * half b ℓ x * perMode b ℓ n x))
      ((ℓ ^ 3)⁻¹ * ∫ x, conj (f x) * g x) := by
    convert hs using 1; exact hi.symm
  have hs' := hs0.mul_left (((ℓ : ℂ) ^ 3) ^ 2)
  have hL3 : (ℓ : ℂ) ^ 3 ≠ 0 := by exact_mod_cast (pow_pos hℓ 3).ne'
  have hℓc : (ℓ : ℂ) ≠ 0 := by exact_mod_cast hℓ.ne'
  convert hs' using 1
  · funext n
    simp only [ew_kv, ← mul_assoc, map_mul, Complex.conj_ofReal]
    push_cast
    field_simp
  · push_cast; field_simp

/-! ### Synthesis from coefficients -/

/-- Box coordinates modulo one. -/
def boxToTorus (ℓ : ℝ) (x : R3) : UnitAddTorus (Fin 3) :=
  fun j => ((⟪b j, x⟫ / ℓ : ℝ) : UnitAddCircle)

theorem continuous_boxToTorus (ℓ : ℝ) : Continuous (boxToTorus b ℓ) := by
  unfold boxToTorus
  exact continuous_pi fun j => continuous_quot_mk.comp (by fun_prop)

theorem inner_torusToBoxND (ℓ : ℝ) (t : UnitAddTorus (Fin 3)) (j : Fin 3) :
    ⟪b j, torusToBoxND b ℓ t⟫ =
      ℓ * (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).1 j := by
  rw [← b.repr_apply_apply]
  unfold torusToBoxND
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem boxToTorus_torusToBoxND (hℓ : 0 < ℓ) (t : UnitAddTorus (Fin 3)) :
    boxToTorus b ℓ (torusToBoxND b ℓ t) = t := by
  let y := UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t
  have ht : (fun j : Fin 3 => (y.1 j : UnitAddCircle)) = t := by
    simpa only [UnitAddTorus.coe_symm_measurableEquivPiIoc_apply] using
      (UnitAddTorus.measurableEquivPiIoc fun _ : Fin 3 => (-1 / 2 : ℝ)).symm_apply_apply t
  conv_rhs => rw [← ht]
  funext j
  simp only [boxToTorus, inner_torusToBoxND]
  congr 1
  field_simp
  rfl

theorem torusToBoxND_mem (ℓ : ℝ) (hℓ : 0 < ℓ) (t : UnitAddTorus (Fin 3)) :
    torusToBoxND b ℓ t ∈ boxSetND b ℓ := by
  intro j
  rw [inner_torusToBoxND]
  have h := (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin 3 => (-1 / 2 : ℝ)) t).2 j
  simp only [Set.mem_Ioc] at h ⊢
  constructor <;> nlinarith [h.1, h.2]

theorem map_boxToTorus (hℓ : 0 < ℓ) :
    Measure.map (boxToTorus b ℓ) ((volume : Measure R3).restrict (boxSetND b ℓ)) =
      ENNReal.ofReal (ℓ ^ 3) • torusMeasureND 3 := by
  have h1 : (volume : Measure R3).restrict (boxSetND b ℓ) =
      ENNReal.ofReal (ℓ ^ 3) • Measure.map (torusToBoxND b ℓ) (torusMeasureND 3) := by
    rw [map_torusToBoxND_eq b hℓ, smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (by positivity), ENNReal.ofReal_one, one_smul]
  rw [h1, Measure.map_smul, Measure.map_map (continuous_boxToTorus b ℓ).measurable
    (measurable_torusToBoxND b ℓ)]
  congr 1
  rw [show boxToTorus b ℓ ∘ torusToBoxND b ℓ = id from
    funext fun t => boxToTorus_torusToBoxND b hℓ t, Measure.map_id]
  exact (continuous_boxToTorus b ℓ).measurable.aemeasurable

theorem integral_box' (hℓ : 0 < ℓ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : R3 → E} (hF : AEStronglyMeasurable F ((volume : Measure R3).restrict (boxSetND b ℓ)))
    (hsupp : ∀ x, x ∉ boxSetND b ℓ → F x = 0) :
    ∫ x, F x = ℓ ^ 3 • ∫ t, F (torusToBoxND b ℓ t) ∂(torusMeasureND 3) := by
  rw [integral_torusToBoxND b hℓ hF,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => hsupp x hx, smul_smul,
    mul_inv_cancel₀ (by positivity), one_smul]

/-- **Synthesis.** Every square-summable sequence `c` is the coefficient sequence, in the
half-shifted basis, of an `L²` function on the box: `∫ f e^{-iκₙ·x} = ℓ³ cₙ` and
`∫ |f|² = ℓ³ ‖c‖²`. -/
theorem exists_synth (hℓ : 0 < ℓ) (c : lp (fun _ : Fin 3 → ℤ => ℂ) 2) :
    ∃ f : R3 → ℂ, MemLp f 2 ∧ (∀ x, x ∉ boxSetND b ℓ → f x = 0) ∧
      (∀ n, ∫ x, f x * ew (kv b ℓ n) x = ℓ ^ 3 * c n) ∧
      ∫ x, ‖f x‖ ^ 2 = ℓ ^ 3 * ‖c‖ ^ 2 := by
  set p : L2T := UnitAddTorus.mFourierBasis.repr.symm c with hpdef
  have hrepr : ∀ n, UnitAddTorus.mFourierCoeff p n = c n := fun n => by
    rw [← UnitAddTorus.mFourierBasis_repr, hpdef, LinearIsometryEquiv.apply_symm_apply]
  have hβ := continuous_boxToTorus b ℓ
  have hmap := map_boxToTorus b hℓ
  have hpm : AEStronglyMeasurable (⇑p)
      (Measure.map (boxToTorus b ℓ) ((volume : Measure R3).restrict (boxSetND b ℓ))) := by
    rw [hmap]; exact (Lp.aestronglyMeasurable p).smul_measure _
  have hp2 : MemLp (⇑p) 2
      (Measure.map (boxToTorus b ℓ) ((volume : Measure R3).restrict (boxSetND b ℓ))) := by
    rw [hmap]; exact (Lp.memLp p).smul_measure ENNReal.ofReal_ne_top
  have hcomp : MemLp (⇑p ∘ boxToTorus b ℓ) 2 ((volume : Measure R3).restrict (boxSetND b ℓ)) :=
    (memLp_map_measure_iff hpm hβ.aemeasurable).mp hp2
  have hhc : Continuous fun x => conj (half b ℓ x) := by unfold half; fun_prop
  have hq : MemLp (fun x => conj (half b ℓ x) * p (boxToTorus b ℓ x)) 2
      ((volume : Measure R3).restrict (boxSetND b ℓ)) :=
    hcomp.of_le (hhc.aestronglyMeasurable.mul hcomp.aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_conj, norm_half, one_mul]; rfl)
  set f : R3 → ℂ := (boxSetND b ℓ).indicator
    fun x => conj (half b ℓ x) * p (boxToTorus b ℓ x) with hfdef
  have hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0 := fun x hx => Set.indicator_of_notMem hx _
  have hfΦ : ∀ t, f (torusToBoxND b ℓ t) = conj (half b ℓ (torusToBoxND b ℓ t)) * p t := fun t => by
    rw [hfdef, Set.indicator_of_mem (torusToBoxND_mem b ℓ hℓ t), boxToTorus_torusToBoxND b hℓ]
  have hfm : AEStronglyMeasurable f ((volume : Measure R3).restrict (boxSetND b ℓ)) :=
    hq.aestronglyMeasurable.congr (ae_restrict_of_forall_mem (measurableSet_boxSetND b ℓ)
      fun x hx => by rw [hfdef, Set.indicator_of_mem hx])
  refine ⟨f, (memLp_indicator_iff_restrict (measurableSet_boxSetND b ℓ).nullMeasurableSet).2 hq, hfs,
    fun n => ?_, ?_⟩
  · rw [integral_box' b hℓ (F := fun x => f x * ew (kv b ℓ n) x)
      (hfm.mul (continuous_ew _).aestronglyMeasurable)
      fun x hx => by simp [hfs x hx]]
    have h1 : ∫ t, f (torusToBoxND b ℓ t) * ew (kv b ℓ n) (torusToBoxND b ℓ t)
        ∂(torusMeasureND 3) = UnitAddTorus.mFourierCoeff p n := by
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      simp only [hfΦ, ew_kv, smul_eq_mul, ← mFourier_neg_eq_perMode b hℓ]
      linear_combination (UnitAddTorus.mFourier (-n) t * p t) * conj_half_mul b ℓ _
    rw [h1, hrepr, Complex.real_smul]; push_cast; ring
  · rw [integral_box' b hℓ (F := fun x => ‖f x‖ ^ 2) (hfm.norm.pow 2) fun x hx => by simp [hfs x hx]]
    have h1 : ∫ t, ‖f (torusToBoxND b ℓ t)‖ ^ 2 ∂(torusMeasureND 3) =
        ∫ t, ‖p t‖ ^ 2 ∂(torusMeasureND 3) :=
      integral_congr_ae (Eventually.of_forall fun t => by
        simp only [hfΦ, norm_mul, Complex.norm_conj, norm_half, one_mul])
    have hs := UnitAddTorus.hasSum_sq_mFourierCoeff p
    simp only [hrepr] at hs
    have hn := lp.hasSum_norm (p := 2) (by norm_num) c
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hn
    rw [h1, ← hs.unique hn, smul_eq_mul]
    rfl

/-! ### Integration by parts against exponentials -/

theorem fderiv_ew' (z : Fin 3 → ℂ) (x : R3) (v : R3) :
    fderiv ℝ (ew z) x v = -(∑ j, z j * (v j : ℂ)) * ew z x := by
  have h1 : ∀ j : Fin 3, HasFDerivAt (fun y : R3 => (y j : ℂ))
      (ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)) x := fun j =>
    (ofRealCLM.comp (EuclideanSpace.proj (𝕜 := ℝ) j)).hasFDerivAt
  have h2 : HasFDerivAt (fun y : R3 => cexp (-∑ j, z j * (y j : ℂ))) _ x :=
    ((HasFDerivAt.fun_sum (u := Finset.univ) fun j _ => (h1 j).const_mul (z j)).fun_neg).cexp
  rw [show ew z = fun y : R3 => cexp (-∑ j, z j * (y j : ℂ)) from rfl, h2.fderiv]
  simp [mul_comm]

/-- `∫ e^{-w·x} ∂ᵢχ = wᵢ ∫ e^{-w·x} χ` for a compactly supported `C¹` test function `χ`. -/
theorem integral_ew_fderiv (w : Fin 3 → ℂ) {χ : R3 → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hχs : HasCompactSupport χ) (i : Fin 3) :
    ∫ x, ew w x * fderiv ℝ χ x 𝐞(i) = w i * ∫ x, ew w x * χ x := by
  have hc := contDiff_ew w
  have hd : Continuous fun x => fderiv ℝ χ x 𝐞(i) :=
    (hχ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume)
    (f := ew w) (g := χ) (v := 𝐞(i))
    (((hc.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hχ.continuous |>.integrable_of_hasCompactSupport hχs.mul_left)
    ((hc.continuous.mul hd).integrable_of_hasCompactSupport (hχs.fderiv_apply (𝕜 := ℝ) _).mul_left)
    ((hc.continuous.mul hχ.continuous).integrable_of_hasCompactSupport hχs.mul_left)
    (fun x _ => hc.differentiable (by simp) x) (fun x _ => hχ.differentiable one_ne_zero x)
  rw [h, ← integral_neg, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fderiv_ew', PiLp.single_apply]
  simp only [apply_ite, ofReal_one, ofReal_zero, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end MathlibExt.Analysis.Scattering.TwistedBoxFourier3D
