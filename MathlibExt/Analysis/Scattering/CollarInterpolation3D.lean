/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib

/-!
# Interpolation on the exterior collar of a cube, and transfer along rays

For `0 < L` the closed exterior collar of the cube `Q_L = [-L/2, L/2]³` is

  `collarW L = {x | (∃ j, L/2 ≤ |x j|) ∧ ∀ j, |x j| ≤ (L + 1/2)/2}`.

This file proves three elementary estimates on it (paper
`aniso-cal-stab-3d/two-sided/PAPER_PROOF_T2.md` §2-§3, with fix F1 of `REVIEW_T2.md`).

* `exists_corner_cube`: every point of the collar is a corner of an axis-parallel cube of side
  `1/8` inside the collar.
* **Lemma S** `sup_le_of_sq_integral` (sup from `L²`): for `f` that is `M`-Lipschitz on the
  collar with `∫ f² ≤ S²`, `|f x| ≤ C (S^{2/5} M^{3/5} + S)` on the collar.
* **Lemma K** `norm_iteratedFDeriv_le_interp` (Landau–Kolmogorov on the collar): for `g ∈ C⁶`
  with `|g| ≤ M₀` and `‖D⁶ g‖ ≤ M₆` on the collar, `‖D^k g‖ ≤ C (M₀^{1-k/6} M₆^{k/6} + M₀)` there,
  `k ≤ 5`. The route is the one-dimensional inequality `|φ'| ≤ 2 sup|φ|/h + h sup|φ''|` on the
  coordinate edges of the corner cubes, applied to `D^{k-1} g`, combined over `k = 1..5` with
  weights so that the intermediate sups cancel.
* **Lemma R** `norm_iteratedFDeriv_le_ray` (ray transfer): for `x` in the inner collar
  `innerZ L η`, the point `μ • x`, `μ = (L/2 + η)/s`, `s = max_j |x_j|`, lies in the collar at
  distance `≤ 3√3 η`, and `‖D^i g x‖ ≤ Σ_{l < 6-i} ‖D^{i+l} g (μ • x)‖ d^l + K d^{6-i}`,
  `d = 3√3 η`, with `K` a bound of `‖D⁶ g‖` on the segment. (The brief's form has `d^l / l!`;
  this file drops the factorials, which only changes constants.)

All of it is Mathlib-only.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ContDiff

namespace MathlibExt.Analysis.Scattering.CollarInterpolation3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The closed exterior collar `Q_{L+1/2} \ Q_L°`. -/
def collarW (L : ℝ) : Set R3 :=
  {x | (∃ j, L / 2 ≤ |x j|) ∧ ∀ j, |x j| ≤ (L + 1 / 2) / 2}

/-- The inner collar of width `2η` below `∂Q_L` (open on the inside face `∂Q_L`). -/
def innerZ (L η : ℝ) : Set R3 :=
  {x | (∃ j, L / 2 - 2 * η ≤ |x j|) ∧ ∀ j, |x j| < L / 2}

/-- The largest absolute value of a coordinate. -/
def supAbs (x : R3) : ℝ := max |x 0| (max |x 1| |x 2|)

theorem abs_le_supAbs (x : R3) (j : Fin 3) : |x j| ≤ supAbs x := by
  unfold supAbs
  fin_cases j <;> simp

theorem exists_eq_supAbs (x : R3) : ∃ j, |x j| = supAbs x := by
  unfold supAbs
  rcases le_total |x 1| |x 2| with h12 | h12
  · rw [max_eq_right h12]
    rcases le_total |x 0| |x 2| with h | h
    · exact ⟨2, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩
  · rw [max_eq_left h12]
    rcases le_total |x 0| |x 1| with h | h
    · exact ⟨1, (max_eq_right h).symm⟩
    · exact ⟨0, (max_eq_left h).symm⟩

/-- Coordinatewise bound gives a Euclidean bound. -/
theorem norm_le_of_abs_le {v : R3} {h : ℝ} (hh : 0 ≤ h) (hv : ∀ i, |v i| ≤ h) :
    ‖v‖ ≤ Real.sqrt 3 * h := by
  rw [EuclideanSpace.norm_eq]
  have h3 : Real.sqrt 3 * h = Real.sqrt (3 * h ^ 2) := by
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq hh]
  rw [h3]
  apply Real.sqrt_le_sqrt
  have : ∀ i, ‖v.ofLp i‖ ^ 2 ≤ h ^ 2 := fun i => by
    rw [Real.norm_eq_abs, sq_abs]
    have := hv i
    nlinarith [abs_nonneg (v i), sq_abs (v i)]
  simp only [Fin.sum_univ_three]
  linarith [this 0, this 1, this 2]

theorem sqrt_three_le_two : Real.sqrt 3 ≤ 2 := by
  rw [show (2 : ℝ) = Real.sqrt 4 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by norm_num)

/-! ### Corner cubes -/

/-- **Corner cube lemma.** Every point of the collar is a corner of an axis-parallel cube of side
`1/8` inside the collar: there are signs `σ i = ±1` such that every `y` with
`y i = x i + τ_i σ_i`, `0 ≤ τ_i ≤ 1/8`, is in the collar. -/
theorem exists_corner_cube {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ collarW L) :
    ∃ σ : Fin 3 → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) ∧
      ∀ y : R3, (∀ i, ∃ τ, 0 ≤ τ ∧ τ ≤ 1 / 8 ∧ y i = x i + τ * σ i) → y ∈ collarW L := by
  obtain ⟨⟨j0, hj0⟩, hxb⟩ := hx
  classical
  -- outward sign of a coordinate
  let sg : ℝ → ℝ := fun a => if 0 ≤ a then 1 else -1
  let σ : Fin 3 → ℝ := fun i =>
    if i = j0 then (if |x i| ≤ L / 2 + 1 / 8 then sg (x i) else -sg (x i)) else -sg (x i)
  have hsg : ∀ a : ℝ, sg a = 1 ∨ sg a = -1 := fun a => by
    simp only [sg]; split_ifs <;> simp
  -- moving outward / inward by `τ`
  have hout : ∀ a τ : ℝ, 0 ≤ τ → |a + τ * sg a| = |a| + τ := fun a τ hτ => by
    simp only [sg]; split_ifs with ha
    · rw [mul_one, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    · push Not at ha
      rw [abs_of_neg ha, abs_of_neg (by nlinarith)]; ring
  have hin : ∀ a τ : ℝ, 0 ≤ τ → |a + τ * -sg a| ≤ max |a| τ ∧
      (τ ≤ |a| → |a + τ * -sg a| = |a| - τ) := fun a τ hτ => by
    simp only [sg]; split_ifs with ha
    · rw [abs_of_nonneg ha]
      constructor
      · rw [abs_le]; constructor <;> [linarith [le_max_right a τ]; linarith [le_max_left a τ]]
      · intro h; rw [abs_of_nonneg (by linarith)]; ring
    · push Not at ha
      rw [abs_of_neg ha]
      constructor
      · rw [abs_le]; constructor <;> [linarith [le_max_left (-a) τ]; linarith [le_max_right (-a) τ]]
      · intro h; rw [abs_of_nonpos (by linarith)]; ring
  refine ⟨σ, fun i => ?_, fun y hy => ?_⟩
  · simp only [σ]; split_ifs
    · exact hsg _
    · rcases hsg (x i) with h | h <;> simp [h]
    · rcases hsg (x i) with h | h <;> simp [h]
  refine ⟨⟨j0, ?_⟩, fun i => ?_⟩
  · obtain ⟨τ, hτ0, hτ1, hy0⟩ := hy j0
    rw [hy0]
    simp only [σ, ite_true]
    split_ifs with hc
    · rw [hout _ _ hτ0]; linarith
    · push Not at hc
      rw [(hin _ _ hτ0).2 (by linarith)]; linarith
  · obtain ⟨τ, hτ0, hτ1, hyi⟩ := hy i
    rw [hyi]
    have hb := hxb i
    simp only [σ]
    split_ifs with hi hc
    · subst hi; rw [hout _ _ hτ0]; linarith
    · have := (hin (x i) τ hτ0).1
      refine this.trans (max_le hb (by linarith))
    · have := (hin (x i) τ hτ0).1
      refine this.trans (max_le hb (by linarith))

/-! ### Lemma S: sup from `L²` -/

/-- Volume of a coordinate box in `ℝ³`. -/
theorem volume_real_box (a : Fin 3 → ℝ) {h : ℝ} (hh : 0 ≤ h) :
    volume.real {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)} = h ^ 3 := by
  have hset : {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)} =
      (WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Icc (a i) (a i + h)) : Set R3) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hset, measureReal_def,
    (PiLp.volume_preserving_ofLp (ι := Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet,
    volume_pi_pi]
  simp only [Real.volume_Icc, Fin.prod_univ_three, add_sub_cancel_left]
  rw [← ENNReal.ofReal_mul hh, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  ring

theorem measurableSet_box (a : Fin 3 → ℝ) (h : ℝ) :
    MeasurableSet {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)} := by
  have hset : {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)} =
      (WithLp.ofLp ⁻¹' (Set.univ.pi fun i => Icc (a i) (a i + h)) : Set R3) := by
    ext y; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi]
  rw [hset]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (by fun_prop)

/-- The corner cube of side `h ≤ 1/8` as a coordinate box: it lies in the collar and within
distance `2h` of the corner. -/
theorem exists_box {L : ℝ} (hL : 0 < L) {x : R3} (hx : x ∈ collarW L) {h : ℝ} (hh0 : 0 ≤ h)
    (hh : h ≤ 1 / 8) :
    ∃ a : Fin 3 → ℝ, ∀ y : R3, (∀ i, y i ∈ Icc (a i) (a i + h)) →
      y ∈ collarW L ∧ ‖y - x‖ ≤ 2 * h := by
  obtain ⟨σ, hσ, hcube⟩ := exists_corner_cube hL hx
  classical
  refine ⟨fun i => if σ i = 1 then x i else x i - h, fun y hy => ?_⟩
  have hτ : ∀ i, ∃ τ, 0 ≤ τ ∧ τ ≤ h ∧ y i = x i + τ * σ i := fun i => by
    have hyi := hy i
    rcases hσ i with h1 | h1
    · simp only [h1, ite_true, mem_Icc] at hyi
      exact ⟨y i - x i, by linarith, by linarith, by rw [h1]; ring⟩
    · have hne : σ i ≠ 1 := by rw [h1]; norm_num
      simp only [hne, ite_false, mem_Icc] at hyi
      exact ⟨x i - y i, by linarith, by linarith, by rw [h1]; ring⟩
  refine ⟨hcube y fun i => ?_, ?_⟩
  · obtain ⟨τ, h0, h1, h2⟩ := hτ i
    exact ⟨τ, h0, h1.trans hh, h2⟩
  · refine (norm_le_of_abs_le hh0 fun i => ?_).trans
      (mul_le_mul_of_nonneg_right sqrt_three_le_two hh0)
    obtain ⟨τ, h0, h1, h2⟩ := hτ i
    have : (y - x) i = τ * σ i := by simp [h2]
    rw [this, abs_mul]
    rcases hσ i with h3 | h3 <;> simp [h3, abs_of_nonneg h0, h1]

/-- **Lemma S (sup from `L²`).** -/
theorem sup_le_of_sq_integral {L : ℝ} (hL : 0 < L) :
    ∃ C > 0, ∀ (f : R3 → ℝ) (M S : ℝ), 0 ≤ M → 0 ≤ S →
      (∀ x ∈ collarW L, ∀ y ∈ collarW L, |f x - f y| ≤ M * ‖x - y‖) →
      IntegrableOn (fun x => f x ^ 2) (collarW L) → ∫ x in collarW L, f x ^ 2 ≤ S ^ 2 →
      ∀ x ∈ collarW L, |f x| ≤ C * (S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5) + S) := by
  refine ⟨46, by norm_num, fun f M S hM hS hlip hint hS2 x hx => ?_⟩
  set t := |f x| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hP : 0 ≤ S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5) := by positivity
  -- a box of side `h` on which `|f| ≥ t/2` gives `t² h³ / 4 ≤ S²`
  have key : ∀ h : ℝ, 0 ≤ h → h ≤ 1 / 8 → M * (2 * h) ≤ t / 2 → (t / 2) ^ 2 * h ^ 3 ≤ S ^ 2 := by
    intro h hh0 hh hMh
    obtain ⟨a, ha⟩ := exists_box hL hx hh0 hh
    set B := {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)}
    have hBsub : B ⊆ collarW L := fun y hy => (ha y hy).1
    have hlow : ∀ y ∈ B, (t / 2) ^ 2 ≤ f y ^ 2 := by
      intro y hy
      obtain ⟨hyW, hyd⟩ := ha y hy
      have h1 := hlip y hyW x hx
      rw [abs_sub_comm] at h1
      have h2 : |f x| ≤ |f y| + |f x - f y| := by
        have := abs_sub_abs_le_abs_sub (f x) (f y); linarith
      have h3 : M * ‖y - x‖ ≤ M * (2 * h) := mul_le_mul_of_nonneg_left hyd hM
      have h4 : t / 2 ≤ |f y| := by linarith
      rw [← sq_abs (f y)]
      exact pow_le_pow_left₀ (by linarith) h4 2
    have hBint : IntegrableOn (fun x => f x ^ 2) B := hint.mono_set hBsub
    have hge := setIntegral_ge_of_const_le (measurableSet_box a h)
      ((measure_mono (fun y hy => mem_closedBall_iff_norm.2 (ha y hy).2)).trans_lt
        measure_closedBall_lt_top).ne hlow hBint
    rw [show volume.real B = h ^ 3 from volume_real_box a hh0, smul_eq_mul] at hge
    have hmono : ∫ y in B, f y ^ 2 ≤ ∫ y in collarW L, f y ^ 2 :=
      setIntegral_mono_set hint (Eventually.of_forall fun y => sq_nonneg (f y))
        (Eventually.of_forall hBsub)
    have : ∫ y in B, f y ^ 2 = ∫ y in {y : R3 | ∀ i, y i ∈ Icc (a i) (a i + h)}, f y ^ 2 := rfl
    nlinarith
  rcases le_total M (2 * t) with hMt | hMt
  · -- side `1/8`
    have := key (1 / 8) (by norm_num) le_rfl (by linarith)
    have hsq : t ^ 2 ≤ (46 * S) ^ 2 := by nlinarith
    have : t ≤ 46 * S := by
      exact (pow_le_pow_iff_left₀ ht0 (by positivity) (two_ne_zero)).1 hsq
    nlinarith
  · -- side `t/(4M)`
    rcases eq_or_lt_of_le ht0 with h0 | htpos
    · rw [← h0]; positivity
    have hMpos : 0 < M := by linarith
    set h := t / (4 * M)
    have hh0 : 0 ≤ h := by positivity
    have hh : h ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hMh : M * (2 * h) ≤ t / 2 := by
      simp only [h]; field_simp; linarith
    have hk := key h hh0 hh hMh
    -- `t⁵ ≤ 256 M³ S²`
    have h5 : t ^ 5 ≤ 256 * M ^ 3 * S ^ 2 := by
      have : (t / 2) ^ 2 * h ^ 3 = t ^ 5 / (256 * M ^ 3) := by
        simp only [h]; field_simp; ring
      rw [this, div_le_iff₀ (by positivity)] at hk
      linarith
    have hroot : t ≤ 4 * (S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5)) := by
      have e1 : t = (t ^ 5) ^ ((1 : ℝ) / 5) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0]; norm_num
      have e2 : (256 * M ^ 3 * S ^ 2) ^ ((1 : ℝ) / 5) =
          (256 : ℝ) ^ ((1 : ℝ) / 5) * (S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5)) := by
        rw [Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_natCast M, ← Real.rpow_natCast S, ← Real.rpow_mul hM, ← Real.rpow_mul hS]
        norm_num; ring
      have e3 : (256 : ℝ) ^ ((1 : ℝ) / 5) ≤ 4 := by
        rw [show (4 : ℝ) = ((4 : ℝ) ^ (5 : ℕ)) ^ ((1 : ℝ) / 5) by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num]
        exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      calc t = (t ^ 5) ^ ((1 : ℝ) / 5) := e1
        _ ≤ (256 * M ^ 3 * S ^ 2) ^ ((1 : ℝ) / 5) :=
          Real.rpow_le_rpow (by positivity) h5 (by norm_num)
        _ = _ := e2
        _ ≤ 4 * (S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5)) :=
          mul_le_mul_of_nonneg_right e3 hP
    nlinarith

/-! ### Lemma K: interpolation of derivatives on the collar -/

theorem isCompact_collarW (L : ℝ) : IsCompact (collarW L) := by
  have hset : collarW L = (⋃ j : Fin 3, {x : R3 | L / 2 ≤ |x j|}) ∩
      ⋂ j : Fin 3, {x : R3 | |x j| ≤ (L + 1 / 2) / 2} := by
    ext x; simp [collarW]
  have hc : ∀ j : Fin 3, Continuous fun x : R3 => |x j| := fun j => by fun_prop
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · rw [hset]
    exact (isClosed_iUnion_of_finite fun j => isClosed_le continuous_const (hc j)).inter
      (isClosed_iInter fun j => isClosed_le (hc j) continuous_const)
  · rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨Real.sqrt 3 * |(L + 1 / 2) / 2|, fun x hx => ?_⟩
    rw [mem_closedBall_zero_iff]
    exact norm_le_of_abs_le (abs_nonneg _) fun j => (hx.2 j).trans (le_abs_self _)

/-- A linear map on `ℝ³` is bounded by the sum of its values on the unit vectors. -/
theorem opNorm_le_sum_single {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : R3 →L[ℝ] E) : ‖T‖ ≤ ∑ i, ‖T (EuclideanSpace.single i (1 : ℝ))‖ := by
  refine T.opNorm_le_bound (Finset.sum_nonneg fun i _ => norm_nonneg _) fun v => ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [map_smul, norm_smul, mul_comm]
  exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le v i) (norm_nonneg _)

/-- One-dimensional step: `‖F'(x) w‖ ≤ ‖F(x+w)‖ + ‖F x‖ + B ‖w‖²` when `F'` is `B`-Lipschitz
from `x` along the segment `[x, x+w]`. -/
theorem norm_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : R3 → E} (hF : Differentiable ℝ F) (x w : R3) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ y ∈ segment ℝ x (x + w), ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ B * ‖y - x‖) :
    ‖fderiv ℝ F x w‖ ≤ ‖F (x + w)‖ + ‖F x‖ + B * ‖w‖ ^ 2 := by
  set T := fderiv ℝ F x
  let ψ : R3 → E := fun y => F y - T (y - x)
  have hψ : ∀ y, HasFDerivAt ψ (fderiv ℝ F y - T) y := fun y => by
    have h1 := (hF y).hasFDerivAt
    have h2 : HasFDerivAt (fun y => T (y - x)) T y :=
      (T.hasFDerivAt.sub_const (T x)).congr_of_eventuallyEq
        (Eventually.of_forall fun z => by simp [map_sub])
    exact h1.sub h2
  have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := ψ)
    (C := B * ‖w‖) (s := segment ℝ x (x + w)) (x := x) (y := x + w)
    (fun y _ => (hψ y).differentiableAt)
    (fun y hy => by
      rw [(hψ y).fderiv]
      refine (hB y hy).trans ?_
      exact mul_le_mul_of_nonneg_left (by
        have hy' := hy
        rw [segment_eq_image'] at hy'
        obtain ⟨θ, hθ, rfl⟩ := hy'
        have hθ0 : (0 : ℝ) ≤ θ := hθ.1
        have hθ1 : θ ≤ (1 : ℝ) := hθ.2
        rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hθ0]
        exact mul_le_of_le_one_left (norm_nonneg _) hθ1) hB0)
    (convex_segment _ _) (left_mem_segment ℝ x (x + w)) (right_mem_segment ℝ x (x + w))
  have hψe : ψ (x + w) - ψ x = F (x + w) - F x - T w := by
    simp only [ψ, add_sub_cancel_left, sub_self, map_zero, sub_zero]; abel
  rw [hψe, add_sub_cancel_left] at hmv
  have : T w = F (x + w) - F x - (F (x + w) - F x - T w) := by abel
  rw [this]
  calc ‖F (x + w) - F x - (F (x + w) - F x - T w)‖
      ≤ ‖F (x + w) - F x‖ + ‖F (x + w) - F x - T w‖ := norm_sub_le _ _
    _ ≤ ‖F (x + w)‖ + ‖F x‖ + B * ‖w‖ * ‖w‖ := by
      linarith [norm_sub_le (F (x + w)) (F x)]
    _ = _ := by ring

/-- `‖D^{k+1} g‖ ≤ 3 (2A/h + h B)` on the collar, from bounds `A` on `D^k g` and `B` on
`D^{k+2} g`, for every step `0 < h ≤ 1/8`. -/
theorem norm_iteratedFDeriv_succ_le {L : ℝ} (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 6 g)
    {k : ℕ} (hk : k + 2 ≤ 6) {x : R3} (hx : x ∈ collarW L) {h : ℝ} (hh0 : 0 < h)
    (hh : h ≤ 1 / 8) {A B : ℝ} (hA : ∀ y ∈ collarW L, ‖iteratedFDeriv ℝ k g y‖ ≤ A)
    (hB : ∀ y ∈ collarW L, ‖iteratedFDeriv ℝ (k + 2) g y‖ ≤ B) :
    ‖iteratedFDeriv ℝ (k + 1) g x‖ ≤ 3 * (2 * A / h + h * B) := by
  obtain ⟨σ, hσ, hcube⟩ := exists_corner_cube hL hx
  classical
  set F := iteratedFDeriv ℝ k g with hFdef
  have hFd : Differentiable ℝ F :=
    hg.differentiable_iteratedFDeriv (by exact_mod_cast (show k < 6 by omega))
  have hGd : Differentiable ℝ (iteratedFDeriv ℝ (k + 1) g) :=
    hg.differentiable_iteratedFDeriv (by exact_mod_cast (show k + 1 < 6 by omega))
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA x hx)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB x hx)
  have hfe : ∀ z, iteratedFDeriv ℝ (k + 1) g z =
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => R3) ℝ).symm
        (fderiv ℝ F z) := fun z => congrFun iteratedFDeriv_succ_eq_comp_left z
  have hedge : ∀ i, ‖fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))‖ ≤ 2 * A / h + h * B := by
    intro i
    set w : R3 := (h * σ i) • EuclideanSpace.single i (1 : ℝ) with hw
    have hσabs : |σ i| = 1 := by rcases hσ i with h1 | h1 <;> simp [h1]
    have hwn : ‖w‖ = h := by
      have h1 : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
      rw [hw, norm_smul, h1, mul_one, Real.norm_eq_abs,
        abs_mul, hσabs, mul_one, abs_of_pos hh0]
    have hseg : segment ℝ x (x + w) ⊆ collarW L := by
      intro y hy
      rw [segment_eq_image'] at hy
      obtain ⟨θ, hθ, rfl⟩ := hy
      have hθ0 : (0 : ℝ) ≤ θ := hθ.1
      have hθ1 : θ ≤ (1 : ℝ) := hθ.2
      apply hcube
      intro j
      by_cases hji : j = i
      · subst hji
        refine ⟨θ * h, by positivity, by nlinarith, ?_⟩
        simp [hw]; ring
      · refine ⟨0, le_rfl, by norm_num, ?_⟩
        simp [hw, hji]
    have hlip : ∀ y ∈ segment ℝ x (x + w), ‖fderiv ℝ F y - fderiv ℝ F x‖ ≤ B * ‖y - x‖ := by
      intro y hy
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := iteratedFDeriv ℝ (k + 1) g) (C := B) (s := segment ℝ x (x + w))
        (fun z _ => hGd z) (fun z hz => by
          rw [norm_fderiv_iteratedFDeriv]; exact hB z (hseg hz))
        (convex_segment _ _) (left_mem_segment ℝ x (x + w)) hy
      rw [hfe y, hfe x, ← LinearIsometryEquiv.map_sub, LinearIsometryEquiv.norm_map] at hmv
      exact hmv
    have hstep := norm_fderiv_apply_le hFd x w hB0 hlip
    have hxw : x + w ∈ collarW L := hseg (right_mem_segment ℝ x (x + w))
    have happ : fderiv ℝ F x w = (h * σ i) • fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ)) := by
      rw [hw, map_smul]
    rw [happ, norm_smul, Real.norm_eq_abs, abs_mul, hσabs, mul_one, abs_of_pos hh0, hwn] at hstep
    have h2 : h * ‖fderiv ℝ F x (EuclideanSpace.single i (1 : ℝ))‖ ≤ 2 * A + B * h ^ 2 := by
      linarith [hA (x + w) hxw, hA x hx]
    rw [div_add' _ _ _ hh0.ne', le_div_iff₀ hh0]
    nlinarith
  rw [← norm_fderiv_iteratedFDeriv]
  refine (opNorm_le_sum_single _).trans ?_
  rw [Fin.sum_univ_three]
  linarith [hedge 0, hedge 1, hedge 2]

/-- The sup of `‖D^k g‖` over the collar. -/
def supD (L : ℝ) (g : R3 → ℝ) (k : ℕ) : ℝ :=
  sSup ((fun y => ‖iteratedFDeriv ℝ k g y‖) '' collarW L)

theorem bddAbove_supD (L : ℝ) {g : R3 → ℝ} (hg : ContDiff ℝ 6 g) {k : ℕ} (hk : k ≤ 6) :
    BddAbove ((fun y => ‖iteratedFDeriv ℝ k g y‖) '' collarW L) := by
  obtain ⟨C, hC⟩ := (isCompact_collarW L).exists_bound_of_continuousOn
    ((hg.continuous_iteratedFDeriv (by exact_mod_cast hk)).continuousOn)
  exact ⟨C, by rintro _ ⟨y, hy, rfl⟩; exact hC y hy⟩

theorem le_supD {L : ℝ} {g : R3 → ℝ} (hg : ContDiff ℝ 6 g) {k : ℕ} (hk : k ≤ 6) {y : R3}
    (hy : y ∈ collarW L) : ‖iteratedFDeriv ℝ k g y‖ ≤ supD L g k :=
  le_csSup (bddAbove_supD L hg hk) ⟨y, hy, rfl⟩

theorem supD_le {L : ℝ} {g : R3 → ℝ} {k : ℕ} {c : ℝ} (hne : (collarW L).Nonempty)
    (h : ∀ y ∈ collarW L, ‖iteratedFDeriv ℝ k g y‖ ≤ c) : supD L g k ≤ c :=
  csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact h y hy)

/-- Rescaling of the one-step inequality by `l^(k+1)`. -/
theorem scaled_step {a b d c l : ℝ} (k : ℕ) (hc : 0 < c) (hl : 0 < l)
    (h : b ≤ 3 * (2 * a / (c * l) + c * l * d)) :
    b * l ^ (k + 1) ≤ 6 / c * (a * l ^ k) + 3 * c * (d * l ^ (k + 2)) := by
  have h1 := mul_le_mul_of_nonneg_right h (pow_pos hl (k + 1)).le
  have e : 3 * (2 * a / (c * l) + c * l * d) * l ^ (k + 1) =
      6 / c * (a * l ^ k) + 3 * c * (d * l ^ (k + 2)) := by
    field_simp; ring
  linarith

/-- **Lemma K, scaled form.** For every scale `0 < λ ≤ 1`,
`‖D^k g‖ λ^k ≤ C (M₀ + M₆ λ⁶)` on the collar, `k ≤ 5`. -/
theorem norm_iteratedFDeriv_mul_pow_le {L : ℝ} (hL : 0 < L) :
    ∃ C > 0, ∀ (g : R3 → ℝ) (M₀ M₆ : ℝ), ContDiff ℝ 6 g →
      (∀ x ∈ collarW L, |g x| ≤ M₀) → (∀ x ∈ collarW L, ‖iteratedFDeriv ℝ 6 g x‖ ≤ M₆) →
      ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ k ≤ 5, ∀ x ∈ collarW L,
        ‖iteratedFDeriv ℝ k g x‖ * l ^ k ≤ C * (M₀ + M₆ * l ^ 6) := by
  refine ⟨2 ^ 140, by positivity, fun g M₀ M₆ hg h0 h6 l hl0 hl1 k hk x hx => ?_⟩
  have hne : (collarW L).Nonempty := ⟨x, hx⟩
  set s := supD L g with hs
  have hs0 : ∀ j ≤ 6, 0 ≤ s j := fun j hj => (norm_nonneg _).trans (le_supD hg hj hx)
  have hsM0 : s 0 ≤ M₀ := supD_le hne fun y hy => by
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]; exact h0 y hy
  have hsM6 : s 6 ≤ M₆ := supD_le hne h6
  have hrec : ∀ j, j + 2 ≤ 6 → ∀ c : ℝ, 0 < c → c ≤ 1 / 8 →
      s (j + 1) * l ^ (j + 1) ≤ 6 / c * (s j * l ^ j) + 3 * c * (s (j + 2) * l ^ (j + 2)) := by
    intro j hj c hc0 hc1
    refine scaled_step j hc0 hl0 (supD_le hne fun y hy => ?_)
    have hcl : c * l ≤ 1 / 8 := by nlinarith
    have := norm_iteratedFDeriv_succ_le hL hg hj hy (by positivity) hcl
      (A := s j) (B := s (j + 2)) (fun z hz => le_supD hg (by omega) hz)
      (fun z hz => le_supD hg hj hz)
    linarith
  have r1 := hrec 0 (by norm_num) (1 / 2 ^ 39) (by positivity) (by norm_num)
  have r2 := hrec 1 (by norm_num) (1 / 2 ^ 30) (by positivity) (by norm_num)
  have r3 := hrec 2 (by norm_num) (1 / 2 ^ 21) (by positivity) (by norm_num)
  have r4 := hrec 3 (by norm_num) (1 / 2 ^ 12) (by positivity) (by norm_num)
  have r5 := hrec 4 (by norm_num) (1 / 2 ^ 3) (by positivity) (by norm_num)
  norm_num at r1 r2 r3 r4 r5
  have u0 : s 0 * l ^ 0 ≤ M₀ := by simpa using hsM0
  have u6 : s 6 * l ^ 6 ≤ M₆ * l ^ 6 := mul_le_mul_of_nonneg_right hsM6 (by positivity)
  have p : ∀ j ≤ 6, 0 ≤ s j * l ^ j := fun j hj => mul_nonneg (hs0 j hj) (by positivity)
  have p1 := p 1 (by norm_num); have p2 := p 2 (by norm_num); have p3 := p 3 (by norm_num)
  have p4 := p 4 (by norm_num); have p5 := p 5 (by norm_num)
  simp only [pow_zero, mul_one] at u0
  simp only [pow_one] at p1
  have hM6 : 0 ≤ M₆ * l ^ 6 := mul_nonneg ((norm_nonneg _).trans (h6 x hx)) (by positivity)
  have hx' : ‖iteratedFDeriv ℝ k g x‖ * l ^ k ≤ s k * l ^ k :=
    mul_le_mul_of_nonneg_right (le_supD hg (by omega) hx) (by positivity)
  refine hx'.trans ?_
  interval_cases k <;> (try simp only [pow_zero, mul_one, pow_one]) <;> linarith

/-- **Lemma K (Landau–Kolmogorov on the collar).** For `g ∈ C⁶` with `|g| ≤ M₀` and
`‖D⁶ g‖ ≤ M₆` on the collar, `‖D^k g‖ ≤ C (M₀^{1-k/6} M₆^{k/6} + M₀)` there for `k ≤ 5`. -/
theorem norm_iteratedFDeriv_le_interp {L : ℝ} (hL : 0 < L) :
    ∃ C > 0, ∀ (g : R3 → ℝ) (M₀ M₆ : ℝ), ContDiff ℝ 6 g → 0 ≤ M₀ → 0 ≤ M₆ →
      (∀ x ∈ collarW L, |g x| ≤ M₀) → (∀ x ∈ collarW L, ‖iteratedFDeriv ℝ 6 g x‖ ≤ M₆) →
      ∀ k ≤ 5, ∀ x ∈ collarW L,
        ‖iteratedFDeriv ℝ k g x‖ ≤ C * (M₀ ^ (1 - (k : ℝ) / 6) * M₆ ^ ((k : ℝ) / 6) + M₀) := by
  obtain ⟨C, hC, hsc⟩ := norm_iteratedFDeriv_mul_pow_le hL
  refine ⟨2 * C, by positivity, fun g M₀ M₆ hg hM₀ hM₆ h0 h6 k hk x hx => ?_⟩
  have hb := fun l hl0 hl1 => hsc g M₀ M₆ hg h0 h6 l hl0 hl1 k hk x hx
  set N := ‖iteratedFDeriv ℝ k g x‖
  have hN : 0 ≤ N := norm_nonneg _
  have hP : 0 ≤ M₀ ^ (1 - (k : ℝ) / 6) * M₆ ^ ((k : ℝ) / 6) := by positivity
  rcases le_or_gt M₆ M₀ with h60 | h60
  · have := hb 1 one_pos le_rfl
    simp only [one_pow, mul_one] at this
    nlinarith
  rcases eq_or_lt_of_le hM₀ with h00 | h00
  · -- `M₀ = 0`: the bound `N ≤ C M₆ l` for every small `l` forces `N = 0`
    subst h00
    have hM6pos : 0 < M₆ := h60
    have hle : ∀ l : ℝ, 0 < l → l ≤ 1 → N ≤ C * M₆ * l := by
      intro l hl0 hl1
      have h1 := hb l hl0 hl1
      have hsplit : l ^ 6 = l ^ k * l ^ (6 - k) := by
        rw [← pow_add]; congr 1; omega
      have h2 : l ^ (6 - k) ≤ l := by
        calc l ^ (6 - k) ≤ l ^ 1 := pow_le_pow_of_le_one hl0.le hl1 (by omega)
          _ = l := pow_one l
      have hlk : 0 < l ^ k := pow_pos hl0 k
      rw [zero_add, hsplit] at h1
      have h3 : N * l ^ k ≤ (C * M₆ * l) * l ^ k := by
        calc N * l ^ k ≤ C * (M₆ * (l ^ k * l ^ (6 - k))) := h1
          _ = (C * M₆ * l ^ (6 - k)) * l ^ k := by ring
          _ ≤ (C * M₆ * l) * l ^ k := by gcongr
      exact le_of_mul_le_mul_right h3 hlk
    have hN0 : N ≤ 0 := by
      by_contra hpos
      push Not at hpos
      set l := min 1 (N / (2 * C * M₆))
      have hl0 : 0 < l := lt_min one_pos (by positivity)
      have := hle l hl0 (min_le_left _ _)
      have h2 : C * M₆ * l ≤ C * M₆ * (N / (2 * C * M₆)) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      have h3 : C * M₆ * (N / (2 * C * M₆)) = N / 2 := by field_simp
      linarith
    have : (0 : ℝ) ^ (1 - (k : ℝ) / 6) = 0 := by
      apply Real.zero_rpow
      have : (k : ℝ) ≤ 5 := by exact_mod_cast hk
      linarith
    rw [this]; simp; linarith
  · -- `0 < M₀ < M₆`: take `l = (M₀/M₆)^{1/6}`
    have hM6pos : 0 < M₆ := lt_trans h00 h60
    set r := M₀ / M₆
    have hr0 : 0 < r := div_pos h00 hM6pos
    have hr1 : r ≤ 1 := (div_le_one hM6pos).2 h60.le
    set l := r ^ ((1 : ℝ) / 6)
    have hl0 : 0 < l := Real.rpow_pos_of_pos hr0 _
    have hl1 : l ≤ 1 := Real.rpow_le_one hr0.le hr1 (by norm_num)
    have hl6 : l ^ 6 = r := by
      simp only [l]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
    have hlk : l ^ k = M₀ ^ ((k : ℝ) / 6) / M₆ ^ ((k : ℝ) / 6) := by
      simp only [l]; rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le,
        Real.div_rpow h00.le hM6pos.le]
      congr 2 <;> ring
    have h1 := hb l hl0 hl1
    rw [hl6, show M₆ * r = M₀ by simp only [r]; field_simp] at h1
    have hlkpos : 0 < l ^ k := pow_pos hl0 k
    have hquot : M₀ / l ^ k = M₀ ^ (1 - (k : ℝ) / 6) * M₆ ^ ((k : ℝ) / 6) := by
      rw [hlk, Real.rpow_sub h00, Real.rpow_one]
      have : 0 < M₆ ^ ((k : ℝ) / 6) := Real.rpow_pos_of_pos hM6pos _
      have : 0 < M₀ ^ ((k : ℝ) / 6) := Real.rpow_pos_of_pos h00 _
      field_simp
    have h2 : N ≤ 2 * C * (M₀ / l ^ k) := by
      rw [mul_div_assoc', le_div_iff₀ hlkpos]
      linarith
    rw [hquot] at h2
    nlinarith

/-! ### Lemma R: transfer along rays into the inner collar -/

/-- Taylor along a segment, without factorials: if `‖D⁶ g‖ ≤ K` on `[x', x]` and
`‖x - x'‖ ≤ d`, then `‖D^i g x‖ ≤ Σ_{l < 6-i} ‖D^{i+l} g x'‖ d^l + K d^{6-i}`. -/
theorem norm_iteratedFDeriv_le_taylor {g : R3 → ℝ} (hg : ContDiff ℝ 6 g) {x x' : R3} {K d : ℝ}
    (hd : ‖x - x'‖ ≤ d) (hK : ∀ y ∈ segment ℝ x' x, ‖iteratedFDeriv ℝ 6 g y‖ ≤ K) :
    ∀ i ≤ 6, ‖iteratedFDeriv ℝ i g x‖ ≤
      ∑ l ∈ Finset.range (6 - i), ‖iteratedFDeriv ℝ (i + l) g x'‖ * d ^ l + K * d ^ (6 - i) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have hseg : ∀ y ∈ segment ℝ x' x, ‖y - x'‖ ≤ d := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hθ0 : (0 : ℝ) ≤ θ := hθ.1
    have hθ1 : θ ≤ (1 : ℝ) := hθ.2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hθ1).trans hd
  have main : ∀ m, ∀ i, i + m = 6 → ∀ y ∈ segment ℝ x' x, ‖iteratedFDeriv ℝ i g y‖ ≤
      ∑ l ∈ Finset.range m, ‖iteratedFDeriv ℝ (i + l) g x'‖ * d ^ l + K * d ^ m := by
    intro m
    induction m with
    | zero =>
      intro i hi y hy
      simp only [add_zero] at hi
      subst hi
      simpa using hK y hy
    | succ m ih =>
      intro i hi y hy
      have hi1 : i + 1 + m = 6 := by omega
      have hdiff : Differentiable ℝ (iteratedFDeriv ℝ i g) :=
        hg.differentiable_iteratedFDeriv (by exact_mod_cast (show i < 6 by omega))
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
        (f := iteratedFDeriv ℝ i g) (s := segment ℝ x' x)
        (C := ∑ l ∈ Finset.range m, ‖iteratedFDeriv ℝ (i + 1 + l) g x'‖ * d ^ l + K * d ^ m)
        (fun z _ => hdiff z) (fun z hz => by
          rw [norm_fderiv_iteratedFDeriv]; exact ih (i + 1) hi1 z hz)
        (convex_segment _ _) (left_mem_segment ℝ x' x) hy
      have hC0 : 0 ≤ ∑ l ∈ Finset.range m, ‖iteratedFDeriv ℝ (i + 1 + l) g x'‖ * d ^ l +
          K * d ^ m := (norm_nonneg _).trans (ih (i + 1) hi1 x' (left_mem_segment ℝ x' x))
      have h1 : ‖iteratedFDeriv ℝ i g y‖ ≤ ‖iteratedFDeriv ℝ i g x'‖ +
          (∑ l ∈ Finset.range m, ‖iteratedFDeriv ℝ (i + 1 + l) g x'‖ * d ^ l + K * d ^ m) * d := by
        have := norm_sub_norm_le (iteratedFDeriv ℝ i g y) (iteratedFDeriv ℝ i g x')
        have h2 := mul_le_mul_of_nonneg_left (hseg y hy) hC0
        linarith
      refine h1.trans (le_of_eq ?_)
      rw [Finset.sum_range_succ', add_mul, Finset.sum_mul]
      simp only [pow_zero, mul_one, pow_succ]
      have : ∀ l ∈ Finset.range m, ‖iteratedFDeriv ℝ (i + 1 + l) g x'‖ * d ^ l * d =
          ‖iteratedFDeriv ℝ (i + (l + 1)) g x'‖ * (d ^ l * d) := fun l _ => by
        rw [show i + (l + 1) = i + 1 + l by omega]; ring
      rw [Finset.sum_congr rfl this]
      have h0 : ‖iteratedFDeriv ℝ (i + 0) g x'‖ = ‖iteratedFDeriv ℝ i g x'‖ := rfl
      rw [h0]
      ring
  intro i hi
  exact main (6 - i) i (by omega) x (right_mem_segment ℝ x' x)

/-- **Ray geometry.** For `0 < η ≤ min (1/64) (L/16)` and `x` in the inner collar, with
`s = max_j |x_j|` and `μ = (L/2 + η)/s`: `μ • x` is in the collar, `‖x - μ • x‖ ≤ 3√3 η`, and the
segment `[x, μ • x]` stays in the closed cube `{|y_j| ≤ L/2 + 2η}`. -/
theorem ray_geometry {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη : η ≤ min (1 / 64) (L / 16))
    {x : R3} (hx : x ∈ innerZ L η) :
    ((L / 2 + η) / supAbs x) • x ∈ collarW L ∧
      ‖x - ((L / 2 + η) / supAbs x) • x‖ ≤ 3 * Real.sqrt 3 * η ∧
      segment ℝ x (((L / 2 + η) / supAbs x) • x) ⊆ {y : R3 | ∀ j, |y j| ≤ L / 2 + 2 * η} := by
  obtain ⟨⟨j1, hj1⟩, hlt⟩ := hx
  have hη1 : η ≤ 1 / 64 := hη.trans (min_le_left _ _)
  have hη2 : η ≤ L / 16 := hη.trans (min_le_right _ _)
  set s := supAbs x with hsdef
  obtain ⟨j0, hj0⟩ := exists_eq_supAbs x
  have hs_lo : L / 2 - 2 * η ≤ s := hj1.trans (abs_le_supAbs x j1)
  have hs_hi : s < L / 2 := by rw [hsdef, ← hj0]; exact hlt j0
  have hs0 : 0 < s := by linarith
  set μ := (L / 2 + η) / s with hμ
  have hμs : μ * s = L / 2 + η := by simp only [μ]; field_simp
  have hμ1 : 1 ≤ μ := by rw [hμ, le_div_iff₀ hs0]; linarith
  have hμ0 : 0 ≤ μ := by linarith
  have hcoord : ∀ c : ℝ, 0 ≤ c → c ≤ μ → ∀ j, |(c • x) j| ≤ L / 2 + η := by
    intro c hc0 hc j
    have : (c • x) j = c * x j := by simp
    rw [this, abs_mul, abs_of_nonneg hc0, ← hμs]
    exact mul_le_mul hc (abs_le_supAbs x j) (abs_nonneg _) hμ0
  refine ⟨⟨⟨j0, ?_⟩, fun j => ?_⟩, ?_, ?_⟩
  · have : (μ • x) j0 = μ * x j0 := by simp
    rw [this, abs_mul, abs_of_nonneg hμ0, hj0, hμs]; linarith
  · exact (hcoord μ hμ0 le_rfl j).trans (by linarith)
  · have hxs : ‖x‖ ≤ Real.sqrt 3 * s := norm_le_of_abs_le hs0.le (abs_le_supAbs x)
    have : x - μ • x = (1 - μ) • x := by rw [sub_smul, one_smul]
    rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    have h3 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
    calc -(1 - μ) * ‖x‖ ≤ (μ - 1) * (Real.sqrt 3 * s) := by
          rw [neg_sub]; exact mul_le_mul_of_nonneg_left hxs (by linarith)
      _ = Real.sqrt 3 * (μ * s - s) := by ring
      _ ≤ Real.sqrt 3 * (3 * η) := by
          apply mul_le_mul_of_nonneg_left _ h3; rw [hμs]; linarith
      _ = 3 * Real.sqrt 3 * η := by ring
  · intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    have hθ0 : (0 : ℝ) ≤ θ := hθ.1
    have hθ1 : θ ≤ (1 : ℝ) := hθ.2
    have : x + θ • (μ • x - x) = (1 + θ * (μ - 1)) • x := by
      rw [smul_sub, smul_smul, add_smul, one_smul, mul_sub, mul_one, sub_smul]
    intro j
    dsimp only
    rw [this]
    refine (hcoord _ (by nlinarith) (by nlinarith) j).trans (by linarith)

/-- **Lemma R (ray transfer).** For `x` in the inner collar and `g ∈ C⁶` with `‖D⁶ g‖ ≤ K` on the
closed cube `{|y_j| ≤ L/2 + 2η}`: with `x' = μ • x ∈ collarW L` and `d = 3√3 η`,
`‖D^i g x‖ ≤ Σ_{l < 6-i} ‖D^{i+l} g x'‖ d^l + K d^{6-i}` for `i ≤ 6`. -/
theorem norm_iteratedFDeriv_le_ray {L η : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη : η ≤ min (1 / 64) (L / 16)) {x : R3} (hx : x ∈ innerZ L η) {g : R3 → ℝ}
    (hg : ContDiff ℝ 6 g) {K : ℝ}
    (hK : ∀ y : R3, (∀ j, |y j| ≤ L / 2 + 2 * η) → ‖iteratedFDeriv ℝ 6 g y‖ ≤ K) :
    ∀ i ≤ 6, ‖iteratedFDeriv ℝ i g x‖ ≤
      ∑ l ∈ Finset.range (6 - i),
        ‖iteratedFDeriv ℝ (i + l) g (((L / 2 + η) / supAbs x) • x)‖ *
          (3 * Real.sqrt 3 * η) ^ l + K * (3 * Real.sqrt 3 * η) ^ (6 - i) := by
  obtain ⟨-, hd, hseg⟩ := ray_geometry hL hη0 hη hx
  refine norm_iteratedFDeriv_le_taylor hg hd fun y hy => hK y (hseg ?_)
  rwa [segment_symm]

end MathlibExt.Analysis.Scattering.CollarInterpolation3D
