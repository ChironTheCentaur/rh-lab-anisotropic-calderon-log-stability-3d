/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Caro–Rogers lattice transfer, rung R7: mollifier density in `H¹` for the cube

AH76's torus test vectors are built from `1_Q φ`, where `Q = Q_L` is the coordinate cube of side
`L` and `φ` is `C¹` and vanishes on the faces of `Q`. The `ℝ³` Caro–Rogers estimate is stated for
Schwartz functions supported in a ball. This module provides the density step joining the two:

`exists_schwartz_H1_approx_box`: for every `ε > 0` there is `u ∈ 𝓢(ℝ³, ℂ)` vanishing outside
`closedBall 0 R` (any `R` with `3 (L/2)² < R²`, i.e. `Q ⊆ ball 0 R`) such that

`‖1_Q F - u‖_{L²} ≤ ε`  and  `‖1_Q ∂_w F - ∂_w u‖_{L²} ≤ ε ‖w‖`  for every `w ∈ ℝ³`.

`hbdry_of_face` turns the half-open face condition (AH76's `VanishesBoxBdryR` shape) into the
closed-face hypothesis, by continuity.

## Route

* `G = 1_{Q̄} F` (closed cube) is Lipschitz: on a segment leaving `Q̄`, the intermediate value
  theorem applied to `max_j |x_j| - L/2` finds a face point where `F = 0`, then the mean value
  inequality on the convex cube (`lipschitzWith_indicator`). It equals `1_Q F` because `F` vanishes
  on the faces (`indicator_crClosedBox_eq`).
* `u = ρₙ ⋆ G` with the normalised `ContDiffBump` of radius `1/(n+1)` is smooth and supported in
  `closedBall 0 (crBoxRad L + 1/(n+1))`, hence Schwartz (`HasCompactSupport.toSchwartzMap`).
* `∂_w u = ρₙ ⋆ (1_{Q̄} ∂_w F)` (`fderiv_crMoll_indicator`): differentiate under the integral
  (`hasDerivAt_integral_of_dominated_loc_of_lip`, Lipschitz bound from `G`), the line derivative
  of `G` existing off the frontier of the cube, a null set (`Convex.addHaar_frontier`). No
  integration by parts on the cube is needed.
* `L²` convergence of `ρₙ ⋆ K → K` for bounded `K` supported in the cube and continuous a.e.
  (`tendsto_lintegral_crMoll`): dominated convergence in `ℝ≥0∞`, the pointwise limit from
  `ContDiffBump.convolution_tendsto_right`, the dominator from `dist_normed_convolution_le`.
  For a general `w` the three basis directions are combined by the triangle inequality.

Mathlib-only; consumed by the lattice-transfer assembly (R8) in the AH76 closure.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D

open MeasureTheory Set Metric Filter Topology
open scoped ContDiff SchwartzMap

local notation "R3" => EuclideanSpace ℝ (Fin 3)


/-- The closed coordinate cube `[-L/2, L/2]³`. -/
def crClosedBox (L : ℝ) : Set R3 := {x | ∀ j, |x j| ≤ L / 2}
/-- The half-open coordinate cube `(-L/2, L/2]³` (AH60's `boxSetND b3 L` for the standard basis). -/
def crBoxSet (L : ℝ) : Set R3 := {x | ∀ j, x j ∈ Set.Ioc (-L / 2) (L / 2)}

theorem isClosed_crClosedBox (L : ℝ) : IsClosed (crClosedBox L) := by
  have : crClosedBox L = ⋂ j : Fin 3, {x : R3 | |x j| ≤ L / 2} := by
    ext x; simp [crClosedBox]
  rw [this]
  exact isClosed_iInter fun j => isClosed_le (by fun_prop) continuous_const

theorem convex_crClosedBox (L : ℝ) : Convex ℝ (crClosedBox L) := by
  intro x hx y hy a b ha hb hab j
  have h1 := hx j; have h2 := hy j
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith

theorem norm_sq_le_of_mem_crClosedBox {L : ℝ} {x : R3} (hx : x ∈ crClosedBox L) :
    ‖x‖ ^ 2 ≤ 3 * (L / 2) ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity)]
  have : ∀ j, ‖x j‖ ^ 2 ≤ (L / 2) ^ 2 := fun j => by
    rw [Real.norm_eq_abs, sq_abs]
    have := hx j
    rw [abs_le] at this
    nlinarith
  calc ∑ j, ‖x j‖ ^ 2 ≤ ∑ _j : Fin 3, (L / 2) ^ 2 := Finset.sum_le_sum fun j _ => this j
    _ = 3 * (L / 2) ^ 2 := by simp

/-- Radius of a ball containing the closed box. -/
noncomputable def crBoxRad (L : ℝ) : ℝ := Real.sqrt (3 * (L / 2) ^ 2)

theorem norm_le_crBoxRad {L : ℝ} {x : R3} (hx : x ∈ crClosedBox L) : ‖x‖ ≤ crBoxRad L :=
  Real.le_sqrt_of_sq_le (norm_sq_le_of_mem_crClosedBox hx)

theorem crBoxRad_lt {L R : ℝ} (hR : 0 < R) (hLR : 3 * (L / 2) ^ 2 < R ^ 2) : crBoxRad L < R := by
  rw [crBoxRad, Real.sqrt_lt' hR]; exact hLR

theorem isCompact_crClosedBox (L : ℝ) : IsCompact (crClosedBox L) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_crClosedBox L)
    ((isBounded_closedBall (x := (0 : R3)) (r := crBoxRad L)).subset fun x hx => by
      simpa using norm_le_crBoxRad hx)

theorem crBoxSet_subset {L : ℝ} : crBoxSet L ⊆ crClosedBox L := fun x hx j => by
  obtain ⟨h1, h2⟩ := hx j
  rw [abs_le]; constructor <;> linarith

/-- The closed box indicator agrees with the half-open one when `F` vanishes on the faces. -/
theorem indicator_crClosedBox_eq {L : ℝ} {F : R3 → ℂ}
    (hbdry : ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0) :
    (crClosedBox L).indicator F = (crBoxSet L).indicator F := by
  funext x
  by_cases hx : x ∈ crBoxSet L
  · rw [indicator_of_mem hx, indicator_of_mem (crBoxSet_subset hx)]
  · rw [indicator_of_notMem hx]
    by_cases hc : x ∈ crClosedBox L
    · rw [indicator_of_mem hc]
      apply hbdry x hc
      by_contra hne
      push Not at hne
      apply hx
      intro j
      have h1 := hc j; have h2 := hne j
      rw [abs_le] at h1
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [abs_lt] at h; exact ⟨by linarith [h.1], h1.2⟩
      · exact absurd h (not_lt.2 (abs_le.2 h1))
    · rw [indicator_of_notMem hc]

/-- A face point is found on any segment leaving the box (IVT on `max |·ⱼ| - L/2`). -/
theorem exists_face_point_segment {L : ℝ} {x y : R3} (hx : x ∈ crClosedBox L)
    (hy : y ∉ crClosedBox L) :
    ∃ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ crClosedBox L ∧
      ∃ j, |(x + t • (y - x)) j| = L / 2 := by
  let p : ℝ → R3 := fun t => x + t • (y - x)
  let m : R3 → ℝ := fun z => max |z 0| (max |z 1| |z 2|)
  have hm : ∀ z : R3, z ∈ crClosedBox L ↔ m z ≤ L / 2 := fun z => by
    simp only [crClosedBox, mem_ofPred_eq, m, max_le_iff, Fin.forall_fin_succ, Fin.isValue,
      IsEmpty.forall_iff, and_true]
    rfl
  have hcont : ContinuousOn (fun t => m (p t)) (Icc 0 1) := by
    apply Continuous.continuousOn
    simp only [m, p]; fun_prop
  have h0 : m (p 0) ≤ L / 2 := by simpa [p] using (hm x).1 hx
  have h1 : L / 2 ≤ m (p 1) := by
    have : ¬ m y ≤ L / 2 := fun h => hy ((hm y).2 h)
    simp only [p, one_smul, add_sub_cancel]; linarith [not_le.1 this]
  obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc (zero_le_one) hcont ⟨h0, h1⟩
  refine ⟨t, ht, (hm _).2 hteq.le, ?_⟩
  simp only [m] at hteq
  rcases max_choice |p t 0| (max |p t 1| |p t 2|) with h | h
  · rw [h] at hteq; exact ⟨0, hteq⟩
  · rw [h] at hteq
    rcases max_choice |p t 1| |p t 2| with h' | h'
    · rw [h'] at hteq; exact ⟨1, hteq⟩
    · rw [h'] at hteq; exact ⟨2, hteq⟩


section Lip
variable {L : ℝ} {F : R3 → ℂ} {M : ℝ}

theorem norm_sub_le_of_mem {hF : ContDiff ℝ 1 F} (hM : ∀ x ∈ crClosedBox L, ‖fderiv ℝ F x‖ ≤ M)
    {x y : R3} (hx : x ∈ crClosedBox L) (hy : y ∈ crClosedBox L) : ‖F y - F x‖ ≤ M * ‖y - x‖ :=
  (convex_crClosedBox L).norm_image_sub_le_of_norm_fderiv_le
    (fun _ _ => (hF.differentiable one_ne_zero).differentiableAt) hM hx hy

theorem norm_le_of_mem_of_notMem (hF : ContDiff ℝ 1 F)
    (hbdry : ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0)
    (hM : ∀ x ∈ crClosedBox L, ‖fderiv ℝ F x‖ ≤ M) (hM0 : 0 ≤ M)
    {x y : R3} (hx : x ∈ crClosedBox L) (hy : y ∉ crClosedBox L) : ‖F x‖ ≤ M * ‖y - x‖ := by
  obtain ⟨t, ⟨ht0, ht1⟩, hz, hface⟩ := exists_face_point_segment hx hy
  have hFz : F (x + t • (y - x)) = 0 := hbdry _ hz hface
  have := norm_sub_le_of_mem (hF := hF) hM hx hz
  rw [hFz, zero_sub, norm_neg, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg ht0] at this
  calc ‖F x‖ ≤ M * (t * ‖y - x‖) := this
    _ ≤ M * (1 * ‖y - x‖) := by gcongr
    _ = M * ‖y - x‖ := by ring

theorem lipschitzWith_indicator (hF : ContDiff ℝ 1 F)
    (hbdry : ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0)
    (hM : ∀ x ∈ crClosedBox L, ‖fderiv ℝ F x‖ ≤ M) (hM0 : 0 ≤ M) :
    LipschitzWith (Real.toNNReal M) ((crClosedBox L).indicator F) := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ hM0, dist_eq_norm, dist_eq_norm]
  by_cases hx : x ∈ crClosedBox L <;> by_cases hy : y ∈ crClosedBox L
  · rw [indicator_of_mem hx, indicator_of_mem hy, norm_sub_rev, norm_sub_rev x]
    exact norm_sub_le_of_mem (hF := hF) hM hx hy
  · rw [indicator_of_mem hx, indicator_of_notMem hy, sub_zero, norm_sub_rev]
    exact norm_le_of_mem_of_notMem hF hbdry hM hM0 hx hy
  · rw [indicator_of_notMem hx, indicator_of_mem hy, zero_sub, norm_neg]
    exact norm_le_of_mem_of_notMem hF hbdry hM hM0 hy hx
  · rw [indicator_of_notMem hx, indicator_of_notMem hy, sub_zero, norm_zero]
    positivity

theorem exists_fderiv_bound (hF : ContDiff ℝ 1 F) :
    ∃ M, 0 ≤ M ∧ ∀ x ∈ crClosedBox L, ‖fderiv ℝ F x‖ ≤ M := by
  obtain ⟨C, hC⟩ := (isCompact_crClosedBox L).exists_bound_of_continuousOn
    (hF.continuous_fderiv one_ne_zero).continuousOn
  exact ⟨max C 0, le_max_right _ _, fun x hx => (hC x hx).trans (le_max_left _ _)⟩

end Lip

section Moll

open ContinuousLinearMap
open scoped Convolution ENNReal

/-- The bump of outer radius `1/(n+1)`. -/
noncomputable def crBump (n : ℕ) : ContDiffBump (0 : R3) :=
  ⟨1 / (2 * (n + 1)), 1 / (n + 1), by positivity, by
    apply one_div_lt_one_div_of_lt (by positivity); linarith⟩

theorem crBump_rOut (n : ℕ) : (crBump n).rOut = 1 / (n + 1) := rfl

/-- The mollification `ρₙ ⋆ K`. -/
noncomputable def crMoll (n : ℕ) (K : R3 → ℂ) : R3 → ℂ :=
  (crBump n).normed volume ⋆[lsmul ℝ ℝ, volume] K

theorem crMoll_apply (n : ℕ) (K : R3 → ℂ) (x : R3) :
    crMoll n K x = ∫ t, (crBump n).normed volume t • K (x - t) := rfl

variable {L : ℝ}

theorem crMoll_eq_zero {n : ℕ} {K : R3 → ℂ} (hK : ∀ y ∉ crClosedBox L, K y = 0) {x : R3}
    (hx : crBoxRad L + 1 / (n + 1) < ‖x‖) : crMoll n K x = 0 := by
  rw [crMoll_apply]
  have : ∀ t, (crBump n).normed volume t • K (x - t) = 0 := fun t => by
    by_cases ht : (crBump n).normed volume t = 0
    · rw [ht, zero_smul]
    · have hts : t ∈ ball (0 : R3) (1 / (n + 1)) := by
        rw [← crBump_rOut, ← (crBump n).support_normed_eq (μ := volume)]; exact ht
      rw [mem_ball_zero_iff] at hts
      rw [hK, smul_zero]
      intro hmem
      have h1 := norm_le_crBoxRad hmem
      have h2 : ‖x‖ ≤ ‖x - t‖ + ‖t‖ := by
        calc ‖x‖ = ‖(x - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ _ := norm_add_le _ _
      linarith
  simp [this]

theorem crMoll_eq_zero_of_lt {n : ℕ} {K : R3 → ℂ} (hK : ∀ y ∉ crClosedBox L, K y = 0) {x : R3}
    (hx : crBoxRad L + 1 < ‖x‖) : crMoll n K x = 0 := by
  apply crMoll_eq_zero hK
  have : 1 / ((n : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
  linarith

theorem hasCompactSupport_of_box {K : R3 → ℂ} (hK : ∀ y ∉ crClosedBox L, K y = 0) :
    HasCompactSupport K :=
  HasCompactSupport.intro (isCompact_crClosedBox L) hK

theorem locallyIntegrable_of_box {K : R3 → ℂ} (hKm : Measurable K) {B : ℝ}
    (hB : ∀ y, ‖K y‖ ≤ B) (hK : ∀ y ∉ crClosedBox L, K y = 0) :
    LocallyIntegrable K volume := by
  refine Integrable.locallyIntegrable ?_
  exact (Measure.integrableOn_of_bounded (M := B) (isCompact_crClosedBox L).measure_lt_top.ne
    hKm.aestronglyMeasurable (Eventually.of_forall hB)).integrable_of_forall_notMem_eq_zero hK

theorem contDiff_crMoll (n : ℕ) {K : R3 → ℂ} (hK : LocallyIntegrable K volume) :
    ContDiff ℝ ∞ (crMoll n K) :=
  (crBump n).hasCompactSupport_normed.contDiff_convolution_left _ (crBump n).contDiff_normed hK

theorem norm_crMoll_sub_le {n : ℕ} {K : R3 → ℂ} (hKm : Measurable K) {B : ℝ}
    (hB : ∀ y, ‖K y‖ ≤ B) (x : R3) : ‖crMoll n K x - K x‖ ≤ 2 * B := by
  rw [← dist_eq_norm]
  apply (crBump n).dist_normed_convolution_le hKm.aestronglyMeasurable
  intro y _
  rw [dist_eq_norm]
  calc ‖K y - K x‖ ≤ ‖K y‖ + ‖K x‖ := norm_sub_le _ _
    _ ≤ 2 * B := by linarith [hB x, hB y]

theorem tendsto_crMoll_of_continuousAt {K : R3 → ℂ} (hKm : Measurable K) {x : R3}
    (hx : ContinuousAt K x) : Tendsto (fun n => crMoll n K x) atTop (𝓝 (K x)) := by
  have hr : Tendsto (fun n : ℕ => (crBump n).rOut) atTop (𝓝 0) := by
    simp_rw [crBump_rOut]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact ContDiffBump.convolution_tendsto_right hr
    (Eventually.of_forall fun _ => hKm.aestronglyMeasurable) (hx.tendsto.comp tendsto_snd)
    tendsto_const_nhds

theorem tendsto_lintegral_crMoll {K : R3 → ℂ} (hKm : Measurable K) {B : ℝ}
    (hB : ∀ y, ‖K y‖ ≤ B) (hK : ∀ y ∉ crClosedBox L, K y = 0)
    (hcont : ∀ᵐ x ∂volume, ContinuousAt K x) :
    Tendsto (fun n => ∫⁻ x, ‖crMoll n K x - K x‖ₑ ^ 2) atTop (𝓝 0) := by
  have hloc := locallyIntegrable_of_box hKm hB hK
  let c : ℝ≥0∞ := ENNReal.ofReal (2 * B) ^ 2
  let bound : R3 → ℝ≥0∞ := (closedBall (0 : R3) (crBoxRad L + 1)).indicator fun _ => c
  have h0 : (∫⁻ _x : R3, (0 : ℝ≥0∞)) = 0 := lintegral_zero
  rw [← h0]
  refine tendsto_lintegral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · refine Eventually.of_forall fun n => ?_
    exact (((contDiff_crMoll n hloc).continuous.measurable.sub hKm).eNorm).pow_const 2
  · refine Eventually.of_forall fun n => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ closedBall (0 : R3) (crBoxRad L + 1)
    · change _ ≤ (closedBall (0 : R3) (crBoxRad L + 1)).indicator (fun _ => c) x
      rw [indicator_of_mem hx]
      change _ ≤ ENNReal.ofReal (2 * B) ^ 2
      gcongr
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (norm_crMoll_sub_le hKm hB x)
    · rw [mem_closedBall_zero_iff, not_le] at hx
      have hKx : K x = 0 := by
        apply hK; intro hmem; have := norm_le_crBoxRad hmem; linarith
      rw [crMoll_eq_zero_of_lt hK hx, hKx]; simp
  · rw [lintegral_indicator measurableSet_closedBall, setLIntegral_const]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) measure_closedBall_lt_top.ne
  · filter_upwards [hcont] with x hx
    have h1 : Tendsto (fun n => crMoll n K x - K x) atTop (𝓝 0) := by
      simpa using (tendsto_crMoll_of_continuousAt hKm hx).sub_const (K x)
    have h2 := ((continuous_eNorm.tendsto (0 : ℂ)).comp h1)
    have h3 := ((ENNReal.continuous_pow 2).tendsto _).comp h2
    simpa [Function.comp_def] using h3

end Moll

section Deriv

open ContinuousLinearMap
open scoped Convolution ENNReal

variable {L : ℝ} {F : R3 → ℂ}

/-- The zero-extended directional derivative `1_Q ∂_w F`. -/
noncomputable def crBoxDeriv (L : ℝ) (F : R3 → ℂ) (w : R3) : R3 → ℂ :=
  (crClosedBox L).indicator fun x => fderiv ℝ F x w

theorem eventuallyEq_of_notMem_frontier {K₁ : R3 → ℂ} {y : R3}
    (hy : y ∉ frontier (crClosedBox L)) :
    (y ∈ crClosedBox L ∧ (crClosedBox L).indicator K₁ =ᶠ[𝓝 y] K₁) ∨
      (y ∉ crClosedBox L ∧ (crClosedBox L).indicator K₁ =ᶠ[𝓝 y] fun _ => 0) := by
  by_cases hmem : y ∈ crClosedBox L
  · left
    have hint : y ∈ interior (crClosedBox L) := by
      rw [← self_sdiff_frontier]; exact ⟨hmem, hy⟩
    refine ⟨hmem, ?_⟩
    filter_upwards [interior_mem_nhds.2 (mem_interior_iff_mem_nhds.1 hint)] with z hz
    exact indicator_of_mem (interior_subset hz) _
  · right
    refine ⟨hmem, ?_⟩
    filter_upwards [(isClosed_crClosedBox L).isOpen_compl.mem_nhds hmem] with z hz
    exact indicator_of_notMem hz _

theorem continuousAt_crBoxDeriv (hF : ContDiff ℝ 1 F) (w : R3) {y : R3}
    (hy : y ∉ frontier (crClosedBox L)) : ContinuousAt (crBoxDeriv L F w) y := by
  rcases eventuallyEq_of_notMem_frontier (K₁ := fun x => fderiv ℝ F x w) hy with
    ⟨_, h⟩ | ⟨_, h⟩
  · exact ContinuousAt.congr
      (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).continuousAt) h.symm
  · exact ContinuousAt.congr continuousAt_const h.symm

theorem hasDerivAt_indicator_line (hF : ContDiff ℝ 1 F) (w : R3) {y : R3}
    (hy : y ∉ frontier (crClosedBox L)) :
    HasDerivAt (fun s : ℝ => (crClosedBox L).indicator F (y + s • w)) (crBoxDeriv L F w y) 0 := by
  have hline : HasDerivAt (fun s : ℝ => y + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add y
  have htend : Tendsto (fun s : ℝ => y + s • w) (𝓝 0) (𝓝 y) := by
    simpa using hline.continuousAt.tendsto
  rcases eventuallyEq_of_notMem_frontier (K₁ := F) hy with ⟨hmem, h⟩ | ⟨hmem, h⟩
  · have hd : HasDerivAt (fun s : ℝ => F (y + s • w)) (fderiv ℝ F y w) 0 := by
      have := ((hF.differentiable one_ne_zero) y).hasFDerivAt
      have hc := HasFDerivAt.comp_hasDerivAt (l := F) (0 : ℝ)
        (by rw [zero_smul, add_zero]; exact this) hline
      exact hc
    rw [crBoxDeriv, indicator_of_mem hmem]
    exact hd.congr_of_eventuallyEq (htend.eventually h)
  · rw [crBoxDeriv, indicator_of_notMem hmem]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq (htend.eventually h)

theorem measurable_crBoxDeriv (hF : ContDiff ℝ 1 F) (w : R3) :
    Measurable (crBoxDeriv L F w) :=
  (((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const).measurable).indicator
    (isClosed_crClosedBox L).measurableSet

theorem volume_frontier_crClosedBox : volume (frontier (crClosedBox L)) = 0 :=
  (convex_crClosedBox L).addHaar_frontier volume

theorem ae_notMem_frontier_sub (x : R3) : ∀ᵐ t ∂(volume : Measure R3),
    x - t ∉ frontier (crClosedBox L) := by
  have hmp := (volume : Measure R3).measurePreserving_sub_left x
  have h0 : volume ((fun t => x - t) ⁻¹' frontier (crClosedBox L)) = 0 := by
    rw [hmp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet]
    exact volume_frontier_crClosedBox
  rw [ae_iff]; simp only [not_not]; exact h0

theorem fderiv_crMoll_indicator (hF : ContDiff ℝ 1 F)
    (hbdry : ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0)
    (n : ℕ) (x w : R3) :
    fderiv ℝ (crMoll n ((crClosedBox L).indicator F)) x w = crMoll n (crBoxDeriv L F w) x := by
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_bound (L := L) hF
  have hlip := lipschitzWith_indicator hF hbdry hM hM0
  set G := (crClosedBox L).indicator F with hG
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, ‖G y‖ ≤ B := by
    obtain ⟨C, hC⟩ :=
      (isCompact_crClosedBox L).exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max C 0, fun y => ?_⟩
    by_cases hy : y ∈ crClosedBox L
    · rw [hG, indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
    · rw [hG, indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have hGm : Measurable G := hlip.continuous.measurable
  have hGloc : LocallyIntegrable G volume := locallyIntegrable_of_box hGm hB
    (fun y hy => indicator_of_notMem hy _)
  let ρ := (crBump n).normed volume
  have hρc : Continuous ρ := (crBump n).contDiff_normed.continuous (n := 0) |>.comp continuous_id
  have hρi : Integrable ρ volume := (crBump n).integrable_normed
  -- the parametric integral
  have key := hasDerivAt_integral_of_dominated_loc_of_lip (μ := volume) (x₀ := (0 : ℝ))
    (F := fun (s : ℝ) (t : R3) => ρ t • G (x + s • w - t))
    (F' := fun t => ρ t • crBoxDeriv L F w (x - t))
    (bound := fun t => ρ t * (M * ‖w‖)) Filter.univ_mem
    (Eventually.of_forall fun s =>
      (hρc.smul (hlip.continuous.comp (by fun_prop))).aestronglyMeasurable)
    (hρi.smul_bdd B (hlip.continuous.comp (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun t => hB _))
    (hρc.aestronglyMeasurable.smul
      ((measurable_crBoxDeriv hF w).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Eventually.of_forall fun t => by
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro s s'
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg ((crBump n).nonneg_normed t), Real.coe_nnabs,
        abs_of_nonneg (by have := (crBump n).nonneg_normed (μ := volume) t; positivity)]
      have h1 := hlip.dist_le_mul (x + s • w - t) (x + s' • w - t)
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hM0] at h1
      have h2 : x + s • w - t - (x + s' • w - t) = (s - s') • w := by
        rw [sub_smul]; abel
      rw [h2, norm_smul, Real.norm_eq_abs] at h1
      calc ρ t * ‖G (x + s • w - t) - G (x + s' • w - t)‖ ≤ ρ t * (M * (|s - s'| * ‖w‖)) := by
            gcongr; exact (crBump n).nonneg_normed t
        _ = ρ t * (M * ‖w‖) * ‖s - s'‖ := by rw [Real.norm_eq_abs]; ring)
    (hρi.mul_const _)
    (by
      filter_upwards [ae_notMem_frontier_sub (L := L) x] with t ht
      have h := (hasDerivAt_indicator_line hF w ht).const_smul (ρ t)
      refine h.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
      simp only [G, Pi.smul_apply]
      rw [add_sub_right_comm])
  have h1 : HasDerivAt (fun s : ℝ => crMoll n G (x + s • w)) (crMoll n (crBoxDeriv L F w) x) 0 :=
    key.2
  have hline : HasDerivAt (fun s : ℝ => x + s • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
  have h2 : HasDerivAt (fun s : ℝ => crMoll n G (x + s • w)) (fderiv ℝ (crMoll n G) x w) 0 := by
    have := (((contDiff_crMoll n hGloc).differentiable (by simp)) x).hasFDerivAt
    have hc := HasFDerivAt.comp_hasDerivAt (l := crMoll n G) (0 : ℝ)
      (by rw [zero_smul, add_zero]; exact this) hline
    exact hc
  exact h2.unique h1

end Deriv

section Bridge

/-- Bridge from the half-open face condition (AH76's `VanishesBoxBdryR` shape: faces at `±L/2`,
transverse coordinates in `Ioc (-L/2) (L/2)`) to the closed-face hypothesis of
`exists_schwartz_H1_approx_box`, by continuity. -/
theorem hbdry_of_face {L : ℝ} (hL : 0 < L) {F : R3 → ℂ} (hFc : Continuous F)
    (hface : ∀ x : R3, (∃ j, (x j = L / 2 ∨ x j = -L / 2) ∧
      ∀ k, k ≠ j → x k ∈ Set.Ioc (-L / 2) (L / 2)) → F x = 0) :
    ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0 := by
  intro x hx ⟨j, hj⟩
  let y : ℝ → R3 := fun c => c • x + ((1 - c) * x j) • EuclideanSpace.single j (1 : ℝ)
  have hy1 : y 1 = x := by simp [y]
  have hyj : ∀ c, y c j = x j := fun c => by simp [y]; ring
  have hyk : ∀ c k, k ≠ j → y c k = c * x k := fun c k hk => by simp [y, hk]
  have hzero : ∀ c ∈ Ioo (0 : ℝ) 1, F (y c) = 0 := fun c ⟨hc0, hc1⟩ => by
    apply hface
    refine ⟨j, ?_, fun k hk => ?_⟩
    · rw [hyj]
      rcases abs_eq (by linarith : (0 : ℝ) ≤ L / 2) |>.1 hj with h | h
      · exact Or.inl h
      · right; rw [h]; ring
    · rw [hyk c k hk]
      have hb := hx k
      rw [abs_le] at hb
      constructor <;> nlinarith [hb.1, hb.2]
  have hcont : Continuous fun c => F (y c) := hFc.comp (by fun_prop)
  have ht : Tendsto (fun c => F (y c)) (𝓝[<] 1) (𝓝 (F x)) := by
    rw [← hy1]; exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ht0 : Tendsto (fun c => F (y c)) (𝓝[<] 1) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT zero_lt_one)
      fun c hc => (hzero c hc).symm)
  exact tendsto_nhds_unique ht ht0

end Bridge

section Main

theorem interior_crClosedBox_subset {L : ℝ} : interior (crClosedBox L) ⊆ crBoxSet L := by
  intro x hx j
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior x hx
  have hmem : ∀ c : ℝ, |c| < r → x + c • EuclideanSpace.single j (1 : ℝ) ∈ crClosedBox L :=
    fun c hc => interior_subset (hball (by
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]; simpa using hc))
  have h1 := hmem (r / 2) (by rw [abs_of_pos (by positivity)]; linarith) j
  have h2 := hmem (-(r / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) j
  have hs : (EuclideanSpace.single j (1 : ℝ)) j = 1 := by simp
  simp only [PiLp.add_apply, PiLp.smul_apply, hs, smul_eq_mul, mul_one] at h1 h2
  rw [abs_le] at h1 h2
  constructor <;> linarith [h1.2, h2.1]

theorem mem_frontier_of_mem_of_notMem {L : ℝ} {x : R3} (h1 : x ∈ crClosedBox L)
    (h2 : x ∉ crBoxSet L) : x ∈ frontier (crClosedBox L) := by
  rw [frontier, (isClosed_crClosedBox L).closure_eq]
  exact ⟨h1, fun h => h2 (interior_crClosedBox_subset h)⟩

theorem ae_notMem_frontier {L : ℝ} :
    ∀ᵐ x ∂(volume : Measure R3), x ∉ frontier (crClosedBox L) := by
  have h0 : volume (frontier (crClosedBox L)) = 0 := volume_frontier_crClosedBox
  rw [ae_iff]; simpa using h0

open scoped ENNReal

theorem eLpNorm_two_le_of_lintegral {f : R3 → ℂ} (hf : AEStronglyMeasurable f volume) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∫⁻ x, ‖f x‖ₑ ^ 2 ≤ ENNReal.ofReal (δ ^ 2)) :
    eLpNorm f 2 volume ≤ ENNReal.ofReal δ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf]
  have h2 : ((2 : ℝ≥0∞).toReal) = ((2 : ℕ) : ℝ) := by norm_num
  simp only [h2, ENNReal.rpow_natCast]
  rw [ENNReal.ofReal_pow hδ] at h
  calc (∫⁻ x, ‖f x‖ₑ ^ 2) ^ (1 / ((2 : ℕ) : ℝ))
      ≤ (ENNReal.ofReal δ ^ 2) ^ (1 / ((2 : ℕ) : ℝ)) := ENNReal.rpow_le_rpow h (by positivity)
    _ = ENNReal.ofReal δ := by rw [one_div, ENNReal.pow_rpow_inv_natCast (by norm_num)]

/-- **R7 (mollifier density).** A `C¹` function vanishing on the faces of the cube
`Q_L = [-L/2, L/2]³`, extended by zero, is the `H¹` limit of Schwartz functions supported in any
ball `closedBall 0 R ⊋ Q_L`: for every `ε > 0` there is `u ∈ 𝓢(ℝ³)` vanishing off `closedBall 0 R`
with `‖1_Q F - u‖_{L²} ≤ ε` and `‖1_Q ∂_w F - ∂_w u‖_{L²} ≤ ε ‖w‖` for every direction `w`. -/
theorem exists_schwartz_H1_approx_box {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    (hLR : 3 * (L / 2) ^ 2 < R ^ 2) {F : R3 → ℂ} (hF : ContDiff ℝ 1 F)
    (hbdry : ∀ x : R3, (∀ j, |x j| ≤ L / 2) → (∃ j, |x j| = L / 2) → F x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ u : 𝓢(R3, ℂ), (∀ x : R3, R < ‖x‖ → u x = 0) ∧
      eLpNorm ((crBoxSet L).indicator F - ⇑u) 2 volume ≤ ENNReal.ofReal ε ∧
      ∀ w : R3, eLpNorm ((crBoxSet L).indicator (fun x => fderiv ℝ F x w) -
        fun x => fderiv ℝ u x w) 2 volume ≤ ENNReal.ofReal (ε * ‖w‖) := by
  have _ := hL
  obtain ⟨M, hM0, hM⟩ := exists_fderiv_bound (L := L) hF
  have hlip := lipschitzWith_indicator hF hbdry hM hM0
  set G := (crClosedBox L).indicator F with hG
  obtain ⟨B, hB⟩ : ∃ B, ∀ y, ‖G y‖ ≤ B := by
    obtain ⟨C, hC⟩ :=
      (isCompact_crClosedBox L).exists_bound_of_continuousOn hF.continuous.continuousOn
    refine ⟨max C 0, fun y => ?_⟩
    by_cases hy : y ∈ crClosedBox L
    · rw [hG, indicator_of_mem hy]; exact (hC y hy).trans (le_max_left _ _)
    · rw [hG, indicator_of_notMem hy, norm_zero]; exact le_max_right _ _
  have hGm : Measurable G := hlip.continuous.measurable
  have hG0 : ∀ y ∉ crClosedBox L, G y = 0 := fun y hy => indicator_of_notMem hy _
  have hGloc : LocallyIntegrable G volume := locallyIntegrable_of_box hGm hB hG0
  let e : Fin 3 → R3 := fun j => EuclideanSpace.single j 1
  have hH0 : ∀ j, ∀ y ∉ crClosedBox L, crBoxDeriv L F (e j) y = 0 :=
    fun j y hy => indicator_of_notMem hy _
  have hHB : ∀ j, ∀ y, ‖crBoxDeriv L F (e j) y‖ ≤ M * ‖e j‖ := fun j y => by
    by_cases hy : y ∈ crClosedBox L
    · rw [crBoxDeriv, indicator_of_mem hy]
      exact ((fderiv ℝ F y).le_opNorm _).trans (by gcongr; exact hM y hy)
    · rw [crBoxDeriv, indicator_of_notMem hy, norm_zero]; positivity
  set ε' := ε / 3 with hε'
  have hε'0 : 0 < ε' := by positivity
  have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε' ^ 2) := ENNReal.ofReal_pos.2 (by positivity)
  have hconvG := tendsto_lintegral_crMoll hGm hB hG0
    (Eventually.of_forall fun x => hlip.continuous.continuousAt)
  have hconvH : ∀ j, Tendsto (fun n => ∫⁻ x, ‖crMoll n (crBoxDeriv L F (e j)) x -
      crBoxDeriv L F (e j) x‖ₑ ^ 2) atTop (𝓝 0) := fun j =>
    tendsto_lintegral_crMoll (measurable_crBoxDeriv hF (e j)) (hHB j) (hH0 j)
      (by
        filter_upwards [ae_notMem_frontier] with x hx
        exact continuousAt_crBoxDeriv hF (e j) hx)
  have hrad := crBoxRad_lt hR hLR
  have hsmall : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < R - crBoxRad L :=
    (tendsto_order.1 tendsto_one_div_add_atTop_nhds_zero_nat).2 _ (by linarith)
  obtain ⟨n, hnG, hnH, hn⟩ := ((tendsto_order.1 hconvG).2 _ hpos |>.and
    ((eventually_all.2 fun j => (tendsto_order.1 (hconvH j)).2 _ hpos).and hsmall)).exists
  -- the Schwartz approximant
  have hcs : HasCompactSupport (crMoll n G) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) (crBoxRad L + 1 / (n + 1)))
      fun x hx => crMoll_eq_zero hG0 (by rw [mem_closedBall_zero_iff, not_le] at hx; exact hx)
  let u : 𝓢(R3, ℂ) := hcs.toSchwartzMap (contDiff_crMoll n hGloc)
  have hu : ⇑u = crMoll n G := rfl
  have hfd : ∀ x w, fderiv ℝ (⇑u) x w = crMoll n (crBoxDeriv L F w) x := fun x w => by
    rw [hu]; exact fderiv_crMoll_indicator hF hbdry n x w
  refine ⟨u, fun x hx => ?_, ?_, fun w => ?_⟩
  · rw [hu]; exact crMoll_eq_zero hG0 (by linarith)
  · rw [← indicator_crClosedBox_eq hbdry, ← hG, hu]
    refine (eLpNorm_two_le_of_lintegral
      (hGm.sub (contDiff_crMoll n hGloc).continuous.measurable).aestronglyMeasurable hε'0.le
      ?_).trans (ENNReal.ofReal_le_ofReal (by linarith))
    simp_rw [Pi.sub_apply, eNorm_sub_rev (G _)]
    exact hnG.le
  · -- decompose `w` along the standard basis
    have hw : w = ∑ j, w j • e j := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr w
      simpa [e, EuclideanSpace.basisFun_apply] using this.symm
    let D : Fin 3 → R3 → ℂ := fun j x =>
      crBoxDeriv L F (e j) x - crMoll n (crBoxDeriv L F (e j)) x
    have hlinF : ∀ x, fderiv ℝ F x w = ∑ j, w j • fderiv ℝ F x (e j) := fun x => by
      conv_lhs => rw [hw]
      rw [map_sum]; simp_rw [map_smul]
    have hlinu : ∀ x, fderiv ℝ (⇑u) x w = ∑ j, w j • fderiv ℝ (⇑u) x (e j) := fun x => by
      conv_lhs => rw [hw]
      rw [map_sum]; simp_rw [map_smul]
    have hD : ((crBoxSet L).indicator (fun x => fderiv ℝ F x w) - fun x => fderiv ℝ u x w)
        =ᵐ[volume]
        ∑ j, (w j : ℝ) • D j := by
      filter_upwards [ae_notMem_frontier] with x hx
      have hind : (crBoxSet L).indicator (fun x => fderiv ℝ F x w) x =
          ∑ j, w j • crBoxDeriv L F (e j) x := by
        by_cases h1 : x ∈ crBoxSet L
        · rw [indicator_of_mem h1, hlinF]
          simp_rw [crBoxDeriv, indicator_of_mem (crBoxSet_subset h1)]
        · have h2 : x ∉ crClosedBox L := fun h2 => hx (mem_frontier_of_mem_of_notMem h2 h1)
          rw [indicator_of_notMem h1]
          simp_rw [crBoxDeriv, indicator_of_notMem h2, smul_zero, Finset.sum_const_zero]
      simp only [Pi.sub_apply, hind, hlinu, hfd, Finset.sum_apply, Pi.smul_apply, D, smul_sub,
        Finset.sum_sub_distrib]
    have hDm : ∀ j, AEStronglyMeasurable (D j) volume := fun j =>
      ((measurable_crBoxDeriv hF (e j)).sub
        (contDiff_crMoll n (locallyIntegrable_of_box (measurable_crBoxDeriv hF (e j)) (hHB j)
          (hH0 j))).continuous.measurable).aestronglyMeasurable
    have hDj : ∀ j, eLpNorm (D j) 2 volume ≤ ENNReal.ofReal ε' := fun j => by
      refine eLpNorm_two_le_of_lintegral (hDm j) hε'0.le ?_
      simp_rw [D, eNorm_sub_rev (crBoxDeriv L F (e j) _)]
      exact (hnH j).le
    rw [eLpNorm_congr_ae hD]
    calc eLpNorm (∑ j, (w j : ℝ) • D j) 2 volume
        ≤ ∑ j, eLpNorm ((w j : ℝ) • D j) 2 volume := eLpNorm_sum_le (by norm_num)
      _ = ∑ j, ‖w j‖ₑ * eLpNorm (D j) 2 volume := by simp_rw [eLpNorm_const_smul]
      _ ≤ ∑ _j : Fin 3, ENNReal.ofReal (‖w‖ * ε') := by
          gcongr with j
          rw [ENNReal.ofReal_mul (norm_nonneg _), ← ofReal_norm]
          gcongr
          · exact PiLp.norm_apply_le w j
          · exact hDj j
      _ = ENNReal.ofReal (ε * ‖w‖) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
          congr 1
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [hε']; push_cast; ring

end Main

end MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
