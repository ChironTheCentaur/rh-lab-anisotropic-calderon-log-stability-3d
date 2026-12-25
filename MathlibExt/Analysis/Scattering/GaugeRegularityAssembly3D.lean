/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeRegularity3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
public import MathlibExt.Analysis.Scattering.IsotropicCoordinates3D

/-!
# Gauge regularity: the named input `GaugeRegularity`

This file proves the named input `NearConstantGaugeError3D.GaugeRegularity L hL` (rung A2-reg,
paper §2d): near the cube `Q_L`, on `Q_{L+3/4}`, the Dirichlet corrector `v_j = Y_j - x_j`
agrees almost everywhere (value and gradient) with a `C⁶` function whose derivatives up to
order `6` are `O(δ)`.

The proof feeds `GaugeRegularity3D.exists_small_near_cube` (with `L₁ = L + 7/8`, `L' = L + 1`)
two facts about `v_j`:

* `flux_dirCorr`: the weak equation of `v_j` in the flux form used there, from the
  harmonicity of `Y_j` tested against `C^∞` functions supported in the open cube;
* `eta_le`: `∑ₖ ∫ |v_j^{(k)}| ≤ C δ`, from the energy estimate
  `IsotropicDataBound3D.lift_sub_grad_le`, `‖P ∇x_j‖ ≤ 3 δ |Q|^{1/2} √3` and Poincaré.

## Main results

* `gaugeRegularity`: `GaugeRegularity L hL` for every `L > 0`, with no hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.GaugeRegularityAssembly3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3 isCompact_closedBox3
open MathlibExt.Analysis.Scattering.InteriorGradientL4DtN3D (openBox3 vanishesBoxBdryR_of_tsupport
  memLp_coord)
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D hiding exists_real_solution
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D (gradVec_coord mem_boxSetND_iff)
open MathlibExt.Analysis.Scattering.IsotropicDataBound3D
open MathlibExt.Analysis.Scattering.IsotropicCoordinates3D (mulGrad_emb_le)
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.GaugeRegularity3D (openCube exists_small_near_cube
  gradVec_eq_zero_of_notMem)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-! ### Cubes -/

theorem openCube_subset_box {s : ℝ} : openCube s ⊆ boxSetND b3 s := fun x hx => by
  rw [mem_boxSetND_iff]
  intro j
  have := abs_lt.1 (hx j)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem openCube_eq_openBox3 (s : ℝ) : openCube s = openBox3 s := by
  ext x
  simp only [openCube, openBox3, mem_ofPred_eq, mem_Ioo, abs_lt]
  exact forall_congr' fun j => by constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem box_subset_openCube {s t : ℝ} (h : s < t) : boxSetND b3 s ⊆ openCube t := fun x hx j => by
  have := mem_boxSetND_iff.1 hx j
  exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [this.1], this.2⟩) (by linarith)

/-! ### Facts about `1 + P` -/

theorem continuous_P {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hPc : ∀ i j, Continuous fun x => (1 + P x) i j) (i j : Fin 3) :
    Continuous fun x => P x i j := by
  have h : (fun x => P x i j) =
      fun x => (1 + P x) i j - (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    funext x; simp
  rw [h]; exact (hPc i j).sub continuous_const

theorem isSymm_P {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} {c C : ℝ}
    (hE : IsAnisoElliptic c C fun x => 1 + P x) (x : R3) : (P x).IsSymm := by
  refine Matrix.IsSymm.ext fun i j => ?_
  have h := (hE x).1.apply i j
  simp only [Matrix.add_apply] at h
  by_cases hij : i = j
  · subst hij; rfl
  · simpa [Matrix.one_apply_ne hij, Matrix.one_apply_ne (Ne.symm hij)] using h

theorem isAnisoElliptic_one : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  fun _ => ⟨Matrix.isSymm_one, fun v => by
    have h0 : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have h1 : dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) = ∑ i, v i ^ 2 := by
      simp [Matrix.one_mulVec, dotProduct, sq]
    rw [h1]; constructor <;> linarith⟩

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-! ### The flux form of the equation of `v_j` -/

/-- **The weak equation of `v_j`.** For `C^∞` tests supported in the open cube `Q_{L+1}`,
`∫ (1 + P)(e_j + ∇v_j) · ∇φ = 0`. -/
theorem flux_dirCorr (j : Fin 3) (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ openCube (L + 1)) :
    ∑ i, ∫ x, fluxR P (fun y => y j) (dirCorr hL hPc hE j) i x * gradVec φ x i = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφ2 : ContDiff ℝ 2 φ := by exact_mod_cast contDiff_infty.mp hφ 2
  have hG1 : ContDiff ℝ 1 (fun y : R3 => y j) := contDiff_coordFn j
  have hd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ1
  have hdc : ∀ i, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hφc.fderiv_apply (𝕜 := ℝ) _
  have iT := fun i => integrable_fluxR_mul hPc hG1 (dirCorr hL hPc hE j) i (hd i) (hdc i)
  set u := dirCoord hL hPc hE j
  set g := embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)
  have hsub : ∀ᵐ x ∂μBox3 (L + 1), ∀ k, ((dirCorr hL hPc hE j).1 x : EuclideanSpace ℝ (Fin 4)) k =
      (u.1 x : EuclideanSpace ℝ (Fin 4)) k - jet4 (coordFn j) x k := by
    filter_upwards [Lp.coeFn_sub u.1 g.1,
      (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 hG1)).coeFn_toLp] with x h1 h2 k
    have h1' : (dirCorr hL hPc hE j).1 x = u.1 x - g.1 x := h1
    have h2' : g.1 x = jet4 (coordFn j) x := h2
    rw [h1', h2']; rfl
  have hφj : ∀ᵐ x ∂μBox3 (L + 1), (embH1 (L + 1) (pos_succ hL) φ hφ1).1 x = jet4 φ x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 hφ1)).coeFn_toLp
  have hQ := measurableSet_boxSetND b3 (L + 1)
  have hmem : embH1 (L + 1) (pos_succ hL) φ hφ1 ∈ H10Box3 (L + 1) (pos_succ hL) :=
    embH1_mem_H10Box3 (pos_succ hL) hφ2
      (vanishesBoxBdryR_of_tsupport ((openCube_eq_openBox3 (L + 1)) ▸ hφs))
  rw [← integral_finsetSum _ fun i _ => iT i,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 (L + 1)) fun x hx => by
      have hx' : x ∉ tsupport φ := fun h => hx (openCube_subset_box (hφs h))
      simp [gradVec_eq_zero_of_notMem hx'],
    ← dirCoord_harmonic hL hPc hE j _ hmem]
  refine integral_congr_ae ?_
  filter_upwards [hsub, hφj, ae_restrict_mem hQ] with x h1 h2 hx
  have hS := (hE x).1
  have hs' : ∀ i k, (1 + P x) i k = (1 + P x) k i := fun i k => hS.apply k i
  simp only [fluxR, ext0, indicator_of_mem hx, h1, h2, dotProduct, Matrix.mulVec]
  have hj : ∀ (f : R3 → ℝ) (k : Fin 3), (jet4 f x) k.succ = gradVec f x k := fun f k => by
    simp [jet4]
  have hcj : (fun y : R3 => y j) = coordFn j := rfl
  simp only [hj, hcj, add_sub_cancel, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  rw [hs' k i]; ring

/-! ### The size of `v_j` -/

/-- `x_j` is a weak solution for the identity matrix. -/
theorem coord_harmonic (j : Fin 3) :
    ∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1)
      (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)) e = 0 := fun e he => by
  rw [h1AnisoBilin_embH1_eq_neg_div (A := fun _ => 1) (pos_succ hL) (by norm_num : (0 : ℝ) < 1 / 2)
    (fun _ _ => contDiff_const) isAnisoElliptic_one (contDiff_coordFn j) he]
  have h : ∀ x, divAnisoOpR (fun _ => 1) (coordFn j) x = 0 := fun x => by
    simp [divAnisoOpR, show coordFn j = (fun y : R3 => y j) from rfl, gradVec_coord]
  simp [h]

/-- **Energy estimate.** `‖∇v_j‖ ≤ 6 δ (3 |Q_{L+1}|)^{1/2}` if the entries of `P` are at most
`δ`. -/
theorem gradNorm_dirCorr_le {δ : ℝ} (hδ : 0 ≤ δ) (hP : ∀ x i j, |P x i j| ≤ δ) (j : Fin 3) :
    √(h1GradNormSq (L + 1) (dirCorr hL hPc hE j)) ≤
      6 * δ * √(3 * (μBox3 (L + 1)).real univ) := by
  have h := lift_sub_grad_le (C := 2) (A₀ := fun _ => 1) (H := P) (pos_succ hL)
    (by norm_num : (0 : ℝ) < 1 / 2) (fun _ _ => continuous_const) hPc isAnisoElliptic_one hE
    (continuous_P hPc) (isSymm_P hE) (coord_harmonic hL j)
  have h2 := mulGrad_emb_le (ℓ := L + 1) (pos_succ hL) hδ zero_le_one hP
    (contDiff_coordFn j (n := 1)) fun x _ k => by
      rw [show coordFn j = fun y : R3 => y j from rfl, gradVec_coord]
      split_ifs <;> norm_num
  have h3 : (1 / 2 : ℝ) * √(h1GradNormSq (L + 1) (dirCorr hL hPc hE j)) ≤
      3 * δ * 1 * √(3 * (μBox3 (L + 1)).real univ) := h.trans h2
  linarith

/-- `∫ |f| ≤ |Q|^{1/2} (∫ f²)^{1/2}` on the cube. -/
theorem integral_abs_le {ℓ : ℝ} {f : R3 → ℝ} (hf : MemLp f 2 (μBox3 ℓ)) :
    ∫ x, |f x| ∂(μBox3 ℓ) ≤ √(∫ x, f x ^ 2 ∂(μBox3 ℓ)) * √((μBox3 ℓ).real univ) := by
  have ha : ∀ i : Fin 3, MemLp (fun x => if i = 0 then |f x| else 0) 2 (μBox3 ℓ) := fun i => by
    by_cases hi : i = 0
    · simp only [hi, ite_true]
      exact hf.abs
    · simp only [hi, ite_false]; exact memLp_const 0
  have hb : ∀ i : Fin 3, MemLp (fun _ : R3 => if i = 0 then (1 : ℝ) else 0) 2 (μBox3 ℓ) :=
    fun i => memLp_const _
  have h := abs_integral_sum_le ha hb
  simp only [Fin.sum_univ_three, Fin.isValue, ite_true, show ((1 : Fin 3) = 0) = False by decide,
    show ((2 : Fin 3) = 0) = False by decide, ite_false, mul_one, mul_zero, add_zero, sq_abs,
    one_pow, integral_const, smul_eq_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  exact (le_abs_self _).trans h

/-- `∑ₖ ∫ |U_k| ≤ 4 |Q|^{1/2} ‖U‖`. -/
theorem sum_integral_abs_ext0_le {ℓ : ℝ} (U : H1Box3 ℓ) :
    ∑ k, ∫ x, |ext0 U k x| ≤ 4 * (‖U‖ * √((μBox3 ℓ).real univ)) := by
  have hk : ∀ k, ∫ x, |ext0 U k x| ≤ ‖U‖ * √((μBox3 ℓ).real univ) := fun k => by
    have e : ∫ x, |ext0 U k x| = ∫ x, |(U.1 x : EuclideanSpace ℝ (Fin 4)) k| ∂(μBox3 ℓ) := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 ℓ) fun x hx => by
        simp [ext0_of_notMem _ _ hx]]
      refine setIntegral_congr_fun (measurableSet_boxSetND b3 ℓ) fun x hx => ?_
      simp [ext0, indicator_of_mem hx]
    rw [e]
    refine (integral_abs_le (memLp_coord U k)).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    have hn := norm_sq_ambient (ℓ := ℓ) U.1
    have hi : ∀ k, 0 ≤ ∫ x, (U.1 x : EuclideanSpace ℝ (Fin 4)) k ^ 2 ∂(μBox3 ℓ) := fun k =>
      integral_nonneg fun x => sq_nonneg _
    have h1 : ∫ x, (U.1 x : EuclideanSpace ℝ (Fin 4)) k ^ 2 ∂(μBox3 ℓ) ≤ ‖U‖ ^ 2 := by
      rw [show ‖U‖ = ‖U.1‖ from rfl, hn]
      exact Finset.single_le_sum (fun k _ => hi k) (Finset.mem_univ k)
    calc √(∫ x, (U.1 x : EuclideanSpace ℝ (Fin 4)) k ^ 2 ∂(μBox3 ℓ)) ≤ √(‖U‖ ^ 2) :=
          Real.sqrt_le_sqrt h1
      _ = ‖U‖ := Real.sqrt_sq (norm_nonneg _)
  calc ∑ k, ∫ x, |ext0 U k x| ≤ ∑ _k : Fin 4, ‖U‖ * √((μBox3 ℓ).real univ) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by simp

/-- **The size of `v_j`.** `∑ₖ ∫ |v_j^{(k)}| ≤ C_η δ`. -/
theorem eta_le {δ : ℝ} (hδ : 0 ≤ δ) (hP : ∀ x i j, |P x i j| ≤ δ) (j : Fin 3) :
    ∑ k, ∫ x, |ext0 (dirCorr hL hPc hE j) k x| ≤
      (4 * √((L + 1) ^ 2 / 12 + 1) * 6 * √(3 * (μBox3 (L + 1)).real univ) *
        √((μBox3 (L + 1)).real univ)) * δ := by
  set U := dirCorr hL hPc hE j
  set G := h1GradNormSq (L + 1) U
  have hG : 0 ≤ G := by simp only [G, h1GradNormSq]; positivity
  have hP' := h10_poincare_ineq (pos_succ hL) (dirCorr_mem hL hPc hE j)
  have hn : ‖U‖ ≤ √((L + 1) ^ 2 / 12 + 1) * √G := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq (norm_nonneg U)]
    refine Real.sqrt_le_sqrt ?_
    rw [h1_norm_sq_eq]
    nlinarith
  have hg := gradNorm_dirCorr_le hL hPc hE hδ hP j
  have hq0 : 0 ≤ √((μBox3 (L + 1)).real univ) := Real.sqrt_nonneg _
  have hc0 : 0 ≤ √((L + 1) ^ 2 / 12 + 1) := Real.sqrt_nonneg _
  refine (sum_integral_abs_ext0_le U).trans ?_
  have h1 : ‖U‖ ≤ √((L + 1) ^ 2 / 12 + 1) * (6 * δ * √(3 * (μBox3 (L + 1)).real univ)) :=
    hn.trans (mul_le_mul_of_nonneg_left hg hc0)
  have h2 := mul_le_mul_of_nonneg_right h1 hq0
  nlinarith

/-! ### The named input -/

/-- **Rung A2-reg (paper §2d), the named input `GaugeRegularity`, proved.** -/
theorem gaugeRegularity (L : ℝ) (hL : 0 < L) : GaugeRegularity L hL := by
  obtain ⟨C, δ₀, hC, hδ₀, hmain⟩ := exists_small_near_cube (L₁ := L + 7 / 8) (L' := L + 1) hL
    (by linarith) (by linarith) (pos_succ hL)
  set Cη : ℝ := 4 * √((L + 1) ^ 2 / 12 + 1) * 6 * √(3 * (μBox3 (L + 1)).real univ) *
    √((μBox3 (L + 1)).real univ)
  have hCη : 0 ≤ Cη := by positivity
  refine ⟨δ₀, hδ₀, C * (1 + Cη), by positivity, fun δ P hPc hE hδ hPs hP0 j => ?_⟩
  have hδ0 : 0 ≤ δ := hPs.nonneg
  have hPabs : ∀ x i j, |P x i j| ≤ δ := fun x i j => (hPs i j).abs_le x
  obtain ⟨v, hv, h0, hg⟩ := hmain δ P hPs hδ hP0 j (dirCorr hL hPc hE j)
    (dirCorr_mem hL hPc hE j) fun φ hφ hφc hφs => flux_dirCorr hL hPc hE j φ hφ hφc hφs
  have hη := eta_le hL hPc hE hδ0 hPabs j
  refine ⟨v, hv.mono ?_, ?_⟩
  · have : C * (δ + ∑ k, ∫ x, |ext0 (dirCorr hL hPc hE j) k x|) ≤ C * (δ + Cη * δ) :=
      mul_le_mul_of_nonneg_left (by linarith) hC.le
    linarith
  · rw [ae_restrict_iff' (measurableSet_boxSetND b3 (L + 3 / 4))]
    filter_upwards [h0, ae_all_iff.2 hg] with x hx0 hxi hxB
    have hxc : x ∈ openCube (L + 7 / 8) := box_subset_openCube (by linarith) hxB
    have hxQ : x ∈ boxSetND b3 (L + 1) :=
      openCube_subset_box (box_subset_openCube (s := L + 3 / 4) (by linarith) hxB)
    have he : ∀ k, ext0 (dirCorr hL hPc hE j) k x =
        ((dirCorr hL hPc hE j).1 x : EuclideanSpace ℝ (Fin 4)) k := fun k => by
      simp [ext0, indicator_of_mem hxQ]
    ext k
    refine Fin.cases ?_ (fun i => ?_) k
    · simp [jet4, hx0 hxc, he]
    · simp [jet4, hxi i hxc, he]

end MathlibExt.Analysis.Scattering.GaugeRegularityAssembly3D
