/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D

/-!
# `C²` functions are dense in `H¹(Q_L)` on the cube (`BoxC2Dense`, AH93)

`HabermanW13DtNLink3D` (AH93 piece 3) proves the box Alessandrini zero for all weakly harmonic
pairs from equal weak DtN data and ONE named hypothesis, `BoxC2Dense L hL`: the `C²` functions
are dense in the weak Sobolev space `H1Box3 L` (no trace condition). This file proves it, with no
hypothesis, and restates the three AH93 consumers without it.

## Route (no reflection, no mollifier)

`H1Box3 L` is a closed subspace of `L²(Q_L; ℝ⁴)`, hence complete, so density of the subspace
`c2Sub` of `C²` functions is equivalent to `c2Subᗮ = ⊥` (`Submodule.topologicalClosure_eq_top_iff`).
Let `V = (V₀, V₁, V₂, V₃) ⊥ c2Sub`.

1. *Extended weak identity* (`weak_identity_ext`). The defining identity
   `∫_Q V₀ ∂ⱼφ + Vⱼ φ = 0` of `H1Box3` holds for `C²` tests vanishing on ALL faces; multiplying by
   smooth cutoffs in the coordinates other than `j` (`cutX`, built from `ContDiffBump`) and using
   dominated convergence (the faces are null, `volume_coord_eq`) extends it to bounded tests with
   bounded `∂ⱼφ` that vanish only on the two faces `xⱼ = ±L/2`.
2. *Neumann cosines* (`cosK L k`, `k ∈ ℤ³`): `∂ⱼ cosK = -ωⱼ sinKⱼ`, `∂ⱼ sinKⱼ = ωⱼ cosK`, and
   `sinKⱼ` vanishes on `xⱼ = ±L/2`. Orthogonality to `embH1 cosK` plus step 1 with `φ = sinKⱼ`
   gives `(1 + ∑ ωⱼ²) ∫_Q V₀ cosK = 0` (`integral_cmp_cosK_eq_zero`).
3. *Stone–Weierstrass* (`cosAlg_dense`): the span of the cosine products is a subalgebra of
   `C(closedBox3 L, ℝ)` (product-to-sum, `cK_mul`) that separates points (`cos` is injective on
   `[0, π]`), so `∫_Q V₀ g = 0` for every continuous `g` (`integral_mul_continuous_eq_zero`), and
   `V₀ = 0` a.e. (`ae_eq_zero_of_integral_contDiff_smul_eq_zero`).
4. With `V₀ = 0`, the weak identity on smooth tests supported in the open cube gives `Vⱼ = 0`
   a.e. (`ae_grad_zero`, `IsOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero`). So `V = 0`.

## Main results

* `boxC2Dense : BoxC2Dense L hL` for every `L > 0`.
* `habermanBoxAlessandriniZero_of_equalDtN_uncond`, `habermanBoxAlessandriniZero_integral_uncond`,
  `weak_alessandrini_zero_of_harmonic_uncond`: the AH93 piece-3 statements with the density
  premise discharged.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.BoxC2Dense3D

open MeasureTheory Filter Topology Real
open scoped RealInnerProductSpace
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-! ## Section 1: components and the two pointwise inner products -/

/-- Pointwise inner product of a jet vector with `jet4 g x`. -/
theorem inner_jet4_right (w : EuclideanSpace ℝ (Fin 4)) (g : R3 → ℝ) (x : R3) :
    ⟪w, jet4 g x⟫ = w 0 * g x + ∑ j : Fin 3, w j.succ * gradVec g x j := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, Fin.sum_univ_three, jet4,
    WithLp.ofLp_toLp]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [h1, h2, h3, Fin.cases_zero, Fin.cases_succ]
  ring

theorem inner_ibpTestVec_right (w : EuclideanSpace ℝ (Fin 4)) (φ : R3 → ℝ) (j : Fin 3) (x : R3) :
    ⟪w, ibpTestVec φ j x⟫ = w 0 * gradVec φ x j + w j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_four, ibpTestVec, WithLp.ofLp_toLp]
  fin_cases j <;> simp <;> ring

/-- Value component of an ambient jet. -/
noncomputable def cmp (L : ℝ) (V : H1Ambient L) (k : Fin 4) (x : R3) : ℝ := (V x) k

theorem integrable_cmp (L : ℝ) (V : H1Ambient L) (k : Fin 4) :
    Integrable (cmp L V k) (μBox3 L) := by
  have hV : Integrable (fun x => V x) (μBox3 L) :=
    (Lp.memLp V).integrable (by norm_num)
  exact (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).integrable_comp hV

theorem inner_embH1_eq {L : ℝ} (hL : 0 < L) (V : H1Box3 L) (g : R3 → ℝ) (hg : ContDiff ℝ 1 g) :
    ⟪(V : H1Ambient L), (embH1 L hL g hg : H1Ambient L)⟫ =
      ∫ x, (cmp L V 0 x * g x + ∑ j : Fin 3, cmp L V j.succ x * gradVec g x j) ∂(μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).coeFn_toLp] with x hx
  change ⟪(V : H1Ambient L) x, ((memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).toLp
    (jet4 g)) x⟫ = _
  rw [hx, inner_jet4_right]; rfl

theorem inner_ibpTestLp_eq (L : ℝ) (V : H1Ambient L) (φ : R3 → ℝ) (hφ : ContDiff ℝ 1 φ)
    (j : Fin 3) :
    ⟪V, ibpTestLp L φ hφ j⟫ =
      ∫ x, (cmp L V 0 x * gradVec φ x j + cmp L V j.succ x * φ x) ∂(μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).coeFn_toLp]
    with x hx
  change ⟪V x, ((memLp_two_μBox3_of_continuous L (continuous_ibpTestVec hφ j)).toLp
    (ibpTestVec φ j)) x⟫ = _
  rw [hx, inner_ibpTestVec_right]; rfl

/-- The weak-gradient identity of `V ∈ H¹(Q_L)`, componentwise. -/
theorem weak_identity {L : ℝ} (V : H1Box3 L) (φ : R3 → ℝ) (hφ : ContDiff ℝ 2 φ)
    (hb : VanishesBoxBdryR L φ) (j : Fin 3) :
    ∫ x, (cmp L V 0 x * gradVec φ x j + cmp L V j.succ x * φ x) ∂(μBox3 L) = 0 := by
  rw [← inner_ibpTestLp_eq L V φ (hφ.of_le (by norm_num)) j]
  exact V.2 φ hφ hb j

/-! ## Section 2: coordinates, faces are null -/

theorem inner_b3 (i : Fin 3) (x : R3) : ⟪b3 i, x⟫ = x i := by
  simp [b3, EuclideanSpace.inner_single_left]

theorem gradVec_eq_fderiv_b3 (f : R3 → ℝ) (x : R3) (j : Fin 3) :
    gradVec f x j = fderiv ℝ f x (b3 j) := by
  simp [gradVec, b3]

/-- Coordinate hyperplanes are Lebesgue-null. -/
theorem volume_coord_eq (i : Fin 3) (c : ℝ) : volume {x : R3 | x i = c} = 0 := by
  let s : AffineSubspace ℝ R3 :=
    AffineSubspace.mk' (c • b3 i)
      (LinearMap.ker (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).toLinearMap)
  have hs : (s : Set R3) = {x : R3 | x i = c} := by
    ext x
    simp [s, AffineSubspace.mem_mk', b3, sub_eq_zero]
  have hne : s ≠ ⊤ := by
    intro htop
    have hmem : ((c + 1) • b3 i : R3) ∈ (s : Set R3) := by rw [htop]; trivial
    rw [hs] at hmem
    simp [b3] at hmem
  rw [← hs]
  exact Measure.addHaar_affineSubspace volume s hne

/-- Open cube. -/
def openCube (L : ℝ) : Set R3 := {x : R3 | ∀ i : Fin 3, x i ∈ Set.Ioo (-L / 2) (L / 2)}

theorem isOpen_openCube (L : ℝ) : IsOpen (openCube L) := by
  have : openCube L = ⋂ i : Fin 3, (fun x : R3 => x i) ⁻¹' Set.Ioo (-L / 2) (L / 2) := by
    ext x; simp [openCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_Ioo.preimage ((EuclideanSpace.proj i : R3 →L[ℝ] ℝ).continuous)

theorem mem_boxSetND_iff (L : ℝ) (x : R3) :
    x ∈ boxSetND b3 L ↔ ∀ i : Fin 3, x i ∈ Set.Ioc (-L / 2) (L / 2) := by
  simp only [boxSetND, Set.mem_ofPred_eq, inner_b3]

theorem openCube_subset (L : ℝ) : openCube L ⊆ boxSetND b3 L := by
  intro x hx
  rw [mem_boxSetND_iff]
  exact fun i => Set.Ioo_subset_Ioc_self (hx i)

/-- Almost every point of the box lies in the open cube. -/
theorem ae_mem_openCube (L : ℝ) : ∀ᵐ x ∂(μBox3 L), x ∈ openCube L := by
  have h0 : ∀ᵐ x ∂(volume : Measure R3), ∀ i : Fin 3, x i ≠ L / 2 := by
    rw [ae_all_iff]
    intro i
    rw [ae_iff]
    simpa using volume_coord_eq i (L / 2)
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  filter_upwards [h0] with x hx hxQ
  rw [mem_boxSetND_iff] at hxQ
  exact fun i => ⟨(hxQ i).1, lt_of_le_of_ne (hxQ i).2 (hx i)⟩

theorem mem_closedBox3_coord {L : ℝ} {x : R3} (hx : x ∈ closedBox3 L) (i : Fin 3) :
    x i ∈ Set.Icc (-L / 2) (L / 2) := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [← inner_b3, boxCoordEquiv_inner]
  exact hy i (Set.mem_univ i)

/-! ## Section 3: the weak identity for tests vanishing only on the two `j`-faces -/

/-- A directional derivative vanishes along a direction in which `f` is constant. -/
theorem fderiv_apply_eq_zero_of_const {f : R3 → ℝ} {x v : R3} (hf : DifferentiableAt ℝ f x)
    (hc : ∀ t : ℝ, f (x + t • v) = f x) : fderiv ℝ f x v = 0 := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hf' : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := by
    simpa using hf.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => f (x + t • v)) (fderiv ℝ f x v) 0 :=
    hf'.comp_hasDerivAt (0 : ℝ) hline
  have h2 : HasDerivAt (fun t : ℝ => f (x + t • v)) 0 0 := by
    simp only [hc]; exact hasDerivAt_const _ _
  exact h1.unique h2

theorem cut_rIn_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < L / 2 - L / (n + 4) := by
  have : L / (n + 4) < L / 2 :=
    div_lt_div_of_pos_left hL (by norm_num) (by linarith [n.cast_nonneg (α := ℝ)])
  linarith

theorem cut_rIn_lt {L : ℝ} (hL : 0 < L) (n : ℕ) :
    L / 2 - L / (n + 4) < L / 2 - L / (2 * (n + 4)) := by
  have hpos : (0 : ℝ) < n + 4 := by positivity
  have : L / (2 * (n + 4)) < L / (n + 4) := by
    rw [div_lt_div_iff₀ (by positivity) hpos]; nlinarith
  linarith

/-- One-dimensional cutoffs: `1` on `[-L/2 + L/(n+4), L/2 - L/(n+4)]`, `0` near `±L/2`. -/
noncomputable def cutBump {L : ℝ} (hL : 0 < L) (n : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨L / 2 - L / (n + 4), L / 2 - L / (2 * (n + 4)), cut_rIn_pos hL n, cut_rIn_lt hL n⟩

theorem cutBump_face {L : ℝ} (hL : 0 < L) (n : ℕ) {t : ℝ} (ht : t = L / 2 ∨ t = -L / 2) :
    cutBump hL n t = 0 := by
  apply ContDiffBump.zero_of_le_dist
  have hpos : (0 : ℝ) < 2 * (n + 4) := by positivity
  have : 0 ≤ L / (2 * (n + 4)) := by positivity
  change L / 2 - L / (2 * (n + 4)) ≤ dist t 0
  rw [Real.dist_eq, sub_zero]
  rcases ht with rfl | rfl
  · rw [abs_of_pos (by linarith)]; linarith
  · rw [show -L / 2 = -(L / 2) by ring, abs_neg, abs_of_pos (by linarith)]; linarith

theorem cutBump_eventually_one {L : ℝ} (hL : 0 < L) {t : ℝ} (ht : t ∈ Set.Ioo (-L / 2) (L / 2)) :
    ∀ᶠ n : ℕ in atTop, cutBump hL n t = 1 := by
  have hgap : 0 < L / 2 - |t| := by
    have := abs_lt.2 ⟨by linarith [ht.1], ht.2⟩; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (L / (L / 2 - |t|))
  filter_upwards [eventually_ge_atTop N] with n hn
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  change |t| ≤ L / 2 - L / (n + 4)
  have hn' : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : (0 : ℝ) < n + 4 := by positivity
  have : L / (n + 4) ≤ L / 2 - |t| := by
    rw [div_le_iff₀ hpos]
    have h1 : L < (L / 2 - |t|) * N := by
      rw [div_lt_iff₀ hgap] at hN; linarith [mul_comm (N : ℝ) (L / 2 - |t|)]
    nlinarith
  linarith

/-- Cutoff in the coordinates other than `j`. -/
noncomputable def cutX {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) (x : R3) : ℝ :=
  ∏ i ∈ Finset.univ.erase j, cutBump hL n (x i)

theorem contDiff_cutX {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) :
    ContDiff ℝ (⊤ : ℕ∞) (cutX hL n j) := by
  unfold cutX
  refine contDiff_prod fun i _ => ?_
  exact ((cutBump hL n).contDiff (n := (⊤ : ℕ∞))).comp
    (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff

theorem cutX_nonneg {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) (x : R3) : 0 ≤ cutX hL n j x :=
  Finset.prod_nonneg fun _ _ => (cutBump hL n).nonneg

theorem cutX_le_one {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) (x : R3) : cutX hL n j x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => (cutBump hL n).nonneg) fun _ _ => (cutBump hL n).le_one

theorem cutX_line {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) (x : R3) (t : ℝ) :
    cutX hL n j (x + t • b3 j) = cutX hL n j x := by
  unfold cutX
  refine Finset.prod_congr rfl fun i hi => ?_
  have hij : i ≠ j := Finset.ne_of_mem_erase hi
  congr 1
  simp [b3, hij]

theorem gradVec_cutX_mul {L : ℝ} (hL : 0 < L) (n : ℕ) (j : Fin 3) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (x : R3) :
    gradVec (fun y => cutX hL n j y * φ y) x j = cutX hL n j x * gradVec φ x j := by
  have hc : DifferentiableAt ℝ (cutX hL n j) x :=
    ((contDiff_cutX hL n j).differentiable (by simp)) x
  have hd : DifferentiableAt ℝ φ x := (hφ.differentiable one_ne_zero) x
  simp only [gradVec_eq_fderiv_b3]
  rw [(hc.hasFDerivAt.fun_mul hd.hasFDerivAt).fderiv]
  simp only [add_apply, smul_apply, smul_eq_mul]
  rw [fderiv_apply_eq_zero_of_const hc (cutX_line hL n j x), mul_zero, add_zero]

theorem cutX_eventually_one {L : ℝ} (hL : 0 < L) (j : Fin 3) {x : R3} (hx : x ∈ openCube L) :
    ∀ᶠ n : ℕ in atTop, cutX hL n j x = 1 := by
  have h : ∀ᶠ n : ℕ in atTop, ∀ i : Fin 3, cutBump hL n (x i) = 1 :=
    eventually_all.2 fun i => cutBump_eventually_one hL (hx i)
  filter_upwards [h] with n hn
  unfold cutX
  exact Finset.prod_eq_one fun i _ => hn i

theorem continuous_gradVec_coord {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (j : Fin 3) :
    Continuous (fun x => gradVec φ x j) :=
  continuous_gradVec_coord_h1 hφ j

/-- **Extended weak identity.** For `V ∈ H¹(Q_L)` and a bounded `C²` test `φ` with bounded
`∂_j φ` that vanishes on the two faces `x_j = ±L/2` (and nothing is assumed on the other faces),
`∫_Q (V₀ ∂_jφ + V_j φ) = 0`. -/
theorem weak_identity_ext {L : ℝ} (hL : 0 < L) (V : H1Box3 L) (j : Fin 3) (φ : R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (hface : ∀ x : R3, (x j = L / 2 ∨ x j = -L / 2) → φ x = 0)
    (C : ℝ) (hC : ∀ x, |φ x| ≤ C ∧ |gradVec φ x j| ≤ C) :
    ∫ x, (cmp L V 0 x * gradVec φ x j + cmp L V j.succ x * φ x) ∂(μBox3 L) = 0 := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  set F : ℕ → R3 → ℝ := fun n x =>
    cmp L V 0 x * (cutX hL n j x * gradVec φ x j) + cmp L V j.succ x * (cutX hL n j x * φ x)
  have hzero : ∀ n, ∫ x, F n x ∂(μBox3 L) = 0 := by
    intro n
    have hψ : ContDiff ℝ 2 (fun y => cutX hL n j y * φ y) :=
      ((contDiff_cutX hL n j).of_le (by simp)).mul hφ
    have hb : VanishesBoxBdryR L (fun y => cutX hL n j y * φ y) := by
      intro j' y _
      have key : ∀ s : ℝ, (s = L / 2 ∨ s = -L / 2) →
          cutX hL n j (boxPoint b3 j' s y) * φ (boxPoint b3 j' s y) = 0 := by
        intro s hs
        have hcoord : (boxPoint b3 j' s y) j' = s := by
          rw [← inner_b3, boxPoint_inner_same]
        by_cases hjj : j' = j
        · subst hjj
          rw [hface _ (by rw [hcoord]; exact hs), mul_zero]
        · have : cutX hL n j (boxPoint b3 j' s y) = 0 := by
            unfold cutX
            refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hjj, Finset.mem_univ _⟩) ?_
            rw [hcoord]; exact cutBump_face hL n hs
          rw [this, zero_mul]
      exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩
    have := weak_identity V _ hψ hb j
    simpa only [gradVec_cutX_mul hL n j hφ1] using this
  have hlim : Tendsto (fun n => ∫ x, F n x ∂(μBox3 L)) atTop
      (𝓝 (∫ x, (cmp L V 0 x * gradVec φ x j + cmp L V j.succ x * φ x) ∂(μBox3 L))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => C * (|cmp L V 0 x| + |cmp L V j.succ x|)) (fun n => ?_) ?_ (fun n => ?_) ?_
    · have h1 : Continuous fun x => cutX hL n j x * gradVec φ x j :=
        (contDiff_cutX hL n j).continuous.mul (continuous_gradVec_coord hφ1 j)
      have h2 : Continuous fun x => cutX hL n j x * φ x :=
        (contDiff_cutX hL n j).continuous.mul hφ.continuous
      exact ((integrable_cmp L V 0).aestronglyMeasurable.mul h1.aestronglyMeasurable).add
        ((integrable_cmp L V j.succ).aestronglyMeasurable.mul h2.aestronglyMeasurable)
    · exact ((integrable_cmp L V 0).abs.add (integrable_cmp L V j.succ).abs).const_mul C
    · refine Eventually.of_forall fun x => ?_
      have hc0 := cutX_nonneg hL n j x
      have hc1 := cutX_le_one hL n j x
      obtain ⟨hC1, hC2⟩ := hC x
      have hCnn : 0 ≤ C := (abs_nonneg _).trans hC1
      simp only [F, Real.norm_eq_abs]
      calc |cmp L V 0 x * (cutX hL n j x * gradVec φ x j) +
            cmp L V j.succ x * (cutX hL n j x * φ x)|
          ≤ |cmp L V 0 x| * (cutX hL n j x * |gradVec φ x j|) +
            |cmp L V j.succ x| * (cutX hL n j x * |φ x|) := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc0]
        _ ≤ |cmp L V 0 x| * C + |cmp L V j.succ x| * C := by
            gcongr
            · nlinarith
            · nlinarith
        _ = C * (|cmp L V 0 x| + |cmp L V j.succ x|) := by ring
    · filter_upwards [ae_mem_openCube L] with x hx
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [cutX_eventually_one hL j hx] with n hn
      simp only [F, hn, one_mul]
  simp only [hzero] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ## Section 4: separable products and the Neumann cosine family -/

/-- Separable product `f₀(x₀) f₁(x₁) f₂(x₂)`. -/
noncomputable def sep (f : Fin 3 → ℝ → ℝ) (x : R3) : ℝ := f 0 (x 0) * f 1 (x 1) * f 2 (x 2)

theorem contDiff_sep {n : WithTop ℕ∞} {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ n (f i)) :
    ContDiff ℝ n (sep f) := by
  have hc : ∀ i : Fin 3, ContDiff ℝ n (fun x : R3 => f i (x i)) := fun i =>
    (hf i).comp (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).contDiff
  exact ((hc 0).mul (hc 1)).mul (hc 2)

theorem gradVec_sep {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, Differentiable ℝ (f i)) (x : R3) (j : Fin 3) :
    gradVec (sep f) x j = sep (Function.update f j (deriv (f j))) x := by
  have hc : ∀ i : Fin 3, HasFDerivAt (fun x : R3 => f i (x i))
      (deriv (f i) (x i) • (EuclideanSpace.proj i : R3 →L[ℝ] ℝ)) x := fun i =>
    ((hf i) (x i)).hasDerivAt.comp_hasFDerivAt x (EuclideanSpace.proj i : R3 →L[ℝ] ℝ).hasFDerivAt
  have h := ((hc 0).fun_mul (hc 1)).fun_mul (hc 2)
  have hsep : sep f = fun x : R3 => f 0 (x 0) * f 1 (x 1) * f 2 (x 2) := rfl
  rw [gradVec, hsep, h.fderiv]
  fin_cases j <;>
    simp [sep, Function.update] <;> ring

theorem sep_update_mul (f : Fin 3 → ℝ → ℝ) (j : Fin 3) (c : ℝ) (g : ℝ → ℝ) (x : R3) :
    sep (Function.update f j (fun t => c * g t)) x = c * sep (Function.update f j g) x := by
  fin_cases j <;> simp [sep, Function.update] <;> ring

theorem sep_update_eq_zero (f : Fin 3 → ℝ → ℝ) (j : Fin 3) (g : ℝ → ℝ) (x : R3)
    (hg : g (x j) = 0) : sep (Function.update f j g) x = 0 := by
  fin_cases j <;> simp_all [sep, Function.update]

theorem abs_sep_le_one {f : Fin 3 → ℝ → ℝ} (hf : ∀ i t, |f i t| ≤ 1) (x : R3) :
    |sep f x| ≤ 1 := by
  unfold sep
  rw [abs_mul, abs_mul]
  have h0 := hf 0 (x 0); have h1 := hf 1 (x 1); have h2 := hf 2 (x 2)
  have ha := abs_nonneg (f 0 (x 0)); have hb := abs_nonneg (f 1 (x 1))
  have hc := abs_nonneg (f 2 (x 2))
  have hab : |f 0 (x 0)| * |f 1 (x 1)| ≤ 1 := by nlinarith
  nlinarith [mul_nonneg ha hb]

/-- Phase `n π (t + L/2) / L`. -/
noncomputable def arg (L : ℝ) (n : ℤ) (t : ℝ) : ℝ := n * π / L * (t + L / 2)

/-- Frequency `n π / L`. -/
noncomputable def freq (L : ℝ) (n : ℤ) : ℝ := n * π / L

noncomputable def cfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (t : ℝ) : ℝ := Real.cos (arg L (k i) t)

noncomputable def sfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (t : ℝ) : ℝ := Real.sin (arg L (k i) t)

/-- Neumann cosine product `∏ᵢ cos(kᵢ π (xᵢ + L/2) / L)`. -/
noncomputable def cosK (L : ℝ) (k : Fin 3 → ℤ) : R3 → ℝ := sep (cfac L k)

/-- Its `j`-th sine partner. -/
noncomputable def sinK (L : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) : R3 → ℝ :=
  sep (Function.update (cfac L k) j (sfac L k j))

theorem hasDerivAt_cfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (cfac L k i) (-(freq L (k i)) * sfac L k i t) t := by
  have h : HasDerivAt (fun t => arg L (k i) t) (freq L (k i)) t := by
    have := ((hasDerivAt_id t).add_const (L / 2)).const_mul ((k i : ℝ) * π / L)
    simpa [arg, freq] using this
  have := h.cos
  change HasDerivAt (fun t => Real.cos (arg L (k i) t)) _ t
  convert this using 1
  simp only [sfac]; ring

theorem hasDerivAt_sfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) (t : ℝ) :
    HasDerivAt (sfac L k i) (freq L (k i) * cfac L k i t) t := by
  have h : HasDerivAt (fun t => arg L (k i) t) (freq L (k i)) t := by
    have := ((hasDerivAt_id t).add_const (L / 2)).const_mul ((k i : ℝ) * π / L)
    simpa [arg, freq] using this
  have := h.sin
  change HasDerivAt (fun t => Real.sin (arg L (k i) t)) _ t
  convert this using 1
  simp only [cfac]; ring

theorem contDiff_cfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (cfac L k i) := by
  unfold cfac arg
  exact Real.contDiff_cos.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem contDiff_sfac (L : ℝ) (k : Fin 3 → ℤ) (i : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sfac L k i) := by
  unfold sfac arg
  exact Real.contDiff_sin.comp (contDiff_const.mul (contDiff_id.add contDiff_const))

theorem contDiff_update_fac {n : WithTop ℕ∞} {f : Fin 3 → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ n (f i))
    (j : Fin 3) {g : ℝ → ℝ} (hg : ContDiff ℝ n g) (i : Fin 3) :
    ContDiff ℝ n (Function.update f j g i) := by
  by_cases h : i = j
  · subst h; simpa using hg
  · simpa [Function.update_of_ne h] using hf i

theorem contDiff_cosK (L : ℝ) (k : Fin 3 → ℤ) {n : WithTop ℕ∞} : ContDiff ℝ n (cosK L k) :=
  contDiff_sep fun i => contDiff_cfac L k i

theorem contDiff_sinK (L : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n (sinK L k j) :=
  contDiff_sep (contDiff_update_fac (fun i => contDiff_cfac L k i) j (contDiff_sfac L k j))

theorem gradVec_cosK (L : ℝ) (k : Fin 3 → ℤ) (x : R3) (j : Fin 3) :
    gradVec (cosK L k) x j = -(freq L (k j)) * sinK L k j x := by
  unfold cosK
  rw [gradVec_sep (fun i => (contDiff_cfac L k i (n := 1)).differentiable one_ne_zero)]
  have : deriv (cfac L k j) = fun t => -(freq L (k j)) * sfac L k j t :=
    funext fun t => (hasDerivAt_cfac L k j t).deriv
  rw [this, sep_update_mul]; rfl

theorem gradVec_sinK (L : ℝ) (k : Fin 3 → ℤ) (x : R3) (j : Fin 3) :
    gradVec (sinK L k j) x j = freq L (k j) * cosK L k x := by
  unfold sinK
  rw [gradVec_sep (fun i => (contDiff_update_fac (fun i => contDiff_cfac L k i) j
    (contDiff_sfac L k j) i (n := 1)).differentiable one_ne_zero)]
  have : deriv (Function.update (cfac L k) j (sfac L k j) j) =
      fun t => freq L (k j) * cfac L k j t := by
    rw [Function.update_self]
    exact funext fun t => (hasDerivAt_sfac L k j t).deriv
  rw [this, Function.update_idem, sep_update_mul, Function.update_eq_self]; rfl

theorem abs_cosK_le (L : ℝ) (k : Fin 3 → ℤ) (x : R3) : |cosK L k x| ≤ 1 :=
  abs_sep_le_one (fun _ _ => Real.abs_cos_le_one _) x

theorem abs_sinK_le (L : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) (x : R3) : |sinK L k j x| ≤ 1 := by
  refine abs_sep_le_one (fun i t => ?_) x
  by_cases h : i = j
  · subst h; simpa [sfac] using Real.abs_sin_le_one _
  · simpa [Function.update_of_ne h, cfac] using Real.abs_cos_le_one _

theorem sinK_face {L : ℝ} (hL : 0 < L) (k : Fin 3 → ℤ) (j : Fin 3) (x : R3)
    (hx : x j = L / 2 ∨ x j = -L / 2) : sinK L k j x = 0 := by
  unfold sinK
  refine sep_update_eq_zero _ _ _ _ ?_
  unfold sfac arg
  rcases hx with h | h <;> rw [h]
  · have : (k j : ℝ) * π / L * (L / 2 + L / 2) = (k j : ℝ) * π := by field_simp; ring
    rw [this, Real.sin_int_mul_pi]
  · rw [show -L / 2 + L / 2 = (0 : ℝ) by ring]; simp

/-! ## Section 5: an `H¹`-orthogonal element has value orthogonal to every cosine -/

theorem integrable_mul_bdd {L : ℝ} {f c : R3 → ℝ} (hf : Integrable f (μBox3 L))
    (hc : Continuous c) (C : ℝ) (hC : ∀ x, |c x| ≤ C) :
    Integrable (fun x => f x * c x) (μBox3 L) :=
  hf.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

theorem integrable_mul_continuous {L : ℝ} {f c : R3 → ℝ} (hf : Integrable f (μBox3 L))
    (hc : Continuous c) : Integrable (fun x => f x * c x) (μBox3 L) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBox3 L).exists_bound_of_continuousOn hc.continuousOn
  refine hf.mul_bdd (c := C) hc.aestronglyMeasurable ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  exact Eventually.of_forall fun x hx => hC x (boxSetND_subset_closedBox3 L hx)

/-- If `V ⊥ embH1 g` for every `C²` `g`, then `∫_Q V₀ cosK = 0` for every Neumann cosine. -/
theorem integral_cmp_cosK_eq_zero {L : ℝ} (hL : 0 < L) (V : H1Box3 L)
    (horth : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      ⟪(V : H1Ambient L), (embH1 L hL g (hg.of_le (by norm_num)) : H1Ambient L)⟫ = 0)
    (k : Fin 3 → ℤ) :
    ∫ x, cmp L V 0 x * cosK L k x ∂(μBox3 L) = 0 := by
  set a := ∫ x, cmp L V 0 x * cosK L k x ∂(μBox3 L)
  set b : Fin 3 → ℝ := fun j => ∫ x, cmp L V j.succ x * sinK L k j x ∂(μBox3 L)
  have hcc : Continuous (cosK L k) := (contDiff_cosK L k (n := 0)).continuous
  have hsc : ∀ j, Continuous (sinK L k j) := fun j => (contDiff_sinK L k j (n := 0)).continuous
  have ia : Integrable (fun x => cmp L V 0 x * cosK L k x) (μBox3 L) :=
    integrable_mul_bdd (integrable_cmp L V 0) hcc 1 (abs_cosK_le L k)
  have ib : ∀ j : Fin 3, Integrable (fun x => cmp L V j.succ x * sinK L k j x) (μBox3 L) :=
    fun j => integrable_mul_bdd (integrable_cmp L V j.succ) (hsc j) 1 (abs_sinK_le L k j)
  -- the extended weak identity with the sine partner
  have hj : ∀ j : Fin 3, freq L (k j) * a + b j = 0 := by
    intro j
    have h := weak_identity_ext hL V j (sinK L k j) (contDiff_sinK L k j)
      (fun x hx => sinK_face hL k j x hx) (|freq L (k j)| + 1) (fun x => by
        refine ⟨(abs_sinK_le L k j x).trans (by linarith [abs_nonneg (freq L (k j))]), ?_⟩
        rw [gradVec_sinK, abs_mul]
        have := abs_cosK_le L k x
        nlinarith [abs_nonneg (freq L (k j)), abs_nonneg (cosK L k x)])
    simp only [gradVec_sinK] at h
    have e1 : (fun x => cmp L V 0 x * (freq L (k j) * cosK L k x)) =
        fun x => freq L (k j) * (cmp L V 0 x * cosK L k x) := by ext x; ring
    rw [integral_add (by rw [e1]; exact ia.const_mul _) (ib j), e1, integral_const_mul] at h
    exact h
  -- the orthogonality relation
  have h0 : a - ∑ j : Fin 3, freq L (k j) * b j = 0 := by
    have h := horth (cosK L k) (contDiff_cosK L k)
    rw [inner_embH1_eq] at h
    simp only [gradVec_cosK] at h
    have e2 : ∀ j : Fin 3, (fun x => cmp L V j.succ x * (-freq L (k j) * sinK L k j x)) =
        fun x => -freq L (k j) * (cmp L V j.succ x * sinK L k j x) := fun j => by ext x; ring
    have isum : Integrable (fun x => ∑ j : Fin 3,
        cmp L V j.succ x * (-freq L (k j) * sinK L k j x)) (μBox3 L) := by
      refine integrable_finsetSum _ fun j _ => ?_
      rw [e2]; exact (ib j).const_mul _
    rw [integral_add ia isum, integral_finsetSum _ fun j _ => by rw [e2]; exact (ib j).const_mul _]
      at h
    simp only [e2, integral_const_mul] at h
    rw [← h]
    simp only [b, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rfl
  have hsum : a * (1 + ∑ j : Fin 3, freq L (k j) ^ 2) = 0 := by
    have hb : ∀ j, b j = -(freq L (k j) * a) := fun j => by linarith [hj j]
    simp only [hb] at h0
    rw [mul_add, mul_one, Finset.mul_sum]
    have : ∑ j : Fin 3, freq L (k j) * -(freq L (k j) * a) =
        -∑ j : Fin 3, a * freq L (k j) ^ 2 := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  have hpos : 0 < 1 + ∑ j : Fin 3, freq L (k j) ^ 2 := by
    have := Finset.sum_nonneg (fun j (_ : j ∈ Finset.univ) => sq_nonneg (freq L (k j)))
    linarith
  exact (mul_eq_zero.1 hsum).resolve_right hpos.ne'

/-! ## Section 6: Stone–Weierstrass for the cosine algebra on the closed cube -/

instance compactSpace_closedBox3 (L : ℝ) : CompactSpace (closedBox3 L) :=
  isCompact_iff_compactSpace.1 (isCompact_closedBox3 L)

/-- The cosine products as continuous functions on the closed cube. -/
noncomputable def cK (L : ℝ) (k : Fin 3 → ℤ) : C(closedBox3 L, ℝ) :=
  ⟨fun x => cosK L k x.1, (contDiff_cosK L k (n := 0)).continuous.comp continuous_subtype_val⟩

theorem cosK_apply (L : ℝ) (k : Fin 3 → ℤ) (x : R3) :
    cosK L k x = Real.cos (arg L (k 0) (x 0)) * Real.cos (arg L (k 1) (x 1)) *
      Real.cos (arg L (k 2) (x 2)) := rfl

theorem arg_add_mul (L : ℝ) (a e b : ℤ) (t : ℝ) :
    arg L (a + e * b) t = arg L a t + e * arg L b t := by
  unfold arg; push_cast; ring

theorem trig8 (a0 a1 a2 b0 b1 b2 : ℝ) :
    Real.cos a0 * Real.cos a1 * Real.cos a2 * (Real.cos b0 * Real.cos b1 * Real.cos b2) =
      1 / 8 * (Real.cos (a0 + b0) * Real.cos (a1 + b1) * Real.cos (a2 + b2) +
        Real.cos (a0 + b0) * Real.cos (a1 + b1) * Real.cos (a2 + -1 * b2) +
        Real.cos (a0 + b0) * Real.cos (a1 + -1 * b1) * Real.cos (a2 + b2) +
        Real.cos (a0 + b0) * Real.cos (a1 + -1 * b1) * Real.cos (a2 + -1 * b2) +
        Real.cos (a0 + -1 * b0) * Real.cos (a1 + b1) * Real.cos (a2 + b2) +
        Real.cos (a0 + -1 * b0) * Real.cos (a1 + b1) * Real.cos (a2 + -1 * b2) +
        Real.cos (a0 + -1 * b0) * Real.cos (a1 + -1 * b1) * Real.cos (a2 + b2) +
        Real.cos (a0 + -1 * b0) * Real.cos (a1 + -1 * b1) * Real.cos (a2 + -1 * b2)) := by
  simp only [neg_one_mul, ← sub_eq_add_neg, Real.cos_add, Real.cos_sub]
  ring

/-- Index `k + e ⊙ m`. -/
def comb (k m e : Fin 3 → ℤ) : Fin 3 → ℤ := fun i => k i + e i * m i

theorem cK_mul (L : ℝ) (k m : Fin 3 → ℤ) :
    cK L k * cK L m = (1 / 8 : ℝ) • (cK L (comb k m ![1, 1, 1]) + cK L (comb k m ![1, 1, -1]) +
      cK L (comb k m ![1, -1, 1]) + cK L (comb k m ![1, -1, -1]) +
      cK L (comb k m ![-1, 1, 1]) + cK L (comb k m ![-1, 1, -1]) +
      cK L (comb k m ![-1, -1, 1]) + cK L (comb k m ![-1, -1, -1])) := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.smul_apply, ContinuousMap.add_apply, cK,
    ContinuousMap.coe_mk, cosK_apply, comb, arg_add_mul, smul_eq_mul]
  rw [trig8]
  simp

/-- The real span of the cosine products. -/
noncomputable def cosSpan (L : ℝ) : Submodule ℝ C(closedBox3 L, ℝ) :=
  Submodule.span ℝ (Set.range (cK L))

theorem cK_mem (L : ℝ) (k : Fin 3 → ℤ) : cK L k ∈ cosSpan L :=
  Submodule.subset_span ⟨k, rfl⟩

theorem one_mem_cosSpan (L : ℝ) : (1 : C(closedBox3 L, ℝ)) ∈ cosSpan L := by
  have : cK L 0 = 1 := by
    ext x; simp [cK, cosK_apply, arg]
  rw [← this]; exact cK_mem L 0

theorem mul_mem_cosSpan (L : ℝ) {a b : C(closedBox3 L, ℝ)} (ha : a ∈ cosSpan L)
    (hb : b ∈ cosSpan L) : a * b ∈ cosSpan L := by
  have hmul : a * b ∈ cosSpan L * cosSpan L := Submodule.mul_mem_mul ha hb
  unfold cosSpan at hmul
  rw [Submodule.span_mul_span] at hmul
  refine Submodule.span_le.2 ?_ hmul
  rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨m, rfl⟩, rfl⟩
  change cK L k * cK L m ∈ cosSpan L
  rw [cK_mul]
  refine Submodule.smul_mem _ _ ?_
  repeat' refine Submodule.add_mem _ ?_ (cK_mem L _)
  exact cK_mem L _

/-- The cosine algebra. -/
noncomputable def cosAlg (L : ℝ) : Subalgebra ℝ C(closedBox3 L, ℝ) :=
  (cosSpan L).toSubalgebra (one_mem_cosSpan L) fun _ _ => mul_mem_cosSpan L

theorem cosK_single (L : ℝ) (i : Fin 3) (x : R3) :
    cosK L (Pi.single i 1) x = Real.cos (arg L 1 (x i)) := by
  fin_cases i <;> simp [cosK_apply, arg]

theorem cosAlg_separatesPoints {L : ℝ} (hL : 0 < L) : (cosAlg L).SeparatesPoints := by
  intro x y hxy
  have : ∃ i : Fin 3, x.1 i ≠ y.1 i := by
    by_contra h
    push Not at h
    exact hxy (Subtype.ext (PiLp.ext h))
  obtain ⟨i, hi⟩ := this
  refine ⟨cK L (Pi.single i 1), ⟨cK L (Pi.single i 1), cK_mem L _, rfl⟩, ?_⟩
  change cosK L (Pi.single i 1) x.1 ≠ cosK L (Pi.single i 1) y.1
  rw [cosK_single, cosK_single]
  intro heq
  have hmem : ∀ z : closedBox3 L, arg L 1 (z.1 i) ∈ Set.Icc 0 π := by
    intro z
    have hz := mem_closedBox3_coord z.2 i
    unfold arg
    constructor
    · have : 0 ≤ z.1 i + L / 2 := by linarith [hz.1]
      positivity
    · rw [show ((1 : ℤ) : ℝ) * π / L * (z.1 i + L / 2) = π * ((z.1 i + L / 2) / L) by
        push_cast; field_simp]
      have : (z.1 i + L / 2) / L ≤ 1 := by rw [div_le_one hL]; linarith [hz.2]
      nlinarith [Real.pi_pos]
  have := Real.injOn_cos (hmem x) (hmem y) heq
  unfold arg at this
  have hne : ((1 : ℤ) : ℝ) * π / L ≠ 0 := by
    have := Real.pi_pos; positivity
  exact hi (by linarith [mul_left_cancel₀ hne this])

theorem cosAlg_dense {L : ℝ} (hL : 0 < L) : (cosAlg L).topologicalClosure = ⊤ :=
  ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints _
    (cosAlg_separatesPoints hL)

theorem eq_zero_of_abs_le {I M : ℝ} (hM : 0 ≤ M) (h : ∀ ε > 0, |I| ≤ ε * M) : I = 0 := by
  by_contra hI
  have hpos := abs_pos.2 hI
  have hε : 0 < |I| / (2 * (M + 1)) := by positivity
  have h1 := h _ hε
  have h2 : |I| / (2 * (M + 1)) * M < |I| := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `∫_Q f cosK = 0` for every cosine product, then `∫_Q f g = 0` for every continuous `g`. -/
theorem integral_mul_continuous_eq_zero {L : ℝ} (hL : 0 < L) {f : R3 → ℝ}
    (hf : Integrable f (μBox3 L)) (hcos : ∀ k, ∫ x, f x * cosK L k x ∂(μBox3 L) = 0)
    {g : R3 → ℝ} (hg : Continuous g) : ∫ x, f x * g x ∂(μBox3 L) = 0 := by
  -- every element of the span is represented on the cube by a continuous orthogonal function
  have lift : ∀ a ∈ cosSpan L, ∃ c : R3 → ℝ, Continuous c ∧ (∀ x : closedBox3 L, a x = c x.1) ∧
      ∫ x, f x * c x ∂(μBox3 L) = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨k, rfl⟩ := ha
      exact ⟨cosK L k, (contDiff_cosK L k (n := 0)).continuous, fun x => rfl, hcos k⟩
    | zero => exact ⟨0, continuous_const, fun x => rfl, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨c₁, hc₁, he₁, hi₁⟩ := iha
      obtain ⟨c₂, hc₂, he₂, hi₂⟩ := ihb
      refine ⟨c₁ + c₂, hc₁.add hc₂, fun x => by simp [he₁, he₂], ?_⟩
      simp only [Pi.add_apply, mul_add]
      rw [integral_add (integrable_mul_continuous hf hc₁) (integrable_mul_continuous hf hc₂),
        hi₁, hi₂, add_zero]
    | smul r a _ iha =>
      obtain ⟨c, hc, he, hi⟩ := iha
      refine ⟨r • c, hc.const_smul r, fun x => by simp [he], ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]
      have : (fun x => f x * (r * c x)) = fun x => r * (f x * c x) := by ext x; ring
      rw [this, integral_const_mul, hi, mul_zero]
  let gK : C(closedBox3 L, ℝ) := ⟨fun x => g x.1, hg.comp continuous_subtype_val⟩
  have hgK : gK ∈ closure (cosAlg L : Set C(closedBox3 L, ℝ)) := by
    rw [← Subalgebra.topologicalClosure_coe, cosAlg_dense hL]; trivial
  refine eq_zero_of_abs_le (M := ∫ x, |f x| ∂(μBox3 L)) (integral_nonneg fun x => abs_nonneg _)
    fun ε hε => ?_
  obtain ⟨a, ha, hdist⟩ := Metric.mem_closure_iff.1 hgK ε hε
  obtain ⟨c, hc, he, hi⟩ := lift a ha
  have hsub : ∫ x, f x * g x ∂(μBox3 L) = ∫ x, f x * (g x - c x) ∂(μBox3 L) := by
    simp only [mul_sub]
    rw [integral_sub (integrable_mul_continuous hf hg) (integrable_mul_continuous hf hc), hi,
      sub_zero]
  rw [hsub, ← integral_const_mul]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.abs.const_mul ε) ?_
  rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)]
  refine Eventually.of_forall fun x hx => ?_
  have hxK := boxSetND_subset_closedBox3 L hx
  have h1 : |g x - c x| ≤ ε := by
    have := ContinuousMap.dist_apply_le_dist (f := gK) (g := a) ⟨x, hxK⟩
    rw [← he ⟨x, hxK⟩]
    rw [Real.dist_eq] at this
    exact this.trans hdist.le
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [abs_nonneg (f x)]

/-! ## Section 7: vanishing of the components -/

/-- `∫_Q f g = 0` for every continuous `g` forces `f = 0` a.e. on `Q`. -/
theorem ae_zero_of_integral_mul_continuous {L : ℝ} {f : R3 → ℝ} (hf : Integrable f (μBox3 L))
    (h : ∀ g : R3 → ℝ, Continuous g → ∫ x, f x * g x ∂(μBox3 L) = 0) :
    ∀ᵐ x ∂(μBox3 L), f x = 0 := by
  have hQ := measurableSet_boxSetND b3 L
  have hint : Integrable ((boxSetND b3 L).indicator f) volume :=
    (integrable_indicator_iff hQ).2 hf
  have hae := ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.locallyIntegrable
    (fun g hg _ => by
      have e : (fun x => g x • (boxSetND b3 L).indicator f x) =
          (boxSetND b3 L).indicator (fun x => f x * g x) := by
        ext x
        by_cases hx : x ∈ boxSetND b3 L
        · simp [Set.indicator_of_mem hx, mul_comm]
        · simp [Set.indicator_of_notMem hx]
      rw [e, integral_indicator hQ]
      exact h g hg.continuous)
  rw [ae_restrict_iff' hQ]
  filter_upwards [hae] with x hx hxQ
  rwa [Set.indicator_of_mem hxQ] at hx

/-- Smooth tests compactly supported in the open cube vanish on the faces. -/
theorem vanishes_of_tsupport_subset {L : ℝ} {g : R3 → ℝ} (hg : tsupport g ⊆ openCube L) :
    VanishesBoxBdryR L g := by
  intro j y _
  have key : ∀ s : ℝ, (s = L / 2 ∨ s = -L / 2) → g (boxPoint b3 j s y) = 0 := by
    intro s hs
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h := (hg hmem j)
    have hcoord : (boxPoint b3 j s y) j = s := by rw [← inner_b3, boxPoint_inner_same]
    rw [hcoord] at h
    rcases hs with rfl | rfl
    · exact lt_irrefl _ h.2
    · exact lt_irrefl _ h.1
  exact ⟨key _ (Or.inl rfl), key _ (Or.inr rfl)⟩

/-- If the value component of `V ∈ H¹(Q_L)` vanishes, so do its gradient components. -/
theorem ae_grad_zero {L : ℝ} (V : H1Box3 L) (h0 : ∀ᵐ x ∂(μBox3 L), cmp L V 0 x = 0)
    (j : Fin 3) : ∀ᵐ x ∂(μBox3 L), cmp L V j.succ x = 0 := by
  have hQ := measurableSet_boxSetND b3 L
  have hU := isOpen_openCube L
  have hloc : LocallyIntegrableOn (cmp L V j.succ) (openCube L) volume :=
    ((show IntegrableOn (cmp L V j.succ) (boxSetND b3 L) volume from
      integrable_cmp L V j.succ).mono_set (openCube_subset L)).locallyIntegrableOn
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
    (fun g hg _ hsupp => by
      have hw := weak_identity V g (hg.of_le (by simp)) (vanishes_of_tsupport_subset hsupp) j
      have e1 : (fun x => cmp L V 0 x * gradVec g x j + cmp L V j.succ x * g x) =ᵐ[μBox3 L]
          fun x => g x • cmp L V j.succ x := by
        filter_upwards [h0] with x hx
        rw [hx, zero_mul, zero_add, smul_eq_mul, mul_comm]
      rw [integral_congr_ae e1] at hw
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := boxSetND b3 L) (fun x hx => by
        have : x ∉ tsupport g := fun h => hx (openCube_subset L (hsupp h))
        rw [image_eq_zero_of_notMem_tsupport this, zero_smul])]
      exact hw)
  filter_upwards [ae_restrict_of_ae hae, ae_mem_openCube L] with x hx hxU
  exact hx hxU

/-! ## Section 8: `BoxC2Dense` -/

/-- The `C²` functions, as a subspace of `H¹(Q_L)`. -/
noncomputable def c2Sub (L : ℝ) (hL : 0 < L) : Submodule ℝ (H1Box3 L) where
  carrier := {u : H1Box3 L | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    u = embH1 L hL g (hg.of_le (by norm_num))}
  zero_mem' := ⟨0, contDiff_const, (embH1_zero L hL).symm⟩
  add_mem' := by
    rintro _ _ ⟨g₁, hg₁, rfl⟩ ⟨g₂, hg₂, rfl⟩
    exact ⟨g₁ + g₂, hg₁.add hg₂, (embH1_add hL _ _).symm⟩
  smul_mem' := by
    rintro c _ ⟨g, hg, rfl⟩
    exact ⟨c • g, hg.const_smul c, (embH1_smul hL c _).symm⟩

/-- **`C²` functions are dense in `H¹(Q_L)`** (no hypothesis). -/
theorem boxC2Dense (L : ℝ) (hL : 0 < L) : BoxC2Dense L hL := by
  have htop : (c2Sub L hL).topologicalClosure = ⊤ := by
    rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
    intro V hV
    rw [Submodule.mem_orthogonal] at hV
    have horth : ∀ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
        ⟪(V : H1Ambient L), (embH1 L hL g (hg.of_le (by norm_num)) : H1Ambient L)⟫ = 0 := by
      intro g hg
      have := hV _ ⟨g, hg, rfl⟩
      rw [Submodule.coe_inner, real_inner_comm] at this
      exact this
    have h0 : ∀ᵐ x ∂(μBox3 L), cmp L V 0 x = 0 :=
      ae_zero_of_integral_mul_continuous (integrable_cmp L V 0) fun g hg =>
        integral_mul_continuous_eq_zero hL (integrable_cmp L V 0)
          (integral_cmp_cosK_eq_zero hL V horth) hg
    have hj := ae_grad_zero V h0
    apply Subtype.ext
    rw [Submodule.coe_zero, Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [h0, hj 0, hj 1, hj 2] with x hx0 hx1 hx2 hx3
    change (V : H1Ambient L) x = 0
    ext k
    fin_cases k
    · exact hx0
    · exact hx1
    · exact hx2
    · exact hx3
  have hcl : closure (c2Sub L hL : Set (H1Box3 L)) = Set.univ := by
    rw [← Submodule.topologicalClosure_coe, htop, Submodule.top_coe]
  exact dense_iff_closure_eq.2 hcl

/-! ## Section 9: AH93 piece 3 without the density hypothesis -/

/-- **AH93 piece 3, unconditional.** Equal weak `H¹(Q_L)` DtN maps of isotropic bounded measurable
conductivities give `HabermanBoxAlessandriniZero` (the `BoxC2Dense` premise is discharged). -/
theorem habermanBoxAlessandriniZero_of_equalDtN_uncond {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) :
    HabermanBoxAlessandriniZero L hL γ₁ γ₂ :=
  habermanBoxAlessandriniZero_of_equalDtN hL hc_min hdtn (boxC2Dense L hL)

/-- **AH93 piece 3, scalar form, unconditional.** -/
theorem habermanBoxAlessandriniZero_integral_uncond {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {u₁ u₂ : H1Box3 L} (hu₁ : IsWeakHarmonicMeas L hL (isoMat3 γ₁) u₁)
    (hu₂ : IsWeakHarmonicMeas L hL (isoMat3 γ₂) u₂) :
    ∫ x, (γ₁ x - γ₂ x) * ∑ i : Fin 3, (u₂.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (u₁.1 x : EuclideanSpace ℝ (Fin 4)) i.succ ∂(μBox3 L) = 0 :=
  habermanBoxAlessandriniZero_integral hL hc_min hdtn (boxC2Dense L hL) hu₁ hu₂

/-- Equal anisotropic weak DtN data ⇒ the Alessandrini form vanishes on all harmonic pairs,
unconditionally. -/
theorem weak_alessandrini_zero_of_harmonic_uncond {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂)
    {u₁ u₂ : H1Box3 L} (hu₁ : IsWeakHarmonicMeas L hL A₁ u₁)
    (hu₂ : IsWeakHarmonicMeas L hL A₂ u₂) :
    h1AnisoBilin L (fun x => A₁ x - A₂ x) u₂ u₁ = 0 :=
  weak_alessandrini_zero_of_harmonic hL hc_min hdtn (boxC2Dense L hL) hu₁ hu₂

end MathlibExt.Analysis.Scattering.BoxC2Dense3D
