/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
public import MathlibExt.Analysis.Scattering.BoxC2Dense3D
public import MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
public import MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
public import MathlibExt.Analysis.Scattering.NearConstantPushGap3D

/-!
# Restriction and zero extension between nested cubes

Steps 1-2 of the gauge assembly (rung A2 toward log stability for the anisotropic Calderón
problem near the identity). For `0 < L ≤ L'`:

* `restrA`, `extA`: restriction `L²(Q_{L'}) → L²(Q_L)` and zero extension `L²(Q_L) → L²(Q_{L'})`
  of the ambient `ℝ⁴`-valued spaces carrying `(u, ∇u)`.
* `restrH1`: restriction maps `H¹(Q_{L'})` into `H¹(Q_L)` (by density of `C²` functions,
  `BoxC2Dense3D.boxC2Dense`).
* `extA_mem_H10`: zero extension maps `H¹₀(Q_L)` into `H¹₀(Q_{L'})`. A `C²` function vanishing on
  `∂Q_L`, extended by zero, is an `H¹` limit of smooth functions vanishing near `∂Q_{L'}`: the
  mollifications of `CaroRogersMollifierDensity3D`, whose support is controlled here by a box
  rather than a ball (`exists_smooth_H1_approx_box`).
* `restrH1_extH10`: `r (ext e) = e`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D (hatH)
open MathlibExt.Analysis.Scattering.NearConstantPushGap3D (divCol continuous_divCol
  sum_integral_eq_neg_divCol divCol_eq_zero_on norm_sum_hatH_le_of_ball abs_bilin_push_sub_one_le)

/-! ### Nested cubes -/

theorem boxSetND_mono {L L' : ℝ} (h : L ≤ L') : boxSetND b3 L ⊆ boxSetND b3 L' := by
  intro x hx
  rw [mem_boxSetND_iff] at hx ⊢
  intro j
  obtain ⟨h1, h2⟩ := hx j
  constructor <;> linarith

theorem μBox3_mono {L L' : ℝ} (h : L ≤ L') : μBox3 L ≤ μBox3 L' :=
  Measure.restrict_mono (boxSetND_mono h) le_rfl

theorem restrict_μBox3 {L L' : ℝ} (h : L ≤ L') :
    (μBox3 L').restrict (boxSetND b3 L) = μBox3 L := by
  rw [Measure.restrict_restrict (measurableSet_boxSetND b3 L),
    inter_eq_left.2 (boxSetND_mono h)]

/-! ### Restriction on the ambient spaces -/

section Restrict

variable {L L' : ℝ}

/-- Restriction `L²(Q_{L'}; ℝ⁴) → L²(Q_L; ℝ⁴)` as a linear map. -/
def restrLM (h : L ≤ L') : H1Ambient L' →ₗ[ℝ] H1Ambient L where
  toFun U := ((Lp.memLp U).mono_measure (μBox3_mono h)).toLp U
  map_add' U V := by
    refine Lp.ext ?_
    filter_upwards [((Lp.memLp (U + V)).mono_measure (μBox3_mono h)).coeFn_toLp,
      ae_mono (μBox3_mono h) (Lp.coeFn_add U V),
      Lp.coeFn_add (((Lp.memLp U).mono_measure (μBox3_mono h)).toLp U)
        (((Lp.memLp V).mono_measure (μBox3_mono h)).toLp V),
      ((Lp.memLp U).mono_measure (μBox3_mono h)).coeFn_toLp,
      ((Lp.memLp V).mono_measure (μBox3_mono h)).coeFn_toLp] with x h1 h2 h3 h4 h5
    rw [h1, h3, h2, Pi.add_apply, Pi.add_apply, h4, h5]
  map_smul' c U := by
    refine Lp.ext ?_
    filter_upwards [((Lp.memLp (c • U)).mono_measure (μBox3_mono h)).coeFn_toLp,
      ae_mono (μBox3_mono h) (Lp.coeFn_smul c U),
      Lp.coeFn_smul c (((Lp.memLp U).mono_measure (μBox3_mono h)).toLp U),
      ((Lp.memLp U).mono_measure (μBox3_mono h)).coeFn_toLp] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, h2, Pi.smul_apply, Pi.smul_apply, h4]

theorem norm_restrLM_le (h : L ≤ L') (U : H1Ambient L') : ‖restrLM h U‖ ≤ ‖U‖ := by
  change ‖((Lp.memLp U).mono_measure (μBox3_mono h)).toLp U‖ ≤ ‖U‖
  rw [Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top U) (eLpNorm_mono_measure _ (μBox3_mono h))

/-- Restriction `L²(Q_{L'}; ℝ⁴) → L²(Q_L; ℝ⁴)`. -/
def restrA (h : L ≤ L') : H1Ambient L' →L[ℝ] H1Ambient L :=
  (restrLM h).mkContinuous 1 fun U => by rw [one_mul]; exact norm_restrLM_le h U

theorem coeFn_restrA (h : L ≤ L') (U : H1Ambient L') : (restrA h U : R3 → _) =ᵐ[μBox3 L] U :=
  ((Lp.memLp U).mono_measure (μBox3_mono h)).coeFn_toLp

end Restrict

/-! ### Zero extension on the ambient spaces -/

section Extend

variable {L L' : ℝ}

theorem memLp_indicator (h : L ≤ L') (U : H1Ambient L) :
    MemLp ((boxSetND b3 L).indicator U) 2 (μBox3 L') := by
  rw [memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet, restrict_μBox3 h]
  exact Lp.memLp U

/-- Zero extension `L²(Q_L; ℝ⁴) → L²(Q_{L'}; ℝ⁴)` as a linear map. -/
def extLM (h : L ≤ L') : H1Ambient L →ₗ[ℝ] H1Ambient L' where
  toFun U := (memLp_indicator h U).toLp _
  map_add' U V := by
    refine Lp.ext ?_
    have hae : ∀ᵐ x ∂((μBox3 L').restrict (boxSetND b3 L)), (U + V : H1Ambient L) x = U x + V x := by
      rw [restrict_μBox3 h]; exact Lp.coeFn_add U V
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)] at hae
    filter_upwards [(memLp_indicator h (U + V)).coeFn_toLp,
      Lp.coeFn_add ((memLp_indicator h U).toLp _) ((memLp_indicator h V).toLp _),
      (memLp_indicator h U).coeFn_toLp, (memLp_indicator h V).coeFn_toLp, hae]
      with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.add_apply, h3, h4]
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [indicator_of_mem hx]; exact h5 hx
    · simp [indicator_of_notMem hx]
  map_smul' c U := by
    refine Lp.ext ?_
    have hae : ∀ᵐ x ∂((μBox3 L').restrict (boxSetND b3 L)), (c • U : H1Ambient L) x = c • U x := by
      rw [restrict_μBox3 h]; exact Lp.coeFn_smul c U
    rw [ae_restrict_iff' (measurableSet_boxSetND b3 L)] at hae
    filter_upwards [(memLp_indicator h (c • U)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_indicator h U).toLp _),
      (memLp_indicator h U).coeFn_toLp, hae] with x h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]
    by_cases hx : x ∈ boxSetND b3 L
    · simp only [indicator_of_mem hx]; exact h4 hx
    · simp [indicator_of_notMem hx]

theorem norm_extLM (h : L ≤ L') (U : H1Ambient L) : ‖extLM h U‖ = ‖U‖ := by
  change ‖(memLp_indicator h U).toLp _‖ = ‖U‖
  rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict
    (measurableSet_boxSetND b3 L).nullMeasurableSet, restrict_μBox3 h]

/-- Zero extension `L²(Q_L; ℝ⁴) → L²(Q_{L'}; ℝ⁴)`. -/
def extA (h : L ≤ L') : H1Ambient L →L[ℝ] H1Ambient L' :=
  (extLM h).mkContinuous 1 fun U => by rw [one_mul, norm_extLM]

theorem norm_extA (h : L ≤ L') (U : H1Ambient L) : ‖extA h U‖ = ‖U‖ := norm_extLM h U

theorem coeFn_extA (h : L ≤ L') (U : H1Ambient L) :
    (extA h U : R3 → _) =ᵐ[μBox3 L'] (boxSetND b3 L).indicator U :=
  (memLp_indicator h U).coeFn_toLp

theorem restrA_extA (h : L ≤ L') (U : H1Ambient L) : restrA h (extA h U) = U := by
  refine Lp.ext ?_
  have h1 : ∀ᵐ x ∂(μBox3 L), (extA h U : R3 → _) x = (boxSetND b3 L).indicator U x := by
    have h2 := ae_restrict_of_ae (s := boxSetND b3 L) (coeFn_extA h U)
    rwa [restrict_μBox3 h] at h2
  filter_upwards [coeFn_restrA h (extA h U), h1,
    ae_restrict_mem (μ := volume) (measurableSet_boxSetND b3 L)] with x hx1 hx2 hx3
  rw [hx1, hx2, indicator_of_mem hx3]

end Extend

/-! ### Restriction of `H¹` functions -/

section RestrictH1

variable {L L' : ℝ}

theorem restrA_embH1 (h : L ≤ L') (hL : 0 < L) (hL' : 0 < L') {g : R3 → ℝ}
    (hg : ContDiff ℝ 1 g) :
    restrA h (embH1 L' hL' g hg : H1Ambient L') = (embH1 L hL g hg : H1Ambient L) := by
  refine Lp.ext ?_
  filter_upwards [coeFn_restrA h (embH1 L' hL' g hg : H1Ambient L'),
    ae_mono (μBox3_mono h) (memLp_two_μBox3_of_continuous L' (continuous_jet4 hg)).coeFn_toLp,
    (memLp_two_μBox3_of_continuous L (continuous_jet4 hg)).coeFn_toLp] with x h1 h2 h3
  exact h1.trans (h2.trans h3.symm)

/-- The restriction of an element of `H¹(Q_{L'})` lies in `H¹(Q_L)`. -/
theorem restrA_mem (h : L ≤ L') (hL : 0 < L) (u : H1Box3 L') :
    restrA h (u : H1Ambient L') ∈ H1Box3 L := by
  have hL' : 0 < L' := hL.trans_le h
  have hS : IsClosed {u : H1Box3 L' | restrA h (u : H1Ambient L') ∈ H1Box3 L} :=
    (isClosed_H1Box3 L).preimage ((restrA h).continuous.comp continuous_subtype_val)
  have hsub : {u : H1Box3 L' | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      u = embH1 L' hL' g (hg.of_le (by norm_num))} ⊆
      {u : H1Box3 L' | restrA h (u : H1Ambient L') ∈ H1Box3 L} := by
    rintro _ ⟨g, hg, rfl⟩
    change restrA h _ ∈ H1Box3 L
    rw [restrA_embH1 h hL hL']
    exact (embH1 L hL g _).2
  have hcl := closure_minimal hsub hS
  rw [Dense.closure_eq (BoxC2Dense3D.boxC2Dense L' hL')] at hcl
  exact hcl (mem_univ u)

/-- Restriction `H¹(Q_{L'}) → H¹(Q_L)`. -/
def restrH1 (h : L ≤ L') (hL : 0 < L) : H1Box3 L' →L[ℝ] H1Box3 L :=
  ((restrA h).comp (H1Box3 L').subtypeL).codRestrict (H1Box3 L) (restrA_mem h hL)

theorem restrH1_coe (h : L ≤ L') (hL : 0 < L) (u : H1Box3 L') :
    (restrH1 h hL u : H1Ambient L) = restrA h (u : H1Ambient L') := rfl

theorem restrH1_embH1 (h : L ≤ L') (hL : 0 < L) {g : R3 → ℝ} (hg : ContDiff ℝ 1 g) :
    restrH1 h hL (embH1 L' (hL.trans_le h) g hg) = embH1 L hL g hg :=
  Subtype.ext (restrA_embH1 h hL (hL.trans_le h) hg)

/-- The integrand of `h1AnisoBilin`. -/
def bilinDensity (A : AnisoMatR 3) (U V : EuclideanSpace ℝ (Fin 4)) (x : R3) : ℝ :=
  dotProduct (fun i : Fin 3 => U i.succ) ((A x).mulVec (fun j : Fin 3 => V j.succ))

theorem h1AnisoBilin_eq (L : ℝ) (A : AnisoMatR 3) (u v : H1Box3 L) :
    h1AnisoBilin L A u v = ∫ x, bilinDensity A (u.1 x) (v.1 x) x ∂(μBox3 L) := rfl

/-- If the energy density of `u, v` vanishes off `Q_L`, the energy on `Q_{L'}` is the energy of
the restrictions on `Q_L`. -/
theorem h1AnisoBilin_restr (h : L ≤ L') (hL : 0 < L) (A : AnisoMatR 3) (u v : H1Box3 L')
    (hz : ∀ᵐ x ∂(μBox3 L'), x ∉ boxSetND b3 L → bilinDensity A (u.1 x) (v.1 x) x = 0) :
    h1AnisoBilin L' A u v = h1AnisoBilin L A (restrH1 h hL u) (restrH1 h hL v) := by
  rw [h1AnisoBilin_eq, h1AnisoBilin_eq,
    ← setIntegral_eq_integral_of_ae_compl_eq_zero hz, restrict_μBox3 h]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_restrA h (u : H1Ambient L'), coeFn_restrA h (v : H1Ambient L')]
    with x h1 h2
  change _ = bilinDensity A ((restrA h (u : H1Ambient L')) x) ((restrA h (v : H1Ambient L')) x) x
  rw [h1, h2]

theorem bilinDensity_of_zero_mat (A : AnisoMatR 3) (U V : EuclideanSpace ℝ (Fin 4)) (x : R3)
    (hA : A x = 0) : bilinDensity A U V x = 0 := by
  simp [bilinDensity, hA]

theorem bilinDensity_of_grad_zero_right (A : AnisoMatR 3) (U V : EuclideanSpace ℝ (Fin 4))
    (x : R3) (hV : ∀ j : Fin 3, V j.succ = 0) : bilinDensity A U V x = 0 := by
  have h0 : (fun j : Fin 3 => V j.succ) = 0 := funext hV
  simp [bilinDensity, h0]

theorem bilinDensity_of_grad_zero_left (A : AnisoMatR 3) (U V : EuclideanSpace ℝ (Fin 4))
    (x : R3) (hU : ∀ j : Fin 3, U j.succ = 0) : bilinDensity A U V x = 0 := by
  simp [bilinDensity, hU]

end RestrictH1

/-! ### A smooth cube cutoff -/

section Cutoff

/-- A smooth cutoff for cubes: `1` where every `|x j| ≤ a`, `0` where some `|x j| ≥ b`. -/
def cubeCut (a b : ℝ) (ha : 0 < a) (hab : a < b) (x : R3) : ℝ :=
  ∏ j : Fin 3, (⟨a, b, ha, hab⟩ : ContDiffBump (0 : ℝ)) (x j)

variable {a b : ℝ} (ha : 0 < a) (hab : a < b)

theorem contDiff_cubeCut {n : ℕ∞} : ContDiff ℝ n (cubeCut a b ha hab) := by
  unfold cubeCut
  exact contDiff_prod fun j _ =>
    (ContDiffBump.contDiff _).comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff

theorem cubeCut_eq_one {x : R3} (hx : ∀ j, |x j| ≤ a) : cubeCut a b ha hab x = 1 := by
  unfold cubeCut
  refine Finset.prod_eq_one fun j _ => ContDiffBump.one_of_mem_closedBall _ ?_
  rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hx j

theorem cubeCut_eq_zero {x : R3} (hx : ∃ j, b ≤ |x j|) : cubeCut a b ha hab x = 0 := by
  obtain ⟨j, hj⟩ := hx
  unfold cubeCut
  refine Finset.prod_eq_zero (Finset.mem_univ j) (ContDiffBump.zero_of_le_dist _ ?_)
  rw [Real.dist_0_eq_abs]; exact hj

theorem cubeCut_nonneg (x : R3) : 0 ≤ cubeCut a b ha hab x :=
  Finset.prod_nonneg fun _ _ => ContDiffBump.nonneg _

theorem cubeCut_le_one (x : R3) : cubeCut a b ha hab x ≤ 1 :=
  Finset.prod_le_one₀ (fun _ _ => ContDiffBump.nonneg _) fun _ _ => ContDiffBump.le_one _

theorem hasCompactSupport_cubeCut : HasCompactSupport (cubeCut a b ha hab) := by
  refine HasCompactSupport.intro
    (CaroRogersMollifierDensity3D.isCompact_crClosedBox (2 * b)) fun x hx => ?_
  apply cubeCut_eq_zero
  simp only [CaroRogersMollifierDensity3D.crClosedBox, mem_ofPred_eq, not_forall, not_le] at hx
  obtain ⟨j, hj⟩ := hx
  exact ⟨j, by linarith⟩

theorem gradVec_cubeCut_eq_zero {x : R3} (hx : ∀ j, |x j| < a) (j : Fin 3) :
    gradVec (cubeCut a b ha hab) x j = 0 := by
  have hopen : IsOpen {y : R3 | ∀ j, |y j| < a} := by
    have : {y : R3 | ∀ j, |y j| < a} = ⋂ j : Fin 3, (fun y : R3 => |y j|) ⁻¹' Iio a := by
      ext y; simp
    rw [this]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_Iio.preimage (continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)
  have hev : cubeCut a b ha hab =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
    Filter.eventually_of_mem (hopen.mem_nhds hx) fun y hy =>
      cubeCut_eq_one ha hab fun j => (hy j).le
  simp [gradVec, hev.fderiv_eq]

theorem exists_gradVec_cubeCut_le :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x j, |gradVec (cubeCut a b ha hab) x j| ≤ M := by
  have hc : Continuous (fderiv ℝ (cubeCut a b ha hab)) :=
    (contDiff_cubeCut (n := 1) ha hab).continuous_fderiv (by norm_num)
  obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support ((hasCompactSupport_cubeCut ha hab).fderiv (𝕜 := ℝ))
  refine ⟨max C 0, le_max_right _ _, fun x j => ?_⟩
  rw [← Real.norm_eq_abs]
  calc ‖gradVec (cubeCut a b ha hab) x j‖
      ≤ ‖fderiv ℝ (cubeCut a b ha hab) x‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ (cubeCut a b ha hab) x).le_opNorm _
    _ ≤ max C 0 := by
        rw [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 j, mul_one]
        exact (hC x).trans (le_max_left _ _)

end Cutoff

/-! ### Zero extension of `H¹₀` functions -/

section ExtH10

open CaroRogersMollifierDensity3D (crBoxSet)

variable {L L' : ℝ}

theorem boxSetND_eq_crBoxSet (L : ℝ) : boxSetND b3 L = crBoxSet L := by
  ext x
  rw [mem_boxSetND_iff]
  change _ ↔ ∀ j, x j ∈ Ioc (-L / 2) (L / 2)
  exact forall_congr' fun j => mem_Ioc.symm

/-- A function vanishing on the faces of `Q_L` (`VanishesBoxBdryR`) vanishes at every point with
one coordinate `±L/2` and the others in `(-L/2, L/2]`. -/
theorem face_zero {e : R3 → ℝ} (hb : VanishesBoxBdryR L e) (x : R3)
    (hx : ∃ j, (x j = L / 2 ∨ x j = -L / 2) ∧ ∀ k, k ≠ j → x k ∈ Ioc (-L / 2) (L / 2)) :
    e x = 0 := by
  obtain ⟨j, hj, hk⟩ := hx
  set y : Fin 2 → ℝ := fun k => x (j.succAbove k)
  have hy : y ∈ boxCube 2 L := Set.mem_univ_pi.2 fun k => hk _ (Fin.succAbove_ne j k)
  have hxe : ∀ t, x j = t → x = boxPoint b3 j t y := fun t ht => by
    ext i
    refine Fin.succAboveCases j ?_ (fun k => ?_) i
    · rw [← BoxC2Dense3D.inner_b3 j (boxPoint b3 j t y), boxPoint_inner_same, ht]
    · rw [← BoxC2Dense3D.inner_b3 (j.succAbove k) (boxPoint b3 j t y),
        boxPoint_inner_succAbove]
  rcases hj with hj | hj
  · rw [hxe _ hj]; exact (hb j y hy).1
  · rw [hxe _ hj]; exact (hb j y hy).2

theorem fderiv_re_apply {u : R3 → ℂ} {x : R3} (hu : DifferentiableAt ℝ u x) (w : R3) :
    fderiv ℝ (fun y => (u y).re) x w = (fderiv ℝ u x w).re := by
  have h := Complex.reCLM.hasFDerivAt.comp x hu.hasFDerivAt
  rw [show (fun y => (u y).re) = Complex.reCLM ∘ u from rfl, h.fderiv]
  rfl

theorem fderiv_ofReal_apply {e : R3 → ℝ} {x : R3} (he : DifferentiableAt ℝ e x) (w : R3) :
    fderiv ℝ (fun y => (e y : ℂ)) x w = (fderiv ℝ e x w : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x he.hasFDerivAt
  rw [show (fun y => (e y : ℂ)) = Complex.ofRealCLM ∘ e from rfl, h.fderiv]
  rfl

theorem norm_le_sum_abs (v : EuclideanSpace ℝ (Fin 4)) : ‖v‖ ≤ ∑ k, |v k| := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp only [Real.norm_eq_abs, sq_abs, Fin.sum_univ_four]
  nlinarith [abs_nonneg (v 0), abs_nonneg (v 1), abs_nonneg (v 2), abs_nonneg (v 3),
    sq_abs (v 0), sq_abs (v 1), sq_abs (v 2), sq_abs (v 3)]

/-- **Smooth approximation of a zero extension.** A `C²` function vanishing on `∂Q_L`, extended by
zero, is within `ε` in `L²(Q_{L'}; ℝ⁴)` (value and gradient) of a `C²` function vanishing on
`∂Q_{L'}`: a cube cutoff times the real part of the mollification of
`CaroRogersMollifierDensity3D.exists_schwartz_H1_approx_box`. -/
theorem exists_smooth_approx (hL : 0 < L) (hLL : L < L') {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : R3 → ℝ, ∃ hg : ContDiff ℝ 2 g, VanishesBoxBdryR L' g ∧
      ‖extA hLL.le (embH1 L hL e (he.of_le (by norm_num)) : H1Ambient L) -
        (embH1 L' (hL.trans hLL) g (hg.of_le (by norm_num)) : H1Ambient L')‖ ≤ ε := by
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  set F : R3 → ℂ := fun x => (e x : ℂ) with hFdef
  have hF : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp he
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hbdry := CaroRogersMollifierDensity3D.hbdry_of_face hL hF.continuous
    (fun x hx => by simp [F, face_zero hb x hx])
  set a := L / 2 + (L' - L) / 6 with ha_def
  set b := L / 2 + (L' - L) / 3 with hb_def
  have ha : 0 < a := by rw [ha_def]; linarith
  have hab : a < b := by rw [ha_def, hb_def]; linarith
  set χ := cubeCut a b ha hab with hχ
  have hχs : ContDiff ℝ 2 χ := contDiff_cubeCut (n := 2) ha hab
  obtain ⟨M, hM0, hM⟩ := exists_gradVec_cubeCut_le ha hab
  set ε' := ε / (4 + 3 * M) with hε'_def
  have hε' : 0 < ε' := by positivity
  obtain ⟨u, -, hu0, hu1⟩ := CaroRogersMollifierDensity3D.exists_schwartz_H1_approx_box hL hL
    (by nlinarith) hF1 hbdry hε'
  have hus : ContDiff ℝ 2 (fun x => u x) := u.smooth 2
  have hur : ContDiff ℝ 2 (fun x => (u x).re) := Complex.reCLM.contDiff.comp hus
  set g : R3 → ℝ := fun x => χ x * (u x).re with hg_def
  have hg : ContDiff ℝ 2 g := hχs.mul hur
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by norm_num)
  refine ⟨g, hg, ?_, ?_⟩
  · intro j y _
    have hp : ∀ t, boxPoint b3 j t y j = t := fun t => by
      rw [← BoxC2Dense3D.inner_b3, boxPoint_inner_same]
    have h1 : b ≤ |L' / 2| := by rw [abs_of_pos (by linarith)]; rw [hb_def]; linarith
    have h2 : b ≤ |-L' / 2| := by
      rw [neg_div, abs_neg, abs_of_pos (by linarith)]; rw [hb_def]; linarith
    constructor
    · simp only [g]
      rw [show χ _ = 0 from cubeCut_eq_zero ha hab ⟨j, by rw [hp]; exact h1⟩, zero_mul]
    · simp only [g]
      rw [show χ _ = 0 from cubeCut_eq_zero ha hab ⟨j, by rw [hp]; exact h2⟩, zero_mul]
  -- the pointwise difference
  set α : R3 → ℂ := (crBoxSet L).indicator F - fun x => u x with hα
  set β : Fin 3 → R3 → ℂ := fun j => (crBoxSet L).indicator
    (fun x => fderiv ℝ F x (EuclideanSpace.single j 1)) -
      fun x => fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1) with hβ
  set D : R3 → EuclideanSpace ℝ (Fin 4) := (boxSetND b3 L).indicator (jet4 e) - jet4 g with hD
  set B : R3 → ℝ := fun x => (1 + 3 * M) * ‖α x‖ + ∑ j, ‖β j x‖ with hB
  have hQ : ∀ x, x ∈ boxSetND b3 L ↔ x ∈ crBoxSet L := fun x => by rw [boxSetND_eq_crBoxSet]
  have hpt : ∀ x, ‖D x‖ ≤ B x := by
    intro x
    have hcomp0 : |D x 0| ≤ ‖α x‖ := by
      by_cases hx : x ∈ boxSetND b3 L
      · have hχ1 : χ x = 1 := cubeCut_eq_one ha hab fun j => by
          have := (mem_boxSetND_iff.1 hx) j
          rw [abs_le]; constructor <;> linarith [this.1, this.2]
        have : D x 0 = (α x).re := by
          simp [hD, hα, indicator_of_mem hx, indicator_of_mem ((hQ x).1 hx), jet4, g, hχ1, F]
        rw [this]; exact Complex.abs_re_le_norm _
      · have : D x 0 = -(χ x * (u x).re) := by
          simp [hD, indicator_of_notMem hx, jet4, g]
        have hα' : α x = -u x := by
          simp [hα, indicator_of_notMem (fun h => hx ((hQ x).2 h))]
        rw [this, hα', norm_neg, abs_neg, abs_mul, abs_of_nonneg (cubeCut_nonneg ha hab x)]
        calc χ x * |(u x).re| ≤ 1 * ‖u x‖ := by
              gcongr
              · exact cubeCut_le_one ha hab x
              · exact Complex.abs_re_le_norm _
          _ = ‖u x‖ := one_mul _
    have hgrad : ∀ j : Fin 3, gradVec g x j =
        χ x * (fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1)).re +
          (u x).re * gradVec χ x j := by
      intro j
      have hd := fderiv_mul (hχs.differentiable (by norm_num) x)
        (hur.differentiable (by norm_num) x)
      simp only [gradVec, g]
      change fderiv ℝ (χ * fun x => (u x).re) x _ = _
      rw [hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
        ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul,
        fderiv_re_apply (hus.differentiable (by norm_num) x)]
    have hcompj : ∀ j : Fin 3, |D x j.succ| ≤ M * ‖α x‖ + ‖β j x‖ := by
      intro j
      by_cases hx : x ∈ boxSetND b3 L
      · have hlt : ∀ i, |x i| < a := fun i => by
          have := (mem_boxSetND_iff.1 hx) i
          rw [abs_lt]; constructor <;> linarith [this.1, this.2]
        have hχ1 : χ x = 1 := cubeCut_eq_one ha hab fun i => (hlt i).le
        have h0 : gradVec χ x j = 0 := gradVec_cubeCut_eq_zero ha hab hlt j
        have : D x j.succ = (β j x).re := by
          simp only [hD, hβ, Pi.sub_apply, indicator_of_mem hx, indicator_of_mem ((hQ x).1 hx)]
          change gradVec e x j - gradVec g x j = _
          rw [hgrad j, hχ1, h0, hFdef, fderiv_ofReal_apply (he1.differentiable one_ne_zero x)]
          simp [gradVec]
        rw [this]
        exact (Complex.abs_re_le_norm _).trans (le_add_of_nonneg_left (by positivity))
      · have hα' : α x = -u x := by
          simp [hα, indicator_of_notMem (fun h => hx ((hQ x).2 h))]
        have hβ' : β j x = -fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1) := by
          simp [hβ, indicator_of_notMem (fun h => hx ((hQ x).2 h))]
        have : D x j.succ = -gradVec g x j := by
          simp only [hD, Pi.sub_apply, indicator_of_notMem hx]
          change 0 - gradVec g x j = _
          ring
        rw [this, abs_neg, hgrad j, hα', hβ', norm_neg, norm_neg]
        calc |χ x * (fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1)).re +
              (u x).re * gradVec χ x j|
            ≤ |χ x * (fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1)).re| +
              |(u x).re * gradVec χ x j| := abs_add_le _ _
          _ ≤ 1 * ‖fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1)‖ + ‖u x‖ * M := by
              rw [abs_mul, abs_mul, abs_of_nonneg (cubeCut_nonneg ha hab x)]
              gcongr
              · exact cubeCut_le_one ha hab x
              · exact Complex.abs_re_le_norm _
              · exact Complex.abs_re_le_norm _
              · exact hM x j
          _ = M * ‖u x‖ + ‖fderiv ℝ (fun x => u x) x (EuclideanSpace.single j 1)‖ := by ring
    calc ‖D x‖ ≤ ∑ k, |D x k| := norm_le_sum_abs _
      _ = |D x 0| + ∑ j : Fin 3, |D x j.succ| := Fin.sum_univ_succ _
      _ ≤ ‖α x‖ + ∑ j : Fin 3, (M * ‖α x‖ + ‖β j x‖) := by
          exact add_le_add hcomp0 (Finset.sum_le_sum fun j _ => hcompj j)
      _ = B x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp only [hB, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  -- the `H¹` difference is `D` almost everywhere
  have hUe' : ∀ᵐ x ∂(μBox3 L'), x ∈ boxSetND b3 L →
      ((embH1 L hL e he1 : H1Ambient L) : R3 → _) x = jet4 e x := by
    rw [← ae_restrict_iff' (measurableSet_boxSetND b3 L), restrict_μBox3 hLL.le]
    exact (memLp_two_μBox3_of_continuous L (continuous_jet4 he1)).coeFn_toLp
  have hae : ((extA hLL.le (embH1 L hL e he1 : H1Ambient L) -
      (embH1 L' (hL.trans hLL) g hg1 : H1Ambient L') : H1Ambient L') : R3 → _) =ᵐ[μBox3 L'] D := by
    filter_upwards [Lp.coeFn_sub (extA hLL.le (embH1 L hL e he1 : H1Ambient L))
        (embH1 L' (hL.trans hLL) g hg1 : H1Ambient L'),
      coeFn_extA hLL.le (embH1 L hL e he1 : H1Ambient L),
      (memLp_two_μBox3_of_continuous L' (continuous_jet4 hg1)).coeFn_toLp, hUe']
      with x h1 h2 h3 h4
    rw [h1, Pi.sub_apply, h2]
    change _ - ((memLp_two_μBox3_of_continuous L' (continuous_jet4 hg1)).toLp (jet4 g)) x = _
    rw [h3]
    by_cases hx : x ∈ boxSetND b3 L
    · simp [hD, indicator_of_mem hx, h4 hx]
    · simp [hD, indicator_of_notMem hx]
  -- measurability
  have hS : MeasurableSet (crBoxSet L) := boxSetND_eq_crBoxSet L ▸ measurableSet_boxSetND b3 L
  have hαM : Measurable α :=
    (hF.continuous.measurable.indicator hS).sub u.continuous.measurable
  have hβM : ∀ j, Measurable (β j) := fun j =>
    (((hF1.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable.indicator
      hS).sub ((hus.continuous_fderiv (by norm_num)).clm_apply continuous_const).measurable
  have hα2 : eLpNorm α 2 volume ≤ ENNReal.ofReal ε' := hu0
  have hβ2 : ∀ j, eLpNorm (β j) 2 volume ≤ ENNReal.ofReal ε' := fun j => by
    have h := hu1 (EuclideanSpace.single j 1)
    rwa [(EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 j, mul_one] at h
  have hc0 : (0 : ℝ) ≤ 1 + 3 * M := by positivity
  have hB1 : eLpNorm (fun x => (1 + 3 * M) * ‖α x‖) 2 volume ≤
      ENNReal.ofReal ((1 + 3 * M) * ε') := by
    rw [show (fun x => (1 + 3 * M) * ‖α x‖) = (1 + 3 * M) • fun x => ‖α x‖ from rfl,
      eLpNorm_const_smul, eLpNorm_norm _ hαM.aestronglyMeasurable, Real.enorm_eq_ofReal hc0, ENNReal.ofReal_mul hc0]
    gcongr
  have hB2 : eLpNorm (fun x => ∑ j, ‖β j x‖) 2 volume ≤ ENNReal.ofReal (3 * ε') := by
    rw [show (fun x => ∑ j, ‖β j x‖) = ∑ j : Fin 3, fun x => ‖β j x‖ by ext x; simp]
    refine (eLpNorm_sum_le (by norm_num)).trans ?_
    calc ∑ j : Fin 3, eLpNorm (fun x => ‖β j x‖) 2 volume
        ≤ ∑ _j : Fin 3, ENNReal.ofReal ε' :=
          Finset.sum_le_sum fun j _ => by
            rw [eLpNorm_norm _ (hβM j).aestronglyMeasurable]; exact hβ2 j
      _ = ENNReal.ofReal (3 * ε') := by
          rw [ENNReal.ofReal_mul (by norm_num)]
          simp [Finset.sum_const, nsmul_eq_mul]
  have hBn : eLpNorm B 2 volume ≤ ENNReal.ofReal ε := by
    calc eLpNorm B 2 volume ≤ eLpNorm (fun x => (1 + 3 * M) * ‖α x‖) 2 volume +
          eLpNorm (fun x => ∑ j, ‖β j x‖) 2 volume :=
          eLpNorm_add_le (f := fun x => (1 + 3 * M) * ‖α x‖) (g := fun x => ∑ j, ‖β j x‖)
            (by norm_num)
      _ ≤ ENNReal.ofReal ((1 + 3 * M) * ε') + ENNReal.ofReal (3 * ε') := add_le_add hB1 hB2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          rw [hε'_def]
          field_simp
          ring
  rw [Lp.norm_def, eLpNorm_congr_ae hae]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ?_
  calc eLpNorm D 2 (μBox3 L') ≤ eLpNorm B 2 (μBox3 L') :=
        eLpNorm_mono (((continuous_jet4 he1).measurable.indicator
          (measurableSet_boxSetND b3 L)).sub (continuous_jet4 hg1).measurable).aestronglyMeasurable
          fun x => by rw [Real.norm_eq_abs (B x)]; exact (hpt x).trans (le_abs_self _)
    _ ≤ eLpNorm B 2 volume := eLpNorm_mono_measure _ Measure.restrict_le_self
    _ ≤ _ := hBn

/-- `H¹₀(Q_{L'})` as a closed subset of the ambient space `L²(Q_{L'}; ℝ⁴)`. -/
theorem isClosed_H10_ambient (hL' : 0 < L') :
    IsClosed (Subtype.val '' (H10Box3 L' hL' : Set (H1Box3 L'))) :=
  (isClosed_H1Box3 L').isClosedEmbedding_subtypeVal.isClosedMap _ (isClosed_H10Box3 L' hL')

/-- **Zero extension maps `H¹₀(Q_L)` into `H¹₀(Q_{L'})`.** -/
theorem extA_mem_H10_image (hL : 0 < L) (hLL : L < L') {e : H1Box3 L} (he : e ∈ H10Box3 L hL) :
    extA hLL.le (e : H1Ambient L) ∈
      Subtype.val '' (H10Box3 L' (hL.trans hLL) : Set (H1Box3 L')) := by
  have hT := isClosed_H10_ambient (hL.trans hLL)
  refine H10Box3_closed_prop hL (P := fun u : H1Box3 L =>
      extA hLL.le (u : H1Ambient L) ∈
        Subtype.val '' (H10Box3 L' (hL.trans hLL) : Set (H1Box3 L')))
    (hT.preimage ((extA hLL.le).continuous.comp continuous_subtype_val)) (fun e he hb => ?_) e he
  rw [← hT.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨g, hg, hgb, hgε⟩ := exists_smooth_approx hL hLL he hb (half_pos hε)
  refine ⟨_, ⟨_, embH1_mem_H10Box3 (hL.trans hLL) hg hgb, rfl⟩, ?_⟩
  rw [dist_eq_norm]
  exact hgε.trans_lt (half_lt_self hε)

theorem extA_mem_H1 (hL : 0 < L) (hLL : L < L') {e : H1Box3 L} (he : e ∈ H10Box3 L hL) :
    extA hLL.le (e : H1Ambient L) ∈ H1Box3 L' := by
  obtain ⟨e', -, he'⟩ := extA_mem_H10_image hL hLL he
  exact he' ▸ e'.2

/-- Zero extension `H¹₀(Q_L) → H¹(Q_{L'})`. -/
def extH10 (hL : 0 < L) (hLL : L < L') : H10Box3 L hL →L[ℝ] H1Box3 L' :=
  ((extA hLL.le).comp ((H1Box3 L).subtypeL.comp (H10Box3 L hL).subtypeL)).codRestrict
    (H1Box3 L') fun e => extA_mem_H1 hL hLL e.2

theorem extH10_coe (hL : 0 < L) (hLL : L < L') (e : H10Box3 L hL) :
    (extH10 hL hLL e : H1Ambient L') = extA hLL.le ((e : H1Box3 L) : H1Ambient L) := rfl

theorem extH10_mem (hL : 0 < L) (hLL : L < L') (e : H10Box3 L hL) :
    extH10 hL hLL e ∈ H10Box3 L' (hL.trans hLL) := by
  obtain ⟨e', he'1, he'2⟩ := extA_mem_H10_image hL hLL e.2
  have : e' = extH10 hL hLL e := Subtype.ext he'2
  exact this ▸ he'1

theorem restrH1_extH10 (hL : 0 < L) (hLL : L < L') (e : H10Box3 L hL) :
    restrH1 hLL.le hL (extH10 hL hLL e) = e :=
  Subtype.ext (restrA_extA hLL.le _)

/-- Off `Q_L` the zero extension has zero gradient. -/
theorem ae_extH10_grad_zero (hL : 0 < L) (hLL : L < L') (e : H10Box3 L hL) :
    ∀ᵐ x ∂(μBox3 L'), x ∉ boxSetND b3 L →
      ∀ j : Fin 3, ((extH10 hL hLL e).1 x : EuclideanSpace ℝ (Fin 4)) j.succ = 0 := by
  filter_upwards [coeFn_extA hLL.le ((e : H1Box3 L) : H1Ambient L)] with x hx hxQ j
  change (extA hLL.le ((e : H1Box3 L) : H1Ambient L) x) j.succ = 0
  rw [hx, indicator_of_notMem hxQ]
  rfl

/-- Testing on `Q_{L'}` against a zero extension is testing on `Q_L`. -/
theorem h1AnisoBilin_extH10_right (hL : 0 < L) (hLL : L < L') (A : AnisoMatR 3)
    (u : H1Box3 L') (e : H10Box3 L hL) :
    h1AnisoBilin L' A u (extH10 hL hLL e) = h1AnisoBilin L A (restrH1 hLL.le hL u) e := by
  rw [h1AnisoBilin_restr hLL.le hL A u _ ?_, restrH1_extH10]
  filter_upwards [ae_extH10_grad_zero hL hLL e] with x hx hxQ
  exact bilinDensity_of_grad_zero_right _ _ _ _ (hx hxQ)

theorem h1AnisoBilin_extH10_left (hL : 0 < L) (hLL : L < L') (A : AnisoMatR 3)
    (u : H1Box3 L') (e : H10Box3 L hL) :
    h1AnisoBilin L' A (extH10 hL hLL e) u = h1AnisoBilin L A e (restrH1 hLL.le hL u) := by
  rw [h1AnisoBilin_restr hLL.le hL A _ u ?_, restrH1_extH10]
  filter_upwards [ae_extH10_grad_zero hL hLL e] with x hx hxQ
  exact bilinDensity_of_grad_zero_left _ _ _ _ (hx hxQ)

/-- A weak `A`-solution on `Q_{L'}` restricts to a weak `A`-solution on `Q_L`. -/
theorem restrH1_harmonic (hL : 0 < L) (hLL : L < L') (A : AnisoMatR 3) {u : H1Box3 L'}
    (hu : ∀ e ∈ H10Box3 L' (hL.trans hLL), h1AnisoBilin L' A u e = 0) :
    ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A (restrH1 hLL.le hL u) e = 0 := fun e he => by
  rw [← h1AnisoBilin_extH10_right hL hLL A u ⟨e, he⟩]
  exact hu _ (extH10_mem hL hLL ⟨e, he⟩)

end ExtH10

/-! ### The gauge energy identity (paper §2b) -/

section Energy

/-- The constant conductivity `1`. -/
def oneMat : AnisoMatR 3 := fun _ => 1

theorem oneMat_cont : ∀ i j : Fin 3, Continuous fun x => oneMat x i j :=
  fun _ _ => continuous_const

theorem isAnisoElliptic_oneMat : IsAnisoElliptic 1 1 oneMat := fun x => by
  refine ⟨Matrix.isSymm_one, fun v => ?_⟩
  have : dotProduct v ((oneMat x).mulVec v) = ∑ i, v i ^ 2 := by
    simp [oneMat, dotProduct, sq]
  rw [this]; constructor <;> linarith

theorem isAnisoElliptic_oneMat' : IsAnisoElliptic (1 / 2) 2 oneMat :=
  elliptic_mono isAnisoElliptic_oneMat (by norm_num) (by norm_num)

theorem norm_restrH1_le {L L' : ℝ} (h : L ≤ L') (hL : 0 < L) (u : H1Box3 L') :
    ‖restrH1 h hL u‖ ≤ ‖u‖ :=
  norm_restrLM_le h (u : H1Ambient L')

/-- **Step 3.** The coordinate function `x_j` is weakly harmonic: `∫ ∇x_j · ∇ψ = 0` for
`ψ ∈ H¹₀`. -/
theorem coord_harmonic {L : ℝ} (hL : 0 < L) (j : Fin 3) :
    ∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L oneMat (embH1 L hL (coordFn j) (contDiff_coordFn j)) e = 0 := by
  intro e he
  have h := h1AnisoBilin_embH1_eq_neg_div hL (by norm_num : (0 : ℝ) < 1)
    (A := oneMat) (fun _ _ => contDiff_const) isAnisoElliptic_oneMat
    (contDiff_coordFn j (n := 2)) he
  have hdiv : ∀ x, divAnisoOpR oneMat (coordFn j) x = 0 := fun x => by
    have hg : ∀ k z, gradVec (coordFn j) z k = (EuclideanSpace.single k (1 : ℝ) : R3) j :=
      fun k z => by
        have : fderiv ℝ (coordFn j) z = (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) :=
          (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).fderiv
        simp only [gradVec, this]
        rfl
    unfold divAnisoOpR
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun k _ => ?_
    simp only [hg, oneMat]
    simp
  simpa [hdiv] using h

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

theorem lt_succ (L : ℝ) : L < L + 1 := by linarith

/-- The `1`-harmonic Dirichlet lift, on `Q_L`, of the restriction of the corrector `v_j`. -/
def corrLift (j : Fin 3) : H1Box3 L :=
  weakAnisoDirichletLift hL (by norm_num : (0 : ℝ) < 1 / 2) oneMat_cont isAnisoElliptic_oneMat'
    (restrH1 (lt_succ L).le hL (dirCorr hL hPc hE j))

/-- `w = r v_j − (its harmonic lift) ∈ H¹₀(Q_L)`. -/
def corrW (j : Fin 3) : H10Box3 L hL :=
  ⟨restrH1 (lt_succ L).le hL (dirCorr hL hPc hE j) - corrLift hL hPc hE j, by
    have h := weakAnisoDirichletLift_sub_mem hL (by norm_num : (0 : ℝ) < 1 / 2) oneMat_cont
      isAnisoElliptic_oneMat' (restrH1 (lt_succ L).le hL (dirCorr hL hPc hE j))
    have := (H10Box3 L hL).neg_mem h
    rwa [neg_sub] at this⟩

/-- **Step 4.** `ψ_j = v_j − ext w ∈ H¹₀(Q_{L+1})`. -/
def gaugePsi (j : Fin 3) : H1Box3 (L + 1) :=
  dirCorr hL hPc hE j - extH10 hL (lt_succ L) (corrW hL hPc hE j)

theorem gaugePsi_mem (j : Fin 3) : gaugePsi hL hPc hE j ∈ H10Box3 (L + 1) (pos_succ hL) :=
  (H10Box3 (L + 1) (pos_succ hL)).sub_mem (dirCorr_mem hL hPc hE j)
    (extH10_mem hL (lt_succ L) (corrW hL hPc hE j))

theorem restrH1_gaugePsi (j : Fin 3) :
    restrH1 (lt_succ L).le hL (gaugePsi hL hPc hE j) = corrLift hL hPc hE j := by
  rw [gaugePsi, map_sub, restrH1_extH10]
  exact sub_sub_cancel _ _

/-- Off `Q_L`, `ψ_j = v_j` almost everywhere (value and gradient). -/
theorem ae_gaugePsi_eq (j : Fin 3) :
    ∀ᵐ x ∂(μBox3 (L + 1)), x ∉ boxSetND b3 L →
      ((gaugePsi hL hPc hE j).1 x : EuclideanSpace ℝ (Fin 4)) = (dirCorr hL hPc hE j).1 x := by
  filter_upwards [Lp.coeFn_sub ((dirCorr hL hPc hE j : H1Box3 (L + 1)) : H1Ambient (L + 1))
      ((extH10 hL (lt_succ L) (corrW hL hPc hE j) : H1Box3 (L + 1)) : H1Ambient (L + 1)),
    coeFn_extA (lt_succ L).le (((corrW hL hPc hE j : H10Box3 L hL) : H1Box3 L) : H1Ambient L)]
    with x h1 h2 hx
  change (((dirCorr hL hPc hE j : H1Box3 (L + 1)) : H1Ambient (L + 1)) -
    ((extH10 hL (lt_succ L) (corrW hL hPc hE j) : H1Box3 (L + 1)) : H1Ambient (L + 1))) x = _
  rw [h1, Pi.sub_apply, extH10_coe, h2, indicator_of_notMem hx, sub_zero]

/-- **Step 5, energy identity (paper 2b).** `‖∇ψ_j‖² = -∫_Q P ∇Y_j · ∇ψ_j`, written with the
harmonic lift (`= ψ_j` on `Q_L`). -/
theorem gaugePsi_energy (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) (j : Fin 3) :
    h1AnisoBilin (L + 1) oneMat (gaugePsi hL hPc hE j) (gaugePsi hL hPc hE j) =
      -h1AnisoBilin L (fun x => (1 + P x) - oneMat x)
        (restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j)) (corrLift hL hPc hE j) := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  set ψ := gaugePsi hL hPc hE j with hψ
  have hψm := gaugePsi_mem hL hPc hE j
  set w := corrW hL hPc hE j
  have h1 : h1AnisoBilin (L + 1) oneMat ψ ψ = h1AnisoBilin (L + 1) oneMat (dirCorr hL hPc hE j) ψ -
      h1AnisoBilin (L + 1) oneMat (extH10 hL (lt_succ L) w) ψ :=
    h1AnisoBilin_sub_left hc oneMat_cont isAnisoElliptic_oneMat' _ _ ψ
  have h2 : h1AnisoBilin (L + 1) oneMat (extH10 hL (lt_succ L) w) ψ = 0 := by
    rw [h1AnisoBilin_extH10_left, hψ, restrH1_gaugePsi,
      h1AnisoBilin_symm (A := oneMat) (fun _ => Matrix.isSymm_one)]
    exact weakAnisoDirichletLift_harmonic hL hc oneMat_cont isAnisoElliptic_oneMat' _ _ w.2
  have h3 : h1AnisoBilin (L + 1) oneMat (dirCorr hL hPc hE j) ψ =
      h1AnisoBilin (L + 1) oneMat (dirCoord hL hPc hE j) ψ -
        h1AnisoBilin (L + 1) oneMat
          (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)) ψ :=
    h1AnisoBilin_sub_left hc oneMat_cont isAnisoElliptic_oneMat' _ _ ψ
  have h4 := coord_harmonic (pos_succ hL) j ψ hψm
  have h5 := dirCoord_harmonic hL hPc hE j ψ hψm
  have h6 := h1AnisoBilin_sub_mat (L := L + 1) hc hPc oneMat_cont hE isAnisoElliptic_oneMat'
    (dirCoord hL hPc hE j) ψ
  have h7 : h1AnisoBilin (L + 1) (fun x => (1 + P x) - oneMat x) (dirCoord hL hPc hE j) ψ =
      h1AnisoBilin L (fun x => (1 + P x) - oneMat x)
        (restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j)) (corrLift hL hPc hE j) := by
    rw [h1AnisoBilin_restr (lt_succ L).le hL _ _ _ ?_, hψ, restrH1_gaugePsi]
    exact Eventually.of_forall fun x hx =>
      bilinDensity_of_zero_mat _ _ _ x (by simp [oneMat, hP0 x hx])
  linarith

/-- **Step 5, the bound (paper (2.1)).** If the data of `1 + P` and `1` on `Q_L` are `ε`-close,
then `‖ψ_j‖_{H¹(Q_{L+1})} ≤ (1 + (L+1)²/12) ε ‖Y_j‖_{H¹(Q_L)}`. -/
theorem norm_gaugePsi_le (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc oneMat_cont hE isAnisoElliptic_oneMat' ε)
    (j : Fin 3) :
    ‖gaugePsi hL hPc hE j‖ ≤
      (1 + (L + 1) ^ 2 / 12) * ε * ‖restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j)‖ := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  set ψ := gaugePsi hL hPc hE j with hψ
  set R := ‖restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j)‖
  set N := ‖ψ‖
  set K := 1 + (L + 1) ^ 2 / 12 with hK
  have hu := restrH1_harmonic hL (lt_succ L) _ (dirCoord_harmonic hL hPc hE j)
  have hv := weakAnisoDirichletLift_harmonic hL hc oneMat_cont isAnisoElliptic_oneMat'
    (restrH1 (lt_succ L).le hL (dirCorr hL hPc hE j))
  have hgv := dtnGap_of_solutions' hL hc hPc oneMat_cont hE isAnisoElliptic_oneMat' hu hv
  have hlift : ‖corrLift hL hPc hE j‖ ≤ N := by
    rw [← restrH1_gaugePsi]; exact norm_restrH1_le _ hL _
  have hE' : |h1AnisoBilin (L + 1) oneMat ψ ψ| ≤ ε * R * N := by
    rw [gaugePsi_energy hL hPc hE hP0 j, abs_neg]
    have := hgap (restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j))
      (weakAnisoDirichletLift hL hc oneMat_cont isAnisoElliptic_oneMat'
        (restrH1 (lt_succ L).le hL (dirCorr hL hPc hE j)))
    rw [hgv] at this
    exact this.trans (mul_le_mul_of_nonneg_left hlift (by positivity))
  have hG := h1AnisoBilin_ge_elliptic (L := L + 1) one_pos oneMat_cont isAnisoElliptic_oneMat ψ
  have hN := h10_norm_sq_le_grad (pos_succ hL) (gaugePsi_mem hL hPc hE j)
  have hG0 : 0 ≤ h1GradNormSq (L + 1) ψ := sq_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hR0 : 0 ≤ R := norm_nonneg _
  have hN0 : 0 ≤ N := norm_nonneg _
  have key : N ^ 2 ≤ K * ε * R * N := by
    calc N ^ 2 ≤ K * h1GradNormSq (L + 1) ψ := hN
      _ ≤ K * (ε * R * N) := by
          gcongr
          linarith [le_abs_self (h1AnisoBilin (L + 1) oneMat ψ ψ)]
      _ = K * ε * R * N := by ring
  rcases hN0.eq_or_lt with h0 | hpos
  · rw [← h0]; positivity
  · nlinarith

end Energy

/-! ### Interior bounds for the corrector off the cube (paper §2c) -/

section Interior

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

theorem fderiv_eq_zero_of_notMem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) :
    fderiv ℝ φ x = 0 := by
  by_contra h
  exact hx (support_fderiv_subset ℝ (f := φ) h)

theorem gradVec_eq_zero_of_notMem_tsupport {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ)
    (i : Fin 3) : gradVec φ x i = 0 := by
  simp [gradVec, fderiv_eq_zero_of_notMem_tsupport hx]

theorem bilinDensity_oneMat (U V : EuclideanSpace ℝ (Fin 4)) (x : R3) :
    bilinDensity oneMat U V x = ∑ i : Fin 3, U i.succ * V i.succ := by
  simp [bilinDensity, oneMat, dotProduct]

/-- **Weak harmonicity off the cube.** If `w` represents `v_j` on `Q_{L+3/4}` and the ball
`B(x₀, r)` lies in `Q_{L+3/4}` away from `Q_L`, then `w` is weakly harmonic on the ball. -/
theorem weak_harmonic_ball (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) (j : Fin 3)
    {w : R3 → ℝ}
    (hw : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x)
    {x₀ : R3} {r : ℝ} (hsub : Metric.ball x₀ r ⊆ boxSetND b3 (L + 3 / 4))
    (hout : ∀ y ∈ Metric.ball x₀ r, y ∉ boxSetND b3 L)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφs : tsupport φ ⊆ Metric.ball x₀ r) :
    ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0 := by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hsub1 : boxSetND b3 (L + 3 / 4) ⊆ boxSetND b3 (L + 1) := boxSetND_mono (by linarith)
  -- `φ` vanishes on `∂Q_{L+1}`
  have hb : VanishesBoxBdryR (L + 1) φ := by
    intro k y _
    have hp : ∀ t, (boxPoint b3 k t y) k = t := fun t => by
      rw [← BoxC2Dense3D.inner_b3, boxPoint_inner_same]
    have hz : ∀ t, (t = (L + 1) / 2 ∨ t = -(L + 1) / 2) → φ (boxPoint b3 k t y) = 0 := by
      intro t ht
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have h1 := mem_boxSetND_iff.1 (hsub (hφs hmem)) k
      rw [hp] at h1
      rcases ht with rfl | rfl <;> linarith [h1.1, h1.2]
    exact ⟨hz _ (Or.inl rfl), hz _ (Or.inr rfl)⟩
  set e := embH1 (L + 1) (pos_succ hL) φ (hφ2.of_le (by norm_num))
  have he : e ∈ H10Box3 (L + 1) (pos_succ hL) := embH1_mem_H10Box3 (pos_succ hL) hφ2 hb
  have hje : ∀ᵐ x ∂(μBox3 (L + 1)), (e.1 x : EuclideanSpace ℝ (Fin 4)) = jet4 φ x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 (hφ2.of_le (by norm_num)))).coeFn_toLp
  -- off the support of `φ` its jet vanishes; on it, `P = 0`
  have hjz : ∀ x, x ∉ tsupport φ → ∀ i : Fin 3, (jet4 φ x) i.succ = 0 := fun x hx i => by
    simp [jet4, gradVec_eq_zero_of_notMem_tsupport hx]
  have h5 := dirCoord_harmonic hL hPc hE j e he
  have h4 := coord_harmonic (pos_succ hL) j e he
  have h6 := h1AnisoBilin_sub_mat (L := L + 1) hc hPc oneMat_cont hE isAnisoElliptic_oneMat'
    (dirCoord hL hPc hE j) e
  have h7 : h1AnisoBilin (L + 1) (fun x => (1 + P x) - oneMat x) (dirCoord hL hPc hE j) e = 0 := by
    rw [h1AnisoBilin_eq]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hje] with x hx
    by_cases hxs : x ∈ tsupport φ
    · exact bilinDensity_of_zero_mat _ _ _ x (by
        simp [oneMat, hP0 x (hout x (hφs hxs))])
    · exact bilinDensity_of_grad_zero_right _ _ _ x fun i => by rw [hx]; exact hjz x hxs i
  have h3 : h1AnisoBilin (L + 1) oneMat (dirCorr hL hPc hE j) e =
      h1AnisoBilin (L + 1) oneMat (dirCoord hL hPc hE j) e -
        h1AnisoBilin (L + 1) oneMat
          (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)) e :=
    h1AnisoBilin_sub_left hc oneMat_cont isAnisoElliptic_oneMat' _ _ e
  have hv0 : h1AnisoBilin (L + 1) oneMat (dirCorr hL hPc hE j) e = 0 := by linarith
  -- rewrite the energy as an integral over `ℝ³`
  have hw' : ∀ᵐ x ∂(μBox3 (L + 1)), x ∈ boxSetND b3 (L + 3 / 4) →
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x := by
    rw [← ae_restrict_iff' (measurableSet_boxSetND b3 _), restrict_μBox3 (by linarith)]
    exact hw
  rw [h1AnisoBilin_eq] at hv0
  rw [← hv0, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := boxSetND b3 (L + 1)) fun x hx => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [hje, hw'] with x hx1 hx2
    rw [bilinDensity_oneMat, hx1]
    by_cases hxs : x ∈ tsupport φ
    · rw [hx2 (hsub (hφs hxs))]
      simp [jet4]
    · simp [jet4, gradVec_eq_zero_of_notMem_tsupport hxs]
  · have hxs : x ∉ tsupport φ := fun h => hx (hsub1 (hsub (hφs h)))
    simp [gradVec_eq_zero_of_notMem_tsupport hxs]

theorem norm_sq_eq_integral {L : ℝ} (u : H1Box3 L) :
    ‖u‖ ^ 2 = ∫ x, ‖(u.1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂(μBox3 L) := by
  change ‖u.1‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

theorem integrable_norm_sq {L : ℝ} (u : H1Box3 L) :
    Integrable (fun x => ‖(u.1 x : EuclideanSpace ℝ (Fin 4))‖ ^ 2) (μBox3 L) :=
  (L2.integrable_inner (𝕜 := ℝ) u.1 u.1).congr
    (Eventually.of_forall fun x => real_inner_self_eq_norm_sq _)

/-- The `L²` mass of `w` on a ball off the cube is at most `‖ψ_j‖²`. -/
theorem integral_ball_sq_le (j : Fin 3) {w : R3 → ℝ}
    (hw : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x)
    {x₀ : R3} {r : ℝ} (hsub : Metric.ball x₀ r ⊆ boxSetND b3 (L + 3 / 4))
    (hout : ∀ y ∈ Metric.ball x₀ r, y ∉ boxSetND b3 L) :
    ∫ y in Metric.ball x₀ r, w y ^ 2 ≤ ‖gaugePsi hL hPc hE j‖ ^ 2 := by
  set ψ := gaugePsi hL hPc hE j
  have hsub1 : Metric.ball x₀ r ⊆ boxSetND b3 (L + 1) :=
    hsub.trans (boxSetND_mono (by linarith))
  have hμ : volume.restrict (Metric.ball x₀ r) = (μBox3 (L + 1)).restrict (Metric.ball x₀ r) := by
    rw [Measure.restrict_restrict Metric.isOpen_ball.measurableSet, inter_eq_left.2 hsub1]
  have h1 : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 y : EuclideanSpace ℝ (Fin 4)) = jet4 w y :=
    ae_restrict_of_ae_restrict_of_subset hsub hw
  have h2 : ∀ᵐ y ∂(volume.restrict (Metric.ball x₀ r)), y ∉ boxSetND b3 L →
      ((ψ.1 y : EuclideanSpace ℝ (Fin 4))) = (dirCorr hL hPc hE j).1 y := by
    rw [hμ]; exact ae_restrict_of_ae (ae_gaugePsi_eq hL hPc hE j)
  have hint : Integrable (fun y => ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2)
      (volume.restrict (Metric.ball x₀ r)) := by
    rw [hμ]; exact (integrable_norm_sq ψ).restrict
  calc ∫ y in Metric.ball x₀ r, w y ^ 2
      ≤ ∫ y in Metric.ball x₀ r, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) hint ?_
        filter_upwards [h1, h2, ae_restrict_mem Metric.isOpen_ball.measurableSet]
          with y hy1 hy2 hy3
        have hwy : w y = (ψ.1 y : EuclideanSpace ℝ (Fin 4)) 0 := by
          rw [hy2 (hout y hy3), hy1]; rfl
        rw [hwy]
        have := PiLp.norm_apply_le (ψ.1 y : EuclideanSpace ℝ (Fin 4)) 0
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = ∫ y, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂((μBox3 (L + 1)).restrict
          (Metric.ball x₀ r)) := by rw [hμ]
    _ ≤ ∫ y, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂(μBox3 (L + 1)) :=
        setIntegral_le_integral (integrable_norm_sq ψ)
          (Eventually.of_forall fun y => sq_nonneg _)
    _ = ‖ψ‖ ^ 2 := (norm_sq_eq_integral ψ).symm

/-- **Step 6 (paper §2c use).** On the annulus `Q̄_{L+1/2} ∖ Q_{L+3/8}` the derivatives of order
`k ≤ 6` of the regular representative `w` of `v_j` are bounded by `C_k ‖ψ_j‖`, with `C_k`
depending on nothing (it comes from `HarmonicInterior` at radius `1/16`). -/
theorem interior_bound (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) {k : ℕ} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ (w : R3 → ℝ) (x : R3) (r : ℝ), 0 < r → r ≤ 1 → ContDiff ℝ 6 w →
      (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ Metric.ball x r →
        ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0) →
      ‖iteratedFDeriv ℝ k w x‖ ≤
        C * r ^ (-(k : ℝ) - 3 / 2) * Real.sqrt (∫ y in Metric.ball x r, w y ^ 2))
    (j : Fin 3) (w : R3 → ℝ) (hw6 : ContDiff ℝ 6 w)
    (hw : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
        ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x)
    (x : R3) (hx1 : ∀ i, |x i| ≤ (L + 1 / 2) / 2) (hx2 : ∃ i, (L + 3 / 8) / 2 ≤ |x i|) :
    ‖iteratedFDeriv ℝ k w x‖ ≤
      C * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2) * ‖gaugePsi hL hPc hE j‖ := by
  have hr : (0 : ℝ) < 1 / 16 := by norm_num
  have hcoord : ∀ y ∈ Metric.ball x (1 / 16), ∀ i, |y i - x i| < 1 / 16 := fun y hy i => by
    rw [Metric.mem_ball, dist_eq_norm] at hy
    calc |y i - x i| = ‖(y - x) i‖ := by rw [Real.norm_eq_abs]; rfl
      _ ≤ ‖y - x‖ := PiLp.norm_apply_le _ i
      _ < 1 / 16 := hy
  have hsub : Metric.ball x (1 / 16) ⊆ boxSetND b3 (L + 3 / 4) := fun y hy => by
    rw [mem_boxSetND_iff]
    intro i
    have h1 := abs_lt.1 (hcoord y hy i)
    have h2 := abs_le.1 (hx1 i)
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hout : ∀ y ∈ Metric.ball x (1 / 16), y ∉ boxSetND b3 L := fun y hy hyQ => by
    obtain ⟨i, hi⟩ := hx2
    have h1 := abs_lt.1 (hcoord y hy i)
    have h2 := mem_boxSetND_iff.1 hyQ i
    rcases le_abs'.1 hi with h | h <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hharm := fun φ hφ hφs => weak_harmonic_ball hL hPc hE hP0 j hw hsub hout (φ := φ) hφ hφs
  have hmain := hC w x (1 / 16) hr (by norm_num) hw6 hharm
  have hball := integral_ball_sq_le hL hPc hE j hw hsub hout
  have hsq : Real.sqrt (∫ y in Metric.ball x (1 / 16), w y ^ 2) ≤ ‖gaugePsi hL hPc hE j‖ := by
    calc Real.sqrt (∫ y in Metric.ball x (1 / 16), w y ^ 2)
        ≤ Real.sqrt (‖gaugePsi hL hPc hE j‖ ^ 2) := Real.sqrt_le_sqrt hball
      _ = ‖gaugePsi hL hPc hE j‖ := Real.sqrt_sq (norm_nonneg _)
  calc ‖iteratedFDeriv ℝ k w x‖
      ≤ C * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2) * Real.sqrt (∫ y in Metric.ball x (1 / 16), w y ^ 2) :=
        hmain
    _ ≤ C * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2) * ‖gaugePsi hL hPc hE j‖ := by gcongr

end Interior

/-! ### Steps 7-8: the coordinate change `Φ = id + χ w` and smallness of `Φ_*(1 + P) - 1` -/

section Diffeo

theorem small_of_le {n m : ℕ} {δ : ℝ} {f : R3 → ℝ} (hf : Small n δ f) (h : m ≤ n) :
    Small m δ f :=
  ⟨hf.1.of_le (by exact_mod_cast h), fun k hk x => hf.2 k (hk.trans h) x⟩

theorem mSmall_of_le {n m : ℕ} {δ : ℝ} {M : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hM : MSmall n δ M)
    (h : m ≤ n) : MSmall m δ M := fun i j => small_of_le (hM i j) h

theorem exists_small_cubeCut {a b : ℝ} (ha : 0 < a) (hab : a < b) (n : ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ Small n c (cubeCut a b ha hab) := by
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ k (cubeCut a b ha hab) x‖ ≤ C := fun k => by
    have hc : Continuous (iteratedFDeriv ℝ k (cubeCut a b ha hab)) :=
      (contDiff_cubeCut (n := ⊤) ha hab).continuous_iteratedFDeriv (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := hc.norm.bounded_above_of_compact_support
      ((hasCompactSupport_cubeCut ha hab).iteratedFDeriv k).norm
    exact ⟨C, fun x => by simpa using hC x⟩
  choose C hC using hk
  refine ⟨∑ k ∈ Finset.range (n + 1), max (C k) 0,
    Finset.sum_nonneg fun _ _ => le_max_right _ _,
    (contDiff_cubeCut (n := ⊤) ha hab).of_le (by exact_mod_cast le_top), fun k hk x => ?_⟩
  have hs := Finset.single_le_sum (f := fun i => max (C i) 0) (fun _ _ => le_max_right _ _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
  exact (hC k x).trans ((le_max_left _ _).trans hs)

/-- Inner radius of the gauge cutoff: `χ = 1` on `Q_{L+3/8}`. -/
def cutA (L : ℝ) : ℝ := (L + 3 / 8) / 2

/-- Outer radius of the gauge cutoff: `χ = 0` off `Q_{L+7/16}`. -/
def cutB (L : ℝ) : ℝ := (L + 7 / 16) / 2

theorem cutA_pos {L : ℝ} (hL : 0 < L) : 0 < cutA L := by unfold cutA; positivity

theorem cutA_lt_cutB (L : ℝ) : cutA L < cutB L := by unfold cutA cutB; linarith

/-- The gauge cutoff `χ`. -/
def gaugeCut {L : ℝ} (hL : 0 < L) : R3 → ℝ := cubeCut (cutA L) (cutB L) (cutA_pos hL) (cutA_lt_cutB L)

/-- A cube diffeomorphism whose exceptional set sits in a smaller cube. -/
def _root_.MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo.shrink {L L' : ℝ}
    (D : CubeDiffeo L') (h : ∀ x ∈ D.K, ∀ i : Fin 3, |x i| < L / 2) : CubeDiffeo L :=
  { D with inside := h }

/-- **Steps 7-8 (paper §2e, §3a).** From the regularity of the correctors `v_l = w_l` on
`Q_{L+3/4}`, the map `Φ = id + χ w` is a cube diffeomorphism of `Q_{L+1}`, the identity off the
closed cube `Q̄_{L+7/16}`, and `Φ_*(1 + P) - 1` is `C⁵`-small, linearly in `δ`. -/
theorem exists_gauge_diffeo {L : ℝ} (hL : 0 < L) (hGR : GaugeRegularity L hL) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (δ : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x),
        δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
        ∃ w : Fin 3 → R3 → ℝ, (∀ l, Small 6 (K * δ) (w l)) ∧
          (∀ l, ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
            ((dirCorr hL hPc hE l : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) =
              jet4 (w l) x) ∧
          ∃ D : CubeDiffeo (L + 1),
            D.F = (fun x => x + vecOf (fun l y => gaugeCut hL y * w l y) x) ∧
            D.K = InteriorGaugeKernelSubCube3D.closedBox3 (L + 7 / 16) ∧
            ContDiff ℝ 6 D.F ∧ ContDiff ℝ 6 D.G ∧
            (∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k D.G x‖ ≤ 2 ^ k) ∧
            MSmall 5 (K * δ) fun y => D.push (fun x => 1 + P x) y - 1 := by
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hreg⟩ := hGR
  obtain ⟨c, hc0, hc⟩ := exists_small_cubeCut (cutA_pos hL) (cutA_lt_cutB L) 6
  set c' : ℝ := 2 ^ 6 * (c * K₁) + K₁ + 1 with hc'
  have hc'1 : 1 ≤ c' := by have := mul_nonneg hc0 hK₁.le; rw [hc']; nlinarith
  have hc'0 : 0 < c' := by linarith
  refine ⟨min δ₁ (1 / (10 ^ 7 * c')), lt_min hδ₁ (by positivity), 10 ^ 9 * c', by positivity,
    fun δ P hPc hE hδ hP hP0 => ?_⟩
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  have hδa : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδb : 10 ^ 7 * (c' * δ) ≤ 1 := by
    have h := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  choose w hw using fun l => hreg δ P hPc hE hδa hP hP0 l
  have hv : ∀ l, Small 6 (c' * δ) fun y => gaugeCut hL y * w l y := fun l =>
    (hc.mul (hw l).1).mono (by
      have := mul_nonneg hK₁.le hδ0
      have := mul_nonneg hc0 this
      rw [hc']; nlinarith)
  have h0 : ∀ l x, (∃ j, (L + 7 / 16) / 2 ≤ |x j|) → gaugeCut hL x * w l x = 0 := fun l x hx => by
    unfold gaugeCut; rw [cubeCut_eq_zero _ _ (by simpa [cutB] using hx), zero_mul]
  obtain ⟨D', hF, hK, hFc, hGc, hb⟩ :=
    exists_cubeDiffeo (L := L + 7 / 16) hv (by nlinarith [Nat.factorial 6]) h0
  have hin : ∀ x ∈ D'.K, ∀ i : Fin 3, |x i| < (L + 1) / 2 := fun x hx i => by
    rw [hK] at hx
    have := (mem_closedBox3_iff.1 hx) i
    linarith
  set D : CubeDiffeo (L + 1) := D'.shrink hin
  have hKw : ∀ l, Small 6 (10 ^ 9 * c' * δ) (w l) := fun l =>
    (hw l).1.mono (by
      have : K₁ ≤ c' := by have := mul_nonneg hc0 hK₁.le; rw [hc']; nlinarith
      have : K₁ * δ ≤ c' * δ := mul_le_mul_of_nonneg_right this hδ0
      nlinarith [mul_nonneg hc'0.le hδ0])
  refine ⟨w, hKw, fun l => (hw l).2, D, hF, hK, hFc, hGc, hb, ?_⟩
  have hP5 : MSmall 5 (c' * δ) P :=
    (mSmall_of_le hP (by norm_num)).mono (by nlinarith)
  have h := mSmall_push D hv hF (hGc.of_le (by norm_num))
    (fun k hk1 hk5 x => hb k hk1 (by omega) x) hP5 hδb
  rwa [← mul_assoc] at h

end Diffeo

/-! ### The gap on the larger cube -/

section GapSucc

/-- **The lift is bounded in the full `H¹` norm**: `‖u_A(g)‖ ≤ (1 + √(1+L²/12) (C/c + 1)) ‖g‖`. -/
theorem norm_lift_le {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous fun x => A x i j) (hEA : IsAnisoElliptic c C A)
    (g : H1Box3 L) :
    ‖weakAnisoDirichletLift hL hc hA hEA g‖ ≤
      (1 + Real.sqrt (1 + L ^ 2 / 12) * (C / c + 1)) * ‖g‖ := by
  set u := weakAnisoDirichletLift hL hc hA hEA g
  have hd : u - g ∈ H10Box3 L hL := weakAnisoDirichletLift_sub_mem hL hc hA hEA g
  have hsq : ∀ w : H1Box3 L, Real.sqrt (h1GradNormSq L w) = ‖h1GradLp L w‖ := fun w => by
    unfold h1GradNormSq; exact Real.sqrt_sq (norm_nonneg _)
  have hgu := gradNorm_lift_le hL hc hA hEA g
  rw [hsq, hsq] at hgu
  have hgg : ‖h1GradLp L g‖ ≤ ‖g‖ := by rw [← hsq]; exact sqrt_gradNormSq_le_norm g
  have hgu' : ‖h1GradLp L u‖ ≤ C / c * ‖g‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    have hC : 0 ≤ C := by
      have h1 := ((hEA 0).2 ![1, 0, 0]).1; have h2 := ((hEA 0).2 ![1, 0, 0]).2
      simp [Fin.sum_univ_three] at h1 h2; linarith
    nlinarith [mul_le_mul_of_nonneg_left hgg hC]
  have htri : ‖h1GradLp L (u - g)‖ ≤ (C / c + 1) * ‖g‖ := by
    rw [map_sub]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have hP := h10_norm_sq_le_grad hL hd
  have hK : 0 ≤ 1 + L ^ 2 / 12 := by positivity
  have hdn : ‖u - g‖ ≤ Real.sqrt (1 + L ^ 2 / 12) * ((C / c + 1) * ‖g‖) := by
    rw [← Real.sqrt_sq (norm_nonneg (u - g))]
    calc Real.sqrt (‖u - g‖ ^ 2) ≤ Real.sqrt ((1 + L ^ 2 / 12) * h1GradNormSq L (u - g)) :=
          Real.sqrt_le_sqrt hP
      _ = Real.sqrt (1 + L ^ 2 / 12) * ‖h1GradLp L (u - g)‖ := by
          rw [Real.sqrt_mul hK, hsq]
      _ ≤ _ := mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _)
  calc ‖u‖ = ‖(u - g) + g‖ := by rw [sub_add_cancel]
    _ ≤ ‖u - g‖ + ‖g‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith [norm_nonneg g]

/-- The lift constant on `Q_L` for ellipticity constants `1/2` and `2`. -/
def liftConst (L : ℝ) : ℝ := 1 + Real.sqrt (1 + L ^ 2 / 12) * (2 / (1 / 2) + 1)

theorem liftConst_pos (L : ℝ) : 0 < liftConst L := by unfold liftConst; positivity

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- **The gap on `Q_{L+1}` is controlled by the gap on `Q_L`** when `P = 0` off `Q_L`. -/
theorem gapLe_succ (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc oneMat_cont hE isAnisoElliptic_oneMat' ε) :
    GapLe (pos_succ hL) (by norm_num : (0 : ℝ) < 1 / 2) hPc oneMat_cont hE isAnisoElliptic_oneMat'
      (liftConst (L + 1) ^ 2 * ε) := fun g h => by
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  set u := weakAnisoDirichletLift (pos_succ hL) hc hPc hE g
  set v := weakAnisoDirichletLift (pos_succ hL) hc oneMat_cont isAnisoElliptic_oneMat' h
  have hu := restrH1_harmonic hL (lt_succ L) _
    (weakAnisoDirichletLift_harmonic (pos_succ hL) hc hPc hE g)
  have hv := restrH1_harmonic hL (lt_succ L) _
    (weakAnisoDirichletLift_harmonic (pos_succ hL) hc oneMat_cont isAnisoElliptic_oneMat' h)
  have h1 : dtnGap (pos_succ hL) hc hPc oneMat_cont hE isAnisoElliptic_oneMat' g h =
      dtnGap hL hc hPc oneMat_cont hE isAnisoElliptic_oneMat'
        (restrH1 (lt_succ L).le hL u) (restrH1 (lt_succ L).le hL v) := by
    rw [dtnGap_eq_bilin, dtnGap_of_solutions hL hc hPc oneMat_cont hE isAnisoElliptic_oneMat' hu hv]
    refine h1AnisoBilin_restr (lt_succ L).le hL _ _ _ (Eventually.of_forall fun x hx =>
      bilinDensity_of_zero_mat _ _ _ x (by simp [oneMat, hP0 x hx]))
  have hgu := norm_lift_le (pos_succ hL) hc hPc hE g
  have hgv := norm_lift_le (pos_succ hL) hc oneMat_cont isAnisoElliptic_oneMat' h
  have hru := norm_restrH1_le (lt_succ L).le hL u
  have hrv := norm_restrH1_le (lt_succ L).le hL v
  rw [h1]
  refine (hgap _ _).trans ?_
  have hM := (liftConst_pos (L + 1)).le
  change ‖u‖ ≤ liftConst (L + 1) * ‖g‖ at hgu
  change ‖v‖ ≤ liftConst (L + 1) * ‖h‖ at hgv
  calc ε * ‖restrH1 (lt_succ L).le hL u‖ * ‖restrH1 (lt_succ L).le hL v‖ ≤ ε * ‖u‖ * ‖v‖ := by
        gcongr
    _ ≤ ε * (liftConst (L + 1) * ‖g‖) * (liftConst (L + 1) * ‖h‖) := by gcongr
    _ = liftConst (L + 1) ^ 2 * ε * ‖g‖ * ‖h‖ := by ring

end GapSucc

/-! ### The divergence of the push-forward, by change of variables (paper §3b) -/

section PushDiv

variable {L' : ℝ} (D : CubeDiffeo L') {A : AnisoMatR 3}
  (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j)

/-- The field `A ∇F_j` in the source coordinates, as a matrix with all columns equal. -/
def colMat (j : Fin 3) (x : R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i _ => ∑ k, A x i k * D.jac x j k

include hA in
theorem contDiff_colMat (j : Fin 3) (i l : Fin 3) : ContDiff ℝ 1 fun x => colMat D (A := A) j x i l := by
  simp only [colMat, Matrix.of_apply]
  exact ContDiff.sum fun k _ => (hA i k).mul ((D.contDiff_jac j k).of_le (by norm_num))

include hA in
/-- Change of variables in the weak divergence. -/
theorem integral_push_eq (j : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ y, D.push A y i j * gradVec φ y i =
      ∑ i, ∫ x, colMat D (A := A) j x i j * gradVec (φ ∘ D.F) x i := by
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  have hq := contDiff_colMat D hA j
  have hψ : ContDiff ℝ 1 (φ ∘ D.F) := hφ.comp (D.smooth_F.of_le (by norm_num))
  have hψc : HasCompactSupport (φ ∘ D.F) := hφc.comp_homeomorph e
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
  have i1 : ∀ i, Integrable fun y => D.push A y i j * gradVec φ y i := fun i =>
    ((D.contDiff_push hA i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : ∀ i, Integrable fun x => colMat D (A := A) j x i j * gradVec (φ ∘ D.F) x i :=
    fun i => ((hq i j).continuous.mul
      (continuous_gradVec_coord_h1 hψ i)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i, ← integral_finsetSum _ fun i _ => i2 i]
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    MeasurableSet.univ (f := D.F) (f' := fderiv ℝ D.F)
    (fun x _ => (D.differentiable_F x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun y => ∑ i, D.push A y i j * gradVec φ y i)
  have hr : range D.F = univ := e.surjective.range_eq
  rw [image_univ, hr, Measure.restrict_univ] at hcv
  rw [hcv]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hgrad : ∀ i, gradVec (φ ∘ D.F) x i = ∑ k, gradVec φ (D.F x) k * D.jac x k i := by
    intro i
    have hc := ((hφ.differentiable (by norm_num) (D.F x)).hasFDerivAt.comp x
      (D.differentiable_F x).hasFDerivAt).fderiv
    rw [gradVec, hc, ContinuousLinearMap.comp_apply]
    set w := fderiv ℝ D.F x (EuclideanSpace.single i 1) with hw
    have hw' : w = ∑ k, D.jac x k i • (EuclideanSpace.single k (1 : ℝ) : R3) := by
      ext l
      simp only [D.jac_apply, ← hw]
      fin_cases l <;> simp [Fin.sum_univ_three]
    rw [hw', map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hdet : |(fderiv ℝ D.F x).det| = |(D.jac x).det| := by
    rw [CubeDiffeo.jac, clmToMat_det_eq]
  have hd := abs_pos.2 (D.det_jac_ne x)
  simp only [smul_eq_mul, hdet, D.push_F, pushforwardMatAt, hgrad, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply, colMat, Matrix.of_apply, Function.comp]
  generalize |(D.jac x).det| = t at hd
  have ht : ∀ a, t * (t⁻¹ * a) = a := fun a => by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [Finset.mul_sum]
  simp only [mul_assoc, ht, Fin.sum_univ_three]
  ring

/-- The source divergence `g_j = div (A ∇F_j)`. -/
def srcDiv (j : Fin 3) (x : R3) : ℝ := divCol (colMat D (A := A) j) j x

include hA in
theorem continuous_srcDiv (j : Fin 3) : Continuous (srcDiv D (A := A) j) :=
  continuous_divCol (contDiff_colMat D hA j) j

include hA in
/-- Weak form: `∫ φ div(D_* A)_j = ∫ (φ ∘ F) g_j`. -/
theorem integral_mul_divCol_push (j : Fin 3) {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ)
    (hφc : HasCompactSupport φ) :
    ∫ y, φ y * divCol (D.push A) j y = ∫ x, φ (D.F x) * srcDiv D (A := A) j x := by
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  have hψ : ContDiff ℝ 1 (φ ∘ D.F) := hφ.comp (D.smooth_F.of_le (by norm_num))
  have hψc : HasCompactSupport (φ ∘ D.F) := hφc.comp_homeomorph e
  have h1 := sum_integral_eq_neg_divCol (D.contDiff_push hA) j hφ hφc
  have h2 := sum_integral_eq_neg_divCol (contDiff_colMat D hA j) j hψ hψc
  rw [integral_push_eq D hA j hφ hφc, h2] at h1
  simp only [Function.comp] at h1
  unfold srcDiv
  linarith

include hA in
/-- Pointwise (a.e.) Piola identity: `div(D_* A)_j = |det DG| · g_j ∘ G`. -/
theorem divCol_push_ae (j : Fin 3) :
    ∀ᵐ y, divCol (D.push A) j y = |(fderiv ℝ D.G y).det| * srcDiv D (A := A) j (D.G y) := by
  let e : R3 ≃ₜ R3 := ⟨⟨D.G, D.F, D.right_inv, D.left_inv⟩, D.smooth_G.continuous,
    D.smooth_F.continuous⟩
  have hGd : Differentiable ℝ D.G := D.symm.differentiable_F
  have hdc : Continuous fun y => |(fderiv ℝ D.G y).det| := by
    refine continuous_abs.comp ?_
    exact (ContinuousLinearMap.continuous_det).comp
      (D.smooth_G.continuous_fderiv (by norm_num))
  have hc : Continuous fun y =>
      divCol (D.push A) j y - |(fderiv ℝ D.G y).det| * srcDiv D (A := A) j (D.G y) :=
    (continuous_divCol (D.contDiff_push hA) j).sub
      (hdc.mul ((continuous_srcDiv D hA j).comp D.smooth_G.continuous))
  have hz := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hc.locallyIntegrable
    fun φ hφ hφc => by
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hw := integral_mul_divCol_push D hA j hφ1 hφc
      have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
        MeasurableSet.univ (f := D.G) (f' := fderiv ℝ D.G)
        (fun y _ => (hGd y).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
        (fun x => φ (D.F x) * srcDiv D (A := A) j x)
      have hr : range D.G = univ := e.surjective.range_eq
      rw [image_univ, hr, Measure.restrict_univ] at hcv
      simp only [D.right_inv, smul_eq_mul] at hcv
      have i1 : Integrable fun y => φ y * divCol (D.push A) j y :=
        (hφ.continuous.mul (continuous_divCol (D.contDiff_push hA) j)).integrable_of_hasCompactSupport
          hφc.mul_right
      have i2 : Integrable fun y => φ y * (|(fderiv ℝ D.G y).det| * srcDiv D (A := A) j (D.G y)) :=
        (hφ.continuous.mul (hdc.mul ((continuous_srcDiv D hA j).comp
          D.smooth_G.continuous))).integrable_of_hasCompactSupport hφc.mul_right
      simp only [smul_eq_mul, mul_sub]
      rw [integral_sub i1 i2, hw, hcv, sub_eq_zero]
      refine integral_congr_ae (Eventually.of_forall fun y => ?_)
      dsimp only
      ring
  filter_upwards [hz] with y hy
  exact sub_eq_zero.1 hy

include hA in
/-- **`L¹` norm of the divergence is invariant**: `∫ |div(D_* A)_j| = ∫ |div(A ∇F_j)|`. -/
theorem integral_abs_divCol_push (j : Fin 3) :
    ∫ y, |divCol (D.push A) j y| = ∫ x, |srcDiv D (A := A) j x| := by
  let e : R3 ≃ₜ R3 := ⟨⟨D.G, D.F, D.right_inv, D.left_inv⟩, D.smooth_G.continuous,
    D.smooth_F.continuous⟩
  have hGd : Differentiable ℝ D.G := D.symm.differentiable_F
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    MeasurableSet.univ (f := D.G) (f' := fderiv ℝ D.G)
    (fun y _ => (hGd y).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun x => |srcDiv D (A := A) j x|)
  have hr : range D.G = univ := e.surjective.range_eq
  rw [image_univ, hr, Measure.restrict_univ] at hcv
  rw [hcv]
  refine integral_congr_ae ?_
  filter_upwards [divCol_push_ae D hA j] with y hy
  rw [hy, abs_mul, abs_abs, smul_eq_mul]

end PushDiv

/-! ### The source divergence vanishes inside `Q_{L+3/8}` (paper §3b) -/

section GaugeDivInner

theorem gradVec_coordFn (j k : Fin 3) (z : R3) :
    gradVec (coordFn j) z k = if j = k then 1 else 0 := by
  have : fderiv ℝ (coordFn j) z = (EuclideanSpace.proj j : R3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).fderiv
  simp only [gradVec, this]
  change (EuclideanSpace.single k (1 : ℝ) : R3) j = _
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- A pointwise zero divergence from a weak one, with smooth test functions. -/
theorem divCol_eq_zero_on' {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j) (k : Fin 3) {V : Set R3} (hV : IsOpen V)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∑ i, ∫ x, H x i k * gradVec φ x i = 0) :
    ∀ x ∈ V, divCol H k x = 0 := by
  have hz := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := divCol H k)
    ((continuous_divCol hH k).locallyIntegrable.locallyIntegrableOn _)
    fun φ hφ hφc hφV => by
      have h1 := sum_integral_eq_neg_divCol hH k (hφ.of_le (by simp)) hφc
      rw [h φ hφ hφc hφV] at h1
      simpa using h1.symm
  have hae : divCol H k =ᵐ[volume.restrict V] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet]
    filter_upwards [hz] with x hx hxV using hx hxV
  exact fun x hx => Measure.eqOn_open_of_ae_eq hae hV (continuous_divCol hH k).continuousOn
    continuousOn_const hx

/-- A `C²` function supported in `Q_{L+3/4}` vanishes on `∂Q_{L+1}`. -/
theorem vanishes_of_tsupport {L : ℝ} {φ : R3 → ℝ}
    (hs : tsupport φ ⊆ boxSetND b3 (L + 3 / 4)) : VanishesBoxBdryR (L + 1) φ := by
  intro k y _
  have hp : ∀ t, (boxPoint b3 k t y) k = t := fun t => by
    rw [← BoxC2Dense3D.inner_b3, boxPoint_inner_same]
  have hz : ∀ t, (t = (L + 1) / 2 ∨ t = -(L + 1) / 2) → φ (boxPoint b3 k t y) = 0 := by
    intro t ht
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have h1 := mem_boxSetND_iff.1 (hs hmem) k
    rw [hp] at h1
    rcases ht with rfl | rfl <;> linarith [h1.1, h1.2]
  exact ⟨hz _ (Or.inl rfl), hz _ (Or.inr rfl)⟩

/-- The open inner cube `{|xᵢ| < (L+3/8)/2}` where the cutoff is `1`. -/
def innerCube (L : ℝ) : Set R3 := {x | ∀ i : Fin 3, |x i| < cutA L}

theorem isOpen_innerCube (L : ℝ) : IsOpen (innerCube L) := by
  have : innerCube L = ⋂ i : Fin 3, {x : R3 | |x i| < cutA L} := by ext x; simp [innerCube]
  rw [this]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).continuous.abs continuous_const

theorem innerCube_subset {L : ℝ} : innerCube L ⊆ boxSetND b3 (L + 3 / 4) := fun x hx => by
  rw [mem_boxSetND_iff]
  intro i
  have h := abs_lt.1 (hx i)
  unfold cutA at h
  constructor <;> linarith [h.1, h.2]

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

theorem gaugeCut_mul_eventuallyEq {f : R3 → ℝ} {x : R3} (hx : x ∈ innerCube L) :
    (fun y => gaugeCut hL y * f y) =ᶠ[𝓝 x] f := by
  filter_upwards [(isOpen_innerCube L).mem_nhds hx] with y hy
  unfold gaugeCut
  rw [cubeCut_eq_one _ _ fun i => (hy i).le, one_mul]

/-- **Weak `(1+P)`-harmonicity of `F_j` inside.** On `Q_{L+3/8}`, `F_j = x_j + w_j = Y_j`. -/
theorem weak_colMat_inner {L' : ℝ} (D : CubeDiffeo L') {w : Fin 3 → R3 → ℝ}
    (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => gaugeCut hL y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ innerCube L) (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∑ i, ∫ x, colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hvd : ∀ l, Differentiable ℝ fun y => gaugeCut hL y * w l y := fun l =>
    ((contDiff_cubeCut (n := 2) _ _).mul (hw2 l)).differentiable (by norm_num)
  have hjac : ∀ x ∈ innerCube L, ∀ k, D.jac x j k =
      (if j = k then 1 else 0) + gradVec (w j) x k := fun x hx k => by
    rw [jac_eq D hvd hF x, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (gaugeCut_mul_eventuallyEq hL hx).fderiv_eq]
    rfl
  set dens : R3 → ℝ := fun x => ∑ i, gradVec φ x i *
    ∑ k, (1 + P x) i k * ((if j = k then 1 else 0) + gradVec (w j) x k) with hdens
  have hpt : ∀ x, ∑ i, colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i = dens x := by
    intro x
    by_cases hx : x ∈ tsupport φ
    · simp only [hdens, colMat, Matrix.of_apply, hjac x (hφs hx)]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    · simp [hdens, gradVec_eq_zero_of_notMem_tsupport hx]
  have hq := contDiff_colMat D hA1 j
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 (hφ.of_le (by simp))
  have i1 : ∀ i, Integrable fun x => colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i :=
    fun i => ((hq i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i]
  simp only [hpt]
  -- the weak equation for `Y_j`
  have hsub := innerCube_subset (L := L)
  have hsub1 : boxSetND b3 (L + 3 / 4) ⊆ boxSetND b3 (L + 1) := boxSetND_mono (by linarith)
  set e := embH1 (L + 1) (pos_succ hL) φ (hφ2.of_le (by norm_num))
  have he : e ∈ H10Box3 (L + 1) (pos_succ hL) :=
    embH1_mem_H10Box3 (pos_succ hL) hφ2 (vanishes_of_tsupport (hφs.trans hsub))
  have hje : ∀ᵐ x ∂(μBox3 (L + 1)), (e.1 x : EuclideanSpace ℝ (Fin 4)) = jet4 φ x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 (hφ2.of_le (by norm_num)))).coeFn_toLp
  set c := embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)
  have hjc : ∀ᵐ x ∂(μBox3 (L + 1)), (c.1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (coordFn j) x :=
    (memLp_two_μBox3_of_continuous (L + 1) (continuous_jet4 (contDiff_coordFn j))).coeFn_toLp
  have hYeq : dirCoord hL hPc hE j = dirCorr hL hPc hE j + c := (sub_add_cancel _ _).symm
  have hY : ∀ᵐ x ∂(μBox3 (L + 1)), ((dirCoord hL hPc hE j : H1Box3 (L + 1)).1 x :
      EuclideanSpace ℝ (Fin 4)) = (dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x + c.1 x := by
    rw [hYeq]
    exact Lp.coeFn_add _ _
  have hw' : ∀ᵐ x ∂(μBox3 (L + 1)), x ∈ boxSetND b3 (L + 3 / 4) →
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x := by
    rw [← ae_restrict_iff' (measurableSet_boxSetND b3 _), restrict_μBox3 (by linarith)]
    exact hwa
  have h5 := dirCoord_harmonic hL hPc hE j e he
  rw [h1AnisoBilin_symm (fun x => (hE x).1), h1AnisoBilin_eq] at h5
  rw [← h5, ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := boxSetND b3 (L + 1)) fun x hx => ?_]
  · refine integral_congr_ae ?_
    filter_upwards [hje, hjc, hY, hw'] with x hx1 hx2 hx3 hx4
    rw [hx3, hx1, hx2]
    by_cases hxs : x ∈ tsupport φ
    · rw [hx4 (hsub (hφs hxs))]
      simp only [hdens, bilinDensity, jet4, dotProduct, Matrix.mulVec, PiLp.add_apply,
        Fin.cases_succ, gradVec_coordFn]
      exact Finset.sum_congr rfl fun i _ => by
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    · rw [bilinDensity_of_grad_zero_left _ _ _ x fun i => by
        simp [jet4, gradVec_eq_zero_of_notMem_tsupport hxs]]
      simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]
  · have hxs : x ∉ tsupport φ := fun h => hx (hsub1 (hsub (hφs h)))
    simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]

/-- **The source divergence vanishes on the inner cube.** -/
theorem srcDiv_eq_zero_inner {L' : ℝ} (D : CubeDiffeo L') {w : Fin 3 → R3 → ℝ}
    (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => gaugeCut hL y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∀ x ∈ innerCube L, srcDiv D (A := fun x => 1 + P x) j x = 0 :=
  divCol_eq_zero_on' (contDiff_colMat D hA1 j) j (isOpen_innerCube L)
    fun φ hφ hφc hφs => weak_colMat_inner hL hPc hE D hw2 hF j hwa φ hφ hφc hφs hA1


/-- The open set `{∃ i, L/2 < |xᵢ|}` outside the closed cube `Q̄_L`. -/
def outerSet (L : ℝ) : Set R3 := {x | ∃ i : Fin 3, L / 2 < |x i|}

theorem isOpen_outerSet (L : ℝ) : IsOpen (outerSet L) := by
  have : outerSet L = ⋃ i : Fin 3, {x : R3 | L / 2 < |x i|} := by ext x; simp [outerSet]
  rw [this]
  exact isOpen_iUnion fun i =>
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).continuous.abs

theorem notMem_boxSetND_of_outer {L : ℝ} {x : R3} (hx : x ∈ outerSet L) : x ∉ boxSetND b3 L := by
  intro hQ
  obtain ⟨i, hi⟩ := hx
  have h := mem_boxSetND_iff.1 hQ i
  rcases lt_abs.1 hi with h' | h' <;> linarith [h.1, h.2]

theorem norm_single_eq_one (i : Fin 3) : ‖(EuclideanSpace.single i (1 : ℝ) : R3)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).1 i

/-- **Outside `Q̄_L` the source divergence is the Laplacian of the displacement**, so
`|g_j| ≤ 3 ‖D² v_j‖`. -/
theorem abs_srcDiv_le_outer {L L' : ℝ} {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} (D : CubeDiffeo L')
    {v : Fin 3 → R3 → ℝ} (hv2 : ∀ l, ContDiff ℝ 2 (v l)) (hF : D.F = fun x => x + vecOf v x)
    (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) (j : Fin 3) {x : R3} (hx : x ∈ outerSet L) :
    |srcDiv D (A := fun x => 1 + P x) j x| ≤ 3 * ‖iteratedFDeriv ℝ 2 (v j) x‖ := by
  have hvd : ∀ l, Differentiable ℝ (v l) := fun l => (hv2 l).differentiable (by norm_num)
  have hev : ∀ i, (fun y => colMat D (A := fun x => 1 + P x) j y i j) =ᶠ[𝓝 x]
      fun y => (if j = i then (1 : ℝ) else 0) + fderiv ℝ (v j) y (EuclideanSpace.single i 1) := by
    intro i
    filter_upwards [(isOpen_outerSet L).mem_nhds hx] with y hy
    simp only [colMat, Matrix.of_apply, hP0 y (notMem_boxSetND_of_outer hy),
      jac_eq D hvd hF y, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single i (fun k _ hk => by simp [Ne.symm hk]) (by simp)]
    simp
  have hd2 : DifferentiableAt ℝ (fderiv ℝ (v j)) x :=
    ((hv2 j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) x
  have hterm : ∀ i, gradVec (fun y => colMat D (A := fun x => 1 + P x) j y i j) x i =
      iteratedFDeriv ℝ 2 (v j) x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1] := by
    intro i
    rw [gradVec, (hev i).fderiv_eq, fderiv_const_add, iteratedFDeriv_two_apply]
    have h := (hd2.hasFDerivAt.clm_apply (hasFDerivAt_const
      (EuclideanSpace.single i (1 : ℝ) : R3) x)).fderiv
    rw [h]
    simp
  unfold srcDiv divCol
  simp only [hterm]
  calc |∑ i, iteratedFDeriv ℝ 2 (v j) x ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]|
      ≤ ∑ i : Fin 3, |iteratedFDeriv ℝ 2 (v j) x
          ![EuclideanSpace.single i 1, EuclideanSpace.single i 1]| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 3, ‖iteratedFDeriv ℝ 2 (v j) x‖ := Finset.sum_le_sum fun i _ => by
        rw [← Real.norm_eq_abs]
        refine ((iteratedFDeriv ℝ 2 (v j) x).le_opNorm _).trans_eq ?_
        simp [Fin.prod_univ_two, norm_single_eq_one]
    _ = 3 * ‖iteratedFDeriv ℝ 2 (v j) x‖ := by simp

/-- **Pointwise bound for the source divergence (paper §3b, second half).** It vanishes on the
inner cube and off `Q̄_{L+7/16}`; on the annulus it is at most `12 c B`, where `c` bounds the
cutoff in `C²` and `B` bounds `w_j` in `C²` on the annulus. -/
theorem abs_srcDiv_le {L' : ℝ} (D : CubeDiffeo L') {w : Fin 3 → R3 → ℝ}
    (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => gaugeCut hL y * w l y) x)
    (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) {c B : ℝ} (hc : Small 2 c (gaugeCut hL))
    (hB0 : 0 ≤ B)
    (hwb : ∀ k ≤ 2, ∀ x : R3, (∀ i, |x i| ≤ (L + 1 / 2) / 2) → (∃ i, (L + 3 / 8) / 2 ≤ |x i|) →
      ‖iteratedFDeriv ℝ k (w j) x‖ ≤ B) (x : R3) :
    |srcDiv D (A := fun x => 1 + P x) j x| ≤
      (InteriorGaugeKernelSubCube3D.closedBox3 (L + 7 / 16)).indicator (fun _ => 12 * c * B) x := by
  have hc0 := hc.nonneg
  have hind0 : 0 ≤ (InteriorGaugeKernelSubCube3D.closedBox3 (L + 7 / 16)).indicator
      (fun _ => 12 * c * B) x := indicator_nonneg (fun _ _ => by positivity) x
  by_cases h1 : x ∈ innerCube L
  · rw [srcDiv_eq_zero_inner hL hPc hE D hw2 hF j hwa hA1 x h1, abs_zero]; exact hind0
  have h1' : ∃ i, cutA L ≤ |x i| := by
    have : ¬ ∀ i : Fin 3, |x i| < cutA L := h1
    push_neg at this; exact this
  have hout : x ∈ outerSet L := by
    obtain ⟨i, hi⟩ := h1'
    exact ⟨i, by unfold cutA at hi; linarith⟩
  have hv2 : ∀ l, ContDiff ℝ 2 fun y => gaugeCut hL y * w l y := fun l =>
    (contDiff_cubeCut (n := 2) _ _).mul (hw2 l)
  have hlap := abs_srcDiv_le_outer D hv2 hF hP0 j hout
  by_cases h2 : ∃ i, cutB L < |x i|
  · have hz : (fun y => gaugeCut hL y * w j y) =ᶠ[𝓝 x] fun _ => 0 := by
      have ho : IsOpen {y : R3 | ∃ i : Fin 3, cutB L < |y i|} := by
        have : {y : R3 | ∃ i : Fin 3, cutB L < |y i|} = ⋃ i : Fin 3, {y : R3 | cutB L < |y i|} := by
          ext y; simp
        rw [this]
        exact isOpen_iUnion fun i =>
          isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i : R3 →L[ℝ] ℝ).continuous.abs
      filter_upwards [ho.mem_nhds h2] with y hy
      obtain ⟨i, hi⟩ := hy
      unfold gaugeCut
      rw [cubeCut_eq_zero _ _ ⟨i, hi.le⟩, zero_mul]
    have h0 : iteratedFDeriv ℝ 2 (fun y => gaugeCut hL y * w j y) x = 0 := by
      rw [(EventuallyEq.iteratedFDeriv ℝ hz 2).eq_of_nhds]
      simp
    rw [h0, norm_zero, mul_zero] at hlap
    exact hlap.trans hind0
  simp only [not_exists, not_lt] at h2
  have hmem : x ∈ InteriorGaugeKernelSubCube3D.closedBox3 (L + 7 / 16) :=
    mem_closedBox3_iff.2 fun i => by have := h2 i; unfold cutB at this; exact this
  rw [indicator_of_mem hmem]
  have hann1 : ∀ i, |x i| ≤ (L + 1 / 2) / 2 := fun i => by
    have := h2 i; unfold cutB at this; linarith
  have hann2 : ∃ i, (L + 3 / 8) / 2 ≤ |x i| := h1'
  have hprod := norm_iteratedFDeriv_mul_le (n := 2) (N := 2) (contDiff_cubeCut (n := 2)
    (cutA_pos hL) (cutA_lt_cutB L)) (hw2 j) x le_rfl
  have hD2 : ‖iteratedFDeriv ℝ 2 (fun y => gaugeCut hL y * w j y) x‖ ≤ 4 * (c * B) := by
    refine hprod.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    have b0 := hc.2 0 (by norm_num) x
    have b1 := hc.2 1 (by norm_num) x
    have b2 := hc.2 2 (by norm_num) x
    have w0 := hwb 0 (by norm_num) x hann1 hann2
    have w1 := hwb 1 (by norm_num) x hann1 hann2
    have w2 := hwb 2 (by norm_num) x hann1 hann2
    unfold gaugeCut at b0 b1 b2
    simp only [Nat.sub_zero, Nat.sub_self, show 2 - 1 = 1 from rfl, Nat.choose_zero_right,
      Nat.choose_self, Nat.choose_one_right, Nat.cast_one, Nat.cast_ofNat, one_mul]
    have := mul_le_mul b0 w2 (norm_nonneg _) hc0
    have := mul_le_mul b1 w1 (norm_nonneg _) hc0
    have := mul_le_mul b2 w0 (norm_nonneg _) hc0
    linarith
  have : 3 * ‖iteratedFDeriv ℝ 2 (fun y => gaugeCut hL y * w j y) x‖ ≤ 12 * c * B := by linarith
  exact hlap.trans this
end GaugeDivInner

/-! ### Ellipticity and the `L¹` divergence bound -/

section Final

/-- A symmetric `1 + H` with entries of `H` at most `1/6` is elliptic with constants `1/2, 2`. -/
theorem isAnisoElliptic_one_add {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hS : ∀ y, (1 + H y).IsSymm) (hb : ∀ y i k, |H y i k| ≤ 1 / 6) :
    IsAnisoElliptic (1 / 2) 2 fun y => 1 + H y := by
  intro y
  refine ⟨hS y, fun v => ?_⟩
  set S := ∑ i : Fin 3, v i ^ 2
  have hq : dotProduct v ((1 + H y).mulVec v) = S + ∑ i, ∑ k, v i * (H y i k * v k) := by
    simp only [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, S]
    congr 1
    · simp [dotProduct, sq]
    · simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
  have hpt : ∀ i k, |v i * (H y i k * v k)| ≤ (v i ^ 2 + v k ^ 2) / 12 := fun i k => by
    rw [abs_mul, abs_mul]
    have h1 := hb y i k
    have h2 : 2 * (|v i| * |v k|) ≤ v i ^ 2 + v k ^ 2 := by
      nlinarith [sq_nonneg (|v i| - |v k|), sq_abs (v i), sq_abs (v k)]
    have h3 : |v i| * (|H y i k| * |v k|) ≤ |v i| * (1 / 6 * |v k|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (abs_nonneg _)
    nlinarith
  have hsum : |∑ i, ∑ k, v i * (H y i k * v k)| ≤ S / 2 := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hpt i k).trans ?_
    simp only [S, Fin.sum_univ_three]
    linarith
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  rw [hq]
  have := abs_le.1 hsum
  constructor <;> linarith [this.1, this.2]


theorem divCol_sub_one {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (k : Fin 3) (x : R3) :
    divCol (fun y => H y - 1) k x = divCol H k x := by
  unfold divCol gradVec
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Matrix.sub_apply]
  rw [fderiv_sub_const]

/-- **The Fourier clause from the `L¹` divergence bound.** -/
theorem norm_sum_hatH_push_le {L' : ℝ} (D : CubeDiffeo L') {A : AnisoMatR 3}
    (hA1 : ∀ i j, ContDiff ℝ 1 fun x => A x i j) {R M : ℝ} (hR : 0 ≤ R)
    (hHs : ∀ y, y ∉ Metric.closedBall (0 : R3) R → D.push A y - 1 = 0) (k : Fin 3)
    (hM : ∫ x, |srcDiv D (A := A) k x| ≤ M) (κ : R3) :
    ‖∑ i, (κ i : ℂ) * hatH (fun y => D.push A y - 1) κ i k‖ ≤ ‖κ‖ * R * M := by
  have hH : ∀ i j, ContDiff ℝ 1 fun x => (D.push A x - 1) i j := fun i j => by
    simp only [Matrix.sub_apply]
    exact (D.contDiff_push hA1 i j).sub contDiff_const
  refine (norm_sum_hatH_le_of_ball hH hHs κ k).trans ?_
  have hd : ∫ x, |divCol (fun y => D.push A y - 1) k x| = ∫ x, |srcDiv D (A := A) k x| := by
    simp only [divCol_sub_one]
    exact integral_abs_divCol_push D hA1 k
  rw [hd]
  exact mul_le_mul_of_nonneg_left hM (by positivity)

theorem norm_le_of_mem_boxSetND {L : ℝ} (hL : 0 ≤ L) {y : R3} (hy : y ∈ boxSetND b3 (L + 1 / 2)) :
    ‖y‖ ≤ L + 1 := by
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖y i‖ ^ 2 ≤ ((L + 1 / 2) / 2) ^ 2 := fun i => by
    have h := mem_boxSetND_iff.1 hy i
    rw [Real.norm_eq_abs, sq_abs]
    nlinarith [h.1, h.2]
  rw [Real.sqrt_le_left (by linarith)]
  simp only [Fin.sum_univ_three]
  nlinarith [hi 0, hi 1, hi 2]

/-- **Rung A2 (paper §1c, §2, §3): the gauge step with an error linear in `ε`.** This is the
body of `NearConstantStability3D.GaugeWithError L hL`, from the two named inputs. -/
theorem gauge_with_error {L : ℝ} (hL : 0 < L) (hGR : GaugeRegularity L hL)
    (hHI : HarmonicInterior) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
        (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
        δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
          ∃ H : R3 → Matrix (Fin 3) (Fin 3) ℝ,
            (∀ y, D.push (fun x => 1 + P x) y = 1 + H y) ∧
            MSmall 5 (K * δ) H ∧ (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0) ∧
            (∀ y, (H y).IsSymm) ∧
            (∀ (κ : R3) (k : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ K * ε * ‖κ‖) ∧
            ∀ u v : H1Box3 (L + 1),
              (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
                h1AnisoBilin (L + 1) (fun x => 1 + H x) u e = 0) →
              (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
              |h1AnisoBilin (L + 1) H u v| ≤ K * ε * ‖u‖ * ‖v‖ := by
  have hc12 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hdiff⟩ := exists_gauge_diffeo hL hGR
  obtain ⟨c, hc0, hc⟩ := exists_small_cubeCut (cutA_pos hL) (cutA_lt_cutB L) 2
  choose! Cf hCf0 hCf using hHI
  set CI : ℝ := ∑ k ∈ Finset.range 3, Cf k * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2) with hCIdef
  have hCIt : ∀ k ≤ 2, Cf k * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2) ≤ CI := fun k hk =>
    Finset.single_le_sum (f := fun k : ℕ => Cf k * (1 / 16 : ℝ) ^ (-(k : ℝ) - 3 / 2))
      (fun i hi => (mul_pos (hCf0 i (by simp at hi; omega)) (by positivity)).le)
      (Finset.mem_range.2 (by omega))
  have hCI0 : 0 ≤ CI := Finset.sum_nonneg fun i hi =>
    (mul_pos (hCf0 i (by simp at hi; omega)) (by positivity)).le
  set Nc : ℝ := ∑ j : Fin 3, ‖embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)‖
  have hNc0 : 0 ≤ Nc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set V : ℝ := volume.real (InteriorGaugeKernelSubCube3D.closedBox3 (L + 7 / 16))
  have hV0 : 0 ≤ V := measureReal_nonneg
  set Λ := liftConst (L + 1)
  have hΛ := liftConst_pos (L + 1)
  set KF : ℝ := (L + 1) * (V * (12 * c * (CI * ((1 + (L + 1) ^ 2 / 12) * (Λ * Nc)))))
  have hKF0 : 0 ≤ KF := by positivity
  refine ⟨min δ₁ (1 / (6 * K₁)), lt_min hδ₁ (by positivity), K₁ + KF + Λ ^ 2 + 1, by positivity,
    ?_⟩
  intro δ ε P hPc h1c hE hE1 hδ hP hP0 hε hgap
  have hδa : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  have hδb : K₁ * δ ≤ 1 / 6 := by
    have h := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  obtain ⟨w, hw, hwa, D, hF, hK, -, -, -, hH5⟩ := hdiff δ P hPc hE hδa hP hP0
  set H : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun y => D.push (fun x => 1 + P x) y - 1 with hHdef
  have hpush : ∀ y, D.push (fun x => 1 + P x) y = 1 + H y := fun y => by simp [hHdef]
  have hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k := fun i k => by
    have h18 := (hP i k).1
    simp only [Matrix.add_apply]
    exact contDiff_const.add (h18.of_le (by norm_num))
  have hw2 : ∀ l, ContDiff ℝ 2 (w l) := fun l => (hw l).1.of_le (by norm_num)
  -- the coordinate change is the identity near the faces
  have hfix : ∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x := by
    intro x ⟨j, hj⟩
    rw [hF]
    have hz : ∀ l, gaugeCut hL x * w l x = 0 := fun l => by
      unfold gaugeCut
      rw [cubeCut_eq_zero _ _ ⟨j, by unfold cutB; linarith⟩, zero_mul]
    have : vecOf (fun l y => gaugeCut hL y * w l y) x = 0 := by
      ext l; rw [vecOf_apply, hz l]; rfl
    dsimp only
    rw [this, add_zero]
  have hKset : ∀ y, y ∉ boxSetND b3 (L + 1 / 2) → y ∉ D.K := fun y hy hyK => by
    rw [hK] at hyK
    apply hy
    rw [mem_boxSetND_iff]
    intro i
    have h := abs_le.1 ((mem_closedBox3_iff.1 hyK) i)
    constructor <;> linarith [h.1, h.2]
  have hH0 : ∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0 := fun y hy => by
    simp only [hHdef]
    rw [D.push_of_not_mem _ (hKset y hy), hP0 y fun h => hy (boxSetND_mono (by linarith) h)]
    simp
  have hsymP : ∀ y, (D.push (fun x => 1 + P x) y).IsSymm := fun y => by
    rw [D.push_apply]; exact CubeDiffeo.isSymm_pushforwardMatAt (hE _).1
  have hsym : ∀ y, (H y).IsSymm := fun y => (hsymP y).sub Matrix.isSymm_one
  have hEP : IsAnisoElliptic (1 / 2) 2 (D.push fun x => 1 + P x) := by
    have h := isAnisoElliptic_one_add (H := H) (fun y => (hpush y) ▸ hsymP y)
      (fun y i k => ((hH5 i k).abs_le y).trans hδb)
    have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
    rw [he]; exact h
  have hgap' := gapLe_succ hL hPc hE hP0 hε hgap
  refine ⟨D, hfix, H, hpush, (hH5.mono ?_), hH0, hsym, ?_, ?_⟩
  · nlinarith
  · -- the Fourier clause
    intro κ k
    have hR : ∀ y, y ∉ Metric.closedBall (0 : R3) (L + 1) → D.push (fun x => 1 + P x) y - 1 = 0 :=
      fun y hy => hH0 y fun hb => hy (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_boxSetND hL.le hb)
    set B := CI * ‖gaugePsi hL hPc hE k‖
    have hB0 : 0 ≤ B := by positivity
    have hwb : ∀ k' ≤ 2, ∀ x : R3, (∀ i, |x i| ≤ (L + 1 / 2) / 2) →
        (∃ i, (L + 3 / 8) / 2 ≤ |x i|) → ‖iteratedFDeriv ℝ k' (w k) x‖ ≤ B := by
      intro k' hk' x hx1 hx2
      refine (interior_bound hL hPc hE hP0 (hCf0 k' (by omega)).le (hCf k' (by omega)) k (w k)
        (hw k).1 (hwa k) x hx1 hx2).trans ?_
      exact mul_le_mul_of_nonneg_right (hCIt k' hk') (norm_nonneg _)
    have hS := InteriorGaugeKernelSubCube3D.isCompact_closedBox3 (L + 7 / 16)
    have hint : ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ V * (12 * c * B) := by
      rw [← smul_eq_mul, ← integral_indicator_const _ hS.isClosed.measurableSet]
      refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_
        (Eventually.of_forall fun x => abs_srcDiv_le hL hPc hE D hw2 hF hP0 k (hwa k) hA1 hc hB0
          hwb x)
      exact (integrable_indicator_iff hS.isClosed.measurableSet).2
        (integrableOn_const hS.measure_lt_top.ne)
    have hψ := norm_gaugePsi_le hL hPc hE hP0 hε hgap k
    have hY : ‖restrH1 (lt_succ L).le hL (dirCoord hL hPc hE k)‖ ≤ Λ * Nc := by
      refine (norm_restrH1_le _ hL _).trans ?_
      have h := norm_lift_le (pos_succ hL) hc12 hPc hE
        (embH1 (L + 1) (pos_succ hL) (coordFn k) (contDiff_coordFn k))
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ.le)
      exact Finset.single_le_sum (f := fun j : Fin 3 =>
        ‖embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ k)
    have hBle : B ≤ CI * ((1 + (L + 1) ^ 2 / 12) * ε * (Λ * Nc)) := by
      refine mul_le_mul_of_nonneg_left (hψ.trans ?_) hCI0
      exact mul_le_mul_of_nonneg_left hY (by positivity)
    have hM : ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤
        V * (12 * c * (CI * ((1 + (L + 1) ^ 2 / 12) * ε * (Λ * Nc)))) :=
      hint.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBle (by positivity)) hV0)
    have hfour := norm_sum_hatH_push_le D hA1 (by linarith) hR k hM κ
    refine hfour.trans ?_
    have hκ := norm_nonneg κ
    have hKF : (L + 1) * (V * (12 * c * (CI * ((1 + (L + 1) ^ 2 / 12) * ε * (Λ * Nc))))) =
        KF * ε := by simp only [KF]; ring
    calc ‖κ‖ * (L + 1) * (V * (12 * c * (CI * ((1 + (L + 1) ^ 2 / 12) * ε * (Λ * Nc)))))
        = KF * ε * ‖κ‖ := by rw [mul_assoc, hKF]; ring
      _ ≤ (K₁ + KF + Λ ^ 2 + 1) * ε * ‖κ‖ := by
          gcongr
          nlinarith [sq_nonneg Λ]
  · -- the transfer clause
    intro u v hu hv
    have hu' : ∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
        h1AnisoBilin (L + 1) (D.push fun x => 1 + P x) u e = 0 := by
      have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
      rw [he]; exact hu
    have hDfix : ∀ x : R3, (∃ j, (L + 1) / 2 ≤ |x j|) → D.F x = x := fun x ⟨j, hj⟩ =>
      hfix x ⟨j, by linarith⟩
    have hPA : ∀ i j, Continuous fun x => D.push (fun x => 1 + P x) x i j := fun i j =>
      (D.contDiff_push hA1 i j).continuous
    have ht := abs_bilin_push_sub_one_le (pos_succ hL) hc12 D hDfix hPc hE hPA hEP hE1 hgap' hu' hv
    refine ht.trans ?_
    have h0 : 0 ≤ ε * ‖u‖ * ‖v‖ := by positivity
    have hK : Λ ^ 2 ≤ K₁ + KF + Λ ^ 2 + 1 := by linarith
    calc Λ ^ 2 * ε * ‖u‖ * ‖v‖ = Λ ^ 2 * (ε * ‖u‖ * ‖v‖) := by ring
      _ ≤ (K₁ + KF + Λ ^ 2 + 1) * (ε * ‖u‖ * ‖v‖) := mul_le_mul_of_nonneg_right hK h0
      _ = (K₁ + KF + Λ ^ 2 + 1) * ε * ‖u‖ * ‖v‖ := by ring
end Final

end MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
