/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
public import MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D
public import MathlibExt.Analysis.Scattering.BoxC2Dense3D

/-!
# Weak solutions on a neighbourhood of a cube are `H¹` solutions on the cube

Rung A4 bridge. A function `u : ℝ³ → ℂ` with weak gradient `g` on an open set containing the
closed ball `B̄_R ⊇ Q̄_L`, both in `L²(B̄_R)`, restricts (real and imaginary parts) to elements of
`H1Box3 L`; when `(1 + H) g` is weakly divergence free there, the restrictions are weak
`(1 + H)`-solutions against `H¹₀(Q_L)`. The test functions of `H1Box3`/`H¹₀` (`C²`, vanishing on
`∂Q_L`, not compactly supported in `Q_L`) are reached by
`CaroRogersMollifierDensity3D.exists_schwartz_H1_approx_box`.

* `box_identity`: the limit step.
* `transferLe_of_bilin`: an `H1Box3`-level transfer bound gives `TransferLe` (with a factor `4`).
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
open MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.CaroRogersMollifierDensity3D (crBoxSet)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Small helpers -/

theorem norm_integral_mul_le {f g : R3 → ℂ} (hf : MemLp f 2) (hg : MemLp g 2) :
    ‖∫ x, f x * g x‖ ≤ (eLpNorm f 2 volume).toReal * (eLpNorm g 2 volume).toReal := by
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := volume) Real.HolderConjugate.two_two
    (f := fun x => ‖f x‖) (g := fun x => ‖g x‖) (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun _ => norm_nonneg _) (by simpa using hf.norm) (by simpa using hg.norm)
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    hg.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [norm_mul]
  convert h1 using 3 <;> norm_num

theorem boxSetND_eq_crBoxSet (L : ℝ) : boxSetND b3 L = crBoxSet L := by
  ext x
  rw [BoxC2Dense3D.mem_boxSetND_iff]
  change _ ↔ ∀ j, x j ∈ Ioc (-L / 2) (L / 2)
  exact forall_congr' fun j => mem_Ioc.symm

/-- A function vanishing on the faces of `Q_L` vanishes at every point with one coordinate `±L/2`
and the others in `(-L/2, L/2]` (as in the gauge assembly). -/
theorem face_zero {L : ℝ} {e : R3 → ℝ} (hb : VanishesBoxBdryR L e) (x : R3)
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

theorem fderiv_ofReal_apply {e : R3 → ℝ} {x : R3} (he : DifferentiableAt ℝ e x) (w : R3) :
    fderiv ℝ (fun y => (e y : ℂ)) x w = (fderiv ℝ e x w : ℂ) := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp x he.hasFDerivAt
  rw [show (fun y => (e y : ℂ)) = Complex.ofRealCLM ∘ e from rfl, h.fderiv]
  rfl

theorem eq_zero_of_forall_le {T : ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ η : ℝ, 0 < η → ‖T‖ ≤ C * η) :
    T = 0 := by
  refine norm_le_zero_iff.mp (le_of_forall_pos_le_add fun η hη => ?_)
  have := h (η / (C + 1)) (by positivity)
  have h2 : C * (η / (C + 1)) ≤ η := by
    rw [mul_div_assoc']; rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

theorem memLp_indicator_box {L : ℝ} {F : R3 → ℂ} (hF : Continuous F) :
    MemLp ((boxSetND b3 L).indicator F) 2 := by
  rw [memLp_indicator_iff_restrict (measurableSet_boxSetND b3 L).nullMeasurableSet]
  exact memLp_two_μBox3_of_continuous L hF

/-! ### The limit step -/

/-- If `∫ q χ + Σ ∫ pᵢ ∂ᵢχ = 0` for smooth `χ` supported in `B̄_R ⊇ Q̄_L`, the same holds over
`Q_L` for every `C²` function `e` vanishing on `∂Q_L`. -/
theorem box_identity {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : 3 * (L / 2) ^ 2 < R ^ 2)
    {q : R3 → ℂ} {p : Fin 3 → R3 → ℂ} (hq : MemLp q 2) (hp : ∀ i, MemLp (p i) 2)
    (h : ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ →
      tsupport χ ⊆ Metric.closedBall 0 R →
      (∫ x, q x * χ x) + ∑ i, ∫ x, p i x * fderiv ℝ χ x 𝐞(i) = 0)
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    ∫ x in boxSetND b3 L, (q x * e x + ∑ i, p i x * gradVec e x i) = 0 := by
  set F : R3 → ℂ := fun x => (e x : ℂ) with hFdef
  have hF : ContDiff ℝ 2 F := Complex.ofRealCLM.contDiff.comp he
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by norm_num)
  have hbdry := CaroRogersMollifierDensity3D.hbdry_of_face hL hF.continuous
    (fun x hx => by simp [F, face_zero hb x hx])
  have hQ := measurableSet_boxSetND b3 L
  set dF : Fin 3 → R3 → ℂ := fun i x => fderiv ℝ F x 𝐞(i) with hdF
  have hdFc : ∀ i, Continuous (dF i) := fun i =>
    (hF1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdFe : ∀ i x, dF i x = (gradVec e x i : ℂ) := fun i x =>
    fderiv_ofReal_apply ((he.differentiable (by norm_num)) x) _
  have m1 := memLp_indicator_box (L := L) hF.continuous
  have m2 := fun i => memLp_indicator_box (L := L) (hdFc i)
  -- the target as a global integral
  set T : ℂ := (∫ x, q x * (boxSetND b3 L).indicator F x) +
    ∑ i, ∫ x, p i x * (boxSetND b3 L).indicator (dF i) x with hT
  have hgoal : ∫ x in boxSetND b3 L, (q x * e x + ∑ i, p i x * gradVec e x i) = T := by
    have hsum : (fun x => (boxSetND b3 L).indicator
        (fun x => q x * e x + ∑ i, p i x * gradVec e x i) x) = fun x =>
          q x * (boxSetND b3 L).indicator F x +
            ∑ i, p i x * (boxSetND b3 L).indicator (dF i) x := by
      funext x
      by_cases hx : x ∈ boxSetND b3 L
      · simp only [indicator_of_mem hx, F, hdFe]
      · simp [indicator_of_notMem hx]
    have i1 : Integrable fun x => q x * (boxSetND b3 L).indicator F x := hq.integrable_mul m1
    have i2 : ∀ i, Integrable fun x => p i x * (boxSetND b3 L).indicator (dF i) x :=
      fun i => (hp i).integrable_mul (m2 i)
    have i3 : Integrable fun x => ∑ i, p i x * (boxSetND b3 L).indicator (dF i) x :=
      integrable_finsetSum _ fun i _ => i2 i
    rw [← integral_indicator hQ, integral_congr_ae (Eventually.of_forall fun x => congrFun hsum x),
      integral_add i1 i3, integral_finsetSum _ fun i _ => i2 i]
  rw [hgoal]
  set C : ℝ := (eLpNorm q 2 volume).toReal + ∑ i, (eLpNorm (p i) 2 volume).toReal
  refine eq_zero_of_forall_le (C := C) (by positivity) fun η hη => ?_
  obtain ⟨u, hu0, hu1, hu2⟩ :=
    CaroRogersMollifierDensity3D.exists_schwartz_H1_approx_box hL hR hLR hF1 hbdry hη
  rw [← boxSetND_eq_crBoxSet] at hu1 hu2
  have hus : ContDiff ℝ ∞ (fun x => u x) := u.smooth ⊤
  have hsupp : ∀ x, x ∉ Metric.closedBall (0 : R3) R → u x = 0 := fun x hx =>
    hu0 x (by simpa using hx)
  have hcs : HasCompactSupport (fun x => u x) :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) hsupp
  have hts : tsupport (fun x => u x) ⊆ Metric.closedBall 0 R :=
    closure_minimal (fun x hx => by_contra fun h => hx (hsupp x h)) Metric.isClosed_closedBall
  have h0 := h _ hus hcs hts
  have hum : MemLp (fun x => u x) 2 := hus.continuous.memLp_of_hasCompactSupport hcs
  have hdum : ∀ i, MemLp (fun x => fderiv ℝ (fun x => u x) x 𝐞(i)) 2 := fun i =>
    ((hus.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hcs.fderiv_apply (𝕜 := ℝ) _)
  have hdiff : T = (∫ x, q x * ((boxSetND b3 L).indicator F x - u x)) +
      ∑ i, ∫ x, p i x * ((boxSetND b3 L).indicator (dF i) x -
        fderiv ℝ (fun x => u x) x 𝐞(i)) := by
    have e1 : ∫ x, q x * ((boxSetND b3 L).indicator F x - u x) =
        (∫ x, q x * (boxSetND b3 L).indicator F x) - ∫ x, q x * u x := by
      simp only [mul_sub]
      exact integral_sub (hq.integrable_mul m1) (hq.integrable_mul hum)
    have e2 : ∀ i, ∫ x, p i x * ((boxSetND b3 L).indicator (dF i) x -
        fderiv ℝ (fun x => u x) x 𝐞(i)) = (∫ x, p i x * (boxSetND b3 L).indicator (dF i) x) -
          ∫ x, p i x * fderiv ℝ (fun x => u x) x 𝐞(i) := fun i => by
      simp only [mul_sub]
      exact integral_sub ((hp i).integrable_mul (m2 i)) ((hp i).integrable_mul (hdum i))
    rw [e1, Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, hT]
    linear_combination h0
  rw [hdiff]
  have k1 : ‖∫ x, q x * ((boxSetND b3 L).indicator F x - u x)‖ ≤
      (eLpNorm q 2 volume).toReal * η := by
    refine (norm_integral_mul_le hq (m1.sub hum)).trans ?_
    gcongr
    exact ENNReal.toReal_le_of_le_ofReal hη.le hu1
  have k2 : ∀ i, ‖∫ x, p i x * ((boxSetND b3 L).indicator (dF i) x -
      fderiv ℝ (fun x => u x) x 𝐞(i))‖ ≤ (eLpNorm (p i) 2 volume).toReal * η := fun i => by
    refine (norm_integral_mul_le (hp i) ((m2 i).sub (hdum i))).trans ?_
    gcongr
    have := hu2 𝐞(i)
    rw [show ‖𝐞(i)‖ = 1 by simp, mul_one] at this
    exact ENNReal.toReal_le_of_le_ofReal hη.le this
  calc _ ≤ ‖∫ x, q x * ((boxSetND b3 L).indicator F x - u x)‖ +
        ∑ i, ‖∫ x, p i x * ((boxSetND b3 L).indicator (dF i) x -
          fderiv ℝ (fun x => u x) x 𝐞(i))‖ :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    _ ≤ (eLpNorm q 2 volume).toReal * η + ∑ i, (eLpNorm (p i) 2 volume).toReal * η :=
        add_le_add k1 (Finset.sum_le_sum fun i _ => k2 i)
    _ = C * η := by rw [← Finset.sum_mul]; ring

/-! ### Elements of `H1Box3` from a value and a gradient -/

/-- The jet `(f, g₀, g₁, g₂)`. -/
def jetOf (f : R3 → ℝ) (g : Fin 3 → R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (f x) (fun j : Fin 3 => g j x) k)

theorem jetOf_eq (f : R3 → ℝ) (g : Fin 3 → R3 → ℝ) : jetOf f g = fun x =>
    f x • EuclideanSpace.single 0 (1 : ℝ) + g 0 x • EuclideanSpace.single 1 (1 : ℝ) +
      g 1 x • EuclideanSpace.single 2 (1 : ℝ) + g 2 x • EuclideanSpace.single 3 (1 : ℝ) := by
  funext x; ext k
  have h1 : (Fin.cases (f x) (fun j => g j x) (1 : Fin 4) : ℝ) = g 0 x := rfl
  have h2 : (Fin.cases (f x) (fun j => g j x) (2 : Fin 4) : ℝ) = g 1 x := rfl
  have h3 : (Fin.cases (f x) (fun j => g j x) (3 : Fin 4) : ℝ) = g 2 x := rfl
  fin_cases k <;> simp [jetOf, h1, h2, h3]

theorem memLp_smul_single {μ : Measure R3} {f : R3 → ℝ} (hf : MemLp f 2 μ) (k : Fin 4) :
    MemLp (fun x => f x • EuclideanSpace.single k (1 : ℝ)) 2 μ :=
  hf.of_le_mul (c := 1) (hf.aestronglyMeasurable.smul_const _) (Eventually.of_forall fun x => by simp [norm_smul])

theorem memLp_jetOf {μ : Measure R3} {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ} (hf : MemLp f 2 μ)
    (hg : ∀ j, MemLp (g j) 2 μ) : MemLp (jetOf f g) 2 μ := by
  rw [jetOf_eq]
  exact (((memLp_smul_single hf 0).add (memLp_smul_single (hg 0) 1)).add
    (memLp_smul_single (hg 1) 2)).add (memLp_smul_single (hg 2) 3)

theorem norm_sq_jetOf (f : R3 → ℝ) (g : Fin 3 → R3 → ℝ) (x : R3) :
    ‖jetOf f g x‖ ^ 2 = f x ^ 2 + ∑ j, g j x ^ 2 := by
  have h1 : (Fin.cases (f x) (fun j => g j x) (1 : Fin 4) : ℝ) = g 0 x := rfl
  have h2 : (Fin.cases (f x) (fun j => g j x) (2 : Fin 4) : ℝ) = g 1 x := rfl
  have h3 : (Fin.cases (f x) (fun j => g j x) (3 : Fin 4) : ℝ) = g 2 x := rfl
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_three]
  simp [jetOf, sq_abs, h1, h2, h3]
  ring

/-- `(f, g)` as an element of `H¹(Q_L)`, given the weak-gradient identity against the tests of
`H1Box3`. -/
def toH1 (L : ℝ) (f : R3 → ℝ) (g : Fin 3 → R3 → ℝ) (hf : MemLp f 2 (μBox3 L))
    (hg : ∀ j, MemLp (g j) 2 (μBox3 L))
    (hw : ∀ φ : R3 → ℝ, ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x in boxSetND b3 L, (f x * gradVec φ x j + g j x * φ x) = 0) : H1Box3 L :=
  ⟨(memLp_jetOf hf hg).toLp _, fun φ hφ hb j => by
    rw [NearConstantBoundaryData3D.inner_ibpTestLp, ← hw φ hφ hb j]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_jetOf hf hg).coeFn_toLp] with x hx
    rw [hx]
    simp [jetOf]⟩

theorem toH1_coe {L : ℝ} {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ} (hf : MemLp f 2 (μBox3 L))
    (hg : ∀ j, MemLp (g j) 2 (μBox3 L)) (hw) :
    ((toH1 L f g hf hg hw).1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f g :=
  (memLp_jetOf hf hg).coeFn_toLp

theorem embH1_coe {L : ℝ} (hL : 0 < L) {v : R3 → ℝ} (hv : ContDiff ℝ 1 v) :
    ((embH1 L hL v hv).1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L]
      jetOf v (fun j x => gradVec v x j) :=
  (memLp_two_μBox3_of_continuous L (continuous_jet4 hv)).coeFn_toLp

theorem norm_sq_of_coe {L : ℝ} {U : H1Box3 L} {f : R3 → ℝ} {g : Fin 3 → R3 → ℝ}
    (hU : (U.1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f g) :
    ‖U‖ ^ 2 = ∫ x in boxSetND b3 L, (f x ^ 2 + ∑ j, g j x ^ 2) := by
  change ‖U.1‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hU] with x hx
  rw [real_inner_self_eq_norm_sq, hx, norm_sq_jetOf]

theorem h1AnisoBilin_of_coe {L : ℝ} (A : AnisoMatR 3) {U V : H1Box3 L} {f f' : R3 → ℝ}
    {g g' : Fin 3 → R3 → ℝ}
    (hU : (U.1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f g)
    (hV : (V.1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f' g') :
    h1AnisoBilin L A U V = ∫ x in boxSetND b3 L, ∑ i, ∑ j, g i x * A x i j * g' j x := by
  unfold h1AnisoBilin
  refine integral_congr_ae ?_
  filter_upwards [hU, hV] with x h1 h2
  rw [h1, h2]
  simp only [jetOf, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [Fin.cases_succ]
  ring

/-! ### The bridge -/

theorem box_subset_closedBall {L R : ℝ} (hR : 0 < R) (hLR : 3 * (L / 2) ^ 2 < R ^ 2) :
    boxSetND b3 L ⊆ Metric.closedBall (0 : R3) R := fun x hx => by
  rw [boxSetND_eq_crBoxSet] at hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact ((CaroRogersMollifierDensity3D.norm_le_crBoxRad
    (CaroRogersMollifierDensity3D.crBoxSet_subset hx)).trans
    (CaroRogersMollifierDensity3D.crBoxRad_lt hR hLR).le)

theorem exists_bound_of_box {L : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j) (hHs : ∀ x, x ∉ boxSetND b3 L → H x = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x i j, |H x i j| ≤ M := by
  have hf : Continuous fun x => ∑ i, ∑ j, |H x i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hHc i j).abs
  obtain ⟨C, hC⟩ := (BoxSobolevH1DtN3D.isCompact_closedBox3 L).exists_bound_of_continuousOn
    hf.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x i j => ?_⟩
  have hle : |H x i j| ≤ ∑ i, ∑ j, |H x i j| :=
    (Finset.single_le_sum (f := fun j => |H x i j|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, |H x i j|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
  by_cases hx : x ∈ boxSetND b3 L
  · have := hC x (BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L hx)
    rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => abs_nonneg _)] at this
    exact hle.trans (this.trans (le_max_left _ _))
  · simp [hHs x hx]

theorem integral_indicator_mul {S : Set R3} {f k : R3 → ℂ} (hk : ∀ x ∉ S, k x = 0) :
    ∫ x, S.indicator f x * k x = ∫ x, f x * k x := by
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ S
  · simp [indicator_of_mem hx]
  · simp [indicator_of_notMem hx, hk x hx]

theorem fderiv_eq_zero_off {χ : R3 → ℂ} {x : R3} (hx : x ∉ tsupport χ) (w : R3) :
    fderiv ℝ χ x w = 0 := by
  have : fderiv ℝ χ x = 0 := Function.notMem_support.mp fun h => hx (support_fderiv_subset ℝ h)
  simp [this]

theorem setIntegral_re_im {S : Set R3} {F : R3 → ℂ} (hF : Integrable F (volume.restrict S))
    (h : ∫ x in S, F x = 0) : (∫ x in S, (F x).re) = 0 ∧ ∫ x in S, (F x).im = 0 := by
  constructor
  · have := integral_re hF; simp only [RCLike.re_to_complex] at this; rw [this, h]; simp
  · have := integral_im hF; simp only [RCLike.im_to_complex] at this; rw [this, h]; simp

variable {L R : ℝ} (hL : 0 < L) (hR : 0 < R) (hLR : 3 * (L / 2) ^ 2 < R ^ 2)

include hL hR hLR in
/-- The complex weak-gradient identity over `Q_L` against the tests of `H1Box3`. -/
theorem weakGrad_box {U : Set R3} (hKU : Metric.closedBall (0 : R3) R ⊆ U) {u : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hu : MemLp u 2 (volume.restrict (Metric.closedBall 0 R)))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (Metric.closedBall 0 R)))
    (hgrad : IsWeakGradOn U u g) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) (j : Fin 3) :
    ∫ x in boxSetND b3 L, (g j x * e x + u x * gradVec e x j) = 0 := by
  set Bl := Metric.closedBall (0 : R3) R
  have hBm : MeasurableSet Bl := Metric.isClosed_closedBall.measurableSet
  have hu' : MemLp (Bl.indicator u) 2 := (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 hu
  have hg' : ∀ j, MemLp (Bl.indicator (g j)) 2 := fun j =>
    (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 (hg j)
  set p : Fin 3 → R3 → ℂ := fun i => if i = j then Bl.indicator u else 0 with hp
  have hpm : ∀ i, MemLp (p i) 2 := fun i => by
    by_cases hij : i = j
    · simp only [hp, hij, ite_true]; exact hu'
    · simp only [hp, hij, ite_false]; exact MemLp.zero
  have key := box_identity hL hR hLR (hg' j) hpm (fun χ hχ hχc hχs => by
    have h1 := hgrad χ hχ hχc (hχs.trans hKU) j
    have hz : ∀ x ∉ Bl, χ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport
      (fun h => hx (hχs h))
    have hdz : ∀ x ∉ Bl, fderiv ℝ χ x 𝐞(j) = 0 := fun x hx =>
      fderiv_eq_zero_off (fun h => hx (hχs h)) _
    rw [Finset.sum_eq_single j (fun i _ hij => by simp [hp, hij]) (by simp)]
    simp only [hp, ite_true]
    rw [integral_indicator_mul hz, integral_indicator_mul hdz, h1]
    ring) he hb
  rw [← key]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
  have hxB : x ∈ Bl := box_subset_closedBall hR hLR hx
  rw [Finset.sum_eq_single j (fun i _ hij => by simp [hp, hij]) (by simp)]
  simp [hp, indicator_of_mem hxB]

include hL hR hLR in
/-- The complex weak divergence identity over `Q_L` against the tests of `H1Box3`. -/
theorem weakDiv_box {U : Set R3} (hKU : Metric.closedBall (0 : R3) R ⊆ U)
    {F : Fin 3 → R3 → ℂ} (hF : ∀ i, MemLp (F i) 2 (volume.restrict (Metric.closedBall 0 R)))
    (hdiv : IsWeakDivFreeOn U F) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) :
    ∫ x in boxSetND b3 L, ∑ i, F i x * gradVec e x i = 0 := by
  set Bl := Metric.closedBall (0 : R3) R
  have hBm : MeasurableSet Bl := Metric.isClosed_closedBall.measurableSet
  have hF' : ∀ i, MemLp (Bl.indicator (F i)) 2 := fun i =>
    (memLp_indicator_iff_restrict hBm.nullMeasurableSet).2 (hF i)
  have key := box_identity hL hR hLR (q := 0) MemLp.zero hF' (fun χ hχ hχc hχs => by
    have h1 := hdiv χ hχ hχc (hχs.trans hKU)
    have hdz : ∀ i, ∀ x ∉ Bl, fderiv ℝ χ x 𝐞(i) = 0 := fun i x hx =>
      fderiv_eq_zero_off (fun h => hx (hχs h)) _
    simp only [Pi.zero_apply, zero_mul, integral_zero, zero_add]
    rw [Finset.sum_congr rfl fun i _ => integral_indicator_mul (hdz i)]
    exact h1) he hb
  rw [← key]
  refine setIntegral_congr_fun (measurableSet_boxSetND b3 L) fun x hx => ?_
  have hxB : x ∈ Bl := box_subset_closedBall hR hLR hx
  simp [indicator_of_mem hxB]

include hL hR hLR in
/-- Real and imaginary parts of `weakGrad_box`, in the form `toH1` asks for. -/
theorem weakGrad_box_parts {U : Set R3} (hKU : Metric.closedBall (0 : R3) R ⊆ U) {u : R3 → ℂ}
    {g : Fin 3 → R3 → ℂ} (hu : MemLp u 2 (volume.restrict (Metric.closedBall 0 R)))
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (Metric.closedBall 0 R)))
    (hgrad : IsWeakGradOn U u g) {e : R3 → ℝ} (he : ContDiff ℝ 2 e)
    (hb : VanishesBoxBdryR L e) (j : Fin 3) :
    (∫ x in boxSetND b3 L, ((u x).re * gradVec e x j + (g j x).re * e x)) = 0 ∧
      ∫ x in boxSetND b3 L, ((u x).im * gradVec e x j + (g j x).im * e x) = 0 := by
  have hQB := box_subset_closedBall hR hLR (L := L)
  have huQ : MemLp u 2 (μBox3 L) := hu.mono_measure (Measure.restrict_mono hQB le_rfl)
  have hgQ : MemLp (g j) 2 (μBox3 L) := (hg j).mono_measure (Measure.restrict_mono hQB le_rfl)
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hint : Integrable (fun x => g j x * (e x : ℂ) + u x * (gradVec e x j : ℂ)) (μBox3 L) :=
    (hgQ.integrable_mul (memLp_two_μBox3_of_continuous L
      (continuous_ofReal.comp he.continuous))).add (huQ.integrable_mul
        (memLp_two_μBox3_of_continuous L (continuous_ofReal.comp
          (continuous_gradVec_coord_h1 he1 j))))
  obtain ⟨h1, h2⟩ := setIntegral_re_im hint (weakGrad_box hL hR hLR hKU hu hg hgrad he hb j)
  constructor
  · rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  · rw [← h2]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring

theorem norm_one_add_le {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {M : ℝ}
    (hM : ∀ x i j, |H x i j| ≤ M) (x : R3) (i j : Fin 3) : |(1 + H x) i j| ≤ 1 + M := by
  rw [Matrix.add_apply]
  refine (abs_add_le _ _).trans (add_le_add ?_ (hM x i j))
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem memLp_flux {μ : Measure R3} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j) {M : ℝ} (hM : ∀ x i j, |H x i j| ≤ M)
    {g : Fin 3 → R3 → ℂ} (hg : ∀ j, MemLp (g j) 2 μ) (i : Fin 3) :
    MemLp (fun x => ∑ j, ((1 + H x) i j : ℂ) * g j x) 2 μ := by
  refine memLp_finsetSum _ fun j _ => ?_
  have hc : Continuous fun x => ((1 + H x) i j : ℂ) := by
    simp only [Matrix.add_apply]; push_cast
    exact continuous_const.add (continuous_ofReal.comp (hHc i j))
  refine (hg j).of_le_mul (c := 1 + M) (hc.aestronglyMeasurable.mul (hg j).aestronglyMeasurable)
    (Eventually.of_forall fun x => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (norm_one_add_le hM x i j) (norm_nonneg _)

include hL hR hLR in
/-- Real and imaginary parts of `weakDiv_box` for the flux `(1 + H) g`. -/
theorem weakDiv_box_parts {U : Set R3} (hKU : Metric.closedBall (0 : R3) R ⊆ U)
    {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hHc : ∀ i j, Continuous fun x => H x i j) {M : ℝ}
    (hM : ∀ x i j, |H x i j| ≤ M) {g : Fin 3 → R3 → ℂ}
    (hg : ∀ j, MemLp (g j) 2 (volume.restrict (Metric.closedBall 0 R)))
    (hdiv : IsWeakDivFreeOn U (fun i x => ∑ j, ((1 + H x) i j : ℂ) * g j x))
    {e : R3 → ℝ} (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) :
    (∫ x in boxSetND b3 L, ∑ i, ∑ j, (1 + H x) i j * (g j x).re * gradVec e x i) = 0 ∧
      ∫ x in boxSetND b3 L, ∑ i, ∑ j, (1 + H x) i j * (g j x).im * gradVec e x i = 0 := by
  have hQB := box_subset_closedBall hR hLR (L := L)
  have he1 : ContDiff ℝ 1 e := he.of_le (by norm_num)
  have hF := memLp_flux hHc hM hg
  have hint : Integrable (fun x => ∑ i, (∑ j, ((1 + H x) i j : ℂ) * g j x) *
      (gradVec e x i : ℂ)) (μBox3 L) :=
    integrable_finsetSum _ fun i _ => ((hF i).mono_measure
      (Measure.restrict_mono hQB le_rfl)).integrable_mul (memLp_two_μBox3_of_continuous L
        (continuous_ofReal.comp (continuous_gradVec_coord_h1 he1 i)))
  obtain ⟨h1, h2⟩ := setIntegral_re_im hint (weakDiv_box hL hR hLR hKU hF hdiv he hb)
  constructor
  · rw [← h1]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.re_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_re]
  · rw [← h2]; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.im_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [Complex.mul_im]

omit hR hLR in
include hL in
/-- An element whose gradient satisfies the weak `(1 + H)` equation against the `C²` tests is a
weak solution against `H¹₀(Q_L)`. -/
theorem solution_of_tests {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {c C : ℝ} (hc : 0 < c)
    (hAc : ∀ i j, Continuous fun x => (1 + H x) i j) (hE : IsAnisoElliptic c C fun x => 1 + H x)
    {UU : H1Box3 L} {f : R3 → ℝ} {gg : Fin 3 → R3 → ℝ}
    (hUU : (UU.1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f gg)
    (hsol : ∀ e : R3 → ℝ, ContDiff ℝ 2 e → VanishesBoxBdryR L e →
      ∫ x in boxSetND b3 L, ∑ i, ∑ j, (1 + H x) i j * gg j x * gradVec e x i = 0) :
    ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (fun x => 1 + H x) UU e = 0 := by
  refine H10Box3_closed_prop hL (P := fun e => h1AnisoBilin L (fun x => 1 + H x) UU e = 0)
    (isClosed_eq (continuous_h1AnisoBilin_right hc hAc hE UU) continuous_const) ?_
  intro e he hb
  rw [h1AnisoBilin_of_coe _ hUU (embH1_coe hL _), ← hsol e he hb]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hs : (1 + H x) j i = (1 + H x) i j := (hE x).1.apply i j
  rw [hs]; ring

theorem integrable_bilin_box {L : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j) {f : Fin 3 → R3 → ℝ}
    (hf : ∀ i, MemLp (f i) 2 (μBox3 L)) {w : Fin 3 → R3 → ℝ} (hw : ∀ j, Continuous (w j)) :
    Integrable (fun x => ∑ i, ∑ j, f i x * H x i j * w j x) (μBox3 L) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
    have := (hf i).integrable_mul (memLp_two_μBox3_of_continuous L ((hHc i j).mul (hw j)))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp only [Pi.mul_apply]; ring

theorem norm_le_sqrt_of_coe {L R : ℝ} (hQB : boxSetND b3 L ⊆ Metric.closedBall (0 : R3) R)
    {U : H1Box3 L} {f : R3 → ℝ} {gg : Fin 3 → R3 → ℝ}
    (hU : (U.1 : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jetOf f gg)
    (hf : MemLp f 2 (μBox3 L)) (hgg : ∀ j, MemLp (gg j) 2 (μBox3 L))
    {F : R3 → ℂ} {G : Fin 3 → R3 → ℂ} (hfF : ∀ x, f x ^ 2 ≤ ‖F x‖ ^ 2)
    (hgG : ∀ j x, gg j x ^ 2 ≤ ‖G j x‖ ^ 2)
    (hint : IntegrableOn (fun x => ‖F x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) (Metric.closedBall 0 R)) :
    ‖U‖ ≤ Real.sqrt (∫ x in Metric.closedBall 0 R, (‖F x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2)) := by
  rw [← Real.sqrt_sq (norm_nonneg U), norm_sq_of_coe hU]
  refine Real.sqrt_le_sqrt ?_
  have hQ := measurableSet_boxSetND b3 L
  calc ∫ x in boxSetND b3 L, (f x ^ 2 + ∑ j, gg j x ^ 2)
      ≤ ∫ x in boxSetND b3 L, (‖F x‖ ^ 2 + ∑ j, ‖G j x‖ ^ 2) :=
        setIntegral_mono_on (show IntegrableOn (fun x => f x ^ 2 + ∑ j, gg j x ^ 2) _ _ from
          hf.integrable_sq.add (integrable_finsetSum _ fun j _ => (hgg j).integrable_sq))
          (hint.mono_set hQB) hQ
          fun x _ => add_le_add (hfF x) (Finset.sum_le_sum fun j _ => hgG j x)
    _ ≤ _ := setIntegral_mono_set hint (Eventually.of_forall fun x => by
          simp only [Pi.zero_apply]; positivity) (Eventually.of_forall hQB)

theorem re_sq_le (z : ℂ) : z.re ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [sq, ← Complex.normSq_eq_norm_sq]; exact Complex.re_sq_le_normSq z

theorem im_sq_le (z : ℂ) : z.im ^ 2 ≤ ‖z‖ ^ 2 := by
  rw [sq, ← Complex.normSq_eq_norm_sq]; exact Complex.im_sq_le_normSq z

theorem contDiff_fderiv_apply {h : R3 → ℂ} (hh : ContDiff ℝ ∞ h) (i : Fin 3) :
    ContDiff ℝ ∞ fun y => fderiv ℝ h y 𝐞(i) :=
  (hh.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem divAnisoOpR_parts {h : R3 → ℂ} (hh : ContDiff ℝ ∞ h)
    (hharm : ∀ x, ∑ i, fderiv ℝ (fun y => fderiv ℝ h y 𝐞(i)) x 𝐞(i) = 0) (x : R3) :
    divAnisoOpR (fun _ => 1) (fun y => (h y).re) x = 0 ∧
      divAnisoOpR (fun _ => 1) (fun y => (h y).im) x = 0 := by
  rw [NearConstantBoundaryData3D.divAnisoOpR_one, NearConstantBoundaryData3D.divAnisoOpR_one]
  have e1 : ∀ i, (fun y => gradVec (fun z => (h z).re) y i) = fun y => (fderiv ℝ h y 𝐞(i)).re :=
    fun i => funext fun y => NearConstantBoundaryData3D.gradVec_re hh y i
  have e2 : ∀ i, (fun y => gradVec (fun z => (h z).im) y i) = fun y => (fderiv ℝ h y 𝐞(i)).im :=
    fun i => funext fun y => NearConstantBoundaryData3D.gradVec_im hh y i
  simp only [e1, e2, NearConstantBoundaryData3D.gradVec_re (contDiff_fderiv_apply hh _),
    NearConstantBoundaryData3D.gradVec_im (contDiff_fderiv_apply hh _)]
  rw [← Complex.re_sum, ← Complex.im_sum, hharm x]
  simp

theorem isAnisoElliptic_one : IsAnisoElliptic 1 1 fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  fun x => by
    refine ⟨Matrix.isSymm_one, fun v => ?_⟩
    have : dotProduct v ((1 : Matrix (Fin 3) (Fin 3) ℝ).mulVec v) = ∑ i, v i ^ 2 := by
      simp [dotProduct, sq]
    rw [this]; constructor <;> linarith

omit hR hLR in
include hL in
theorem harmonic_solution {v : R3 → ℝ} (hv : ContDiff ℝ ∞ v)
    (hz : ∀ x, divAnisoOpR (fun _ => 1) v x = 0) :
    ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (fun _ => 1) (embH1 L hL v (hv.of_le (by simp))) e = 0 := by
  intro e he
  have h2 : ContDiff ℝ 2 v := hv.of_le (by simp)
  rw [show embH1 L hL v (hv.of_le (by simp)) = embH1 L hL v (h2.of_le (by norm_num)) from rfl,
    h1AnisoBilin_embH1_eq_neg_div (A := fun _ => 1) hL one_pos (fun _ _ => contDiff_const)
      isAnisoElliptic_one h2 he]
  simp [hz]

include hL hR hLR in
/-- **Bridge.** A transfer bound at the level of `H1Box3 L` (weak `(1 + H)`-solutions against weak
harmonic functions) gives `TransferLe` on the closed ball `B̄_R ⊇ Q̄_L`, with a factor `4` from
the real and imaginary parts. -/
theorem transferLe_of_bilin {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j) (hHs : ∀ x, x ∉ boxSetND b3 L → H x = 0)
    {c C B : ℝ} (hc : 0 < c) (hE : IsAnisoElliptic c C fun x => 1 + H x) (hB : 0 ≤ B)
    (hT : ∀ u v : H1Box3 L,
      (∀ e ∈ H10Box3 L hL, h1AnisoBilin L (fun x => 1 + H x) u e = 0) →
      (∀ e ∈ H10Box3 L hL, h1AnisoBilin L (fun _ => 1) v e = 0) →
      |h1AnisoBilin L H u v| ≤ B * ‖u‖ * ‖v‖) :
    TransferLe (Metric.closedBall 0 R) (Metric.closedBall 0 R) (Metric.closedBall 0 R) H
      (4 * B) := by
  intro U _ hKU u g hu hg hgrad hdiv h hh hharm
  have hQB := box_subset_closedBall hR hLR (L := L)
  have hQ := measurableSet_boxSetND b3 L
  obtain ⟨M, -, hM⟩ := exists_bound_of_box hHc hHs
  have hAc : ∀ i j, Continuous fun x => (1 + H x) i j := fun i j => by
    simp only [Matrix.add_apply]; exact continuous_const.add (hHc i j)
  have hsym : ∀ x i j, H x j i = H x i j := fun x i j => by
    have h1 := (hE x).1.apply i j
    have e1 : (1 : Matrix (Fin 3) (Fin 3) ℝ) j i = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
      Matrix.isSymm_one.apply i j
    simp only [Matrix.add_apply] at h1
    linarith
  have hmono := Measure.restrict_mono hQB (le_refl (volume : Measure R3))
  have huQ : MemLp u 2 (μBox3 L) := hu.mono_measure hmono
  have hgQ : ∀ j, MemLp (g j) 2 (μBox3 L) := fun j => (hg j).mono_measure hmono
  have hurQ : MemLp (fun x => (u x).re) 2 (μBox3 L) := Complex.reCLM.comp_memLp' huQ
  have huiQ : MemLp (fun x => (u x).im) 2 (μBox3 L) := Complex.imCLM.comp_memLp' huQ
  have hgrQ : ∀ j, MemLp (fun x => (g j x).re) 2 (μBox3 L) := fun j =>
    Complex.reCLM.comp_memLp' (hgQ j)
  have hgiQ : ∀ j, MemLp (fun x => (g j x).im) 2 (μBox3 L) := fun j =>
    Complex.imCLM.comp_memLp' (hgQ j)
  have hpg := fun (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) (j : Fin 3) =>
    weakGrad_box_parts hL hR hLR hKU hu hg hgrad he hb j
  set UR := toH1 L (fun x => (u x).re) (fun j x => (g j x).re) hurQ hgrQ
    (fun φ hφ hb j => (hpg φ hφ hb j).1) with hURdef
  set UI := toH1 L (fun x => (u x).im) (fun j x => (g j x).im) huiQ hgiQ
    (fun φ hφ hb j => (hpg φ hφ hb j).2) with hUIdef
  have cR := toH1_coe (L := L) hurQ hgrQ (fun φ hφ hb j => (hpg φ hφ hb j).1)
  have cI := toH1_coe (L := L) huiQ hgiQ (fun φ hφ hb j => (hpg φ hφ hb j).2)
  have hpd := fun (e : R3 → ℝ) (he : ContDiff ℝ 2 e) (hb : VanishesBoxBdryR L e) =>
    weakDiv_box_parts hL hR hLR hKU hHc hM hg hdiv he hb
  have sR := solution_of_tests hL hc hAc hE cR (fun e he hb => (hpd e he hb).1)
  have sI := solution_of_tests hL hc hAc hE cI (fun e he hb => (hpd e he hb).2)
  -- the harmonic side
  have hhr : ContDiff ℝ ∞ fun x => (h x).re := Complex.reCLM.contDiff.comp hh
  have hhi : ContDiff ℝ ∞ fun x => (h x).im := Complex.imCLM.contDiff.comp hh
  set VR := embH1 L hL (fun x => (h x).re) (hhr.of_le (by simp))
  set VI := embH1 L hL (fun x => (h x).im) (hhi.of_le (by simp))
  have tR := harmonic_solution hL hhr fun x => (divAnisoOpR_parts hh hharm x).1
  have tI := harmonic_solution hL hhi fun x => (divAnisoOpR_parts hh hharm x).2
  have dR := embH1_coe hL (hhr.of_le (by simp) : ContDiff ℝ 1 fun x => (h x).re)
  have dI := embH1_coe hL (hhi.of_le (by simp) : ContDiff ℝ 1 fun x => (h x).im)
  have gR : ∀ x j, gradVec (fun x => (h x).re) x j = (fderiv ℝ h x 𝐞(j)).re :=
    fun x j => NearConstantBoundaryData3D.gradVec_re hh x j
  have gI : ∀ x j, gradVec (fun x => (h x).im) x j = (fderiv ℝ h x 𝐞(j)).im :=
    fun x j => NearConstantBoundaryData3D.gradVec_im hh x j
  -- norms
  set Nu := Real.sqrt (∫ x in Metric.closedBall 0 R, (‖u x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2))
  set Nh := Real.sqrt (∫ x in Metric.closedBall 0 R, (‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2))
  have hintu : IntegrableOn (fun x => ‖u x‖ ^ 2 + ∑ j, ‖g j x‖ ^ 2) (Metric.closedBall 0 R) :=
    hu.norm.integrable_sq.add (integrable_finsetSum _ fun j _ => (hg j).norm.integrable_sq)
  have hdh : ∀ i, Continuous fun x => fderiv ℝ h x 𝐞(i) := fun i =>
    (contDiff_fderiv_apply hh i).continuous
  have hinth : IntegrableOn (fun x => ‖h x‖ ^ 2 + ∑ i, ‖fderiv ℝ h x 𝐞(i)‖ ^ 2)
      (Metric.closedBall 0 R) :=
    ((hh.continuous.norm.pow 2).add (continuous_finsetSum _ fun i _ =>
      (hdh i).norm.pow 2)).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hdr : ∀ j, MemLp (fun x => gradVec (fun x => (h x).re) x j) 2 (μBox3 L) := fun j =>
    memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hhr.of_le (by simp)) j)
  have hdi : ∀ j, MemLp (fun x => gradVec (fun x => (h x).im) x j) 2 (μBox3 L) := fun j =>
    memLp_two_μBox3_of_continuous L (continuous_gradVec_coord_h1 (hhi.of_le (by simp)) j)
  have nUR : ‖UR‖ ≤ Nu := norm_le_sqrt_of_coe hQB cR hurQ hgrQ (fun x => re_sq_le _)
    (fun j x => re_sq_le _) hintu
  have nUI : ‖UI‖ ≤ Nu := norm_le_sqrt_of_coe hQB cI huiQ hgiQ (fun x => im_sq_le _)
    (fun j x => im_sq_le _) hintu
  have nVR : ‖VR‖ ≤ Nh := norm_le_sqrt_of_coe hQB dR
    (memLp_two_μBox3_of_continuous L hhr.continuous) hdr (fun x => re_sq_le _)
    (fun j x => by rw [gR]; exact re_sq_le _) hinth
  have nVI : ‖VI‖ ≤ Nh := norm_le_sqrt_of_coe hQB dI
    (memLp_two_μBox3_of_continuous L hhi.continuous) hdi (fun x => im_sq_le _)
    (fun j x => by rw [gI]; exact im_sq_le _) hinth
  have hNu : 0 ≤ Nu := Real.sqrt_nonneg _
  have hNh : 0 ≤ Nh := Real.sqrt_nonneg _
  have bnd : ∀ {U' V' : H1Box3 L}, (∀ e ∈ H10Box3 L hL,
      h1AnisoBilin L (fun x => 1 + H x) U' e = 0) →
      (∀ e ∈ H10Box3 L hL, h1AnisoBilin L (fun _ => 1) V' e = 0) → ‖U'‖ ≤ Nu → ‖V'‖ ≤ Nh →
      |h1AnisoBilin L H U' V'| ≤ B * Nu * Nh := fun {U' V'} h1 h2 n1 n2 =>
    (hT U' V' h1 h2).trans (by gcongr)
  -- the four bilinear forms
  have bRR := h1AnisoBilin_of_coe H cR dR
  have bII := h1AnisoBilin_of_coe H cI dI
  have bRI := h1AnisoBilin_of_coe H cR dI
  have bIR := h1AnisoBilin_of_coe H cI dR
  have iRR := integrable_bilin_box hHc hgrQ fun j => continuous_gradVec_coord_h1
    (hhr.of_le (by simp)) j
  have iII := integrable_bilin_box hHc hgiQ fun j => continuous_gradVec_coord_h1
    (hhi.of_le (by simp)) j
  have iRI := integrable_bilin_box hHc hgrQ fun j => continuous_gradVec_coord_h1
    (hhi.of_le (by simp)) j
  have iIR := integrable_bilin_box hHc hgiQ fun j => continuous_gradVec_coord_h1
    (hhr.of_le (by simp)) j
  -- the complex integral
  set Z := ∫ x, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i) with hZ
  have hZQ : Z = ∫ x in boxSetND b3 L, ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by simp [hHs x hx]).symm
  have hiZ : Integrable (fun x => ∑ i, ∑ j, (H x i j : ℂ) * g j x * fderiv ℝ h x 𝐞(i))
      (μBox3 L) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => by
      have := (hgQ j).integrable_mul (memLp_two_μBox3_of_continuous L
        ((continuous_ofReal.comp (hHc i j)).mul (hdh i)))
      refine this.congr (Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply, Function.comp_apply]; ring
  have hre : Z.re = h1AnisoBilin L H UR VR - h1AnisoBilin L H UI VI := by
    rw [bRR, bII, ← integral_sub iRR iII, hZQ]
    have := integral_re hiZ; simp only [RCLike.re_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.re_sum, gR, gI, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    rw [← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym x i j]; ring
  have him : Z.im = h1AnisoBilin L H UR VI + h1AnisoBilin L H UI VR := by
    rw [bRI, bIR, ← integral_add iRI iIR, hZQ]
    have := integral_im hiZ; simp only [RCLike.im_to_complex] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Complex.im_sum, gR, gI, Complex.mul_im, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_zero, add_zero]
    rw [← Finset.sum_add_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hsym x i j]; ring
  have k1 := bnd sR tR nUR nVR
  have k2 := bnd sI tI nUI nVI
  have k3 := bnd sR tI nUR nVI
  have k4 := bnd sI tR nUI nVR
  calc ‖Z‖ ≤ |Z.re| + |Z.im| := Complex.norm_le_abs_re_add_abs_im Z
    _ ≤ (|h1AnisoBilin L H UR VR| + |h1AnisoBilin L H UI VI|) +
        (|h1AnisoBilin L H UR VI| + |h1AnisoBilin L H UI VR|) := by
      rw [hre, him]; exact add_le_add (abs_sub _ _) (abs_add_le _ _)
    _ ≤ 4 * B * Nu * Nh := by linarith

end MathlibExt.Analysis.Scattering.NearConstantCGOBox3D
