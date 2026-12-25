/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.HarmonicCutoffDecay3D

/-!
# Regularity of Dirichlet harmonic coordinates near a small perturbation

Let `P` be small in `C¹⁸` and zero off the cube `Q_L`, and let `x_l + v` solve
`div ((1 + P) ∇(x_l + v)) = 0` weakly on a larger cube `Q_{L'}`, with `v ∈ H¹₀(Q_{L'})`. On every
cube `Q_{L₁}` with `L < L₁ < L'`, `v` agrees with a `C⁶` function whose derivatives of order at most
`6` are bounded by `C (δ + η)`, where `δ` is the size of `P` and `η = ∫ |v| + ∑ ∫ |∂ᵢ v|`.

Unlike `NearConstantLocalUniqueness3D.exists_small_rep`, the equation holds only on `Q_{L'}`, not on
`ℝ³`, so `v` is not known to solve anything across `∂Q_{L'}`. This is the situation of the gauge in
the stability theorem (paper §2d of `aniso-cal-stab-3d`).

## Route

Cut `v` off with `χ = 1` near `Q̄_{L₁}`, `supp χ ⊂ Q_{L'}`. The zero extension of `w = χ v` solves

  `div (∇w + (P e_l - 2 v ∇χ) + P ∇w) = v Δχ`   on `ℝ³`.

`∇χ` and `Δχ` live where `P = 0`, so there `v` is weakly harmonic, and `HarmonicCutoffDecay3D`
replaces `v ∇χ` and `v Δχ` by continuous functions with rapidly decaying transforms, bounded by
`∫ |v|`. Then `IsotropicBootstrap3D.lintegral_grad_le` (the bootstrap with a source) bounds the
weighted transform of `∇w`, and `NearConstantSmoothCoord3D.exists_smooth_rep` gives the `C⁶`
function.

## Main results

* `exists_cutoff`: the cut-off.
* `weak_eq_cutoff`: the equation of `χ v` on `ℝ³`.
* `isWeakHarmonicOn_shell`: `v` is weakly harmonic between the cubes.
* `exists_small_near_cube`: the regularity estimate.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff Topology RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.GaugeRegularity3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantBootstrap3D (pHat)
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D (integral_ofReal_mul)
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.IsotropicBootstrap3D (bigWt Nice integrable_mul_ew hat_add
  hat_sum)
open MathlibExt.Analysis.Scattering.EllipticSmoothness3D (dd contDiff_dd tsupport_dd)
open MathlibExt.Analysis.Scattering.HarmonicCutoffDecay3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-- The open cube `{|x_j| < s/2}`. -/
def openCube (s : ℝ) : Set R3 := {x | ∀ j, |x j| < s / 2}

/-- The shell between the closed cube of side `s` and the open cube of side `s'`. -/
def shell (s s' : ℝ) : Set R3 := {x | (∀ j, |x j| < s' / 2) ∧ ∃ j, s / 2 < |x j|}

theorem isOpen_openCube (s : ℝ) : IsOpen (openCube s) := by
  rw [show openCube s = ⋂ j, {x : R3 | |x j| < s / 2} by ext; simp [openCube]]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)
      continuous_const

theorem isOpen_shell (s s' : ℝ) : IsOpen (shell s s') := by
  have h1 : IsOpen {x : R3 | ∃ j, s / 2 < |x j|} := by
    rw [show {x : R3 | ∃ j, s / 2 < |x j|} = ⋃ j, {x : R3 | s / 2 < |x j|} by ext; simp]
    exact isOpen_iUnion fun j => isOpen_lt continuous_const
      (continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous)
  exact (isOpen_openCube s').inter h1

theorem openCube_subset_closedBall {s : ℝ} (hs : 0 < s) :
    openCube s ⊆ Metric.closedBall (0 : R3) s := by
  intro x hx
  have h : ∀ j : Fin 3, x j ^ 2 ≤ s ^ 2 / 4 := fun j => by
    have := abs_lt.1 (hx j)
    nlinarith [this.1, this.2]
  rw [mem_closedBall_zero_iff]
  refine abs_le_of_sq_le_sq' ?_ hs.le |>.2
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [h 0, h 1, h 2]

/-! ### The cut-off -/

/-- A smooth cut-off equal to `1` where all `|x_j| ≤ a` and `0` where some `|x_j| ≥ b`. -/
theorem exists_cutoff {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ χ : R3 → ℝ, ContDiff ℝ ∞ χ ∧
    (∀ x, (∀ j, |x j| ≤ a) → χ x = 1) ∧ (∀ x, (∃ j, b ≤ |x j|) → χ x = 0) ∧
    (∀ x, ‖χ x‖ ≤ 1) := by
  let ρ : ContDiffBump (0 : ℝ) := ⟨a, b, ha, hab⟩
  refine ⟨fun x => ρ (x 0) * ρ (x 1) * ρ (x 2), ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · have hp : ∀ j : Fin 3, ContDiff ℝ ∞ fun x : R3 => ρ (x j) := fun j =>
      ρ.contDiff.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).contDiff
    exact ((hp 0).mul (hp 1)).mul (hp 2)
  · have h1 : ∀ j, ρ (x j) = 1 := fun j => ρ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, Real.norm_eq_abs]; exact hx j)
    simp [h1]
  · obtain ⟨j, hj⟩ := hx
    have h0 : ρ (x j) = 0 := by
      refine Function.notMem_support.1 fun h => ?_
      rw [ρ.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h
      exact absurd hj (not_le.2 h)
    fin_cases j <;> simp_all
  · have h : ∀ j, ‖ρ (x j)‖ ≤ 1 := fun j => by
      rw [Real.norm_of_nonneg (ρ.nonneg)]; exact ρ.le_one
    simp only [norm_mul]
    calc ‖ρ (x 0)‖ * ‖ρ (x 1)‖ * ‖ρ (x 2)‖ ≤ 1 * 1 * 1 := by
          gcongr
          · exact h 0
          · exact h 1
          · exact h 2
      _ = 1 := by norm_num

/-! ### Real weak equations give complex ones -/

theorem integrable_L2_mul {f : R3 → ℝ} (hf : MemLp f 2) {ψ : R3 → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Integrable fun x => f x * ψ x :=
  hf.integrable_mul (hψ.memLp_of_hasCompactSupport (p := 2) hψc)

/-- A real weak equation `div q = t`, tested against real functions, holds against complex ones. -/
theorem weak_eq_ofReal {q : Fin 3 → R3 → ℝ} {t : R3 → ℝ}
    (hq : ∀ i (ψ : R3 → ℝ), Continuous ψ → HasCompactSupport ψ → Integrable fun x => q i x * ψ x)
    (ht : ∀ (ψ : R3 → ℝ), Continuous ψ → HasCompactSupport ψ → Integrable fun x => t x * ψ x)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = ∫ x, t x * φ x)
    (φ : R3 → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, (q i x : ℂ) * fderiv ℝ φ x (𝐞 i) = ∫ x, (t x : ℂ) * φ x := by
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hm : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hmc : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have I1 : ∀ {ψ : R3 → ℝ}, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → ∀ i,
      Integrable fun x => q i x * gradVec ψ x i := fun hψ hψc i =>
    hq i _ (continuous_gradVec_coord_h1 (hψ.of_le (by simp)) i) (hψc.fderiv_apply (𝕜 := ℝ) _)
  have e : ∀ i, ∫ x, (q i x : ℂ) * fderiv ℝ φ x (𝐞 i) =
      ((∫ x, q i x * gradVec (fun y => (φ y).re) x i : ℝ) : ℂ) +
        ((∫ x, q i x * gradVec (fun y => (φ y).im) x i : ℝ) : ℂ) * Complex.I := fun i => by
    have h1 := I1 hr hrc i
    have h2 := I1 hm hmc i
    simp only [gradVec_re hφ, gradVec_im hφ] at h1 h2 ⊢
    exact integral_ofReal_mul h1 h2
  have e2 : ∫ x, (t x : ℂ) * φ x =
      ((∫ x, t x * (φ x).re : ℝ) : ℂ) + ((∫ x, t x * (φ x).im : ℝ) : ℂ) * Complex.I :=
    integral_ofReal_mul (ht _ hr.continuous hrc) (ht _ hm.continuous hmc)
  simp only [e, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, h _ hr hrc,
    h _ hm hmc, e2]

/-! ### The data of the problem -/

section Setup

variable {L L' : ℝ} {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} {l : Fin 3} {U : H1Box3 L'}

theorem gradVec_mul {f g : R3 → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (x : R3)
    (i : Fin 3) : gradVec (fun y => f y * g y) x i = gradVec f x i * g x + f x * gradVec g x i := by
  simp only [gradVec]
  rw [fderiv_fun_mul (hf x) (hg x)]
  simp; ring

theorem integral_gradVec_eq_zero {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (i : Fin 3) : ∫ x, gradVec ψ x i = 0 := by
  have hd := continuous_gradVec_coord_h1 hψ i
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    (f := fun _ => (1 : ℝ)) (g := ψ) (v := 𝐞 i) (by simp)
    (by simp only [one_mul]; exact (show Continuous fun x : R3 => fderiv ℝ ψ x (𝐞 i) from hd)
      |>.integrable_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) _))
    (by simpa using hψ.continuous.integrable_of_hasCompactSupport hψc)
    (fun x _ => differentiableAt_const _) (fun x _ => hψ.differentiable (by norm_num) x)
  simp only [one_mul] at h
  simp only [gradVec]
  rw [h]; simp


/-- `(χ, ∇χ)` and the Laplacian of `χ`. -/
def lapR (χ : R3 → ℝ) (x : R3) : ℝ := ∑ i, gradVec (fun y => gradVec χ y i) x i

/-- The weak gradient of `χ v`. -/
def gw (χ : R3 → ℝ) (U : H1Box3 L') (i : Fin 3) (x : R3) : ℝ :=
  χ x * ext0 U i.succ x + gradVec χ x i * ext0 U 0 x

/-- The flux of the cut-off equation, without the constant part. -/
def qflux (P : R3 → Matrix (Fin 3) (Fin 3) ℝ) (l : Fin 3) (χ : R3 → ℝ) (U : H1Box3 L') (i : Fin 3)
    (x : R3) : ℝ :=
  gw χ U i x + P x i l - 2 * ext0 U 0 x * gradVec χ x i + ∑ j, P x i j * gw χ U j x

theorem gradVec_coord' (x : R3) (j : Fin 3) :
    gradVec (fun y : R3 => y l) x j = if j = l then 1 else 0 := gradVec_coord l x j

/-- Where `φ` vanishes near `x`, so do its first and second derivatives. -/
theorem gradVec_eq_zero_of_notMem {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) (i : Fin 3) :
    gradVec φ x i = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun y => gradVec φ y i)
    fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)

theorem gradVec2_eq_zero_of_notMem {φ : R3 → ℝ} {x : R3} (hx : x ∉ tsupport φ) (i j : Fin 3) :
    gradVec (fun y => gradVec φ y i) x j = 0 :=
  gradVec_eq_zero_of_notMem (fun h => hx (tsupport_fderiv_apply_subset ℝ _ h)) j

/-- **The equation of the cut-off.** If `x_l + v` solves the equation on `Q_{L'}`, `χ` has support
in `Q_{L'}`, and `χ = 1` near the support of `P`, then on `ℝ³`
`div (∇(χv) + P e_l - 2 v ∇χ + P ∇(χv)) = v Δχ` weakly. -/
theorem weak_eq_cutoff (hL' : 0 < L') (hU : U ∈ H10Box3 L' hL')
    (hPc : ∀ i j, Continuous fun x => P x i j) (hPb : ∃ c, ∀ x i j, |P x i j| ≤ c)
    {χ : R3 → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ openCube L')
    (hχP : ∀ x, P x ≠ 0 → χ x = 1 ∧ (∀ i, gradVec χ x i = 0) ∧
      ∀ i, gradVec (fun y => gradVec χ y i) x i = 0)
    (hw : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openCube L' →
      ∑ i, ∫ x, fluxR P (fun y => y l) U i x * gradVec φ x i = 0)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, qflux P l χ U i x * gradVec φ x i = ∫ x, ext0 U 0 x * lapR χ x * φ x := by
  have hd1 : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ fun y => gradVec f y i :=
    fun hf i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hdiff : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → Differentiable ℝ f :=
    fun hf => hf.differentiable (by simp)
  set ψ : R3 → ℝ := fun y => χ y * φ y
  have hψ : ContDiff ℝ ∞ ψ := hχ.mul hφ
  have hψc : HasCompactSupport ψ := hχc.mul_right
  have hψs : tsupport ψ ⊆ openCube L' := (tsupport_mul_subset_left).trans hχs
  set ϑ : Fin 3 → R3 → ℝ := fun i y => φ y * gradVec χ y i
  have hϑ : ∀ i, ContDiff ℝ ∞ (ϑ i) := fun i => hφ.mul (hd1 hχ i)
  have hϑc : ∀ i, HasCompactSupport (ϑ i) := fun i => hφc.mul_right
  have gψ : ∀ x i, gradVec ψ x i = gradVec χ x i * φ x + χ x * gradVec φ x i := fun x i =>
    gradVec_mul (hdiff hχ) (hdiff hφ) x i
  have gϑ : ∀ x i, gradVec (ϑ i) x i =
      gradVec φ x i * gradVec χ x i + φ x * gradVec (fun y => gradVec χ y i) x i := fun x i =>
    gradVec_mul (hdiff hφ) (hdiff (hd1 hχ i)) x i
  -- the pointwise identity
  have PI : ∀ x, ∑ i, qflux P l χ U i x * gradVec φ x i - ext0 U 0 x * lapR χ x * φ x =
      ∑ i, fluxR P (fun y => y l) U i x * gradVec ψ x i - gradVec ψ x l -
        ∑ i, (ext0 U i.succ x * ϑ i x + ext0 U 0 x * gradVec (ϑ i) x i) := by
    intro x
    simp only [gψ, gϑ, ϑ]
    by_cases hP : P x = 0
    · simp only [qflux, gw, fluxR, lapR, hP, add_zero, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, gradVec_coord']
      fin_cases l <;> simp [Fin.sum_univ_three, Matrix.one_apply] <;> ring
    · obtain ⟨h1, h2, h3⟩ := hχP x hP
      simp only [qflux, gw, fluxR, lapR, h1, h2, h3, gradVec_coord']
      fin_cases l <;> simp [Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply] <;> ring
  -- integrability
  have hPc' : ∀ i j, ∃ c, ∀ x, ‖P x i j‖ ≤ c := fun i j => by
    obtain ⟨c, hc⟩ := hPb; exact ⟨c, fun x => by rw [Real.norm_eq_abs]; exact hc x i j⟩
  have IL : ∀ k {ψ' : R3 → ℝ}, Continuous ψ' → HasCompactSupport ψ' →
      Integrable fun x => ext0 U k x * ψ' x := fun k _ h1 h2 =>
    integrable_L2_mul (memLp_ext0 U k) h1 h2
  have hχd : ∀ i, Continuous fun x => gradVec χ x i := fun i => (hd1 hχ i).continuous
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := fun i => (hd1 hφ i).continuous
  have hφdc : ∀ i, HasCompactSupport fun x => gradVec φ x i :=
    fun i => hφc.fderiv_apply (𝕜 := ℝ) _
  have iG : ∀ j i, Integrable fun x => gw χ U j x * gradVec φ x i := fun j i => by
    simp only [gw, add_mul]
    refine Integrable.add ?_ ?_
    · have := IL j.succ (hχ.continuous.mul (hφd i)) (hφdc i).mul_left
      exact this.congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
    · have := IL 0 ((hχd j).mul (hφd i)) (hφdc i).mul_left
      exact this.congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
  have iQ : ∀ i, Integrable fun x => qflux P l χ U i x * gradVec φ x i := fun i => by
    simp only [qflux, add_mul, sub_mul, Finset.sum_mul]
    refine (((iG i i).add ?_).sub ?_).add (integrable_finsetSum _ fun j _ => ?_)
    · exact ((hPc i l).mul (hφd i)).integrable_of_hasCompactSupport (hφdc i).mul_left
    · have := IL 0 ((hχd i).mul (hφd i)) (hφdc i).mul_left
      exact (this.const_mul 2).congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
    · obtain ⟨c, hc⟩ := hPc' i j
      have := (iG j i).bdd_mul (hPc i j).aestronglyMeasurable (Eventually.of_forall hc)
      exact this.congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
  have iR : Integrable fun x => ext0 U 0 x * lapR χ x * φ x := by
    have hl : Continuous (lapR χ) :=
      continuous_finsetSum _ fun i _ => (hd1 (hd1 hχ i) i).continuous
    have := IL 0 (hl.mul hφ.continuous) hφc.mul_left
    exact this.congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
  have iF : ∀ i, Integrable fun x => fluxR P (fun y => y l) U i x * gradVec ψ x i := fun i =>
    integrable_fluxR_mul (fun i j => continuous_const.add (hPc i j))
      ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff) U i (hd1 hψ i).continuous
      (hψc.fderiv_apply (𝕜 := ℝ) _)
  have iψl : Integrable fun x => gradVec ψ x l :=
    (hd1 hψ l).continuous.integrable_of_hasCompactSupport (hψc.fderiv_apply (𝕜 := ℝ) _)
  have iT : ∀ i, Integrable fun x => ext0 U i.succ x * ϑ i x + ext0 U 0 x * gradVec (ϑ i) x i :=
    fun i => (IL _ (hϑ i).continuous (hϑc i)).add
      (IL 0 (hd1 (hϑ i) i).continuous ((hϑc i).fderiv_apply (𝕜 := ℝ) _))
  -- the three pieces vanish
  have z1 : ∫ x, ∑ i, fluxR P (fun y => y l) U i x * gradVec ψ x i = 0 := by
    rw [integral_finsetSum _ fun i _ => iF i]; exact hw ψ hψ hψc hψs
  have z2 : ∫ x, gradVec ψ x l = 0 := integral_gradVec_eq_zero (hψ.of_le (by simp)) hψc l
  have z3 : ∫ x, ∑ i, (ext0 U i.succ x * ϑ i x + ext0 U 0 x * gradVec (ϑ i) x i) = 0 := by
    rw [integral_finsetSum _ fun i _ => iT i]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_add (IL _ (hϑ i).continuous (hϑc i))
      (IL 0 (hd1 (hϑ i) i).continuous ((hϑc i).fderiv_apply (𝕜 := ℝ) _)),
      weakGrad_ext hL' hU (hϑ i) (hϑc i) i]
    ring
  have hall : ∫ x, (∑ i, qflux P l χ U i x * gradVec φ x i - ext0 U 0 x * lapR χ x * φ x) = 0 := by
    simp only [PI]
    have iA : Integrable fun x => ∑ i, fluxR P (fun y => y l) U i x * gradVec ψ x i -
        gradVec ψ x l := (integrable_finsetSum _ fun i _ => iF i).sub iψl
    rw [integral_sub iA (integrable_finsetSum _ fun i _ => iT i), integral_sub
      (integrable_finsetSum _ fun i _ => iF i) iψl, z1, z2, z3]
    simp
  rw [integral_sub (integrable_finsetSum _ fun i _ => iQ i) iR,
    integral_finsetSum _ fun i _ => iQ i, sub_eq_zero] at hall
  exact hall

/-- **`v` is weakly harmonic where `P = 0`.** -/
theorem isWeakHarmonicOn_of_zero (hL' : 0 < L') (hU : U ∈ H10Box3 L' hL')
    (hPc : ∀ i j, Continuous fun x => P x i j) {V : Set R3} (hV : V ⊆ openCube L')
    (hPV : ∀ x ∈ V, P x = 0)
    (hw : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openCube L' →
      ∑ i, ∫ x, fluxR P (fun y => y l) U i x * gradVec φ x i = 0) :
    IsWeakHarmonicOn V fun x => (ext0 U 0 x : ℂ) := by
  have hd1 : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ fun y => gradVec f y i :=
    fun hf i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  -- the real statement
  have real : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∫ x, ext0 U 0 x * ∑ i, gradVec (fun y => gradVec φ y i) x i = 0 := by
    intro φ hφ hφc hφs
    have PI : ∀ x, ext0 U 0 x * ∑ i, gradVec (fun y => gradVec φ y i) x i =
        ∑ i, (ext0 U 0 x * gradVec (fun y => gradVec φ y i) x i +
          ext0 U i.succ x * gradVec φ x i) -
        ∑ i, fluxR P (fun y => y l) U i x * gradVec φ x i + gradVec φ x l := by
      intro x
      by_cases hx : x ∈ tsupport φ
      · have hP := hPV x (hφs hx)
        simp only [fluxR, hP, add_zero, gradVec_coord']
        fin_cases l <;> simp [Fin.sum_univ_three, Matrix.one_apply] <;> ring
      · simp [gradVec_eq_zero_of_notMem hx, gradVec2_eq_zero_of_notMem hx]
    have IL : ∀ k {ψ' : R3 → ℝ}, Continuous ψ' → HasCompactSupport ψ' →
        Integrable fun x => ext0 U k x * ψ' x := fun k _ h1 h2 =>
      integrable_L2_mul (memLp_ext0 U k) h1 h2
    have hφdc : ∀ i, HasCompactSupport fun x => gradVec φ x i :=
      fun i => hφc.fderiv_apply (𝕜 := ℝ) _
    have iA : ∀ i, Integrable fun x => ext0 U 0 x * gradVec (fun y => gradVec φ y i) x i +
        ext0 U i.succ x * gradVec φ x i := fun i =>
      (IL 0 (hd1 (hd1 hφ i) i).continuous ((hφdc i).fderiv_apply (𝕜 := ℝ) _)).add
        (IL _ (hd1 hφ i).continuous (hφdc i))
    have iF : ∀ i, Integrable fun x => fluxR P (fun y => y l) U i x * gradVec φ x i := fun i =>
      integrable_fluxR_mul (fun i j => continuous_const.add (hPc i j))
        ((EuclideanSpace.proj l : R3 →L[ℝ] ℝ).contDiff) U i (hd1 hφ i).continuous (hφdc i)
    have iφ : Integrable fun x => gradVec φ x l :=
      (hd1 hφ l).continuous.integrable_of_hasCompactSupport (hφdc l)
    simp only [PI]
    have iB : Integrable fun x => ∑ i, (ext0 U 0 x * gradVec (fun y => gradVec φ y i) x i +
        ext0 U i.succ x * gradVec φ x i) - ∑ i, fluxR P (fun y => y l) U i x * gradVec φ x i :=
      (integrable_finsetSum _ fun i _ => iA i).sub (integrable_finsetSum _ fun i _ => iF i)
    rw [integral_add iB iφ, integral_sub
      (integrable_finsetSum _ fun i _ => iA i) (integrable_finsetSum _ fun i _ => iF i),
      integral_finsetSum _ fun i _ => iF i, hw φ hφ hφc (hφs.trans hV),
      integral_gradVec_eq_zero (hφ.of_le (by simp)) hφc l, integral_finsetSum _ fun i _ => iA i]
    have : ∀ i, ∫ x, (ext0 U 0 x * gradVec (fun y => gradVec φ y i) x i +
        ext0 U i.succ x * gradVec φ x i) = 0 := fun i => by
      rw [integral_add (IL 0 (hd1 (hd1 hφ i) i).continuous ((hφdc i).fderiv_apply (𝕜 := ℝ) _))
        (IL _ (hd1 hφ i).continuous (hφdc i)), weakGrad_ext hL' hU (hd1 hφ i) (hφdc i) i]
      ring
    simp [this]
  -- complex test functions
  intro φ hφ hφc hφs
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hm : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hmc : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have hrs : tsupport (fun y => (φ y).re) ⊆ V :=
    (closure_mono (s := Function.support fun y => (φ y).re) (t := Function.support φ)
      fun x hx h => hx (by simp [h])).trans hφs
  have hms : tsupport (fun y => (φ y).im) ⊆ V :=
    (closure_mono (s := Function.support fun y => (φ y).im) (t := Function.support φ)
      fun x hx h => hx (by simp [h])).trans hφs
  have hdd : ∀ i, ContDiff ℝ ∞ (dd i φ) := fun i => contDiff_dd (n := ⊤) (m := ⊤) (by simp) hφ i
  have ere : ∀ x i, (dd i (dd i φ) x).re =
      gradVec (fun y => gradVec (fun z => (φ z).re) y i) x i := fun x i => by
    have h1 : (fun y => gradVec (fun z => (φ z).re) y i) = fun y => (dd i φ y).re :=
      funext fun y => gradVec_re hφ y i
    rw [h1, gradVec_re (hdd i) x i]; rfl
  have eim : ∀ x i, (dd i (dd i φ) x).im =
      gradVec (fun y => gradVec (fun z => (φ z).im) y i) x i := fun x i => by
    have h1 : (fun y => gradVec (fun z => (φ z).im) y i) = fun y => (dd i φ y).im :=
      funext fun y => gradVec_im hφ y i
    rw [h1, gradVec_im (hdd i) x i]; rfl
  have hcont : Continuous fun x => ∑ i, dd i (dd i φ) x :=
    continuous_finsetSum _ fun i _ => (contDiff_dd (n := ⊤) (m := ⊤) (by simp) (hdd i) i).continuous
  have hcs : HasCompactSupport fun x => ∑ i, dd i (dd i φ) x :=
    (IsCutoff.lap (V := tsupport φ) ⟨hφ, hφc, subset_rfl⟩).compact
  have h1 : Integrable fun x => ext0 U 0 x * (∑ i, dd i (dd i φ) x).re :=
    integrable_L2_mul (memLp_ext0 U 0) (Complex.continuous_re.comp hcont)
      (hcs.comp_left (g := Complex.re) rfl)
  have h2 : Integrable fun x => ext0 U 0 x * (∑ i, dd i (dd i φ) x).im :=
    integrable_L2_mul (memLp_ext0 U 0) (Complex.continuous_im.comp hcont)
      (hcs.comp_left (g := Complex.im) rfl)
  rw [integral_ofReal_mul h1 h2]
  simp only [Complex.re_sum, Complex.im_sum, ere, eim]
  rw [real _ hr hrc hrs, real _ hm hmc hms]
  simp

/-- The weak gradient of `χ v`, against real test functions. -/
theorem weakGrad_cutoff_real (hL' : 0 < L') (hU : U ∈ H10Box3 L' hL') {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) (i : Fin 3) :
    ∫ x, χ x * ext0 U 0 x * gradVec φ x i = -∫ x, gw χ U i x * φ x := by
  have hd1 : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ fun y => gradVec f y i :=
    fun hf i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have IL : ∀ k {ψ' : R3 → ℝ}, Continuous ψ' → HasCompactSupport ψ' →
      Integrable fun x => ext0 U k x * ψ' x := fun k _ h1 h2 =>
    integrable_L2_mul (memLp_ext0 U k) h1 h2
  have hψ : ContDiff ℝ ∞ fun y => χ y * φ y := hχ.mul hφ
  have hψc : HasCompactSupport fun y => χ y * φ y := hχc.mul_right
  have h1 := weakGrad_ext hL' hU hψ hψc i
  have e1 : ∀ x, χ x * ext0 U 0 x * gradVec φ x i =
      ext0 U 0 x * gradVec (fun y => χ y * φ y) x i - ext0 U 0 x * (gradVec χ x i * φ x) :=
    fun x => by
      rw [gradVec_mul (hχ.differentiable (by simp)) (hφ.differentiable (by simp))]; ring
  have i1 := IL 0 (hd1 hψ i).continuous (hψc.fderiv_apply (𝕜 := ℝ) _)
  have i2 := IL 0 ((hd1 hχ i).continuous.mul hφ.continuous) hφc.mul_left
  have i3 := IL i.succ (hχ.continuous.mul hφ.continuous) hφc.mul_left
  simp only [Pi.mul_apply] at i2 i3
  simp only [e1]
  rw [integral_sub i1 i2, h1]
  have e2 : ∀ x, gw χ U i x * φ x =
      ext0 U i.succ x * (χ x * φ x) + ext0 U 0 x * (gradVec χ x i * φ x) := fun x => by
    simp only [gw]; ring
  simp only [e2]
  rw [integral_add i3 i2]
  ring

/-- **The weak gradient of `χ v`.** -/
theorem isWeakGrad_cutoff (hL' : 0 < L') (hU : U ∈ H10Box3 L' hL') {χ : R3 → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    IsWeakGrad (fun x => ((χ x * ext0 U 0 x : ℝ) : ℂ)) fun i x => (gw χ U i x : ℂ) := by
  have hd1 : ∀ {f : R3 → ℝ}, ContDiff ℝ ∞ f → ∀ i, ContDiff ℝ ∞ fun y => gradVec f y i :=
    fun hf i => (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have IL : ∀ k {ψ' : R3 → ℝ}, Continuous ψ' → HasCompactSupport ψ' →
      Integrable fun x => ext0 U k x * ψ' x := fun k _ h1 h2 =>
    integrable_L2_mul (memLp_ext0 U k) h1 h2
  have real := weakGrad_cutoff_real hL' hU hχ hχc
  intro φ hφ hφc i
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hm : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hmc : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have iW : ∀ {ψ : R3 → ℝ}, Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => χ x * ext0 U 0 x * ψ x := fun h1 h2 =>
    (IL 0 (hχ.continuous.mul h1) h2.mul_left).congr (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
  have iG : ∀ {ψ : R3 → ℝ}, Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => gw χ U i x * ψ x := fun h1 h2 => by
    have := (IL i.succ (hχ.continuous.mul h1) h2.mul_left).add
      (IL 0 ((hd1 hχ i).continuous.mul h1) h2.mul_left)
    exact this.congr (Eventually.of_forall fun x => by
      simp only [gw, Pi.add_apply, Pi.mul_apply]; ring)
  have hdr := continuous_gradVec_coord_h1 (hr.of_le (by simp)) i
  have hdm := continuous_gradVec_coord_h1 (hm.of_le (by simp)) i
  have h3 := iW hdr (hrc.fderiv_apply (𝕜 := ℝ) _)
  have h4 := iW hdm (hmc.fderiv_apply (𝕜 := ℝ) _)
  simp only [gradVec_re hφ, gradVec_im hφ] at h3 h4
  rw [integral_ofReal_mul h3 h4, integral_ofReal_mul (iG hr.continuous hrc) (iG hm.continuous hmc)]
  simp only [← gradVec_re hφ, ← gradVec_im hφ]
  rw [real _ hr hrc i, real _ hm hmc i]
  push_cast; ring

end Setup


/-! ### The cut-off near the cube -/

theorem continuous_abs_coord (j : Fin 3) : Continuous fun x : R3 => |x j| :=
  continuous_abs.comp (EuclideanSpace.proj j : R3 →L[ℝ] ℝ).continuous

theorem isOpen_all_lt (a : ℝ) : IsOpen {x : R3 | ∀ j, |x j| < a} := by
  simp only [setOf_forall]
  exact isOpen_iInter_of_finite fun j => isOpen_lt (continuous_abs_coord j) continuous_const

theorem isOpen_exists_gt (b : ℝ) : IsOpen {x : R3 | ∃ j, b < |x j|} := by
  simp only [setOf_exists]
  exact isOpen_iUnion fun j => isOpen_lt continuous_const (continuous_abs_coord j)

/-- The band where the derivatives of the cut-off live. -/
def band (a b : ℝ) : Set R3 := {x | (∃ j, a ≤ |x j|) ∧ ∀ j, |x j| ≤ b}

theorem isClosed_band (a b : ℝ) : IsClosed (band a b) := by
  have h1 : IsClosed {x : R3 | ∃ j, a ≤ |x j|} := by
    simp only [setOf_exists]
    exact isClosed_iUnion_of_finite fun j => isClosed_le continuous_const (continuous_abs_coord j)
  have h2 : IsClosed {x : R3 | ∀ j, |x j| ≤ b} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_abs_coord j) continuous_const
  exact h1.inter h2

theorem or_of_notMem_band {a b : ℝ} {x : R3} (hx : x ∉ band a b) :
    (∀ j, |x j| < a) ∨ ∃ j, b < |x j| := by
  by_cases h : ∃ j, a ≤ |x j|
  · refine Or.inr ?_
    by_contra h'
    push Not at h'
    exact hx ⟨h, h'⟩
  · push Not at h
    exact Or.inl h

theorem exists_lt_of_notMem_closedBall {b : ℝ} (hb : 0 < b) {x : R3}
    (hx : x ∉ Metric.closedBall (0 : R3) (4 * b)) : ∃ j, b < |x j| := by
  by_contra h
  push Not at h
  exact hx (openCube_subset_closedBall (by linarith) fun j => by linarith [h j])

/-- `f =ᶠ c` near `x` kills the derivative at `x`. -/
theorem gradVec_eq_zero_of_eventuallyEq {f : R3 → ℝ} {x : R3} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) (i : Fin 3) : gradVec f x i = 0 := by
  simp only [gradVec]
  rw [h.fderiv_eq]
  simp

theorem gradVec2_eq_zero_of_eventuallyEq {f : R3 → ℝ} {x : R3} {c : ℝ}
    (h : f =ᶠ[𝓝 x] fun _ => c) (i k : Fin 3) : gradVec (fun y => gradVec f y i) x k = 0 := by
  have h2 : (fun y => gradVec f y i) =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
    h.eventuallyEq_nhds.mono fun y hy => gradVec_eq_zero_of_eventuallyEq hy i
  exact gradVec_eq_zero_of_eventuallyEq h2 k

/-- A cut-off equal to `1` where all `|x_j| ≤ a` and to `0` where some `|x_j| ≥ b`. -/
structure IsCubeCutoff (a b : ℝ) (χ : R3 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  one : ∀ x, (∀ j, |x j| ≤ a) → χ x = 1
  zero : ∀ x, (∃ j, b ≤ |x j|) → χ x = 0
  le_one : ∀ x, ‖χ x‖ ≤ 1

namespace IsCubeCutoff

variable {a b : ℝ} {χ : R3 → ℝ}

theorem eventuallyEq (hχ : IsCubeCutoff a b χ) {x : R3} (hx : (∀ j, |x j| < a) ∨ ∃ j, b < |x j|) :
    ∃ c : ℝ, χ =ᶠ[𝓝 x] fun _ => c := by
  rcases hx with hx | hx
  · refine ⟨1, ?_⟩
    filter_upwards [(isOpen_all_lt a).mem_nhds hx] with y hy using hχ.one y fun j => (hy j).le
  · refine ⟨0, ?_⟩
    filter_upwards [(isOpen_exists_gt b).mem_nhds hx] with y hy
    obtain ⟨j, hj⟩ := hy
    exact hχ.zero y ⟨j, hj.le⟩

theorem grad_eq_zero (hχ : IsCubeCutoff a b χ) {x : R3} (hx : (∀ j, |x j| < a) ∨ ∃ j, b < |x j|)
    (i : Fin 3) : gradVec χ x i = 0 := by
  obtain ⟨c, hc⟩ := hχ.eventuallyEq hx
  exact gradVec_eq_zero_of_eventuallyEq hc i

theorem grad2_eq_zero (hχ : IsCubeCutoff a b χ) {x : R3}
    (hx : (∀ j, |x j| < a) ∨ ∃ j, b < |x j|) (i k : Fin 3) :
    gradVec (fun y => gradVec χ y i) x k = 0 := by
  obtain ⟨c, hc⟩ := hχ.eventuallyEq hx
  exact gradVec2_eq_zero_of_eventuallyEq hc i k

theorem lap_eq_zero (hχ : IsCubeCutoff a b χ) {x : R3}
    (hx : (∀ j, |x j| < a) ∨ ∃ j, b < |x j|) : lapR χ x = 0 :=
  Finset.sum_eq_zero fun i _ => hχ.grad2_eq_zero hx i i

theorem contDiff_grad (hχ : IsCubeCutoff a b χ) (i : Fin 3) :
    ContDiff ℝ ∞ fun y => gradVec χ y i :=
  (hχ.smooth.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem contDiff_lap (hχ : IsCubeCutoff a b χ) : ContDiff ℝ ∞ (lapR χ) := by
  unfold lapR
  exact ContDiff.sum fun i _ =>
    ((hχ.contDiff_grad i).fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_of_zero {f : R3 → ℝ} (hb : 0 < b)
    (hf : ∀ x, (∃ j, b < |x j|) → f x = 0) : HasCompactSupport f :=
  HasCompactSupport.intro (isCompact_closedBall (0 : R3) (4 * b)) fun x hx =>
    hf x (exists_lt_of_notMem_closedBall hb hx)

theorem tsupport_subset_band {f : R3 → ℝ}
    (hf : ∀ x, ((∀ j, |x j| < a) ∨ ∃ j, b < |x j|) → f x = 0) : tsupport f ⊆ band a b :=
  closure_minimal (fun x hx => by_contra fun h => hx (hf x (or_of_notMem_band h)))
    (isClosed_band a b)

theorem tsupport_subset (hχ : IsCubeCutoff a b χ) {s : ℝ} (hbs : b < s / 2) :
    tsupport χ ⊆ openCube s := by
  have hc : IsClosed {x : R3 | ∀ j, |x j| ≤ b} := by
    simp only [setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (continuous_abs_coord j) continuous_const
  refine (closure_minimal (fun x hx => ?_) hc).trans fun x hx j => (hx j).trans_lt hbs
  intro j
  by_contra h
  push Not at h
  exact hx (hχ.zero x ⟨j, h.le⟩)

end IsCubeCutoff

theorem band_subset_shell {L L' a b : ℝ} (ha : L / 2 < a) (hb : b < L' / 2) :
    band a b ⊆ shell L L' := fun x hx =>
  ⟨fun j => (hx.2 j).trans_lt hb, by obtain ⟨j, hj⟩ := hx.1; exact ⟨j, ha.trans_le hj⟩⟩

theorem isCutoff_ofReal {V : Set R3} {f : R3 → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ V) : IsCutoff V fun x => (f x : ℂ) where
  smooth := Complex.ofRealCLM.contDiff.comp hf
  compact := hfc.comp_left (g := ((↑) : ℝ → ℂ)) Complex.ofReal_zero
  sub := by
    have : tsupport (fun x => (f x : ℂ)) = tsupport f := by
      simp only [tsupport]
      congr 1
      ext x
      simp
    rw [this]
    exact hfs

/-! ### Weighted transforms -/

theorem nice_mono {m : ℕ} {R : ℝ} {θ θ' : ℝ≥0∞} {f : R3 → ℂ} (hf : Nice m R θ f) (h : θ ≤ θ') :
    Nice m R θ' f :=
  ⟨hf.cont, hf.zero_off, hf.hat_le.trans h⟩

theorem nice_zero (m : ℕ) (R : ℝ) : Nice m R 0 fun _ => (0 : ℂ) :=
  ⟨continuous_const, fun _ _ => rfl, by simp [NearConstantVanishing3D.hat]⟩

theorem nice_add_smul {m : ℕ} {R : ℝ} {θ₁ θ₂ : ℝ≥0∞} {f g : R3 → ℂ} (hf : Nice m R θ₁ f)
    (hg : Nice m R θ₂ g) (c : ℂ) : Nice m R (θ₁ + ‖c‖ₑ * θ₂) fun x => f x + c * g x where
  cont := hf.cont.add (continuous_const.mul hg.cont)
  zero_off x hx := by simp [hf.zero_off x hx, hg.zero_off x hx]
  hat_le := by
    have hh : ∀ κ, hat (fun x => f x + c * g x) κ = hat f κ + c * hat g κ := fun κ => by
      rw [hat_add hf.integrable (hg.integrable.const_mul c)]
      congr 1
      simp only [NearConstantVanishing3D.hat, mul_assoc]
      exact integral_const_mul c _
    have m1 : Measurable fun κ => bigWt m κ * ‖hat f κ‖ₑ :=
      (IsotropicBootstrap3D.measurable_bigWt m).mul hf.measurable
    have m2 : Measurable fun κ => bigWt m κ * ‖hat g κ‖ₑ :=
      (IsotropicBootstrap3D.measurable_bigWt m).mul hg.measurable
    calc ∫⁻ κ, bigWt m κ * ‖hat (fun x => f x + c * g x) κ‖ₑ
        ≤ ∫⁻ κ, (bigWt m κ * ‖hat f κ‖ₑ + ‖c‖ₑ * (bigWt m κ * ‖hat g κ‖ₑ)) := by
          refine lintegral_mono fun κ => ?_
          rw [hh κ]
          calc bigWt m κ * ‖hat f κ + c * hat g κ‖ₑ
              ≤ bigWt m κ * (‖hat f κ‖ₑ + ‖c‖ₑ * ‖hat g κ‖ₑ) := by
                gcongr
                exact (enorm_add_le _ _).trans_eq (by rw [enorm_mul])
            _ = _ := by ring
      _ = (∫⁻ κ, bigWt m κ * ‖hat f κ‖ₑ) + ‖c‖ₑ * ∫⁻ κ, bigWt m κ * ‖hat g κ‖ₑ := by
          rw [lintegral_add_left m1, lintegral_const_mul _ m2]
      _ ≤ θ₁ + ‖c‖ₑ * θ₂ := by
          gcongr
          exacts [hf.hat_le, hg.hat_le]

/-- A function small in `C¹⁸` and supported in a ball has a small weighted transform. -/
theorem nice_of_small (R : ℝ) : ∃ B : ℝ, 0 < B ∧ ∀ (δ : ℝ) (f : R3 → ℝ), Small 18 δ f →
    (∀ x, x ∉ Metric.closedBall (0 : R3) R → f x = 0) →
      Nice 5 R (ENNReal.ofReal (B * δ)) fun x => (f x : ℂ) := by
  obtain ⟨B, hB, h⟩ := lintegral_pHat_le R
  refine ⟨B, hB, fun δ f hf hs => ⟨continuous_ofReal.comp hf.1.continuous, fun x hx => by
    simp [hs x hx], ?_⟩⟩
  refine (lintegral_mono fun κ => ?_).trans (h δ (fun x => Matrix.of fun _ _ => f x)
    (fun _ _ => hf) fun x hx => by ext; simp [hs x hx])
  unfold bigWt pHat
  gcongr
  exact (Finset.single_le_sum (f := fun _ : Fin 3 => ‖hat (fun x => (f x : ℂ)) κ‖ₑ)
    (fun _ _ => zero_le) (Finset.mem_univ 0)).trans (Finset.single_le_sum
      (f := fun _ : Fin 3 => ∑ _j : Fin 3, ‖hat (fun x => (f x : ℂ)) κ‖ₑ)
        (fun _ _ => zero_le) (Finset.mem_univ 0))


/-! ### The estimate -/

set_option maxHeartbeats 1000000 in
/-- **Regularity near the cube (paper §2d).** Let `L < L₁ < L'`. There are `C` and `δ₀` such that
whenever `P` is at most `δ ≤ δ₀` in `C¹⁸` and zero off `Q_L`, and `U ∈ H¹₀(Q_{L'})` is such that
`x_l + U` solves `div ((1 + P) ∇(x_l + U)) = 0` weakly on the open cube `Q_{L'}`, then on `Q_{L₁}` `U`
agrees with a `C⁶` function `v` all of whose derivatives of order at most `6` are bounded by
`C (δ + η)`, `η = ∫ |U| + ∑ ∫ |∂ᵢ U|`, and `∇v = ∇U` there. -/
theorem exists_small_near_cube {L L₁ L' : ℝ} (hL : 0 < L) (h1 : L < L₁) (h2 : L₁ < L')
    (hL' : 0 < L') :
    ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ ∀ (δ : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ), MSmall 18 δ P →
      δ ≤ δ₀ → (∀ x, x ∉ boxSetND b3 L → P x = 0) → ∀ (l : Fin 3) (U : H1Box3 L'),
      U ∈ H10Box3 L' hL' →
      (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ openCube L' →
        ∑ i, ∫ x, fluxR P (fun y => y l) U i x * gradVec φ x i = 0) →
      ∃ v : R3 → ℝ, Small 6 (C * (δ + ∑ k, ∫ x, |ext0 U k x|)) v ∧
        (∀ᵐ x, x ∈ openCube L₁ → v x = ext0 U 0 x) ∧
        ∀ i, ∀ᵐ x, x ∈ openCube L₁ → gradVec v x i = ext0 U i.succ x := by
  -- the cut-off
  set a : ℝ := L₁ / 2
  set b : ℝ := (L₁ + L') / 4
  have ha : 0 < a := by simp only [a]; linarith
  have hab : a < b := by simp only [a, b]; linarith
  have hb : 0 < b := ha.trans hab
  have hLa : L / 2 < a := by simp only [a]; linarith
  have hbL : b < L' / 2 := by simp only [b]; linarith
  obtain ⟨χ, hχs, hχ1, hχ0, hχle⟩ := exists_cutoff ha hab
  have hχ : IsCubeCutoff a b χ := ⟨hχs, hχ1, hχ0, hχle⟩
  have hχc : HasCompactSupport χ :=
    IsCubeCutoff.hasCompactSupport_of_zero hb fun x hx => by
      obtain ⟨j, hj⟩ := hx
      exact hχ0 x ⟨j, hj.le⟩
  set V := shell L L'
  have hVL' : V ⊆ openCube L' := fun x hx => hx.1
  have hball' := openCube_subset_closedBall hL'
  have hbandV : band a b ⊆ V := band_subset_shell hLa hbL
  have hzG : ∀ i x, ((∀ j, |x j| < a) ∨ ∃ j, b < |x j|) → gradVec χ x i = 0 :=
    fun i x hx => hχ.grad_eq_zero hx i
  have hcG : ∀ i, HasCompactSupport fun x => gradVec χ x i := fun i =>
    IsCubeCutoff.hasCompactSupport_of_zero hb fun x hx => hzG i x (Or.inr hx)
  have cG : ∀ i, IsCutoff V fun x => (gradVec χ x i : ℂ) := fun i =>
    isCutoff_ofReal (hχ.contDiff_grad i) (hcG i)
      ((IsCubeCutoff.tsupport_subset_band (hzG i)).trans hbandV)
  have cT : IsCutoff V fun x => (lapR χ x : ℂ) :=
    isCutoff_ofReal hχ.contDiff_lap
      (IsCubeCutoff.hasCompactSupport_of_zero hb fun x hx => hχ.lap_eq_zero (Or.inr hx))
      ((IsCubeCutoff.tsupport_subset_band fun x hx => hχ.lap_eq_zero hx).trans hbandV)
  -- the constants
  choose KG hKG0 hKG using fun i => exists_rep V (cG i) 5
  obtain ⟨KT, hKT0, hKT⟩ := exists_rep V cT 5
  obtain ⟨B, hB, hnice⟩ := nice_of_small L'
  obtain ⟨cχ, hcχ⟩ : ∃ c : ℝ, ∀ i x, ‖gradVec χ x i‖ ≤ c := by
    choose c hc using fun i => (hcG i).exists_bound_of_continuous (hχ.contDiff_grad i).continuous
    exact ⟨∑ i, |c i|, fun i x => (hc i x).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun j => |c j|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)))⟩
  have hcχ0 : 0 ≤ cχ := (norm_nonneg _).trans (hcχ 0 0)
  set W := ∫⁻ κ in Metric.closedBall (0 : R3) 1, bigWt 5 κ
  have hW : W ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal ((1 + 1) ^ (2 * 5 + 4)) *
      volume (Metric.closedBall (0 : R3) 1)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (isCompact_closedBall _ _).measure_lt_top.ne) ?_
    rw [← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun κ hκ => ?_
    rw [mem_closedBall_zero_iff] at hκ
    exact ENNReal.ofReal_le_ofReal (by gcongr)
  set SK : ℝ := ∑ i, KG i + KT
  have hSK : 0 ≤ SK := add_nonneg (Finset.sum_nonneg fun i _ => hKG0 i) hKT0
  have hKGle : ∀ i, KG i ≤ SK := fun i =>
    le_add_of_le_of_nonneg (Finset.single_le_sum (fun j _ => hKG0 j) (Finset.mem_univ i)) hKT0
  have hKTle : KT ≤ SK := le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => hKG0 i)
  have hWt : 0 ≤ W.toReal := ENNReal.toReal_nonneg
  set D : ℝ := 16 * (B + 2 * SK) + 2 * (W.toReal * (3 * (1 + cχ)))
  have hD : 0 ≤ D := by
    have : 0 ≤ W.toReal * (3 * (1 + cχ)) := mul_nonneg hWt (by linarith)
    simp only [D]; nlinarith
  have hC : 0 < (1 + 2 * b) * (D + 1) := mul_pos (by linarith) (by linarith)
  refine ⟨(1 + 2 * b) * (D + 1), (36 * B)⁻¹, hC, by positivity, ?_⟩
  intro δ P hP hδ hPs l U hU hw
  have hδ0 : 0 ≤ δ := hP.nonneg
  have hBδ : 0 ≤ B * δ := mul_nonneg hB.le hδ0
  have hBδ' : B * δ ≤ 1 / 36 := by
    calc B * δ ≤ B * (36 * B)⁻¹ := mul_le_mul_of_nonneg_left hδ hB.le
      _ = 1 / 36 := by field_simp
  have hPc : ∀ i j, Continuous fun x => P x i j := fun i j => (hP i j).1.continuous
  set η := ∑ k, ∫ x, |ext0 U k x|
  have hball := boxSetND_subset_closedBall hL'
  have hballL : boxSetND b3 L ⊆ Metric.closedBall (0 : R3) L' :=
    (boxSetND_subset_closedBall hL).trans (Metric.closedBall_subset_closedBall (by linarith))
  have hzr : ∀ k x, x ∉ Metric.closedBall (0 : R3) L' → ext0 U k x = 0 := fun k x hx =>
    ext0_of_notMem _ _ fun h => hx (hball h)
  have hz : ∀ k x, x ∉ Metric.closedBall (0 : R3) L' → (ext0 U k x : ℂ) = 0 := fun k x hx => by
    rw [hzr k x hx]; rfl
  have hm : ∀ k, MemLp (fun x => (ext0 U k x : ℂ)) 2 := fun k => (memLp_ext0 U k).ofReal
  have hi : ∀ k, Integrable fun x => (ext0 U k x : ℂ) := fun k => integrable_of_ball (hm k) (hz k)
  have hir : ∀ k, Integrable fun x => ext0 U k x := fun k => by simpa using (hi k).re
  have hη : ∀ k, ∫ x, |ext0 U k x| ≤ η := fun k =>
    Finset.single_le_sum (f := fun k => ∫ x, |ext0 U k x|)
      (fun k _ => integral_nonneg fun x => abs_nonneg _) (Finset.mem_univ k)
  have hη0 : 0 ≤ η := Finset.sum_nonneg fun k _ => integral_nonneg fun x => abs_nonneg _
  -- `U` is weakly harmonic between the cubes
  set u : R3 → ℂ := fun x => (ext0 U 0 x : ℂ)
  have hPV : ∀ x ∈ V, P x = 0 := fun x hx => hPs x (notMem_of_lt_abs hx.2)
  have hharm : IsWeakHarmonicOn V u := isWeakHarmonicOn_of_zero hL' hU hPc hVL' hPV hw
  have huV : IntegrableOn u V := (hi 0).integrableOn
  set I := ∫ x in V, ‖u x‖
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => norm_nonneg _)
  have hIη : I ≤ η := by
    refine (setIntegral_le_integral (hi 0).norm (Eventually.of_forall fun x => norm_nonneg _)).trans
      ?_
    simp only [u, Complex.norm_real, Real.norm_eq_abs]
    exact hη 0
  -- continuous representatives of `U ∇χ` and `U Δχ`
  have hsub : ∀ {f : R3 → ℂ}, IsCutoff V f → tsupport f ⊆ Metric.closedBall (0 : R3) L' :=
    fun hf => hf.sub.trans (hVL'.trans hball')
  choose r hrc hre hr0 hrh hrb using fun i => hKG i u huV hharm L' (hsub (cG i))
  obtain ⟨rT, hTc, hTe, hT0, hTh, hTb⟩ := hKT u huV hharm L' (hsub cT)
  -- the coefficients are `Nice`
  have hθ0 : 0 ≤ B * δ + 2 * (SK * I) := by nlinarith [mul_nonneg hSK hI0]
  have nP : ∀ i j, Nice 5 L' (ENNReal.ofReal (B * δ)) fun x => (P x i j : ℂ) := fun i j =>
    hnice δ _ (hP i j) fun x hx => by
      rw [hPs x fun h => hx (hballL h)]; rfl
  have nS : ∀ i, Nice 5 L' (ENNReal.ofReal (B * δ + 2 * (SK * I)))
      fun x => (P x i l : ℂ) + (-2) * r i x := fun i => by
    refine nice_mono (nice_add_smul (nP i l)
      (show Nice 5 L' (ENNReal.ofReal (KG i * I)) (r i) from ⟨hrc i, hr0 i, hrb i⟩) (-2)) ?_
    rw [← ofReal_norm, show ‖(-2 : ℂ)‖ = 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hBδ (by nlinarith [hKG0 i])]
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right (hKGle i) hI0]
  have nT : Nice 5 L' (ENNReal.ofReal (B * δ + 2 * (SK * I))) rT := by
    refine nice_mono (show Nice 5 L' (ENNReal.ofReal (KT * I)) rT from ⟨hTc, hT0, hTb⟩) ?_
    refine ENNReal.ofReal_le_ofReal ?_
    nlinarith [mul_le_mul_of_nonneg_right hKTle hI0, mul_nonneg hSK hI0]
  -- `w = χ U` and its gradient
  have hML : ∀ {f : R3 → ℝ} (k : Fin 4) (c : ℝ), Continuous f → (∀ x, ‖f x‖ ≤ c) →
      MemLp (fun x => f x * ext0 U k x) 2 := fun k c hf hfc =>
    (memLp_ext0 U k).of_le_mul (hf.aestronglyMeasurable.mul (memLp_ext0 U k).aestronglyMeasurable)
      (Eventually.of_forall fun x => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hfc x) (norm_nonneg _))
  have hgwL2 : ∀ i, MemLp (gw χ U i) 2 := fun i =>
    (hML i.succ 1 hχs.continuous hχle).add (hML 0 cχ (hχ.contDiff_grad i).continuous (hcχ i))
  set g : Fin 3 → R3 → ℂ := fun i x => (gw χ U i x : ℂ)
  set w : R3 → ℂ := fun x => ((χ x * ext0 U 0 x : ℝ) : ℂ)
  have hgL2 : ∀ i, MemLp (g i) 2 := fun i => (hgwL2 i).ofReal
  have hwL2 : MemLp w 2 := (hML 0 1 hχs.continuous hχle).ofReal
  have hgrad : IsWeakGrad w g := isWeakGrad_cutoff hL' hU hχs hχc
  have hws : ∀ x, x ∉ Metric.closedBall (0 : R3) L' → w x = 0 := fun x hx => by
    simp [w, hzr 0 x hx]
  have hgs : ∀ i x, x ∉ Metric.closedBall (0 : R3) L' → g i x = 0 := fun i x hx => by
    simp [g, gw, hzr 0 x hx, hzr i.succ x hx]
  -- the equation of `w`
  have hχP : ∀ x, P x ≠ 0 → χ x = 1 ∧ (∀ i, gradVec χ x i = 0) ∧
      ∀ i, gradVec (fun y => gradVec χ y i) x i = 0 := fun x hx => by
    have hxB : x ∈ boxSetND b3 L := by_contra fun h => hx (hPs x h)
    have hlt : ∀ j, |x j| < a := fun j => by
      have := mem_boxSetND_iff.1 hxB j
      exact lt_of_le_of_lt (abs_le.2 ⟨by linarith [this.1], this.2⟩) hLa
    exact ⟨hχ1 x fun j => (hlt j).le, fun i => hχ.grad_eq_zero (Or.inl hlt) i,
      fun i => hχ.grad2_eq_zero (Or.inl hlt) i i⟩
  have hreal := weak_eq_cutoff hL' hU hPc ⟨δ, fun x i j => (hP i j).abs_le x⟩ hχs hχc
    (hχ.tsupport_subset hbL) hχP hw
  have hq : ∀ i (ψ : R3 → ℝ), Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => qflux P l χ U i x * ψ x := fun i ψ hψ hψc => by
    have A : ∀ {f : R3 → ℝ}, MemLp f 2 → ∀ {c : R3 → ℝ}, Continuous c →
        Integrable fun x => f x * (c x * ψ x) := fun hf _ hc =>
      integrable_L2_mul hf (hc.mul hψ) hψc.mul_left
    have h0 := ((A (hgwL2 i) (c := fun _ => 1) continuous_const).add
      (((hPc i l).mul hψ).integrable_of_hasCompactSupport hψc.mul_left)).sub
      (A (memLp_ext0 U 0) (c := fun x => 2 * gradVec χ x i)
        (continuous_const.mul (hχ.contDiff_grad i).continuous))
    have h3 := h0.add (integrable_finsetSum Finset.univ fun j _ => A (hgwL2 j) (hPc i j))
    refine h3.congr (Eventually.of_forall fun x => ?_)
    have hs : (∑ j, P x i j * gw χ U j x) * ψ x = ∑ j, gw χ U j x * (P x i j * ψ x) := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, qflux, add_mul, sub_mul, hs]
    ring
  have ht : ∀ (ψ : R3 → ℝ), Continuous ψ → HasCompactSupport ψ →
      Integrable fun x => (ext0 U 0 x * lapR χ x) * ψ x := fun ψ hψ hψc =>
    (integrable_L2_mul (memLp_ext0 U 0) (hχ.contDiff_lap.continuous.mul hψ) hψc.mul_left).congr
      (Eventually.of_forall fun x => by (try simp only [Pi.mul_apply]); ring)
  have hdiv : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, (g i x + (((P x i l : ℂ) + (-2) * r i x) + ∑ j, (P x i j : ℂ) * g j x)) *
        fderiv ℝ φ x (𝐞 i) = ∫ x, (rT x + ∑ j, (0 : ℂ) * g j x) * φ x := by
    intro φ hφ hφc
    have hc := weak_eq_ofReal hq ht hreal φ hφ hφc
    have e1 : ∀ i, ∫ x, (g i x + (((P x i l : ℂ) + (-2) * r i x) + ∑ j, (P x i j : ℂ) * g j x)) *
        fderiv ℝ φ x (𝐞 i) = ∫ x, (qflux P l χ U i x : ℂ) * fderiv ℝ φ x (𝐞 i) := fun i =>
      integral_congr_ae (by
        filter_upwards [hre i] with x hx
        rw [hx]
        simp only [g, u, qflux, gw]
        push_cast
        ring)
    have e2 : ∫ x, (rT x + ∑ j, (0 : ℂ) * g j x) * φ x =
        ∫ x, ((ext0 U 0 x * lapR χ x : ℝ) : ℂ) * φ x :=
      integral_congr_ae (by
        filter_upwards [hTe] with x hx
        rw [hx]
        simp only [u, zero_mul, Finset.sum_const_zero, add_zero]
        push_cast
        ring)
    simp only [e1, e2]
    exact hc
  have hsmall : 18 * ENNReal.ofReal (B * δ) + ENNReal.ofReal (2 / 1) * (3 * 0) ≤ 1 / 2 := by
    rw [mul_zero, mul_zero, add_zero, show (18 : ℝ≥0∞) = ENNReal.ofReal 18 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num),
      show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hest := IsotropicBootstrap3D.lintegral_grad_le 5 (le_refl (1 : ℝ))
    ENNReal.ofReal_ne_top ENNReal.zero_ne_top nS nT nP (fun _ => nice_zero 5 L') hgL2 hws hgs
    hgrad hdiv hsmall
  -- the size of `∇w`
  have hgn : ∀ i, ∫ x, ‖g i x‖ ≤ (1 + cχ) * η := fun i => by
    have hle : ∀ x, ‖g i x‖ ≤ |ext0 U i.succ x| + cχ * |ext0 U 0 x| := fun x => by
      simp only [g, gw, Complex.norm_real, Real.norm_eq_abs]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · have h' := hχle x
        rw [Real.norm_eq_abs] at h'
        rw [abs_mul]
        nlinarith [abs_nonneg (ext0 U i.succ x), abs_nonneg (χ x)]
      · have h' := hcχ i x
        rw [Real.norm_eq_abs] at h'
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right h' (abs_nonneg _)
    calc ∫ x, ‖g i x‖ ≤ ∫ x, (|ext0 U i.succ x| + cχ * |ext0 U 0 x|) :=
          integral_mono (integrable_of_ball (hgL2 i) (hgs i)).norm
            ((hir _).abs.add ((hir 0).abs.const_mul cχ)) hle
      _ = (∫ x, |ext0 U i.succ x|) + cχ * ∫ x, |ext0 U 0 x| := by
          rw [integral_add (hir _).abs ((hir 0).abs.const_mul cχ), integral_const_mul]
      _ ≤ η + cχ * η := add_le_add (hη _) (mul_le_mul_of_nonneg_left (hη 0) hcχ0)
      _ = (1 + cχ) * η := by ring
  have hsum : ∑ i, ENNReal.ofReal (∫ x, ‖g i x‖) ≤ ENNReal.ofReal (3 * ((1 + cχ) * η)) := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => integral_nonneg fun x => norm_nonneg _]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i, ∫ x, ‖g i x‖ ≤ ∑ _i : Fin 3, (1 + cχ) * η := Finset.sum_le_sum fun i _ => hgn i
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hX : 0 ≤ W.toReal * (3 * ((1 + cχ) * η)) :=
    mul_nonneg hWt (by nlinarith [mul_nonneg hcχ0 hη0])
  have hΘ : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ 5) * ∑ i, ‖hat (g i) κ‖ₑ ≤
      ENNReal.ofReal (D * (δ + η)) := by
    refine hest.trans ?_
    calc 16 * ENNReal.ofReal (B * δ + 2 * (SK * I)) + 2 * (W * ∑ i, ENNReal.ofReal (∫ x, ‖g i x‖))
        ≤ 16 * ENNReal.ofReal (B * δ + 2 * (SK * I)) +
            2 * (W * ENNReal.ofReal (3 * ((1 + cχ) * η))) := by gcongr
      _ = ENNReal.ofReal (16 * (B * δ + 2 * (SK * I)) +
            2 * (W.toReal * (3 * ((1 + cχ) * η)))) := by
          nth_rw 1 [← ENNReal.ofReal_toReal hW]
          rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num,
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul hWt, ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_add (by linarith) (by linarith)]
      _ ≤ ENNReal.ofReal (D * (δ + η)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have k1 : SK * I ≤ SK * η := mul_le_mul_of_nonneg_left hIη hSK
          have k2 : 0 ≤ SK * δ := mul_nonneg hSK hδ0
          have k3 : 0 ≤ W.toReal * (3 * (1 + cχ)) * δ :=
            mul_nonneg (mul_nonneg hWt (by linarith)) hδ0
          have k4 : 0 ≤ B * η := mul_nonneg hB.le hη0
          simp only [D]
          nlinarith
  -- the smooth function
  set Dη := D * (δ + η)
  have hDη : 0 ≤ Dη := mul_nonneg hD (by linarith)
  obtain ⟨w', hwC, hwe, hwb⟩ := exists_smooth_rep 5 hwL2 hgL2 hws hgs hgrad
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΘ)
  have hΘ' : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k w' x‖ ≤ Dη := fun k h1 h2 x => by
    refine (hwb k h1 h2 x).trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hΘ).trans ?_)
    rw [ENNReal.toReal_ofReal hDη]
  set v : R3 → ℝ := fun x => (w' x).re
  have hvC : ContDiff ℝ 6 v := Complex.reCLM.contDiff.comp hwC
  have hve : v =ᵐ[volume] fun x => χ x * ext0 U 0 x := by
    filter_upwards [hwe] with x hx
    simp only [v, hx, w, Complex.ofReal_re]
  have hvb : ∀ k, 1 ≤ k → k ≤ 6 → ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤ Dη := fun k h1 h2 x => by
    have h3 := Complex.reCLM.norm_iteratedFDeriv_comp_left hwC.contDiffAt
      (by exact_mod_cast h2 : (k : ℕ∞ω) ≤ ((5 + 1 : ℕ) : ℕ∞ω)) (x := x)
    rw [Complex.reCLM_norm, one_mul] at h3
    exact h3.trans (hΘ' k h1 h2 x)
  have h2b : 0 < 2 * b := by linarith
  have hv0 : ∀ x : R3, (∃ j, b ≤ |x j|) → v x = 0 := by
    intro x hx
    refine eq_zero_of_le_abs h2b hvC.continuous (fun y hy => ?_) x
      (by obtain ⟨j, hj⟩ := hx; exact ⟨j, by linarith⟩)
    have ho := isOpen_exists_gt (2 * b / 2)
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := v) (g := fun _ => 0) ?_ ho
      hvC.continuous.continuousOn continuousOn_const hy
    filter_upwards [ae_restrict_of_ae hve, ae_restrict_mem ho.measurableSet] with z hz1 hz2
    obtain ⟨j, hj⟩ := hz2
    rw [hz1, hχ0 z ⟨j, by linarith⟩, zero_mul]
  have hvd := hvC.differentiable (by norm_num)
  have hsup : ∀ x, |v x| ≤ Dη * (2 * b) := fun x => by
    by_cases hx : ∃ j, b ≤ |x j|
    · rw [hv0 x hx, abs_zero]; exact mul_nonneg hDη h2b.le
    · push Not at hx
      have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := v)
        (C := Dη) (fun z _ => hvd z)
        (fun z _ => by simpa [norm_iteratedFDeriv_one] using hvb 1 le_rfl (by norm_num) z)
        (mem_univ (x + (2 * b) • 𝐞 0)) (mem_univ x)
      rw [hv0 (x + (2 * b) • 𝐞 0) ⟨0, ?_⟩, sub_zero, Real.norm_eq_abs] at h1
      · refine h1.trans (le_of_eq ?_)
        rw [sub_add_cancel_left, norm_neg, norm_smul]
        simp [abs_of_pos h2b, hb.le]
      · have := (abs_lt.1 (hx 0)).1
        have h2 : (x + (2 * b) • 𝐞 0 : R3) 0 = x 0 + 2 * b := by simp
        rw [h2]
        exact le_trans (by linarith) (le_abs_self _)
  have hs0 : 0 ≤ δ + η := by linarith
  refine ⟨v, ⟨hvC, fun k hk x => ?_⟩, ?_, fun i => ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | h
    · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      refine (hsup x).trans ?_
      simp only [Dη]
      nlinarith [mul_nonneg hD hs0, mul_nonneg hb.le hs0, mul_nonneg (mul_nonneg hD hs0) hb.le]
    · refine (hvb k h hk x).trans ?_
      simp only [Dη]
      nlinarith [mul_nonneg hD hs0, mul_nonneg hb.le hs0, mul_nonneg (mul_nonneg hD hs0) hb.le]
  · filter_upwards [hve] with x hx hxQ
    have hxa : ∀ j, |x j| ≤ a := fun j => (hxQ j).le
    rw [hx, hχ1 x hxa, one_mul]
  · have hv1 : ContDiff ℝ 1 v := hvC.of_le (by norm_num)
    have hdc := continuous_gradVec_coord_h1 hv1 i
    have hG : (fun x => gradVec v x i) =ᵐ[volume] gw χ U i := by
      refine ae_eq_of_integral_contDiff_smul_eq hdc.locallyIntegrable
        ((hgwL2 i).locallyIntegrable (by norm_num)) fun φ hφ hφc => ?_
      have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
      have hdφ := continuous_gradVec_coord_h1 hφ1 i
      have e1 : ∫ x, v x * gradVec φ x i = -∫ x, gradVec v x i * φ x :=
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ)
          ((hdc.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
          ((hvC.continuous.mul hdφ).integrable_of_hasCompactSupport
            (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
          ((hvC.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
          (fun x _ => hvd x) (fun x _ => hφ1.differentiable (by norm_num) x)
      have e2 : ∫ x, v x * gradVec φ x i = ∫ x, χ x * ext0 U 0 x * gradVec φ x i :=
        integral_congr_ae (by filter_upwards [hve] with x hx; rw [hx])
      have e3 := weakGrad_cutoff_real hL' hU hχs hχc φ hφ hφc i
      simp only [smul_eq_mul, mul_comm (φ _)]
      linarith
    filter_upwards [hG] with x hx hxQ
    have hxa : ∀ j, |x j| < a := hxQ
    rw [hx]
    simp only [gw]
    rw [hχ1 x fun j => (hxa j).le, hχ.grad_eq_zero (Or.inl hxa) i]
    ring

end MathlibExt.Analysis.Scattering.GaugeRegularity3D
