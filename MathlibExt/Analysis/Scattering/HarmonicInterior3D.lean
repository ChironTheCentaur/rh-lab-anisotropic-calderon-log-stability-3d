/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.GaugeRegularity3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D

/-!
# Interior estimate for weakly harmonic functions: the named input `HarmonicInterior`

This file proves the named input `NearConstantGaugeError3D.HarmonicInterior` (paper §2c): if a
`C⁶` function `w` on `ℝ³` is weakly harmonic on a ball `B(x, r)` with `r ≤ 1`, then for
`k ≤ 6`, `|D^k w(x)| ≤ C r^{-k-3/2} ‖w‖_{L²(B(x, r))}`.

The proof:

* `exists_smooth_rep0`: a compactly supported integrable function whose transform is integrable
  with weight `(1 + |κ|)ᵐ` agrees a.e. with a `Cᵐ` function whose derivatives of order `≤ m` are
  bounded by that weighted integral (Fourier inversion).
* `unit_bound`: for `x = 0`, `r = 1`. A bump `χ` equal to `1` near `0` is a cut-off in `B(0, 1)`;
  Lemma H (`HarmonicCutoffDecay3D.exists_rep`) bounds the weighted transform of `χ w` by
  `K ∫_{B(0,1)} |w|`, and `χ w = w` near `0`.
* scaling: `w₁(y) = w(x + r y)` is weakly harmonic on `B(0, 1)`, `D^k w₁(0) = r^k D^k w(x)` and
  `‖w₁‖_{L²(B(0,1))} = r^{-3/2} ‖w‖_{L²(B(x,r))}`; Hölder turns `L¹` into `L²`.

## Main results

* `harmonicInterior : HarmonicInterior`, with no hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex Module Metric
open scoped ENNReal ContDiff Topology RealInnerProductSpace FourierTransform

namespace MathlibExt.Analysis.Scattering.HarmonicInterior3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
open MathlibExt.Analysis.Scattering.NearConstantBoundaryData3D (gradVec_re gradVec_im)
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D (integral_ofReal_mul)
open MathlibExt.Analysis.Scattering.IsotropicBootstrap3D (bigWt)
open MathlibExt.Analysis.Scattering.EllipticSmoothness3D (dd contDiff_dd)
open MathlibExt.Analysis.Scattering.HarmonicCutoffDecay3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.GaugeRegularity3D (lapR gradVec_mul integral_gradVec_eq_zero
  isCutoff_ofReal)
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis vector. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Smooth representatives from the transform of the function itself -/

/-- **Smooth representative.** If `w` is integrable and `Θ = ∫ (1 + |κ|)ᵐ |ŵ|` is finite, then `w`
agrees almost everywhere with a `Cᵐ` function whose derivatives of order `≤ m` are bounded by
`Θ`. -/
theorem exists_smooth_rep0 (m : ℕ) {w : R3 → ℂ} (hw1 : Integrable w)
    (hfin : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ‖hat w κ‖ₑ ≠ ⊤) :
    ∃ v : R3 → ℂ, ContDiff ℝ m v ∧ v =ᵐ[volume] w ∧
      ∀ k, k ≤ m → ∀ x, ‖iteratedFDeriv ℝ k v x‖ ≤
        (∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ‖hat w κ‖ₑ).toReal := by
  set Θ := ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ m) * ‖hat w κ‖ₑ
  have hwc := continuous_hat hw1
  set G : R3 → ℝ := fun κ => (1 + ‖κ‖) ^ m * ‖hat w κ‖
  have hGc : Continuous G := by fun_prop
  have hG0 : ∀ κ, 0 ≤ G κ := fun κ => by positivity
  have hGe : ∫⁻ κ, ENNReal.ofReal (G κ) = Θ := by
    refine lintegral_congr fun κ => ?_
    simp only [G]
    rw [ENNReal.ofReal_mul (by positivity), ofReal_norm]
  have hGi : Integrable G := by
    refine ⟨hGc.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hG0), hGe]
    exact lt_top_iff_ne_top.2 hfin
  have hGv : ∫ κ, G κ = Θ.toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hG0) hGc.aestronglyMeasurable,
      hGe]
  have hle : ∀ κ k, k ≤ m → ‖κ‖ ^ k * ‖hat w κ‖ ≤ G κ := fun κ k hk => by
    simp only [G]
    gcongr
    calc ‖κ‖ ^ k ≤ (1 + ‖κ‖) ^ k := by gcongr; linarith
      _ ≤ (1 + ‖κ‖) ^ m := pow_le_pow_right₀ (by linarith [norm_nonneg κ]) hk
  have hint : ∀ k, k ≤ m → Integrable fun κ => ‖κ‖ ^ k * ‖hat w κ‖ := fun k hk =>
    hGi.mono' (by fun_prop : Continuous fun κ => ‖κ‖ ^ k * ‖hat w κ‖).aestronglyMeasurable
      (Eventually.of_forall fun κ => by rw [Real.norm_of_nonneg (by positivity)]; exact hle κ k hk)
  set f : R3 → ℂ := fun ξ => hat w ((2 * Real.pi) • ξ)
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  have hfc : Continuous f := by fun_prop
  have hsc : ∀ k ξ, ‖(2 * Real.pi) • ξ‖ ^ k * ‖hat w ((2 * Real.pi) • ξ)‖ =
      (2 * Real.pi) ^ k * (‖ξ‖ ^ k * ‖f ξ‖) := fun k ξ => by
    rw [norm_smul, Real.norm_of_nonneg hp.le, mul_pow]; ring
  have hfi : ∀ k : ℕ, (k : ℕ∞) ≤ (m : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ k * ‖f ξ‖ := by
    intro k hk
    have h := (integrable_comp_smul_iff volume (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) hp.ne').2
      (hint k (by exact_mod_cast hk))
    simp only [hsc] at h
    exact (integrable_const_mul_iff (isUnit_iff_ne_zero.2 (by positivity)) _).1 h
  have hsm : ContDiff ℝ m (𝓕 f) := Real.contDiff_fourier hfi
  have hf1 : Integrable f := by
    have h := hfi 0 (by simp)
    simp only [pow_zero, one_mul] at h
    exact (integrable_norm_iff hfc.aestronglyMeasurable).1 h
  refine ⟨𝓕 f, hsm, ae_eq_fourier_hat hw1 hf1 hsm.continuous, fun k h2 x => ?_⟩
  have hk : (k : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast h2
  rw [Real.iteratedFDeriv_fourier hfi hfc.aestronglyMeasurable hk, Real.fourier_eq]
  have hI := (integrable_comp_smul_iff volume (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) hp.ne').2
    (hint k h2)
  calc _ ≤ ∫ ξ, ‖(2 * Real.pi) • ξ‖ ^ k * ‖hat w ((2 * Real.pi) • ξ)‖ := by
        refine norm_integral_le_of_norm_le hI (Eventually.of_forall fun ξ => ?_)
        rw [Circle.norm_smul]
        refine (VectorFourier.norm_fourierPowSMulRight_le _ _ _ _).trans ?_
        rw [hsc, ← mul_assoc]
        have hL : 2 * Real.pi * ‖(innerSL ℝ : R3 →L[ℝ] R3 →L[ℝ] ℝ)‖ ≤ 2 * Real.pi :=
          mul_le_of_le_one_right hp.le (norm_innerSL_le ℝ)
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by positivity) hL k) (by positivity)) (norm_nonneg _)
    _ = |((2 * Real.pi) ^ 3)⁻¹| • ∫ κ, ‖κ‖ ^ k * ‖hat w κ‖ := by
        have h := Measure.integral_comp_smul volume
          (fun κ : R3 => ‖κ‖ ^ k * ‖hat w κ‖) (2 * Real.pi)
        simpa only [finrank_euclideanSpace, Fintype.card_fin] using h
    _ ≤ 1 * ∫ κ, ‖κ‖ ^ k * ‖hat w κ‖ := by
        rw [smul_eq_mul]
        gcongr
        rw [abs_of_pos (by positivity)]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [Real.pi_gt_three]))
    _ ≤ ∫ κ, G κ := by
        rw [one_mul]
        exact integral_mono (hint k h2) hGi fun κ => hle κ k h2
    _ = Θ.toReal := hGv

/-! ### From the gradient form to `IsWeakHarmonicOn` -/

theorem re_lap {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (y : R3) :
    (∑ i, dd i (dd i φ) y).re = lapR (fun z => (φ z).re) y := by
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => (dd i φ z).re) = fun z => gradVec (fun y => (φ y).re) z i := by
    funext z; rw [gradVec_re hφ]; rfl
  rw [← h1, gradVec_re (contDiff_dd (by simp) hφ i)]
  rfl

theorem im_lap {φ : R3 → ℂ} (hφ : ContDiff ℝ ∞ φ) (y : R3) :
    (∑ i, dd i (dd i φ) y).im = lapR (fun z => (φ z).im) y := by
  rw [Complex.im_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (fun z => (dd i φ z).im) = fun z => gradVec (fun y => (φ y).im) z i := by
    funext z; rw [gradVec_im hφ]; rfl
  rw [← h1, gradVec_im (contDiff_dd (by simp) hφ i)]
  rfl

theorem contDiff_gradVec {a : R3 → ℝ} (ha : ContDiff ℝ ∞ a) (i : Fin 3) :
    ContDiff ℝ ∞ fun y => gradVec a y i := by
  unfold gradVec
  exact (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

/-- `∫ w Δa = - ∫ ∇w · ∇a` for compactly supported `a`. -/
theorem integral_mul_lapR {w : R3 → ℝ} (hw : ContDiff ℝ 1 w) {a : R3 → ℝ} (ha : ContDiff ℝ ∞ a)
    (hac : HasCompactSupport a) :
    ∫ y, w y * lapR a y = -∫ y, ∑ i, gradVec w y i * gradVec a y i := by
  have hw1 := hw.differentiable (by norm_num)
  have hda : ∀ i, ContDiff ℝ ∞ fun y => gradVec a y i := contDiff_gradVec ha
  have hdac : ∀ i, HasCompactSupport fun y => gradVec a y i := fun i =>
    hac.fderiv_apply (𝕜 := ℝ) _
  have hd2c : ∀ i, HasCompactSupport fun y => gradVec (fun z => gradVec a z i) y i := fun i =>
    (hdac i).fderiv_apply (𝕜 := ℝ) _
  have hwc := hw.continuous
  have hgw : ∀ i, Continuous fun y => gradVec w y i := continuous_gradVec_coord_h1 hw
  have i1 : ∀ i, Integrable fun y => w y * gradVec (fun z => gradVec a z i) y i := fun i =>
    (hwc.mul (continuous_gradVec_coord_h1 ((hda i).of_le (by simp)) i)).integrable_of_hasCompactSupport
      (hd2c i).mul_left
  have i2 : ∀ i, Integrable fun y => gradVec w y i * gradVec a y i := fun i =>
    ((hgw i).mul (hda i).continuous).integrable_of_hasCompactSupport (hdac i).mul_left
  have hibp : ∀ i, ∫ y, w y * gradVec (fun z => gradVec a z i) y i =
      -∫ y, gradVec w y i * gradVec a y i := fun i => by
    have hψ : ContDiff ℝ 1 fun y => w y * gradVec a y i := hw.mul ((hda i).of_le (by simp))
    have hψc : HasCompactSupport fun y => w y * gradVec a y i := (hdac i).mul_left
    have h0 := integral_gradVec_eq_zero hψ hψc i
    have e : (fun y => gradVec (fun y => w y * gradVec a y i) y i) = fun y =>
        gradVec w y i * gradVec a y i + w y * gradVec (fun z => gradVec a z i) y i := by
      funext y
      exact gradVec_mul hw1 ((hda i).differentiable (by simp)) y i
    rw [e, integral_add (i2 i) (i1 i)] at h0
    linarith
  have hs : ∫ y, w y * lapR a y = ∑ i, ∫ y, w y * gradVec (fun z => gradVec a z i) y i := by
    rw [← integral_finsetSum _ fun i _ => i1 i]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [lapR, Finset.mul_sum]
  rw [hs, integral_finsetSum _ fun i _ => i2 i, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => hibp i

theorem tsupport_re_subset {φ : R3 → ℂ} : tsupport (fun y => (φ y).re) ⊆ tsupport φ :=
  closure_mono fun y hy => by
    intro h; apply hy; simp [h]

theorem tsupport_im_subset {φ : R3 → ℂ} : tsupport (fun y => (φ y).im) ⊆ tsupport φ :=
  closure_mono fun y hy => by
    intro h; apply hy; simp [h]

/-- A `C¹` function satisfying the gradient form of the weak equation on an open set `V` is weakly
harmonic there in the sense of `IsWeakHarmonicOn`. -/
theorem isWeakHarmonicOn_of_grad {V : Set R3} {w : R3 → ℝ} (hw : ContDiff ℝ 1 w)
    (H : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ V →
      ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0) :
    IsWeakHarmonicOn V fun y => (w y : ℂ) := by
  intro φ hφ hφc hφs
  have hr : ContDiff ℝ ∞ fun y => (φ y).re := Complex.reCLM.contDiff.comp hφ
  have hm : ContDiff ℝ ∞ fun y => (φ y).im := Complex.imCLM.contDiff.comp hφ
  have hrc : HasCompactSupport fun y => (φ y).re := hφc.comp_left (g := Complex.re) rfl
  have hmc : HasCompactSupport fun y => (φ y).im := hφc.comp_left (g := Complex.im) rfl
  have hl : ∀ {a : R3 → ℝ}, ContDiff ℝ ∞ a → HasCompactSupport a →
      Integrable fun y => w y * lapR a y := fun {a} ha hac => by
    have hc : Continuous (lapR a) := by
      unfold lapR
      exact continuous_finsetSum _ fun i _ =>
        continuous_gradVec_coord_h1 ((contDiff_gradVec ha i).of_le (by simp)) i
    have hcc : HasCompactSupport (lapR a) := by
      unfold lapR
      exact HasCompactSupport.intro hac fun y hy => Finset.sum_eq_zero fun i _ =>
        GaugeRegularity3D.gradVec2_eq_zero_of_notMem hy i i
    exact (hw.continuous.mul hc).integrable_of_hasCompactSupport hcc.mul_left
  have h1 : Integrable fun y => w y * (∑ i, dd i (dd i φ) y).re := by
    simp only [re_lap hφ]; exact hl hr hrc
  have h2 : Integrable fun y => w y * (∑ i, dd i (dd i φ) y).im := by
    simp only [im_lap hφ]; exact hl hm hmc
  rw [integral_ofReal_mul h1 h2]
  simp only [re_lap hφ, im_lap hφ]
  rw [integral_mul_lapR hw hr hrc, integral_mul_lapR hw hm hmc,
    H _ hr (tsupport_re_subset.trans hφs), H _ hm (tsupport_im_subset.trans hφs)]
  simp

/-! ### The unit scale -/

/-- The bump used at the unit scale: `1` on `B(0, 1/4)`, support `B̄(0, 1/2)`. -/
def bump : ContDiffBump (0 : R3) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- **The interior estimate on the unit ball**, in `L¹` form. -/
theorem unit_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ w : R3 → ℝ, ContDiff ℝ 6 w →
    (∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball (0 : R3) 1 →
      ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0) →
    ∀ k, k ≤ 6 → ‖iteratedFDeriv ℝ k w 0‖ ≤ C * ∫ y in ball (0 : R3) 1, |w y| := by
  set χ := bump
  have hχs : tsupport (χ : R3 → ℝ) ⊆ ball (0 : R3) 1 := by
    rw [χ.tsupport_eq]
    exact closedBall_subset_ball (by simp only [χ, bump]; norm_num)
  have hχ : IsCutoff (ball (0 : R3) 1) fun x => ((χ x : ℝ) : ℂ) :=
    isCutoff_ofReal χ.contDiff χ.hasCompactSupport hχs
  obtain ⟨K, hK0, hK⟩ := exists_rep (ball (0 : R3) 1) hχ 1
  refine ⟨K, hK0, fun w hw H k hk => ?_⟩
  set u : R3 → ℂ := fun y => (w y : ℂ)
  have huc : Continuous u := continuous_ofReal.comp hw.continuous
  have hui : IntegrableOn u (ball (0 : R3) 1) :=
    (huc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : R3) 1)).mono_set
      ball_subset_closedBall
  have hwh := isWeakHarmonicOn_of_grad (hw.of_le (by norm_num)) H
  obtain ⟨r, hrc, hre, hr0, -, hrb⟩ := hK u hui hwh 1 (hχ.sub.trans ball_subset_closedBall)
  have hr1 : Integrable r := hrc.integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 1) hr0)
  have hΘ : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ 6) * ‖hat r κ‖ₑ ≤
      ENNReal.ofReal (K * ∫ y in ball (0 : R3) 1, ‖u y‖) := by
    refine le_trans (le_of_eq ?_) hrb
    simp only [bigWt]
  have hfin : ∫⁻ κ, ENNReal.ofReal ((1 + ‖κ‖) ^ 6) * ‖hat r κ‖ₑ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hΘ
  obtain ⟨v, hvC, hve, hvb⟩ := exists_smooth_rep0 6 hr1 hfin
  have hχw : ContDiff ℝ 6 fun y => χ y * w y := χ.contDiff.mul hw
  have hcu : Continuous fun y => ((χ y * w y : ℝ) : ℂ) := continuous_ofReal.comp hχw.continuous
  have hv_eq : v = fun y => ((χ y * w y : ℝ) : ℂ) := by
    refine (hvC.continuous.ae_eq_iff_eq volume hcu).1 ?_
    refine hve.trans (hre.trans (Eventually.of_forall fun y => ?_))
    simp [u]
  have hnorm : ‖iteratedFDeriv ℝ k v 0‖ = ‖iteratedFDeriv ℝ k (fun y => χ y * w y) 0‖ := by
    rw [hv_eq]
    exact Complex.ofRealLI.norm_iteratedFDeriv_comp_left hχw.contDiffAt (by exact_mod_cast hk)
  have hloc : (fun y => χ y * w y) =ᶠ[𝓝 0] w := by
    filter_upwards [ball_mem_nhds (0 : R3) χ.rIn_pos] with y hy
    rw [χ.one_of_mem_closedBall (ball_subset_closedBall hy), one_mul]
  have hD : iteratedFDeriv ℝ k (fun y => χ y * w y) 0 = iteratedFDeriv ℝ k w 0 :=
    (hloc.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds
  rw [← hD, ← hnorm]
  refine (hvb k hk 0).trans ?_
  have hI : ∫ y in ball (0 : R3) 1, ‖u y‖ = ∫ y in ball (0 : R3) 1, |w y| := by
    simp only [u, Complex.norm_real, Real.norm_eq_abs]
  rw [← hI]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg hK0 (integral_nonneg fun _ => norm_nonneg _)) hΘ

/-! ### Scaling -/

theorem gradVec_affine {f : R3 → ℝ} (hf : Differentiable ℝ f) (a : R3) (c : ℝ) (y : R3)
    (i : Fin 3) : gradVec (fun z => f (a + c • z)) y i = c * gradVec f (a + c • y) i := by
  have h : HasFDerivAt (fun z : R3 => a + c • z) (c • ContinuousLinearMap.id ℝ R3) y :=
    ((hasFDerivAt_id y).const_smul c).const_add a
  have h2 := (hf (a + c • y)).hasFDerivAt.comp y h
  rw [gradVec, show (fun z => f (a + c • z)) = f ∘ fun z => a + c • z from rfl, h2.fderiv]
  simp [gradVec]

/-- `w₁(y) = w(x + r y)` is weakly harmonic on `B(0, 1)` if `w` is on `B(x, r)`. -/
theorem scaled_weak {w : R3 → ℝ} (hw : ContDiff ℝ 1 w) {x : R3} {r : ℝ} (hr : 0 < r)
    (H : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball x r →
      ∫ y, ∑ i : Fin 3, gradVec w y i * gradVec φ y i = 0) :
    ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → tsupport φ ⊆ ball (0 : R3) 1 →
      ∫ y, ∑ i : Fin 3, gradVec (fun z => w (x + r • z)) y i * gradVec φ y i = 0 := by
  intro φ hφ hφs
  set ψ : R3 → ℝ := fun z => φ (-(r⁻¹ • x) + r⁻¹ • z)
  have hT : Continuous fun z : R3 => -(r⁻¹ • x) + r⁻¹ • z := by fun_prop
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp (contDiff_const.add (contDiff_id.const_smul _))
  have hψs : tsupport ψ ⊆ ball x r := by
    have h1 : tsupport ψ ⊆ (fun z => -(r⁻¹ • x) + r⁻¹ • z) ⁻¹' tsupport φ :=
      closure_minimal (fun z hz => subset_tsupport _ hz) ((isClosed_tsupport _).preimage hT)
    refine h1.trans fun z hz => ?_
    simp only [mem_preimage] at hz
    have hz' := hφs hz
    rw [mem_ball_zero_iff] at hz'
    rw [mem_ball, dist_eq_norm]
    have e : -(r⁻¹ • x) + r⁻¹ • z = r⁻¹ • (z - x) := by rw [smul_sub]; abel
    rw [e, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hr.le)] at hz'
    have := (inv_mul_lt_iff₀ hr).1 hz'
    linarith
  have h0 := H ψ hψ hψs
  set F : R3 → ℝ := fun z => ∑ i : Fin 3, gradVec w z i * gradVec ψ z i
  have hpt : ∀ y, ∑ i : Fin 3, gradVec (fun z => w (x + r • z)) y i * gradVec φ y i =
      r ^ 2 * F (x + r • y) := fun y => by
    simp only [F, ψ]
    have hy : -(r⁻¹ • x) + r⁻¹ • (x + r • y) = y := by
      rw [smul_add, smul_smul, inv_mul_cancel₀ hr.ne', one_smul, neg_add_cancel_left]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradVec_affine (hw.differentiable (by norm_num)) x r y i,
      gradVec_affine (hφ.differentiable (by simp)) (-(r⁻¹ • x)) r⁻¹ (x + r • y) i, hy]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have h2 := Measure.integral_comp_smul volume (fun z => F (x + z)) r
  rw [h2, integral_add_left_eq_self x (f := F), h0]
  simp

/-- `‖w₁‖²_{L²(B(0,1))} = r⁻³ ‖w‖²_{L²(B(x,r))}`. -/
theorem integral_sq_scaled (w : R3 → ℝ) (x : R3) {r : ℝ} (hr : 0 < r) :
    ∫ y in ball (0 : R3) 1, w (x + r • y) ^ 2 = (r ^ 3)⁻¹ * ∫ z in ball x r, w z ^ 2 := by
  have hmem : ∀ y : R3, x + r • y ∈ ball x r ↔ y ∈ ball (0 : R3) 1 := fun y => by
    rw [mem_ball, mem_ball_zero_iff, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hr.le]
    constructor
    · intro h; by_contra h'; push Not at h'; nlinarith
    · intro h; nlinarith
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  have e : (ball (0 : R3) 1).indicator (fun y => w (x + r • y) ^ 2) =
      fun y => (ball x r).indicator (fun z => w z ^ 2) (x + r • y) := by
    funext y
    by_cases hy : y ∈ ball (0 : R3) 1
    · rw [indicator_of_mem hy, indicator_of_mem ((hmem y).2 hy)]
    · rw [indicator_of_notMem hy, indicator_of_notMem fun h => hy ((hmem y).1 h)]
  rw [e]
  have h2 := Measure.integral_comp_smul volume
    (fun z => (ball x r).indicator (fun z => w z ^ 2) (x + z)) r
  simp only [finrank_euclideanSpace, Fintype.card_fin] at h2
  rw [h2, integral_add_left_eq_self x (f := (ball x r).indicator fun z => w z ^ 2), smul_eq_mul,
    abs_of_pos (by positivity)]

/-- Hölder on the unit ball: `∫ |f| ≤ |B|^{1/2} (∫ f²)^{1/2}`. -/
theorem integral_abs_le_ball {f : R3 → ℝ} (hf : Continuous f) :
    ∫ y in ball (0 : R3) 1, |f y| ≤
      √(volume.real (ball (0 : R3) 1)) * √(∫ y in ball (0 : R3) 1, f y ^ 2) := by
  set μ := volume.restrict (ball (0 : R3) 1)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : R3) 1).exists_bound_of_continuousOn hf.continuousOn
  have hb : MemLp (fun y => |f y|) (ENNReal.ofReal 2) μ := by
    rw [show ENNReal.ofReal 2 = 2 by norm_num]
    refine MemLp.of_bound hf.abs.aestronglyMeasurable M ?_
    rw [ae_restrict_iff' measurableSet_ball]
    exact Eventually.of_forall fun y hy => by simpa using hM y (ball_subset_closedBall hy)
  have h1 : MemLp (fun _ : R3 => (1 : ℝ)) (ENNReal.ofReal 2) μ := memLp_const 1
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun y => abs_nonneg (f y)) (Eventually.of_forall fun _ => zero_le_one)
    hb h1
  simp only [mul_one, Real.one_rpow, integral_const, smul_eq_mul, Real.rpow_two, sq_abs] at h
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  rw [mul_comm]
  simpa [μ, measureReal_restrict_apply_univ] using h

/-! ### The named input -/

/-- **Paper §2c, the named input `HarmonicInterior`, proved.** -/
theorem harmonicInterior : HarmonicInterior := by
  intro k hk
  obtain ⟨C₁, hC₁, hunit⟩ := unit_bound
  set V := volume.real (ball (0 : R3) 1)
  refine ⟨(C₁ + 1) * (√V + 1), by positivity, fun w x r hr _ hw H => ?_⟩
  set w₁ : R3 → ℝ := fun y => w (x + r • y)
  have hw₁ : ContDiff ℝ 6 w₁ := hw.comp (contDiff_const.add (contDiff_id.const_smul r))
  have H₁ := scaled_weak (hw.of_le (by norm_num)) hr H
  have hb := hunit w₁ hw₁ H₁ k hk
  have hD : iteratedFDeriv ℝ k w₁ 0 = r ^ k • iteratedFDeriv ℝ k w x := by
    have hW : ContDiff ℝ k (fun z => w (x + z)) :=
      (hw.of_le (by exact_mod_cast hk)).comp (contDiff_const.add contDiff_id)
    have e := iteratedFDeriv_comp_const_smul (𝕜 := ℝ) r hW
    rw [show w₁ = fun z => (fun z => w (x + z)) (r • z) from rfl, e]
    simp only [smul_zero]
    rw [iteratedFDeriv_comp_add_left, add_zero]
  have hnD : ‖iteratedFDeriv ℝ k w₁ 0‖ = r ^ k * ‖iteratedFDeriv ℝ k w x‖ := by
    rw [hD, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hL := integral_abs_le_ball hw₁.continuous
  have hS := integral_sq_scaled w x hr
  set A := ∫ z in ball x r, w z ^ 2
  have hsq : √(∫ y in ball (0 : R3) 1, w₁ y ^ 2) = (√(r ^ 3))⁻¹ * √A := by
    rw [hS, Real.sqrt_mul (inv_nonneg.2 (by positivity)), Real.sqrt_inv]
  have hs3 : √(r ^ 3) = r ^ ((3 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hr.le]; norm_num
  have hpow : r ^ (-(k : ℝ) - 3 / 2) = (r ^ k)⁻¹ * (√(r ^ 3))⁻¹ := by
    rw [Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_natCast, hs3, div_eq_mul_inv]
  have hk0 : 0 < r ^ k := by positivity
  have h3 : r ^ k * ‖iteratedFDeriv ℝ k w x‖ ≤ C₁ * (√V * ((√(r ^ 3))⁻¹ * √A)) := by
    rw [← hnD, ← hsq]; exact hb.trans (mul_le_mul_of_nonneg_left hL hC₁)
  rw [hpow]
  have h4 : ‖iteratedFDeriv ℝ k w x‖ ≤ (r ^ k)⁻¹ * (C₁ * (√V * ((√(r ^ 3))⁻¹ * √A))) := by
    rw [le_inv_mul_iff₀ hk0]; exact h3
  refine h4.trans ?_
  have hc : C₁ * √V ≤ (C₁ + 1) * (√V + 1) := by nlinarith [Real.sqrt_nonneg V]
  have hX : 0 ≤ (r ^ k)⁻¹ * (√(r ^ 3))⁻¹ * √A := by positivity
  calc _ = (C₁ * √V) * ((r ^ k)⁻¹ * (√(r ^ 3))⁻¹ * √A) := by ring
    _ ≤ (C₁ + 1) * (√V + 1) * ((r ^ k)⁻¹ * (√(r ^ 3))⁻¹ * √A) :=
        mul_le_mul_of_nonneg_right hc hX
    _ = _ := by ring

end MathlibExt.Analysis.Scattering.HarmonicInterior3D
