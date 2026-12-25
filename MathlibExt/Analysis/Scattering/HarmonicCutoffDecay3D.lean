/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.EllipticSmoothness3D
public import MathlibExt.Analysis.Scattering.IsotropicBootstrap3D

/-!
# Cut-offs of weakly harmonic functions on `ℝ³`

Let `u` be integrable on an open set `V` and weakly harmonic there: `∫ u Δφ = 0` for every test
function `φ` supported in `V`. For every smooth compactly supported `χ` with support in `V`, the
transform of `χ u` decays faster than every power, with a bound linear in `∫_V |u|`:

  `(1 + |κ|)ᵐ |(χ u)^(κ)| ≤ C(m, χ) ∫_V |u|`.

This is a quantitative form of Weyl's lemma, and it gives `χ u` a continuous representative whose
transform is integrable with every polynomial weight.

## Route

Test the equation with `χ e`, `e(x) = e^{iκ·x}`. Then
`(∑ zᵢ²) (χu)^ = 2 ∑ zᵢ ((∂ᵢχ) u)^ - ((Δχ) u)^` with `z = -iκ`, so `|κ|² a ≤ |κ| b + c`, and the
functions `∂ᵢχ`, `Δχ` are again cut-offs supported in `V`. Induction on `m`, over all cut-offs at
once, gives the bound. The algebra is that of `EllipticSmoothness3D.Decays.step`, here for weak
solutions and with a constant that does not depend on `u`.

## Main results

* `IsWeakHarmonicOn`: the very weak form of `Δu = 0` on `V`.
* `lap_mul_ew`: the Laplacian of `χ e`.
* `hat_step`: the identity at one frequency.
* `decay`: the bound for every order.
* `exists_rep`: a continuous representative with a weighted transform bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff Topology FourierTransform

namespace MathlibExt.Analysis.Scattering.HarmonicCutoffDecay3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantSmoothCoord3D
open MathlibExt.Analysis.Scattering.EllipticSmoothness3D
open MathlibExt.Analysis.Scattering.IsotropicBootstrap3D (bigWt measurable_bigWt
  integrable_mul_ew)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `u` is weakly harmonic on `V`: `∫ u Δφ = 0` for smooth `φ` with compact support in `V`. -/
def IsWeakHarmonicOn (V : Set R3) (u : R3 → ℂ) : Prop :=
  ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ V →
    ∫ x, u x * ∑ i, dd i (dd i φ) x = 0

/-- A cut-off in `V`: smooth, with compact support inside `V`. -/
structure IsCutoff (V : Set R3) (χ : R3 → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  sub : tsupport χ ⊆ V

namespace IsCutoff

variable {V : Set R3} {χ : R3 → ℂ}

theorem dd' (hχ : IsCutoff V χ) (i : Fin 3) : IsCutoff V (dd i χ) where
  smooth := contDiff_dd (n := ⊤) (m := ⊤) (by simp) hχ.smooth i
  compact := hχ.compact.fderiv_apply (𝕜 := ℝ) _
  sub := (tsupport_dd i χ).trans hχ.sub

theorem const_mul (hχ : IsCutoff V χ) (c : ℂ) : IsCutoff V fun x => c * χ x where
  smooth := contDiff_const.mul hχ.smooth
  compact := hχ.compact.mul_left
  sub := (tsupport_mul_subset_right).trans hχ.sub

theorem add {ψ : R3 → ℂ} (hχ : IsCutoff V χ) (hψ : IsCutoff V ψ) :
    IsCutoff V fun x => χ x + ψ x where
  smooth := hχ.smooth.add hψ.smooth
  compact := hχ.compact.add hψ.compact
  sub := (tsupport_add χ ψ).trans (union_subset hχ.sub hψ.sub)

theorem lap (hχ : IsCutoff V χ) : IsCutoff V fun x => ∑ i, dd i (dd i χ) x := by
  simp only [Fin.sum_univ_three]
  exact (((hχ.dd' 0).dd' 0).add ((hχ.dd' 1).dd' 1)).add ((hχ.dd' 2).dd' 2)

end IsCutoff

/-- The Laplacian of `χ e`. -/
theorem lap_mul_ew {χ : R3 → ℂ} (hχ : ContDiff ℝ ∞ χ) (z : Fin 3 → ℂ) (x : R3) :
    ∑ i, dd i (dd i fun y => χ y * ew z y) x =
      (∑ i, dd i (dd i χ) x) * ew z x - 2 * ∑ i, z i * (dd i χ x * ew z x) +
        (∑ i, z i ^ 2) * (χ x * ew z x) := by
  have dχ : Differentiable ℝ χ := hχ.differentiable (by simp)
  have de : Differentiable ℝ (ew z) := (contDiff_ew z).differentiable (by simp)
  have ddχ : ∀ i, Differentiable ℝ (dd i χ) := fun i =>
    (contDiff_dd (n := ⊤) (m := ⊤) (by simp) hχ i).differentiable (by simp)
  have dde : ∀ i y, dd i (ew z) y = -z i * ew z y := fun i y => fderiv_ew z y i
  have e1 : ∀ i, (dd i fun y => χ y * ew z y) = fun y => dd i χ y * ew z y + χ y * (-z i * ew z y) :=
    fun i => funext fun y => by rw [dd_mul (dχ y) (de y), dde]
  have e2 : ∀ i, dd i (dd i fun y => χ y * ew z y) x =
      dd i (dd i χ) x * ew z x - 2 * (z i * (dd i χ x * ew z x)) + z i ^ 2 * (χ x * ew z x) := by
    intro i
    rw [e1 i]
    have h1 : Differentiable ℝ fun y => dd i χ y * ew z y := (ddχ i).mul de
    have h2 : Differentiable ℝ fun y => χ y * (-z i * ew z y) := dχ.mul (de.const_mul _)
    rw [dd_add (h1 x) (h2 x), dd_mul ((ddχ i) x) (de x), dd_mul (dχ x) ((de.const_mul _) x)]
    have h3 : dd i (fun y => -z i * ew z y) x = -z i * dd i (ew z) x := by
      simp only [dd]
      rw [fderiv_const_mul (de x)]; rfl
    rw [h3, dde]
    ring
  simp only [e2, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]

/-! ### Integrability -/

theorem integrable_mul {V : Set R3} {u : R3 → ℂ} (hu : IntegrableOn u V) {f : R3 → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ V) :
    Integrable fun x => f x * u x := by
  obtain ⟨c, hc⟩ := hfc.exists_bound_of_continuous hf
  have h1 : IntegrableOn (fun x => f x * u x) V :=
    hu.bdd_mul hf.aestronglyMeasurable.restrict (Eventually.of_forall hc)
  refine (integrableOn_iff_integrable_of_support_subset fun x hx => ?_).1 h1
  by_contra h
  exact hx (by simp [image_eq_zero_of_notMem_tsupport fun h' => h (hfs h')])

/-- The transform of `f u` is at most `sup |f| ∫_V |u|`. -/
theorem norm_hat_le {V : Set R3} {u : R3 → ℂ} (hu : IntegrableOn u V) {f : R3 → ℂ}
    (hf : Continuous f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ V) {c : ℝ}
    (hc : ∀ x, ‖f x‖ ≤ c) (κ : R3) :
    ‖hat (fun x => f x * u x) κ‖ ≤ c * ∫ x in V, ‖u x‖ := by
  have hV0 : ∀ x, x ∉ V → ‖f x * u x‖ = 0 := fun x hx => by
    simp [image_eq_zero_of_notMem_tsupport fun h' => hx (hfs h')]
  calc ‖hat (fun x => f x * u x) κ‖ ≤ ∫ x, ‖f x * u x‖ := by
        refine (norm_integral_le_integral_norm _).trans_eq ?_
        simp only [norm_mul, norm_ew_real, mul_one]
    _ = ∫ x in V, ‖f x * u x‖ := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hV0]
    _ ≤ ∫ x in V, c * ‖u x‖ := by
        refine integral_mono (integrable_mul hu hf hfc hfs).norm.integrableOn
          (hu.norm.const_mul c) fun x => ?_
        simp only [norm_mul]
        gcongr
        exact hc x
    _ = c * ∫ x in V, ‖u x‖ := integral_const_mul _ _

/-! ### One frequency -/

/-- **The identity at one frequency.** -/
theorem hat_step {V : Set R3} {u : R3 → ℂ} (hu : IntegrableOn u V) (hh : IsWeakHarmonicOn V u)
    {χ : R3 → ℂ} (hχ : IsCutoff V χ) (κ : R3) :
    (∑ i, cvec 0 (-κ) i ^ 2) * hat (fun x => χ x * u x) κ =
      2 * ∑ i, cvec 0 (-κ) i * hat (fun x => dd i χ x * u x) κ -
        hat (fun x => (∑ i, dd i (dd i χ) x) * u x) κ := by
  set z := cvec 0 (-κ)
  have he : ContDiff ℝ ∞ (ew z) := contDiff_ew z
  have hφ : IsCutoff V fun y => χ y * ew z y :=
    ⟨hχ.smooth.mul he, hχ.compact.mul_right, (tsupport_mul_subset_left).trans hχ.sub⟩
  have h0 := hh _ hφ.smooth hφ.compact hφ.sub
  have i1 : Integrable fun x => ((∑ i, dd i (dd i χ) x) * ew z x) * u x :=
    integrable_mul hu (hχ.lap.smooth.continuous.mul he.continuous) hχ.lap.compact.mul_right
      ((tsupport_mul_subset_left).trans hχ.lap.sub)
  have i2 : ∀ i, Integrable fun x => (z i * (dd i χ x * ew z x)) * u x := fun i =>
    integrable_mul hu (continuous_const.mul ((hχ.dd' i).smooth.continuous.mul he.continuous))
      ((hχ.dd' i).compact.mul_right.mul_left)
      ((tsupport_mul_subset_right).trans ((tsupport_mul_subset_left).trans (hχ.dd' i).sub))
  have i3 : Integrable fun x => ((∑ i, z i ^ 2) * (χ x * ew z x)) * u x :=
    integrable_mul hu (continuous_const.mul (hχ.smooth.continuous.mul he.continuous))
      hχ.compact.mul_right.mul_left
      ((tsupport_mul_subset_right).trans ((tsupport_mul_subset_left).trans hχ.sub))
  have h1 : ∫ x, u x * ∑ i, dd i (dd i fun y => χ y * ew z y) x =
      (∫ x, ((∑ i, dd i (dd i χ) x) * ew z x) * u x) -
        2 * ∑ i, (∫ x, (z i * (dd i χ x * ew z x)) * u x) +
        ∫ x, ((∑ i, z i ^ 2) * (χ x * ew z x)) * u x := by
    have hfun : (fun x => u x * ∑ i, dd i (dd i fun y => χ y * ew z y) x) = fun x =>
        ((∑ i, dd i (dd i χ) x) * ew z x) * u x - 2 * ∑ i, (z i * (dd i χ x * ew z x)) * u x +
          ((∑ i, z i ^ 2) * (χ x * ew z x)) * u x := funext fun x => by
      rw [lap_mul_ew hχ.smooth z x]
      simp only [← Finset.sum_mul]
      ring
    have iS := integrable_finsetSum Finset.univ fun i _ => i2 i
    have iB : Integrable fun x => 2 * ∑ i, (z i * (dd i χ x * ew z x)) * u x := iS.const_mul 2
    have iA : Integrable fun x => ((∑ i, dd i (dd i χ) x) * ew z x) * u x -
        2 * ∑ i, (z i * (dd i χ x * ew z x)) * u x := i1.sub iB
    have hs : ∫ x, ∑ i, z i * (dd i χ x * ew z x) * u x =
        ∑ i, ∫ x, z i * (dd i χ x * ew z x) * u x := integral_finsetSum _ fun i _ => i2 i
    rw [hfun, integral_add iA i3, integral_sub i1 iB,
      integral_const_mul, hs]
  rw [h1] at h0
  have e1 : ∫ x, ((∑ i, dd i (dd i χ) x) * ew z x) * u x =
      hat (fun x => (∑ i, dd i (dd i χ) x) * u x) κ :=
    integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e2 : ∀ i, ∫ x, (z i * (dd i χ x * ew z x)) * u x =
      z i * hat (fun x => dd i χ x * u x) κ := fun i => by
    rw [hat, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  have e3 : ∫ x, ((∑ i, z i ^ 2) * (χ x * ew z x)) * u x =
      (∑ i, z i ^ 2) * hat (fun x => χ x * u x) κ := by
    rw [hat, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [e1, e3] at h0
  simp only [e2] at h0
  linear_combination h0

/-! ### Every order -/

/-- **Decay of cut-offs of a weakly harmonic function.** For every order `m` and every cut-off `χ`
in `V` there is `C`, not depending on `u`, with `(1 + |κ|)ᵐ |(χ u)^(κ)| ≤ C ∫_V |u|`. -/
theorem decay (V : Set R3) (m : ℕ) : ∀ χ : R3 → ℂ, IsCutoff V χ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ u : R3 → ℂ, IntegrableOn u V → IsWeakHarmonicOn V u → ∀ κ : R3,
      (1 + ‖κ‖) ^ m * ‖hat (fun x => χ x * u x) κ‖ ≤ C * ∫ x in V, ‖u x‖ := by
  induction m with
  | zero =>
    intro χ hχ
    obtain ⟨c, hc⟩ := hχ.compact.exists_bound_of_continuous hχ.smooth.continuous
    refine ⟨max c 0, le_max_right _ _, fun u hu _ κ => ?_⟩
    rw [pow_zero, one_mul]
    exact norm_hat_le hu hχ.smooth.continuous hχ.compact hχ.sub
      (fun x => (hc x).trans (le_max_left _ _)) κ
  | succ m ih =>
    intro χ hχ
    obtain ⟨C, hC0, hC⟩ := ih χ hχ
    choose B hB0 hB using fun i => ih _ ((hχ.dd' i).const_mul 2)
    obtain ⟨G, hG0, hG⟩ := ih _ hχ.lap
    refine ⟨2 * (C + ∑ i, B i + G), mul_nonneg zero_le_two
      (add_nonneg (add_nonneg hC0 (Finset.sum_nonneg fun i _ => hB0 i)) hG0), fun u hu hh κ => ?_⟩
    set I := ∫ x in V, ‖u x‖
    set z := cvec 0 (-κ)
    have key := hat_step hu hh hχ κ
    have hz2 : ‖∑ j, z j ^ 2‖ = ‖κ‖ ^ 2 := by rw [sum_sq_cvec]; simp
    have hz1 : ∀ j, ‖z j‖ ≤ ‖κ‖ := fun j => by
      have h := Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ j)
      refine le_of_sq_le_sq (h.trans_eq ?_) (norm_nonneg _)
      rw [sum_norm_sq_cvec]; simp
    have k0 := norm_nonneg κ
    set a := ‖hat (fun x => χ x * u x) κ‖
    set b := ∑ i, ‖hat (fun x => (2 * dd i χ x) * u x) κ‖
    set c := ‖hat (fun x => (∑ i, dd i (dd i χ) x) * u x) κ‖
    have e2 : ∀ i, hat (fun x => (2 * dd i χ x) * u x) κ =
        2 * hat (fun x => dd i χ x * u x) κ := fun i => by
      rw [hat, hat, ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun x => by ring)
    have h2 : ‖κ‖ ^ 2 * a ≤ ‖κ‖ * b + c := by
      rw [← hz2, ← norm_mul, key]
      refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
      rw [Finset.mul_sum, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [e2 j, show 2 * (z j * hat (fun x => dd j χ x * u x) κ) =
        z j * (2 * hat (fun x => dd j χ x * u x) κ) by ring, norm_mul]
      gcongr
      exact hz1 j
    have ha : 0 ≤ a := norm_nonneg _
    have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hc : 0 ≤ c := norm_nonneg _
    have h3 : (1 + ‖κ‖) * a ≤ 2 * (a + b + c) := by
      refine le_of_mul_le_mul_left ?_ (by linarith : 0 < 1 + ‖κ‖)
      nlinarith [mul_nonneg k0 ha, mul_nonneg k0 hb, mul_nonneg k0 hc, sq_nonneg (1 - ‖κ‖)]
    have h4 : (1 + ‖κ‖) ^ m * b ≤ (∑ i, B i) * I := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hB i u hu hh κ
    have hp : 0 ≤ (1 + ‖κ‖) ^ m := by positivity
    calc (1 + ‖κ‖) ^ (m + 1) * a = (1 + ‖κ‖) ^ m * ((1 + ‖κ‖) * a) := by ring
      _ ≤ (1 + ‖κ‖) ^ m * (2 * (a + b + c)) := by gcongr
      _ = 2 * ((1 + ‖κ‖) ^ m * a + (1 + ‖κ‖) ^ m * b + (1 + ‖κ‖) ^ m * c) := by ring
      _ ≤ 2 * (C * I + (∑ i, B i) * I + G * I) :=
          mul_le_mul_of_nonneg_left (add_le_add (add_le_add (hC u hu hh κ) h4) (hG u hu hh κ))
            zero_le_two
      _ = _ := by ring

/-! ### A continuous representative -/

/-- **A continuous representative of `χ u`**, zero off any ball containing the support of `χ`,
whose transform is integrable with the weight `(1 + |κ|)^{2m+4}`, bounded by `K ∫_V |u|`. -/
theorem exists_rep (V : Set R3) {χ : R3 → ℂ} (hχ : IsCutoff V χ) (m : ℕ) : ∃ K : ℝ, 0 ≤ K ∧
    ∀ u : R3 → ℂ, IntegrableOn u V → IsWeakHarmonicOn V u → ∀ R : ℝ,
      tsupport χ ⊆ Metric.closedBall (0 : R3) R → ∃ r : R3 → ℂ, Continuous r ∧
        r =ᵐ[volume] (fun x => χ x * u x) ∧ (∀ x, x ∉ Metric.closedBall (0 : R3) R → r x = 0) ∧
        (∀ κ, hat r κ = hat (fun x => χ x * u x) κ) ∧
        ∫⁻ κ, bigWt m κ * ‖hat r κ‖ₑ ≤ ENNReal.ofReal (K * ∫ x in V, ‖u x‖) := by
  obtain ⟨C, hC0, hC⟩ := decay V (2 * m + 8) χ hχ
  have hJ : Integrable (fun κ : R3 => (1 + ‖κ‖) ^ (-(4 : ℝ))) :=
    integrable_one_add_norm (by simp; norm_num)
  set J := ∫ κ : R3, (1 + ‖κ‖) ^ (-(4 : ℝ))
  have hJ0 : 0 ≤ J := integral_nonneg fun κ => by positivity
  refine ⟨C * J, by positivity, fun u hu hh R hR => ?_⟩
  set I := ∫ x in V, ‖u x‖
  have hI0 : 0 ≤ I := setIntegral_nonneg_of_ae (Eventually.of_forall fun x => norm_nonneg _)
  set w : R3 → ℂ := fun x => χ x * u x
  have hw : Integrable w := integrable_mul hu hχ.smooth.continuous hχ.compact hχ.sub
  -- pointwise decay
  have hpt : ∀ κ : R3, (1 + ‖κ‖) ^ (2 * m + 4) * ‖hat w κ‖ ≤
      C * I * (1 + ‖κ‖) ^ (-(4 : ℝ)) := fun κ => by
    have hκ : 0 < 1 + ‖κ‖ := by positivity
    have h2 := hC u hu hh κ
    have h3 : (1 + ‖κ‖) ^ (-(4 : ℝ)) = ((1 + ‖κ‖) ^ 4)⁻¹ := by
      rw [Real.rpow_neg hκ.le]; norm_cast
    rw [h3, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h2
    ring
  have hpt0 : ∀ κ : R3, ‖hat w κ‖ ≤ C * I * (1 + ‖κ‖) ^ (-(4 : ℝ)) := fun κ =>
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg κ]))).trans
      (hpt κ)
  have hwc : Continuous (hat w) := continuous_hat hw
  have hwi : Integrable (hat w) :=
    ((hJ.const_mul (C * I))).mono' hwc.aestronglyMeasurable
      (Eventually.of_forall fun κ => hpt0 κ)
  -- the representative
  set f : R3 → ℂ := fun ξ => hat w ((2 * Real.pi) • ξ)
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hfc : Continuous f := by fun_prop
  have hf1 : Integrable f := hwi.comp_smul hp
  have hfi : ∀ k : ℕ, (k : ℕ∞) ≤ ((0 : ℕ) : ℕ∞) → Integrable fun ξ => ‖ξ‖ ^ k * ‖f ξ‖ := by
    intro k hk
    have : k = 0 := by exact_mod_cast le_zero_iff.1 hk
    subst this
    simpa using hf1.norm
  have hsm : ContDiff ℝ ((0 : ℕ) : ℕ∞) (𝓕 f) := Real.contDiff_fourier hfi
  have hrep : 𝓕 f =ᵐ[volume] w := ae_eq_fourier_hat hw hf1 hsm.continuous
  have hhat : ∀ κ, hat (𝓕 f) κ = hat w κ := fun κ =>
    integral_congr_ae (by filter_upwards [hrep] with x hx; rw [hx])
  refine ⟨𝓕 f, hsm.continuous, hrep, fun x hx => ?_, hhat, ?_⟩
  · have ho : IsOpen (Metric.closedBall (0 : R3) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
    refine Measure.eqOn_open_of_ae_eq (μ := volume) (f := 𝓕 f) (g := fun _ => 0) ?_ ho
      hsm.continuous.continuousOn continuousOn_const hx
    filter_upwards [ae_restrict_of_ae hrep, ae_restrict_mem ho.measurableSet] with y h1 h2
    rw [h1]
    simp [w, image_eq_zero_of_notMem_tsupport fun h => h2 (hR h)]
  · have hle : ∀ κ : R3, bigWt m κ * ‖hat (𝓕 f) κ‖ₑ ≤
        ENNReal.ofReal (C * I * (1 + ‖κ‖) ^ (-(4 : ℝ))) := fun κ => by
      rw [hhat, bigWt, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (hpt κ)
    refine (lintegral_mono hle).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hJ.const_mul _)
      (Eventually.of_forall fun κ => by positivity), integral_const_mul]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

end MathlibExt.Analysis.Scattering.HarmonicCutoffDecay3D
