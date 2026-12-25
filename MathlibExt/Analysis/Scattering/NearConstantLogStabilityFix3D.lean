/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantStability3D

/-!
# Logarithmic stability near the identity with a gauge that fixes the measured cube

Theorem B of the two-sided/boundary-gauge follow-up to `log_stability` (rung T2-L3).

* `GaugeWithErrorFix`: the gauge input of `NearConstantStability3D.GaugeWithError`, but with a
  change of coordinates that is the identity wherever some `|x_j| ≥ L/2` (so it fixes every
  point of `∂Q_L`, the cube where the data are measured), and with the Fourier divergence error
  `K ε^{1/90} |κ|` instead of `K ε |κ|`.
* `log_stability_fix`: from `GaugeWithErrorFix`, the same conclusion as `log_stability` with
  the boundary-fixing gauge, at the rate `C ε^{1/90} + C δ² / log(1/ε)⁵`.

The exponent is `1/90`, not the `1/18` of the paper proof: the Lean gauge
(`NearConstantGaugeFix3D`) bounds the divergence crudely, which avoids two lemmas (high-order
vanishing of `P` on `∂Q_L`, and the classical corrector equation). The log term, which dominates,
is unchanged up to the constant.

The identity region is written `∃ j, L / 2 ≤ |x j|` and not `x ∉ boxSetND b3 L`, because
`boxSetND` is half-open (`(-L/2, L/2]`) and the latter would leave out the faces `x_j = L/2`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex

namespace MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D
open scoped ENNReal ContDiff RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantStability3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
open MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
open MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Named input (rung T2-L4, paper `PAPER_PROOF_T2.md` §2-§4).** As `GaugeWithError`, but the
change of coordinates `D` is the identity wherever some `|x_j| ≥ L/2` (it fixes `∂Q_L`
pointwise), and the divergence error is `K ε^{1/90} |κ|`. -/
def GaugeWithErrorFix (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
      (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
      δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
      GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
      ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) ∧
        ∃ H : R3 → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ y, D.push (fun x => 1 + P x) y = 1 + H y) ∧
          MSmall 5 (K * δ) H ∧ (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0) ∧
          (∀ y, (H y).IsSymm) ∧
          (∀ (κ : R3) (k : Fin 3),
            ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ K * ε ^ ((1 : ℝ) / 90) * ‖κ‖) ∧
          ∀ u v : H1Box3 (L + 1),
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
              h1AnisoBilin (L + 1) (fun x => 1 + H x) u e = 0) →
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
            |h1AnisoBilin (L + 1) H u v| ≤ K * ε * ‖u‖ * ‖v‖

/-- The exponent `ε' = ε^{1/90}` used by `log_stability_fix`. -/
theorem rpow90_facts {ε : ℝ} (hε : 0 ≤ ε) :
    0 ≤ ε ^ ((1 : ℝ) / 90) ∧ (ε = 0 → ε ^ ((1 : ℝ) / 90) = 0) ∧
      (ε ≤ 1 → ε ≤ ε ^ ((1 : ℝ) / 90)) ∧
      (0 < ε → ε < 1 → 0 < ε ^ ((1 : ℝ) / 90) ∧ ε ^ ((1 : ℝ) / 90) < 1 ∧
        Real.log (ε ^ ((1 : ℝ) / 90))⁻¹ = Real.log ε⁻¹ / 90) := by
  refine ⟨Real.rpow_nonneg hε _, fun h0 => by rw [h0, Real.zero_rpow (by norm_num)],
    fun h1 => ?_, fun h0 h1 => ⟨Real.rpow_pos_of_pos h0 _,
      Real.rpow_lt_one hε h1 (by norm_num), ?_⟩⟩
  · rcases hε.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num)]
    · calc ε = ε ^ (1 : ℝ) := (Real.rpow_one ε).symm
        _ ≤ ε ^ ((1 : ℝ) / 90) :=
          Real.rpow_le_rpow_of_exponent_ge h0 h1 (by norm_num)
  · rw [Real.log_inv, Real.log_inv, Real.log_rpow h0]
    ring

set_option maxHeartbeats 1000000 in
/-- **Logarithmic stability near the identity, with a gauge fixing the measured boundary
(Theorem B, from the named input `GaugeWithErrorFix`).** For every `C¹⁸`-small perturbation
`P` supported in `Q_L` whose weak DtN data on `Q_L` are `ε`-close to those of `1`, there is a
change of coordinates `D`, the identity wherever some `|x_j| ≥ L/2` (so it fixes `∂Q_L`
pointwise), with `ε = 0 ⇒ D_*(1 + P) = 1` and, for `ε < 1`,
`∫ |D_*(1 + P) - 1|² ≤ C ε^{1/90} + C δ² / log(1/ε)⁵`. -/
theorem log_stability_fix {L : ℝ} (hL : 0 < L) (hgw : GaugeWithErrorFix L hL) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
        (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
        δ ≤ δ₁ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) ∧
          (ε = 0 → ∀ y, D.push (fun x => 1 + P x) y = 1) ∧
          (ε < 1 → ∫ y, frobSq (D.push (fun x => 1 + P x) y - 1) ≤
            C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
  obtain ⟨δ₀, hδ₀, K, hK, hgw⟩ := hgw
  have hL1 : 0 < L + 1 := by linarith
  have hLR : 3 * ((L + 1) / 2) ^ 2 < (L + 1) ^ 2 := by nlinarith
  obtain ⟨η, hη, C, hC, hcore⟩ := stability_core hL1 (by linarith : (0 : ℝ) ≤ 4 * K)
  obtain ⟨B', hB', hwn⟩ := NearConstantLocalUniqueness3D.weighted_norm_le (L + 1)
  refine ⟨min δ₀ (min (1 / (6 * K)) (η / (K * (B' + 1)))), by positivity,
    C * (1 + B' * K ^ 2) * 90 ^ 5, by positivity,
    fun δ ε P hPc h1c hE hE1 hδ hP hPs hε hgap => ?_⟩
  have hδ0 := hP.nonneg
  have hδa : δ ≤ δ₀ := hδ.trans (min_le_left _ _)
  have hδb : δ ≤ 1 / (6 * K) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ η / (K * (B' + 1)) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, hD, H, hpush, hH5, hHs, hsym, hdiv, htr⟩ :=
    hgw δ ε P hPc h1c hE hE1 hδa hP hPs hε hgap
  refine ⟨D, hD, ?_⟩
  obtain ⟨he0, heq0, hle, hlt⟩ := rpow90_facts hε
  set ε' := ε ^ ((1 : ℝ) / 90) with hε'_def
  have hKδ : K * δ ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left hδb hK.le
    rwa [show K * (1 / (6 * K)) = 1 / 6 by field_simp] at this
  have hKδη : K * δ ≤ η / (B' + 1) := by
    have := mul_le_mul_of_nonneg_left hδc hK.le
    rwa [show K * (η / (K * (B' + 1))) = η / (B' + 1) by field_simp] at this
  have hHe : ∀ i j, Continuous fun x => H x i j := fun i j => (hH5 i j).1.continuous
  have hHc : Continuous H := continuous_pi fun i => continuous_pi fun j => hHe i j
  have hball : boxSetND b3 (L + 1 / 2) ⊆ Metric.closedBall (0 : R3) (L + 1) :=
    (boxSetND_mono (by linarith)).trans (box_subset_closedBall hL1 hLR)
  have hHs' : ∀ x, x ∉ Metric.closedBall (0 : R3) (L + 1) → H x = 0 := fun x hx =>
    hHs x fun h => hx (hball h)
  have hHs1 : ∀ x, x ∉ boxSetND b3 (L + 1) → H x = 0 := fun x hx =>
    hHs x fun h => hx (boxSetND_mono (by linarith) h)
  have hEl : IsAnisoElliptic (1 / 2) 2 fun x => 1 + H x :=
    elliptic_one_add hsym (fun x i j => (hH5 i j).abs_le x) (by linarith)
  obtain ⟨hint, hN⟩ := hwn (K * δ) H hH5 hHs'
  set N := ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 with hN_def
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    integral_nonneg fun κ => by positivity
  have hNη : N ≤ η ^ 2 := by
    have h1 : (K * δ) ^ 2 ≤ (η / (B' + 1)) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hK.le hδ0) hKδη 2
    have h2 : B' * (η / (B' + 1)) ^ 2 ≤ η ^ 2 := by
      rw [div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity)]
      have : B' ≤ (B' + 1) ^ 2 := by nlinarith
      nlinarith [sq_nonneg η]
    nlinarith
  have hdiv' : ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i j‖ ≤ 4 * K * ε' * ‖κ‖ :=
    fun κ j => (hdiv κ j).trans (by
      have : 0 ≤ K * ε' * ‖κ‖ := by positivity
      nlinarith)
  -- the core estimate, run with `ε' = ε^{1/90}`, whenever `ε ≤ 1`
  have hcore' : ε ≤ 1 → (ε' = 0 → H = 0) ∧ (0 < ε' → ε' < 1 →
      ∫ x, frobSq (H x) ≤ C * ε' + C * N / Real.log ε'⁻¹ ^ 5) := by
    intro hε1
    have htrε : ∀ u v : H1Box3 (L + 1),
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
          h1AnisoBilin (L + 1) (fun x => 1 + H x) u e = 0) →
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
        |h1AnisoBilin (L + 1) H u v| ≤ K * ε' * ‖u‖ * ‖v‖ := fun u v hu hv =>
      (htr u v hu hv).trans (by
        have := hle hε1
        have : K * ε ≤ K * ε' := mul_le_mul_of_nonneg_left this hK.le
        have hu0 := norm_nonneg u; have hv0 := norm_nonneg v
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this hu0) hv0)
    have htr' := transferLe_of_bilin (pos_succ hL) hL1 hLR hHe hHs1
      (by norm_num : (0 : ℝ) < 1 / 2) hEl (mul_nonneg hK.le he0) htrε
    rw [show 4 * (K * ε') = 4 * K * ε' by ring] at htr'
    exact hcore H ε' hHc hHs' hsym he0 hdiv' htr' hint hNη
  have hfrob : ∀ y, frobSq (D.push (fun x => 1 + P x) y - 1) = frobSq (H y) := fun y => by
    rw [hpush y, add_sub_cancel_left]
  refine ⟨fun hε0 y => by
      rw [hpush y, ((hcore' (by rw [hε0]; norm_num)).1 (heq0 hε0))]; simp,
    fun hε1 => ?_⟩
  simp only [hfrob]
  obtain ⟨h0, hpos⟩ := hcore' hε1.le
  rcases hε.eq_or_lt with hε0 | hε0
  · subst hε0
    rw [h0 (heq0 rfl)]
    simp [frobSq, hε'_def]
  obtain ⟨he'0, he'1, hlog⟩ := hlt hε0 hε1
  have ht : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hε0, hε1⟩)
  refine (hpos he'0 he'1).trans ?_
  rw [hlog]
  have hNδ : N ≤ B' * K ^ 2 * δ ^ 2 := by nlinarith
  have ht5 : 0 < Real.log ε⁻¹ ^ 5 := by positivity
  have hBK : 0 ≤ B' * K ^ 2 := by positivity
  have e1 : C * ε' ≤ C * (1 + B' * K ^ 2) * 90 ^ 5 * ε' := by
    have : C ≤ C * (1 + B' * K ^ 2) * 90 ^ 5 := by
      have : (1 : ℝ) ≤ (1 + B' * K ^ 2) * 90 ^ 5 := by nlinarith
      nlinarith
    exact mul_le_mul_of_nonneg_right this he0
  have e2 : C * N / (Real.log ε⁻¹ / 90) ^ 5 ≤
      C * (1 + B' * K ^ 2) * 90 ^ 5 * δ ^ 2 / Real.log ε⁻¹ ^ 5 := by
    rw [div_pow, div_div_eq_mul_div]
    apply div_le_div_of_nonneg_right _ ht5.le
    have : C * N ≤ C * (1 + B' * K ^ 2) * δ ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hNδ hC.le, mul_nonneg hC.le (sq_nonneg δ)]
    nlinarith [this]
  linarith

end MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D
