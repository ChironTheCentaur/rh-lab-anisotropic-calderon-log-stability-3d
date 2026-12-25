/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
public import MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-!
# Logarithmic stability near the identity, modulo gauge

Rung A4 (capstone) toward log stability for the anisotropic Calderón problem near the identity.

* `GaugeWithError`: the **named input** delivered by the gauge rung (A2): after a change of
  coordinates `D` that is the identity off `Q_{L+1/2}`, the perturbation `H = D_*(1 + P) - 1` is
  small in `C⁵`, vanishes off `Q_{L+1/2}`, is symmetric, has divergence `O(ε)` in Fourier form,
  and pairs weak solutions on `Q_{L+1}` with an error `O(ε)`, where `ε` bounds the DtN gap on `Q_L`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex

namespace MathlibExt.Analysis.Scattering.NearConstantStability3D
open scoped ENNReal ContDiff RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
open MathlibExt.Analysis.Scattering.NearConstantCGOPairing3D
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
open MathlibExt.Analysis.Scattering.NearConstantCGOBox3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Named input (rung A2, paper §1c, §2, §3).** For `P` small in `C¹⁸`, zero off `Q_L`, whose
weak DtN data are `ε`-close to those of `1` on `Q_L`, there is a coordinate change `D`, the
identity off `Q_{L+1/2}`, such that `H = D_*(1 + P) - 1` is `C⁵`-small, zero off `Q_{L+1/2}`,
symmetric, has `|κ · Ĥ(κ)| ≤ K ε |κ|`, and pairs weak `(1 + H)`-solutions `u` with weak harmonic `v` on
`Q_{L+1}` with an error: `|∫ H ∇u · ∇v| ≤ K ε ‖u‖ ‖v‖` (full `H¹(Q_{L+1})` norms). -/
def GaugeWithError (L : ℝ) (hL : 0 < L) : Prop :=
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
            |h1AnisoBilin (L + 1) H u v| ≤ K * ε * ‖u‖ * ‖v‖

/-! ### Three frequency zones -/

section Split3

variable {F : R3 → ℂ} (hF2 : Integrable fun κ => ‖F κ‖ ^ 2)
  (hF5 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2)

include hF2 hF5 in
/-- Very low frequencies (`|κ| < r₀`) from one bound, the middle range (`r₀ ≤ |κ| ≤ ρ`) from
another, high frequencies from the weighted norm. -/
theorem integral_norm_sq_split3 {r₀ ρ B₁ B₂ : ℝ} (hr₀ : 0 < r₀) (hρ : 0 < ρ)
    (h1 : ∀ κ : R3, ‖κ‖ < r₀ → ‖F κ‖ ≤ B₁)
    (h2 : ∀ κ : R3, κ ≠ 0 → r₀ ≤ ‖κ‖ → ‖κ‖ ≤ ρ → ‖F κ‖ ≤ B₂) :
    ∫ κ, ‖F κ‖ ^ 2 ≤ B₁ ^ 2 * (r₀ ^ 3 * volume.real (Metric.closedBall (0 : R3) 1)) +
      B₂ ^ 2 * (ρ ^ 3 * volume.real (Metric.closedBall (0 : R3) 1)) +
        (∫ κ, ‖κ‖ ^ 5 * ‖F κ‖ ^ 2) / ρ ^ 5 := by
  have hind : ∀ r : ℝ, ∀ c : ℝ, Integrable ((Metric.closedBall (0 : R3) r).indicator fun _ => c) :=
    fun r c => (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const measure_closedBall_lt_top.ne)
  have h := integral_mono_ae hF2 (((hind r₀ (B₁ ^ 2)).add (hind ρ (B₂ ^ 2))).add
    (hF5.div_const (ρ ^ 5))) (by
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : R3))] with κ hκ
    simp only [Pi.add_apply]
    have h0 : 0 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by positivity
    have i1 : 0 ≤ (Metric.closedBall (0 : R3) r₀).indicator (fun _ => B₁ ^ 2) κ :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    have i2 : 0 ≤ (Metric.closedBall (0 : R3) ρ).indicator (fun _ => B₂ ^ 2) κ :=
      indicator_nonneg (fun _ _ => sq_nonneg _) _
    by_cases hk1 : ‖κ‖ < r₀
    · rw [indicator_of_mem (by simpa using hk1.le)]
      have := pow_le_pow_left₀ (norm_nonneg _) (h1 κ hk1) 2
      linarith
    · by_cases hk : ‖κ‖ ≤ ρ
      · rw [indicator_of_mem (s := Metric.closedBall (0 : R3) ρ) (by simpa using hk)]
        have := pow_le_pow_left₀ (norm_nonneg _) (h2 κ hκ (not_lt.1 hk1) hk) 2
        linarith
      · have : ‖F κ‖ ^ 2 ≤ ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := by
          rw [le_div_iff₀ (by positivity), mul_comm]
          gcongr
          exact (not_le.1 hk).le
        linarith)
  refine h.trans_eq ?_
  have j1 : Integrable fun κ => (Metric.closedBall (0 : R3) r₀).indicator (fun _ => B₁ ^ 2) κ +
      (Metric.closedBall (0 : R3) ρ).indicator (fun _ => B₂ ^ 2) κ := (hind r₀ _).add (hind ρ _)
  have j2 : Integrable fun κ => ‖κ‖ ^ 5 * ‖F κ‖ ^ 2 / ρ ^ 5 := hF5.div_const _
  simp only [Pi.add_apply]
  rw [integral_add j1 j2, integral_add (hind r₀ _) (hind ρ _), integral_div,
    integral_indicator measurableSet_closedBall, integral_indicator measurableSet_closedBall,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.addHaar_real_closedBall' volume _ hr₀.le, Measure.addHaar_real_closedBall' volume _ hρ.le]
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  ring

end Split3

/-! ### Pointwise bounds on `Ĥ` -/

theorem toReal_eLpNorm_sq {f : R3 → ℂ} (hf : MemLp f 2) :
    (eLpNorm f 2 volume).toReal ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num),
    ENNReal.toReal_ofReal (by positivity)]
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  simp only [h2]
  have hnn : 0 ≤ ∫ x, ‖f x‖ ^ (2 : ℝ) := integral_nonneg fun _ => by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
  norm_num

/-- Very low frequencies: `|Ĥ_ij(κ)|² ≤ |B_R| ∫ H_ij²`. -/
theorem norm_sq_hatH_le {R : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (κ : R3) (i j : Fin 3) :
    ‖hatH H κ i j‖ ^ 2 ≤ volume.real (Metric.closedBall (0 : R3) R) * ∫ x, (H x i j) ^ 2 := by
  set f : R3 → ℂ := fun x => (H x i j : ℂ)
  have hfc : Continuous f := continuous_ofReal.comp (hHc i j)
  have hfs : HasCompactSupport f :=
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [f, hHs x hx]
  have hf2 : MemLp f 2 := hfc.memLp_of_hasCompactSupport hfs
  set Bl := Metric.closedBall (0 : R3) R
  have : IsFiniteMeasure (volume.restrict Bl) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_closedBall_lt_top⟩
  set g : R3 → ℂ := Bl.indicator fun x => ew (cvec 0 (-κ)) x
  have hg2 : MemLp g 2 :=
    (memLp_indicator_iff_restrict measurableSet_closedBall.nullMeasurableSet).2
      (MemLp.of_bound (contDiff_ew _).continuous.aestronglyMeasurable 1
        (Eventually.of_forall fun x => (norm_ew_imag (-κ) x).le))
  have e1 : hatH H κ i j = ∫ x, f x * g x := by
    simp only [hatH, Matrix.of_apply]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Bl
    · simp [g, indicator_of_mem hx, f]
    · simp [g, indicator_of_notMem hx, f, hHs x hx]
  have e2 : ∫ x, ‖g x‖ ^ 2 = volume.real Bl := by
    rw [← integral_indicator_one measurableSet_closedBall]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Bl
    · simp only [g]; rw [indicator_of_mem hx, indicator_of_mem hx]; simp [norm_ew_imag]
    · simp only [g]; rw [indicator_of_notMem hx, indicator_of_notMem hx]; simp
  have e3 : ∫ x, ‖f x‖ ^ 2 = ∫ x, (H x i j) ^ 2 :=
    integral_congr_ae (Eventually.of_forall fun x => by simp [f, sq_abs])
  rw [e1]
  have h := norm_integral_mul_le hf2 hg2
  have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
  rw [mul_pow, toReal_eLpNorm_sq hf2, toReal_eLpNorm_sq hg2, e2, e3] at h'
  linarith

set_option maxHeartbeats 400000 in
/-- The middle frequencies `r₀ ≤ |κ| ≤ ρ`: approximate Fourier identity (`frameValues_of_transfer`)
plus matrix recovery with the divergence error (`entries_le_of_frames_div`). -/
theorem norm_hatH_le_mid {R δ B β Y r₀ ρ : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hHc : ∀ i j, Continuous fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hR : 0 < R) (hsym : ∀ x, (H x).IsSymm) (hB : 0 ≤ B) (hβ : 0 ≤ β)
    (htr : TransferLe (Metric.closedBall 0 R) (Metric.closedBall 0 R) (Metric.closedBall 0 R) H B)
    (hdv : ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i j‖ ≤ β * ‖κ‖)
    (hY : ∫ x, frobSq (H x) = Y) (hr₀ : 0 < r₀) (hρ1 : 1 ≤ ρ)
    (hsm : (1 + ρ * (2 * R + 1) / Real.pi) * δ ≤ 1 / 4) {κ : R3} (hκ : κ ≠ 0)
    (h1 : r₀ ≤ ‖κ‖) (h2 : ‖κ‖ ≤ ρ) (i j : Fin 3) :
    ‖hatH H κ i j‖ ≤ 44 * (1 + (2 * R + 1) / Real.pi) * ρ * Y +
      (22 * volume.real (Metric.closedBall (0 : R3) R) * B * (1 + (r₀ ^ 2)⁻¹) + 500 * β) *
        Real.exp (2 * R * ρ) := by
  have hk : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set k := ‖κ‖ with hk_def
  set ℓ := 2 * R + 1
  have hpi := Real.pi_pos
  have hℓ : 0 < ℓ := by positivity
  have hs2 : 1 ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hk2 : k / √2 ≤ ρ := (div_le_self hk.le hs2).trans h2
  have hK1 : 1 + k / √2 * ℓ / Real.pi ≤ 1 + ρ * ℓ / Real.pi := by gcongr
  have hsmall : (1 + k / √2 * ℓ / Real.pi) * δ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_right hK1 hδ).trans hsm
  have hHm : ∀ i j, Measurable fun x => H x i j := fun i j => (hHc i j).measurable
  have hP := frameValues_of_transfer hHm hHs hHb hδ hR subset_rfl subset_rfl subset_rfl
    measurableSet_closedBall measurableSet_closedBall hB htr hκ hsmall
  have hs := hatH_symm hsym κ
  have key := entries_le_of_frames_div hs hκ hβ (fun j => hdv κ j) hP i j
  rw [hY] at key
  set V := volume.real (Metric.closedBall (0 : R3) R)
  have hV : 0 ≤ V := measureReal_nonneg
  have hY0 : 0 ≤ Y := hY ▸ integral_nonneg fun x => by unfold frobSq; positivity
  have hK2 : 1 + ρ * ℓ / Real.pi ≤ (1 + ℓ / Real.pi) * ρ := by
    have : ρ * ℓ / Real.pi = ℓ / Real.pi * ρ := by ring
    rw [this]; nlinarith [div_pos hℓ hpi]
  have hq : (1 + k ^ 2) / k ^ 2 ≤ 1 + (r₀ ^ 2)⁻¹ := by
    rw [add_div, div_self (by positivity), add_comm, one_div]
    gcongr
  have he : Real.exp (2 * R * k) ≤ Real.exp (2 * R * ρ) := by gcongr
  have he1 : 1 ≤ Real.exp (2 * R * ρ) := Real.one_le_exp (by positivity)
  have hE1 : 4 * (1 + k / √2 * ℓ / Real.pi) * Y ≤ 4 * ((1 + ℓ / Real.pi) * ρ) * Y := by
    gcongr; exact hK1.trans hK2
  have hE2 : 2 * V * B * (1 + k ^ 2) / k ^ 2 * Real.exp (2 * R * k) ≤
      2 * V * B * (1 + (r₀ ^ 2)⁻¹) * Real.exp (2 * R * ρ) := by
    have : 2 * V * B * (1 + k ^ 2) / k ^ 2 = 2 * V * B * ((1 + k ^ 2) / k ^ 2) := by ring
    rw [this]
    gcongr
  have hβe : β ≤ β * Real.exp (2 * R * ρ) := le_mul_of_one_le_right hβ he1
  refine key.trans ?_
  nlinarith [hE1, hE2, hβe]

theorem pow_three_le_exp {t : ℝ} (ht : 0 ≤ t) : t ^ 3 ≤ 216 * Real.exp (t / 2) := by
  have h1 : t / 6 + 1 ≤ Real.exp (t / 6) := Real.add_one_le_exp _
  have h2 : t ≤ 6 * Real.exp (t / 6) := by linarith
  have h3 : Real.exp (t / 2) = Real.exp (t / 6) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h3]
  calc t ^ 3 ≤ (6 * Real.exp (t / 6)) ^ 3 := pow_le_pow_left₀ ht h2 3
    _ = 216 * Real.exp (t / 6) ^ 3 := by ring

/-- `(x + y)² ≤ 2x² + 2y²`. -/
theorem sq_add_le_two (x y : ℝ) : (x + y) ^ 2 ≤ 2 * x ^ 2 + 2 * y ^ 2 := by
  nlinarith [sq_nonneg (x - y)]

/-- The `ε`-term of the middle frequencies at `ρ ≤ log(1/ε)/(8R)`. -/
theorem eps_term_le {R ε ρ : ℝ} (hR : 0 < R) (hε : 0 < ε) (hρ : 0 ≤ ρ)
    (hρε : ρ ≤ Real.log ε⁻¹ / (8 * R)) (ht : 0 ≤ Real.log ε⁻¹) :
    ρ ^ 3 * ε ^ 2 * Real.exp (4 * R * ρ) ≤ 216 / (8 * R) ^ 3 * ε := by
  set t := Real.log ε⁻¹
  have hexp : Real.exp t = ε⁻¹ := Real.exp_log (inv_pos.2 hε)
  have h1 : ρ ^ 3 ≤ (t / (8 * R)) ^ 3 := pow_le_pow_left₀ hρ hρε 3
  have h2 : (t / (8 * R)) ^ 3 ≤ 216 * Real.exp (t / 2) / (8 * R) ^ 3 := by
    rw [div_pow]; gcongr; exact pow_three_le_exp ht
  have h3 : Real.exp (4 * R * ρ) ≤ Real.exp (t / 2) := by
    gcongr
    calc 4 * R * ρ ≤ 4 * R * (t / (8 * R)) := by gcongr
      _ = t / 2 := by field_simp; ring
  have h4 : Real.exp (t / 2) * Real.exp (t / 2) = ε⁻¹ := by rw [← Real.exp_add, ← hexp]; ring_nf
  have hR3 : 0 < (8 * R) ^ 3 := by positivity
  calc ρ ^ 3 * ε ^ 2 * Real.exp (4 * R * ρ)
      ≤ (216 * Real.exp (t / 2) / (8 * R) ^ 3) * ε ^ 2 * Real.exp (t / 2) := by
        gcongr; exact h1.trans h2
    _ = 216 / (8 * R) ^ 3 * ε ^ 2 * (Real.exp (t / 2) * Real.exp (t / 2)) := by ring
    _ = 216 / (8 * R) ^ 3 * ε := by rw [h4]; field_simp

/-! ### The stability estimate in divergence-free coordinates -/

set_option maxHeartbeats 4000000 in
/-- **Stability core** (paper §5-§6). For a continuous symmetric `H` supported in `B̄_R`, with
divergence `|κ · Ĥ(κ)| ≤ K ε |κ|`, transfer error `K ε` (`TransferLe`) and weighted norm
`N² = ∑ ∫ (1 + |κ|⁵)|Ĥ|² ≤ η²`: `ε = 0` forces `H = 0`, and for `0 < ε < 1`,
`∫ |H|² ≤ C ε + C N² / log(1/ε)⁵`. -/
theorem stability_core {R K : ℝ} (hR : 0 < R) (hK : 0 ≤ K) : ∃ η : ℝ, 0 < η ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), Continuous H →
      (∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) → (∀ x, (H x).IsSymm) → 0 ≤ ε →
      (∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i j‖ ≤ K * ε * ‖κ‖) →
      TransferLe (Metric.closedBall 0 R) (Metric.closedBall 0 R) (Metric.closedBall 0 R) H
        (K * ε) →
      (∀ i j, Integrable fun κ => (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2) →
      ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2 ≤ η ^ 2 →
      (ε = 0 → H = 0) ∧ (0 < ε → ε < 1 → ∫ x, frobSq (H x) ≤
        C * ε + C * (∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hatH H κ i j‖ ^ 2) /
          Real.log ε⁻¹ ^ 5) := by
  have hpi := Real.pi_pos
  set a := 1 + (2 * R + 1) / Real.pi with ha_def
  have ha0 : 0 ≤ (2 * R + 1) / Real.pi := by positivity
  have ha : 1 ≤ a := by linarith
  set A := 44 * a with hA_def
  set V := volume.real (Metric.closedBall (0 : R3) R) with hV_def
  have hV : 0 ≤ V := measureReal_nonneg
  set v := volume.real (Metric.closedBall (0 : R3) 1) with hv_def
  have hv : 0 ≤ v := measureReal_nonneg
  set T : ℝ := (2 * Real.pi) ^ 3 with hT_def
  have hT : 216 ≤ T := by
    have : (6 : ℝ) ^ 3 ≤ T := by simp only [T]; gcongr; linarith [Real.pi_gt_three]
    norm_num at this; linarith
  have hc0 := c0_nonneg
  set c1 := (T + 1 + c0) / 2 with hc1_def
  have hc1 : 0 < c1 := by positivity
  set r₀ := (1 + v * V)⁻¹ with hr₀_def
  have hvV : 0 ≤ v * V := mul_nonneg hv hV
  have hr₀ : 0 < r₀ := by positivity
  have hr₀1 : r₀ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hr₀V : V * (r₀ ^ 3 * v) ≤ 1 := by
    have h1 : r₀ * (v * V) ≤ 1 := by
      have : r₀ * (1 + v * V) = 1 := inv_mul_cancel₀ (by positivity)
      nlinarith
    have h2 : r₀ ^ 3 ≤ r₀ := by
      have : r₀ ^ 2 ≤ 1 := pow_le_one₀ hr₀.le hr₀1
      nlinarith
    have : V * (r₀ ^ 3 * v) = r₀ ^ 3 * (v * V) := by ring
    rw [this]; nlinarith
  set G := 22 * V * K * (1 + (r₀ ^ 2)⁻¹) + 500 * K with hG_def
  have hG : 0 ≤ G := by positivity
  set D := 1 + 18 * A ^ 2 * v + 12 * a * c1 with hD_def
  have hD : 0 < D := by positivity
  set η := D⁻¹ with hη_def
  have hη : 0 < η := inv_pos.2 hD
  have hηD : η * D = 1 := inv_mul_cancel₀ hD.ne'
  have hAv : 0 ≤ 18 * A ^ 2 * v := by positivity
  have hac : 0 ≤ 12 * a * c1 := by positivity
  have e3 : η + η * (18 * A ^ 2 * v) + η * (12 * a * c1) = 1 := by rw [← hηD]; ring
  have hη1 : η ≤ 1 := by nlinarith [mul_nonneg hη.le hAv, mul_nonneg hη.le hac]
  have hηA' : η * (18 * A ^ 2 * v) ≤ 1 := by nlinarith [mul_nonneg hη.le hac]
  have hηA : 18 * A ^ 2 * v * η ^ 2 ≤ 1 := by
    have : 18 * A ^ 2 * v * η ^ 2 = η * (η * (18 * A ^ 2 * v)) := by ring
    rw [this]; nlinarith [mul_nonneg hη.le hAv]
  have hηc : η * (12 * a * c1) ≤ 1 := by nlinarith [mul_nonneg hη.le hAv]
  set C := 18 * G ^ 2 * v * (216 / (8 * R) ^ 3) + (8 * R) ^ 5 + 1 with hC_def
  have hC1 : 18 * G ^ 2 * v * (216 / (8 * R) ^ 3) ≤ C := by
    have : 0 ≤ (8 * R) ^ 5 := by positivity
    linarith
  have hC2 : (8 * R) ^ 5 ≤ C := by
    have : 0 ≤ 18 * G ^ 2 * v * (216 / (8 * R) ^ 3) := by positivity
    linarith
  have hC : 0 < C := by
    have : 0 ≤ 18 * G ^ 2 * v * (216 / (8 * R) ^ 3) := by positivity
    have : 0 ≤ (8 * R) ^ 5 := by positivity
    linarith
  refine ⟨η, hη, C, hC, fun H ε hH hHs hsym hε hdv htr hint hsmall => ?_⟩
  -- each entry
  set f : Fin 3 → Fin 3 → R3 → ℂ := fun i j x => (H x i j : ℂ) with hf_def
  have hHe : ∀ i j, Continuous fun x => H x i j := fun i j => hH.matrix_elem i j
  have hfc : ∀ i j, Continuous (f i j) := fun i j => continuous_ofReal.comp (hHe i j)
  have hfs : ∀ i j, HasCompactSupport (f i j) := fun i j =>
    HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by simp [f, hHs x hx]
  have hf1 : ∀ i j, Integrable (f i j) := fun i j =>
    (hfc i j).integrable_of_hasCompactSupport (hfs i j)
  have hf2 : ∀ i j, MemLp (f i j) 2 := fun i j => (hfc i j).memLp_of_hasCompactSupport (hfs i j)
  have hhat : ∀ i j κ, hatH H κ i j = hat (f i j) κ := fun i j κ => rfl
  simp only [hhat] at hint hsmall ⊢
  have hFc : ∀ i j, Continuous (hat (f i j)) := fun i j => continuous_hat (hf1 i j)
  have hF2 : ∀ i j, Integrable fun κ => ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((hFc i j).norm.pow 2).aestronglyMeasurable (Eventually.of_forall fun κ => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_left (by positivity) (by linarith [pow_nonneg (norm_nonneg κ) 5]))
  have hF5 : ∀ i j, Integrable fun κ => ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2 := fun i j =>
    (hint i j).mono' ((continuous_norm.pow 5).mul ((hFc i j).norm.pow 2)).aestronglyMeasurable
      (Eventually.of_forall fun κ => by
        rw [Real.norm_of_nonneg (by positivity)]
        gcongr; linarith)
  set P : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖hat (f i j) κ‖ ^ 2 with hP_def
  set Q : Fin 3 → Fin 3 → ℝ := fun i j => ∫ κ, ‖κ‖ ^ 5 * ‖hat (f i j) κ‖ ^ 2 with hQ_def
  have hP0 : ∀ i j, 0 ≤ P i j := fun i j => integral_nonneg fun κ => by positivity
  have hQ0 : ∀ i j, 0 ≤ Q i j := fun i j => integral_nonneg fun κ => by positivity
  set N := ∑ i, ∑ j, ∫ κ, (1 + ‖κ‖ ^ 5) * ‖hat (f i j) κ‖ ^ 2 with hN_def
  have hNPQ : N = ∑ i, ∑ j, (P i j + Q i j) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [P, Q, add_mul, one_mul]
    rw [integral_add (hF2 i j) (hF5 i j)]
  have hPQ : ∑ i, ∑ j, (P i j + Q i j) ≤ η ^ 2 := hNPQ ▸ hsmall
  have hsingle : ∀ (a : Fin 3 → Fin 3 → ℝ), (∀ i j, 0 ≤ a i j) → ∀ i j, a i j ≤ ∑ i, ∑ j, a i j :=
    fun a ha i j => (Finset.single_le_sum (f := fun j => a i j) (fun _ _ => ha _ _)
      (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun i => ∑ j, a i j)
        (fun _ _ => Finset.sum_nonneg fun _ _ => ha _ _) (Finset.mem_univ i))
  set Y := ∫ x, frobSq (H x) with hY_def
  have hfrob : ∀ x, 0 ≤ frobSq (H x) := fun x => by unfold frobSq; positivity
  have h2i : ∀ i j, Integrable fun x => ‖f i j x‖ ^ 2 := fun i j => (hf2 i j).norm.integrable_sq
  have hYe : Y = ∑ i, ∑ j, ∫ x, ‖f i j x‖ ^ 2 := by
    have h3 : ∀ x, frobSq (H x) = ∑ i, ∑ j, ‖f i j x‖ ^ 2 := fun x => by
      simp only [frobSq, f, norm_real, Real.norm_eq_abs, sq_abs]
    simp only [Y, h3]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h2i i j]
    exact Finset.sum_congr rfl fun i _ => integral_finsetSum _ fun j _ => h2i i j
  have hYH : ∀ i j, ∫ x, ‖f i j x‖ ^ 2 = ∫ x, (H x i j) ^ 2 := fun i j =>
    integral_congr_ae (Eventually.of_forall fun x => by simp [f, sq_abs])
  have hPY : ∑ i, ∑ j, P i j = T * Y := by
    rw [hYe]
    simp only [P, integral_norm_sq_hat (hf1 _ _) (hf2 _ _), Finset.mul_sum, T]
  have hY0 : 0 ≤ Y := integral_nonneg hfrob
  have hQs : 0 ≤ ∑ i, ∑ j, Q i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hQ0 i j
  have hPs : 0 ≤ ∑ i, ∑ j, P i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hP0 i j
  have hNsplit : N = T * Y + ∑ i, ∑ j, Q i j := by
    rw [hNPQ, ← hPY]; simp only [Finset.sum_add_distrib]
  have hN0 : 0 ≤ N := by rw [hNsplit]; positivity
  -- `Y = 0` forces `H = 0`
  have hH0 : Y = 0 → H = 0 := by
    intro hY
    have hcont : Continuous fun x => frobSq (H x) := by
      unfold frobSq
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => (hHe i j).pow 2
    have hcs : HasCompactSupport fun x => frobSq (H x) :=
      HasCompactSupport.intro (isCompact_closedBall (0 : R3) R) fun x hx => by
        simp [frobSq, hHs x hx]
    funext x
    by_contra hx
    have hne : frobSq (H x) ≠ 0 := fun h => hx (by
      ext i j
      have h4 := hsingle (fun i j => H x i j ^ 2) (fun _ _ => sq_nonneg _) i j
      have h5 : H x i j ^ 2 ≤ 0 := h4.trans_eq h
      simpa using pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm h5 (sq_nonneg _)))
    exact absurd (hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hcs hfrob hne)
      (by rw [← hY_def, hY]; exact lt_irrefl 0)
  have hlog0 : ∀ ε' : ℝ, 0 < ε' → ε' < 1 → 0 < Real.log ε'⁻¹ := fun ε' h0 h1 =>
    Real.log_pos (one_lt_inv_iff₀.2 ⟨h0, h1⟩)
  rcases hY0.eq_or_lt with hY | hY
  · refine ⟨fun _ => hH0 hY.symm, fun hε0 hε1 => ?_⟩
    rw [← hY]
    have := hlog0 ε hε0 hε1
    positivity
  -- `Y > 0`: the frequency scale of the sup bound
  set ρY := (η ^ 2 / Y) ^ ((1 : ℝ) / 5) with hρY_def
  have hρ5 : ρY ^ 5 = η ^ 2 / Y := by
    simp only [ρY]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hρYpos : 0 < ρY := by positivity
  have hYη : Y ≤ η ^ 2 := by
    have : T * Y ≤ η ^ 2 := by
      calc T * Y = ∑ i, ∑ j, P i j := hPY.symm
        _ ≤ ∑ i, ∑ j, (P i j + Q i j) := Finset.sum_le_sum fun i _ =>
            Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (hQ0 i j)
        _ ≤ η ^ 2 := hPQ
    nlinarith
  have hρY1 : 1 ≤ ρY := Real.one_le_rpow ((one_le_div hY).2 hYη) (by norm_num)
  have hρYY : ρY ^ 5 * Y = η ^ 2 := by rw [hρ5]; field_simp
  have hhigh : (∑ i, ∑ j, Q i j) / ρY ^ 5 ≤ Y := by
    rw [div_le_iff₀ (by positivity), mul_comm, hρYY]
    have : ∑ i, ∑ j, Q i j ≤ ∑ i, ∑ j, (P i j + Q i j) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => le_add_of_nonneg_left (hP0 i j)
    linarith
  -- the sup bound
  set δH := 3 * c1 * η / ρY with hδH_def
  have hent : ∀ i j x, |H x i j| ≤ c1 * η / ρY := fun i j x => by
    set s := ρY ^ 4 / η
    have hs : 0 < s := by positivity
    obtain ⟨hi, hb⟩ := integral_norm_le (hFc i j) (hF2 i j) (hF5 i j) hρYpos hs
    have h1 := (norm_le_integral_hat (hfc i j) (hf1 i j) hi x).trans hb
    have h2 : P i j + Q i j / ρY ^ 5 ≤ (T + 1) * Y := by
      have a1 := hsingle P hP0 i j
      have a2 := div_le_div_of_nonneg_right (hsingle Q hQ0 i j) (pow_pos hρYpos 5).le
      linarith
    have h3 : ‖f i j x‖ = |H x i j| := by simp [f]
    rw [← h3]
    refine h1.trans ?_
    calc (s * (P i j + Q i j / ρY ^ 5) + s⁻¹ * (ρY ^ 3 * c0)) / 2
        ≤ (s * ((T + 1) * Y) + s⁻¹ * (ρY ^ 3 * c0)) / 2 := by gcongr
      _ = c1 * η / ρY := by
          have hYρ : Y = η ^ 2 / ρY ^ 5 := by rw [← hρYY]; field_simp
          rw [hYρ]
          simp only [s, c1]
          field_simp
  have hδH : 0 ≤ δH := by positivity
  have hHb : ∀ x, frobSq (H x) ≤ δH ^ 2 := fun x => by
    calc frobSq (H x) ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, (c1 * η / ρY) ^ 2 := by
          unfold frobSq
          exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hent i j x) 2
      _ = δH ^ 2 := by simp [δH]; ring
  -- the split at any scale `1 ≤ ρ ≤ ρY`
  have key : ∀ ρ : ℝ, 1 ≤ ρ → ρ ≤ ρY →
      T * Y ≤ 2 * Y + 18 * G ^ 2 * v * (ρ ^ 3 * ε ^ 2 * Real.exp (4 * R * ρ)) +
        (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
    intro ρ hρ1 hρle
    have hρ : 0 < ρ := by linarith
    have hsm : (1 + ρ * (2 * R + 1) / Real.pi) * δH ≤ 1 / 4 := by
      have hK2 : 1 + ρ * (2 * R + 1) / Real.pi ≤ a * ρ := by
        have : ρ * (2 * R + 1) / Real.pi = (2 * R + 1) / Real.pi * ρ := by ring
        rw [this, ha_def]; nlinarith
      have hρρ : ρ / ρY ≤ 1 := (div_le_one hρYpos).2 hρle
      calc (1 + ρ * (2 * R + 1) / Real.pi) * δH ≤ a * ρ * δH := by gcongr
        _ = 3 * a * c1 * η * (ρ / ρY) := by simp only [δH]; ring
        _ ≤ 3 * a * c1 * η * 1 := by gcongr
        _ ≤ 1 / 4 := by nlinarith
    have hKε : 0 ≤ K * ε := mul_nonneg hK hε
    have hmid : ∀ i j (κ : R3), κ ≠ 0 → r₀ ≤ ‖κ‖ → ‖κ‖ ≤ ρ →
        ‖hat (f i j) κ‖ ≤ A * ρ * Y + G * ε * Real.exp (2 * R * ρ) := by
      intro i j κ hκ h1 h2
      have := norm_hatH_le_mid hHe hHs hHb hδH hR hsym hKε hKε htr hdv rfl hr₀ hρ1 hsm hκ h1 h2 i j
      refine this.trans_eq ?_
      simp only [A, G]; ring
    have hlow : ∀ i j (κ : R3), ‖κ‖ < r₀ →
        ‖hat (f i j) κ‖ ≤ Real.sqrt (V * ∫ x, (H x i j) ^ 2) := fun i j κ _ =>
      (le_abs_self _).trans (Real.abs_le_sqrt (norm_sq_hatH_le hHe hHs κ i j))
    have hspl : ∀ i j, P i j ≤ V * (∫ x, (H x i j) ^ 2) * (r₀ ^ 3 * v) +
        (A * ρ * Y + G * ε * Real.exp (2 * R * ρ)) ^ 2 * (ρ ^ 3 * v) + Q i j / ρ ^ 5 := by
      intro i j
      have h := integral_norm_sq_split3 (hF2 i j) (hF5 i j) hr₀ hρ (hlow i j) (hmid i j)
      rwa [Real.sq_sqrt (mul_nonneg hV (integral_nonneg fun _ => sq_nonneg _))] at h
    have hsum : T * Y ≤ V * (r₀ ^ 3 * v) * Y +
        9 * ((A * ρ * Y + G * ε * Real.exp (2 * R * ρ)) ^ 2 * (ρ ^ 3 * v)) +
          (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
      calc T * Y = ∑ i, ∑ j, P i j := hPY.symm
        _ ≤ ∑ i, ∑ j, (V * (∫ x, (H x i j) ^ 2) * (r₀ ^ 3 * v) +
            (A * ρ * Y + G * ε * Real.exp (2 * R * ρ)) ^ 2 * (ρ ^ 3 * v) + Q i j / ρ ^ 5) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hspl i j
        _ = V * (r₀ ^ 3 * v) * Y +
            9 * ((A * ρ * Y + G * ε * Real.exp (2 * R * ρ)) ^ 2 * (ρ ^ 3 * v)) +
              (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
          have e1 : ∑ i, ∑ j, V * (∫ x, (H x i j) ^ 2) * (r₀ ^ 3 * v) = V * (r₀ ^ 3 * v) * Y := by
            rw [hYe]; simp only [hYH, Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          have e2 : ∀ c : ℝ, ∑ _i : Fin 3, ∑ _j : Fin 3, c = 9 * c := fun c => by
            simp [Finset.sum_const]; ring
          have e3 : ∑ i, ∑ j, Q i j / ρ ^ 5 = (∑ i, ∑ j, Q i j) / ρ ^ 5 := by
            simp [Finset.sum_div]
          simp only [Finset.sum_add_distrib]
          rw [e1, e2, e3]
    have hB2 : (A * ρ * Y + G * ε * Real.exp (2 * R * ρ)) ^ 2 ≤
        2 * (A * ρ * Y) ^ 2 + 2 * (G ^ 2 * ε ^ 2 * Real.exp (4 * R * ρ)) := by
      have he : Real.exp (2 * R * ρ) ^ 2 = Real.exp (4 * R * ρ) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have e : (G * ε * Real.exp (2 * R * ρ)) ^ 2 = G ^ 2 * ε ^ 2 * Real.exp (4 * R * ρ) := by
        rw [mul_pow, mul_pow, he]
      have := sq_add_le_two (A * ρ * Y) (G * ε * Real.exp (2 * R * ρ))
      rwa [e] at this
    have hρ5 : ρ ^ 5 * Y ≤ η ^ 2 := by
      rw [← hρYY]; gcongr
    have hAterm : 9 * (2 * (A * ρ * Y) ^ 2) * (ρ ^ 3 * v) ≤ Y := by
      have : 9 * (2 * (A * ρ * Y) ^ 2) * (ρ ^ 3 * v) = 18 * A ^ 2 * v * (ρ ^ 5 * Y) * Y := by
        ring
      rw [this]
      calc 18 * A ^ 2 * v * (ρ ^ 5 * Y) * Y ≤ 18 * A ^ 2 * v * η ^ 2 * Y := by gcongr
        _ ≤ 1 * Y := by gcongr
        _ = Y := one_mul Y
    have hlowY : V * (r₀ ^ 3 * v) * Y ≤ Y := by
      calc V * (r₀ ^ 3 * v) * Y ≤ 1 * Y := by gcongr
        _ = Y := one_mul Y
    have hρ3v : 0 ≤ ρ ^ 3 * v := by positivity
    have hmul := mul_le_mul_of_nonneg_right hB2 hρ3v
    nlinarith
  have hTY : T * Y ≤ N := by rw [hNsplit]; linarith
  have hQN : ∑ i, ∑ j, Q i j ≤ N := by rw [hNsplit]; nlinarith
  have h216Y : 216 * Y ≤ T * Y := mul_le_mul_of_nonneg_right hT hY.le
  refine ⟨fun hε0 => ?_, fun hε0 hε1 => ?_⟩
  · exfalso
    have hk := key ρY hρY1 le_rfl
    have h0 : ρY ^ 3 * ε ^ 2 * Real.exp (4 * R * ρY) = 0 := by rw [hε0]; ring
    rw [h0, mul_zero, add_zero] at hk
    linarith
  · have ht := hlog0 ε hε0 hε1
    rw [mul_div_assoc]
    set t := Real.log ε⁻¹ with ht_def
    have hNt : 0 ≤ N / t ^ 5 := by positivity
    have hCN : (8 * R) ^ 5 * (N / t ^ 5) ≤ C * (N / t ^ 5) := mul_le_mul_of_nonneg_right hC2 hNt
    have hCe : 0 ≤ C * ε := by positivity
    rcases lt_or_ge t (8 * R) with hts | hts
    · have h1 : 1 ≤ (8 * R) ^ 5 / t ^ 5 := by
        rw [one_le_div (by positivity)]; exact pow_le_pow_left₀ ht.le hts.le 5
      have h2 : N ≤ (8 * R) ^ 5 * (N / t ^ 5) := by
        calc N = 1 * N := (one_mul N).symm
          _ ≤ (8 * R) ^ 5 / t ^ 5 * N := mul_le_mul_of_nonneg_right h1 hN0
          _ = (8 * R) ^ 5 * (N / t ^ 5) := by ring
      linarith
    · have hρε1 : 1 ≤ t / (8 * R) := (one_le_div (by positivity)).2 hts
      have hρ1 : 1 ≤ min ρY (t / (8 * R)) := le_min hρY1 hρε1
      have hk := key (min ρY (t / (8 * R))) hρ1 (min_le_left _ _)
      have he := eps_term_le hR hε0 (by linarith) (min_le_right ρY (t / (8 * R))) ht.le
      have he' := mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 18 * G ^ 2 * v)
      have hεC := mul_le_mul_of_nonneg_right hC1 hε0.le
      have hQε : (∑ i, ∑ j, Q i j) / (t / (8 * R)) ^ 5 ≤ (8 * R) ^ 5 * (N / t ^ 5) := by
        have e : (∑ i, ∑ j, Q i j) / (t / (8 * R)) ^ 5 =
            (8 * R) ^ 5 * ((∑ i, ∑ j, Q i j) / t ^ 5) := by
          rw [div_pow]; field_simp
        rw [e]; gcongr
      have hQ : (∑ i, ∑ j, Q i j) / (min ρY (t / (8 * R))) ^ 5 ≤
          (∑ i, ∑ j, Q i j) / ρY ^ 5 + (∑ i, ∑ j, Q i j) / (t / (8 * R)) ^ 5 := by
        have a1 : 0 ≤ (∑ i, ∑ j, Q i j) / ρY ^ 5 := by positivity
        have a2 : 0 ≤ (∑ i, ∑ j, Q i j) / (t / (8 * R)) ^ 5 := by positivity
        rcases min_cases ρY (t / (8 * R)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
      linarith

/-! ### The capstone -/

theorem boxSetND_mono {a b : ℝ} (hab : a ≤ b) : boxSetND b3 a ⊆ boxSetND b3 b :=
  fun x hx j => ⟨by linarith [(hx j).1], by linarith [(hx j).2]⟩

/-- A symmetric perturbation with entries at most `a`, `3a ≤ 1/2`, keeps `1 + H` elliptic. -/
theorem elliptic_one_add {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {a : ℝ}
    (hsym : ∀ x, (H x).IsSymm) (hb : ∀ x i j, |H x i j| ≤ a) (ha : 3 * a ≤ 1 / 2) :
    IsAnisoElliptic (1 / 2) 2 fun x => 1 + H x := by
  intro x
  refine ⟨Matrix.isSymm_one.add (hsym x), fun v => ?_⟩
  have hterm : ∀ i j, |v i * H x i j * v j| ≤ a * (v i ^ 2 + v j ^ 2) / 2 := fun i j => by
    rw [abs_mul, abs_mul]
    have h1 := hb x i j
    have h2 : 2 * (|v i| * |v j|) ≤ v i ^ 2 + v j ^ 2 := by
      nlinarith [sq_abs (v i), sq_abs (v j), sq_nonneg (|v i| - |v j|)]
    have h3 : 0 ≤ |v i| * |v j| := by positivity
    have h4 : |v i| * |H x i j| * |v j| ≤ |v i| * a * |v j| := by gcongr
    have h0 : 0 ≤ a := (abs_nonneg _).trans h1
    nlinarith [mul_le_mul_of_nonneg_left h2 h0]
  have hl : ∀ i j, -(a * (v i ^ 2 + v j ^ 2) / 2) ≤ v i * H x i j * v j := fun i j =>
    (abs_le.1 (hterm i j)).1
  have hu : ∀ i j, v i * H x i j * v j ≤ a * (v i ^ 2 + v j ^ 2) / 2 := fun i j =>
    (abs_le.1 (hterm i j)).2
  have e : dotProduct v ((1 + H x).mulVec v) = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 +
      (v 0 * H x 0 0 * v 0 + v 0 * H x 0 1 * v 1 + v 0 * H x 0 2 * v 2 +
       v 1 * H x 1 0 * v 0 + v 1 * H x 1 1 * v 1 + v 1 * H x 1 2 * v 2 +
       v 2 * H x 2 0 * v 0 + v 2 * H x 2 1 * v 1 + v 2 * H x 2 2 * v 2) := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
    ring
  rw [e]
  simp only [Fin.sum_univ_three]
  have := hl 0 0; have := hl 0 1; have := hl 0 2; have := hl 1 0; have := hl 1 1
  have := hl 1 2; have := hl 2 0; have := hl 2 1; have := hl 2 2
  have := hu 0 0; have := hu 0 1; have := hu 0 2; have := hu 1 0; have := hu 1 1
  have := hu 1 2; have := hu 2 0; have := hu 2 1; have := hu 2 2
  have h0 : 0 ≤ a := (abs_nonneg _).trans (hb x 0 0)
  constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]

set_option maxHeartbeats 1000000 in
/-- **Logarithmic stability near the identity, modulo gauge (rung A4).** Given the gauge step
`GaugeWithError` (rung A2), for every `C¹⁸`-small symmetric perturbation `P` supported in `Q_L`
with DtN gap `ε` on `Q_L`, there is a change of coordinates `D`, the identity near `∂Q_{L+1}`,
such that `ε = 0` forces `D_*(1 + P) = 1`, and for `ε < 1`
`∫ |D_*(1 + P) - 1|² ≤ C ε + C δ² / log(1/ε)⁵`. -/
theorem log_stability {L : ℝ} (hL : 0 < L) (hgw : GaugeWithError L hL) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
        (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
        δ ≤ δ₁ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
          (ε = 0 → ∀ y, D.push (fun x => 1 + P x) y = 1) ∧
          (ε < 1 → ∫ y, frobSq (D.push (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
  obtain ⟨δ₀, hδ₀, K, hK, hgw⟩ := hgw
  have hL1 : 0 < L + 1 := by linarith
  have hLR : 3 * ((L + 1) / 2) ^ 2 < (L + 1) ^ 2 := by nlinarith
  obtain ⟨η, hη, C, hC, hcore⟩ := stability_core hL1 (by linarith : (0 : ℝ) ≤ 4 * K)
  obtain ⟨B', hB', hwn⟩ := NearConstantLocalUniqueness3D.weighted_norm_le (L + 1)
  refine ⟨min δ₀ (min (1 / (6 * K)) (η / (K * (B' + 1)))), by positivity,
    C * (1 + B' * K ^ 2), by positivity,
    fun δ ε P hPc h1c hE hE1 hδ hP hPs hε hgap => ?_⟩
  have hδ0 := hP.nonneg
  have hδa : δ ≤ δ₀ := hδ.trans (min_le_left _ _)
  have hδb : δ ≤ 1 / (6 * K) := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδc : δ ≤ η / (K * (B' + 1)) := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨D, hD, H, hpush, hH5, hHs, hsym, hdiv, htr⟩ :=
    hgw δ ε P hPc h1c hE hE1 hδa hP hPs hε hgap
  refine ⟨D, hD, ?_⟩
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
  have htr' := transferLe_of_bilin (pos_succ hL) hL1 hLR hHe hHs1 (by norm_num : (0 : ℝ) < 1 / 2)
    hEl (mul_nonneg hK.le hε) htr
  rw [show 4 * (K * ε) = 4 * K * ε by ring] at htr'
  have hdiv' : ∀ (κ : R3) (j : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i j‖ ≤ 4 * K * ε * ‖κ‖ :=
    fun κ j => (hdiv κ j).trans (by
      have : 0 ≤ K * ε * ‖κ‖ := by positivity
      nlinarith)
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
  obtain ⟨h0, hpos⟩ := hcore H ε hHc hHs' hsym hε hdiv' htr' hint hNη
  have hfrob : ∀ y, frobSq (D.push (fun x => 1 + P x) y - 1) = frobSq (H y) := fun y => by
    rw [hpush y, add_sub_cancel_left]
  refine ⟨fun hε0 y => by rw [hpush y, h0 hε0]; simp, fun hε1 => ?_⟩
  simp only [hfrob]
  rcases hε.eq_or_lt with hε0 | hε0
  · rw [← hε0] at h0 ⊢
    rw [h0 rfl]
    simp [frobSq]
  have ht : 0 < Real.log ε⁻¹ := Real.log_pos (one_lt_inv_iff₀.2 ⟨hε0, hε1⟩)
  refine (hpos hε0 hε1).trans ?_
  have hNδ : N ≤ B' * K ^ 2 * δ ^ 2 := by nlinarith
  have ht5 : 0 < Real.log ε⁻¹ ^ 5 := by positivity
  have hBK : 0 ≤ B' * K ^ 2 := by positivity
  have e1 : C * ε ≤ C * (1 + B' * K ^ 2) * ε := by
    have : C ≤ C * (1 + B' * K ^ 2) := le_mul_of_one_le_right hC.le (by linarith)
    exact mul_le_mul_of_nonneg_right this hε
  have e2 : C * N / Real.log ε⁻¹ ^ 5 ≤ C * (1 + B' * K ^ 2) * δ ^ 2 / Real.log ε⁻¹ ^ 5 := by
    apply div_le_div_of_nonneg_right _ ht5.le
    nlinarith [mul_le_mul_of_nonneg_left hNδ hC.le, mul_nonneg hC.le (sq_nonneg δ)]
  linarith

end MathlibExt.Analysis.Scattering.NearConstantStability3D
