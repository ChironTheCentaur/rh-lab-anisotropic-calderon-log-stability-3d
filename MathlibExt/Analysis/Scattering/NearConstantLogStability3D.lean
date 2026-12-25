/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantStability3D
public import MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D

/-!
# Logarithmic stability near the identity, modulo gauge: unconditional

* `log_stability_uncond`: the capstone `NearConstantStability3D.log_stability` with its named input
  `GaugeWithError` discharged by `NearConstantGaugeWithError3D.gaugeWithError` (rung A2).
* `gapLe_scalar`: for `P = (s φ) • 1` with `0 ≤ φ ≤ 1`, `0 ≤ s`, the DtN gap against `1` on
  `Q_L` is at most `64 s`.
* `hypotheses_nonvacuous`: for every `δ > 0` there is a `C^∞` bump perturbation `P` with
  `P 0 ≠ 0` meeting every hypothesis of `log_stability_uncond` with a gap `0 < ε < 1`.
* `log_stability_example`: the estimate applied to that perturbation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter

namespace MathlibExt.Analysis.Scattering.NearConstantLogStability3D
open scoped ENNReal ContDiff RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)
open MathlibExt.Analysis.Scattering.NearConstantVanishing3D
open MathlibExt.Analysis.Scattering.NearConstantStability3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Logarithmic stability near the identity, modulo gauge, unconditional.** For every
`C¹⁸`-small perturbation `P` of the identity metric supported in `Q_L` whose weak DtN data on
`Q_L` are `ε`-close to those of `1`, there is a change of coordinates `D`, the identity near
`∂Q_{L+1}`, with `ε = 0 ⇒ D_*(1 + P) = 1` and, for `ε < 1`,
`∫ |D_*(1 + P) - 1|² ≤ C ε + C δ² / log(1/ε)⁵`. -/
theorem log_stability_uncond {L : ℝ} (hL : 0 < L) :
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
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) :=
  log_stability hL (NearConstantGaugeWithError3D.gaugeWithError L hL)

/-! ### Non-vacuity -/

/-- `(1 + a • 1)` is elliptic with constants `1/2, 2` when `0 ≤ a ≤ 1`. -/
theorem elliptic_scalar {f : R3 → ℝ} (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) :
    IsAnisoElliptic (1 / 2) 2 fun x => 1 + f x • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro x
  refine ⟨Matrix.isSymm_one.add (Matrix.isSymm_one.smul _), fun v => ?_⟩
  have e : dotProduct v ((1 + f x • (1 : Matrix (Fin 3) (Fin 3) ℝ)).mulVec v) =
      (1 + f x) * ∑ i, v i ^ 2 := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul]
    simp only [dotProduct, smul_eq_mul, Fin.sum_univ_three]
    ring
  rw [e]
  have hs : 0 ≤ ∑ i, v i ^ 2 := by positivity
  have := h0 x; have := h1 x
  constructor <;> nlinarith

theorem bilin_smul_one (L : ℝ) (s : ℝ) (f : R3 → ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => (s * f x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) u v =
      s * h1AnisoBilin L (fun x => f x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) u v := by
  unfold h1AnisoBilin
  rw [← integral_const_mul]
  congr 1
  funext x
  simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  ring

theorem continuous_one_add_smul {f : R3 → ℝ} (hf : Continuous f) (i j : Fin 3) :
    Continuous fun x => (1 + f x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j := by
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  fun_prop

/-- **Gap of a scalar bump.** For `P = (s φ) • 1` with `0 ≤ φ ≤ 1` and `0 ≤ s`, the weak DtN
gap against `1` on `Q_L` is at most `64 s`. -/
theorem gapLe_scalar {L : ℝ} (hL : 0 < L) {φ : R3 → ℝ} (hφc : Continuous φ)
    (hφ0 : ∀ x, 0 ≤ φ x) (hφ1 : ∀ x, φ x ≤ 1) {s : ℝ} (hs0 : 0 ≤ s)
    (hPc : ∀ i j, Continuous fun x =>
      (1 + (s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j)
    (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
    (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + (s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ))
    (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1) :
    GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 (64 * s) := by
  intro g h
  have hc : (0 : ℝ) < 1 / 2 := by norm_num
  rw [dtnGap_eq_bilin]
  set U := weakAnisoDirichletLift hL hc h1c hE1 h
  set V := weakAnisoDirichletLift hL hc hPc hE g
  have e1 : (fun x => (1 + (s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - 1) =
      fun x => (s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    funext x; abel
  rw [e1, bilin_smul_one]
  have hΦc := continuous_one_add_smul hφc
  have hΦE := elliptic_scalar hφ0 hφ1
  have e2 : (fun x => φ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      fun x => (1 + φ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - (fun _ : R3 => 1) x := by
    funext x; abel
  rw [e2, h1AnisoBilin_sub_mat hc hΦc h1c hΦE hE1]
  have b1 := abs_h1AnisoBilin_le hc hΦc hΦE U V
  have b2 := abs_h1AnisoBilin_le hc h1c hE1 U V
  have l1 := gradNorm_lift_le hL hc h1c hE1 h
  have l2 := gradNorm_lift_le hL hc hPc hE g
  have n1 := sqrt_gradNormSq_le_norm (L := L) h
  have n2 := sqrt_gradNormSq_le_norm (L := L) g
  set a := Real.sqrt (h1GradNormSq L U)
  set b := Real.sqrt (h1GradNormSq L V)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hb : 0 ≤ b := Real.sqrt_nonneg _
  have ha' : a ≤ 4 * ‖h‖ := by nlinarith
  have hb' : b ≤ 4 * ‖g‖ := by nlinarith
  have hab : a * b ≤ 16 * (‖g‖ * ‖h‖) := by
    calc a * b ≤ (4 * ‖h‖) * (4 * ‖g‖) := mul_le_mul ha' hb' hb (by positivity)
      _ = 16 * (‖g‖ * ‖h‖) := by ring
  have hdiff : |h1AnisoBilin L (fun x => 1 + φ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) U V -
      h1AnisoBilin L (fun _ => 1) U V| ≤ 4 * (a * b) := by
    calc _ ≤ |h1AnisoBilin L (fun x => 1 + φ x • (1 : Matrix (Fin 3) (Fin 3) ℝ)) U V| +
          |h1AnisoBilin L (fun _ => 1) U V| := abs_sub _ _
      _ ≤ 2 * a * b + 2 * a * b := add_le_add b1 b2
      _ = 4 * (a * b) := by ring
  rw [abs_mul, abs_of_nonneg hs0]
  calc s * |_| ≤ s * (4 * (a * b)) := mul_le_mul_of_nonneg_left hdiff hs0
    _ ≤ s * (4 * (16 * (‖g‖ * ‖h‖))) := by gcongr
    _ = 64 * s * ‖g‖ * ‖h‖ := by ring

theorem isAnisoElliptic_one' : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) :=
  fun _ => ⟨Matrix.isSymm_one, fun v => by
    rw [Matrix.one_mulVec]
    simp only [dotProduct, Fin.sum_univ_three]
    constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]⟩

theorem ball_subset_box {L : ℝ} : Metric.ball (0 : R3) (L / 4) ⊆ boxSetND b3 L := by
  intro x hx j
  rw [mem_ball_zero_iff] at hx
  have h1 : |⟪b3 j, x⟫| ≤ ‖x‖ := by
    have := abs_real_inner_le_norm (b3 j) x
    rwa [b3.orthonormal.1 j, one_mul] at this
  have hL : 0 < L := by have := norm_nonneg x; linarith
  constructor <;> linarith [abs_le.1 h1, (abs_le.1 h1).2]

/-- **Non-vacuity.** For every `δ > 0` there is a smooth scalar bump perturbation `P`, with
`P 0 ≠ 0`, that meets every hypothesis of `log_stability_uncond`: `C¹⁸`-small with constant `δ`,
zero off `Q_L`, `1 + P` elliptic, and DtN gap against `1` on `Q_L` at most some `0 < ε < 1`. -/
theorem hypotheses_nonvacuous {L : ℝ} (hL : 0 < L) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : R3 → Matrix (Fin 3) (Fin 3) ℝ) (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
      (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1) (ε : ℝ),
      P 0 ≠ 0 ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε := by
  let β : ContDiffBump (0 : R3) := ⟨L / 8, L / 4, by positivity, by linarith⟩
  set φ : R3 → ℝ := fun x => β x with hφ_def
  have hφs : ContDiff ℝ ∞ φ := β.contDiff
  have hφc : Continuous φ := hφs.continuous
  have hφ0 : ∀ x, 0 ≤ φ x := fun x => β.nonneg
  have hφ1 : ∀ x, φ x ≤ 1 := fun x => β.le_one
  have hbd : ∀ k : ℕ, ∃ M, ∀ x, ‖iteratedFDeriv ℝ k φ x‖ ≤ M := fun k =>
    (hφs.continuous_iteratedFDeriv (by exact_mod_cast le_top)).bounded_above_of_compact_support
      (β.hasCompactSupport.iteratedFDeriv k)
  choose Mk hMk using hbd
  set M := ∑ k ∈ Finset.range 19, |Mk k| with hM_def
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set s := min (δ / (M + 1)) (1 / 128) with hs_def
  have hs : 0 < s := lt_min (by positivity) (by norm_num)
  have hs1 : s ≤ 1 / 128 := min_le_right _ _
  have hsM : s * M ≤ δ := by
    have h1 : s ≤ δ / (M + 1) := min_le_left _ _
    calc s * M ≤ δ / (M + 1) * M := mul_le_mul_of_nonneg_right h1 hM
      _ ≤ δ / (M + 1) * (M + 1) := by gcongr; linarith
      _ = δ := by field_simp
  have hsφ0 : ∀ x, 0 ≤ s * φ x := fun x => mul_nonneg hs.le (hφ0 x)
  have hsφ1 : ∀ x, s * φ x ≤ 1 := fun x => by nlinarith [hφ0 x, hφ1 x]
  refine ⟨fun x => (s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ),
    continuous_one_add_smul (hφc.const_mul s), fun _ _ => continuous_const,
    elliptic_scalar hsφ0 hsφ1, isAnisoElliptic_one', 64 * s, ?_, ?_, ?_, by positivity,
    by linarith, gapLe_scalar hL hφc hφ0 hφ1 hs.le _ _ _ _⟩
  · intro h
    have h0 := congrFun (congrFun h 0) 0
    have hβ : φ 0 = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [hβ] at h0
    exact hs.ne' h0
  · intro i j
    have e : (fun x => ((s * φ x) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) i j) =
        (s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j) • φ := by
      funext x; simp only [Matrix.smul_apply, smul_eq_mul, Pi.smul_apply]; ring
    have hc : |s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| ≤ s := by
      rw [Matrix.one_apply]; split_ifs <;> simp [abs_of_pos hs]; exact hs.le
    rw [e]
    refine ⟨by
      have := (β.contDiff (n := 18)).const_smul (s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      exact this, fun k hk x => ?_⟩
    rw [iteratedFDeriv_const_smul_apply (β.contDiff (n := k)).contDiffAt,
      norm_smul, Real.norm_eq_abs]
    have h1 : ‖iteratedFDeriv ℝ k φ x‖ ≤ M :=
      (hMk k x).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |Mk k|) (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (by omega))))
    calc |s * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j| * ‖iteratedFDeriv ℝ k φ x‖ ≤ s * M :=
          mul_le_mul hc h1 (norm_nonneg _) hs.le
      _ ≤ δ := hsM
  · intro x hx
    have hx' : L / 4 ≤ dist x 0 := by
      rw [dist_zero_right]
      by_contra h
      exact hx (ball_subset_box (mem_ball_zero_iff.2 (not_le.1 h)))
    have : φ x = 0 := β.zero_of_le_dist hx'
    simp [this]

/-- **The estimate applied to a non-trivial metric.** For each `0 < δ ≤ δ₁` there is a bump
perturbation `P` with `P 0 ≠ 0` and a gap `0 < ε < 1` for which `log_stability_uncond` gives a
gauge `D` and the bound `∫ |D_*(1 + P) - 1|² ≤ C ε + C δ² / log(1/ε)⁵`. -/
theorem log_stability_example {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∃ (P : R3 → Matrix (Fin 3) (Fin 3) ℝ) (ε : ℝ), P 0 ≠ 0 ∧ 0 < ε ∧ ε < 1 ∧
        ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
          ∫ y, frobSq (D.push (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5 := by
  obtain ⟨δ₁, hδ₁, C, hC, h⟩ := log_stability_uncond hL
  refine ⟨δ₁, hδ₁, C, hC, fun δ hδ hδ₁' => ?_⟩
  obtain ⟨P, hPc, h1c, hE, hE1, ε, hP0, hP, hPs, hε0, hε1, hgap⟩ := hypotheses_nonvacuous hL hδ
  obtain ⟨D, hD, -, hlog⟩ := h δ ε P hPc h1c hE hE1 hδ₁' hP hPs hε0.le hgap
  exact ⟨P, ε, hP0, hε0, hε1, D, hD, hlog hε1⟩

end MathlibExt.Analysis.Scattering.NearConstantLogStability3D
