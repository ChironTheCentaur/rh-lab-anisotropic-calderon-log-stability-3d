/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

/-!
# Exponential solutions for a conductivity close to the identity: existence

Let `b` be an orthonormal basis of `ℝ³`, `ζ = τ (b₀ + i b₁)` with `τ > 0` (so `ζ·ζ = 0`), and let
`H` be a measurable symmetric-or-not matrix field, `|H| ≤ δ` (Frobenius), vanishing off the ball
of radius `R`. Let `T` be the box of side `ℓ > 2R` aligned with `b` and `K = 1 + τℓ/π`. If
`K δ ≤ 1/4` there are `φ` and `G = ζφ + ∇φ` in `L²(T)` with

* `u = e^{ζ·x} (1 + φ)` a weak solution of `div ((1 + H) ∇u) = 0` in the open box, with
  `∇u = e^{ζ·x} (ζ + G)`;
* `‖G‖_{L²(T)} ≤ (4/3) K ‖Hζ‖_{L²}` and `‖φ‖_{L²(T)} ≤ τ⁻¹ ‖G‖_{L²(T)}`.

Unlike `NearConstantCorrector3D.solution_estimate`, which bounds a corrector that is already known
to exist and to be compactly supported, this builds the solution, for every `τ > 0`. The corrector
`φ` is not compactly supported; it is `e^{iπ b₀·x/ℓ}` times a periodic `H¹` function on `T`.

## Route

Expand in the half-shifted modes `e^{iκₙ·x}` of `TwistedBoxFourier3D`. With `zₙ = ζ + iκₙ` the
equation reads `(zₙ·zₙ) φ̂ₙ + zₙ·F̂ₙ = 0`, `F = H (ζ + G)`. For `aₙ = |zₙ| φ̂ₙ` this is a fixed point
problem in `ℓ²(ℤ³)`, and the symbol bound `|z|² ≤ K |z·z|` makes it a contraction with constant
`K δ ≤ 1/4`. The weak form on the open box follows from Parseval and integration by parts against
the exponentials; the constant part `ζ` of the flux drops out because `ζ·ζ = 0`.

## Main results

* `exists_cgo_aniso`: the statement above.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace ComplexConjugate

namespace MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.TwistedBoxFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- `ℓ²(ℤ³)`. -/
local notation "L2Z" => lp (fun _ : Fin 3 → ℤ => ℂ) 2

/-- The standard basis vector. -/
local notation:max "𝐞(" i ")" => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Weak forms on an open set -/

/-- `g = ∇w` weakly in `U`. -/
def IsWeakGradOn (U : Set R3) (w : R3 → ℂ) (g : Fin 3 → R3 → ℂ) : Prop :=
  ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U → ∀ i,
    ∫ x, w x * fderiv ℝ χ x 𝐞(i) = -∫ x, g i x * χ x

/-- `div F = 0` weakly in `U`. -/
def IsWeakDivFreeOn (U : Set R3) (F : Fin 3 → R3 → ℂ) : Prop :=
  ∀ χ : R3 → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
    ∑ i, ∫ x, F i x * fderiv ℝ χ x 𝐞(i) = 0

variable (b : OrthonormalBasis (Fin 3) ℝ R3)

/-- The open box of side `ℓ` aligned with `b`. -/
def openBox (ℓ : ℝ) : Set R3 := {x | ∀ j, |⟪b j, x⟫| < ℓ / 2}

theorem openBox_subset (ℓ : ℝ) : openBox b ℓ ⊆ boxSetND b ℓ := fun x hx j => by
  have := abs_lt.1 (hx j)
  exact ⟨by linarith [this.1], by linarith [this.2]⟩

theorem isOpen_openBox (ℓ : ℝ) : IsOpen (openBox b ℓ) := by
  have : openBox b ℓ = ⋂ j : Fin 3, (fun x : R3 => |⟪b j, x⟫|) ⁻¹' Set.Iio (ℓ / 2) := by
    ext x; simp [openBox]
  rw [this]
  exact isOpen_iInter_of_finite fun j => isOpen_Iio.preimage (by fun_prop)

/-! ### Algebra -/

theorem norm_dot_sq_le (z w : Fin 3 → ℂ) :
    ‖∑ i, z i * w i‖ ^ 2 ≤ (∑ i, ‖z i‖ ^ 2) * ∑ i, ‖w i‖ ^ 2 := by
  have h : ‖∑ i, z i * w i‖ ≤ ∑ i, ‖z i‖ * ‖w i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_mul _ _).le)
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem sum_norm_sq_matvec_le (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℂ) :
    ∑ i, ‖∑ j, (M i j : ℂ) * v j‖ ^ 2 ≤ frobSq M * ∑ j, ‖v j‖ ^ 2 := by
  rw [frobSq, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have := norm_dot_sq_le (fun j => (M i j : ℂ)) v
  simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using this

theorem sum_sq_nullVec (τ : ℝ) : ∑ j, nullVec b τ j ^ 2 = 0 := by
  rw [nullVec, sum_sq_cvec, norm_smul, norm_smul, b.orthonormal.1 0, b.orthonormal.1 1,
    inner_smul_left, inner_smul_right, b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)]
  simp

theorem abs_entry_le {M : Matrix (Fin 3) (Fin 3) ℝ} {δ : ℝ} (hδ : 0 ≤ δ) (h : frobSq M ≤ δ ^ 2)
    (i j : Fin 3) : |M i j| ≤ δ := by
  have h1 : M i j ^ 2 ≤ frobSq M :=
    (Finset.single_le_sum (f := fun j => M i j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, M i j ^ 2)
        (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  exact (pow_le_pow_iff_left₀ (abs_nonneg _) hδ two_ne_zero).1 (by rw [sq_abs]; linarith)

/-! ### `ℓ²` helpers -/

theorem memℓp_two_of_le {f : (Fin 3 → ℤ) → ℂ} {u : (Fin 3 → ℤ) → ℝ} (hu : Summable u)
    (h : ∀ n, ‖f n‖ ^ 2 ≤ u n) : Memℓp f 2 := by
  refine (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).2 ?_
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  exact Summable.of_nonneg_of_le (fun n => by positivity) h hu

theorem hasSum_sq (a : L2Z) : HasSum (fun n => ‖a n‖ ^ 2) (‖a‖ ^ 2) := by
  have := lp.hasSum_norm (p := 2) (by norm_num) a
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using this

/-! ### The size of the symbol -/

/-- `|zₙ|`. -/
def nz (ℓ τ : ℝ) (n : Fin 3 → ℤ) : ℝ := √(∑ j, ‖modeVec b ℓ τ n j‖ ^ 2)

theorem nz_sq (ℓ τ : ℝ) (n : Fin 3 → ℤ) : nz b ℓ τ n ^ 2 = ∑ j, ‖modeVec b ℓ τ n j‖ ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem tau_le_nz {ℓ τ : ℝ} (hτ : 0 ≤ τ) (n : Fin 3 → ℤ) : τ ≤ nz b ℓ τ n :=
  (Real.le_sqrt hτ (by positivity)).2 (sq_le_symbol b ℓ τ n)

theorem nz_pos {ℓ τ : ℝ} (hτ : 0 < τ) (n : Fin 3 → ℤ) : 0 < nz b ℓ τ n :=
  hτ.trans_le (tau_le_nz b hτ.le n)

theorem norm_le_nz (ℓ τ : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) : ‖modeVec b ℓ τ n j‖ ≤ nz b ℓ τ n :=
  (Real.le_sqrt (norm_nonneg _) (by positivity)).2 (Finset.single_le_sum (f := fun j => ‖modeVec b ℓ τ n j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ j))

theorem norm_div_nz_le (ℓ τ : ℝ) (n : Fin 3 → ℤ) (j : Fin 3) :
    ‖modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ)‖ ≤ 1 := by
  have h0 : 0 ≤ nz b ℓ τ n := Real.sqrt_nonneg _
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0]
  rcases h0.eq_or_lt with h | h
  · rw [← h, div_zero]; norm_num
  · exact div_le_one_of_le₀ (norm_le_nz b ℓ τ n j) h.le

/-- `‖−|z| (z·w) / ((z·z) c)‖² ≤ (K/c)² |w|²` from `|z|² ≤ K |z·z|`. -/
theorem norm_sq_quot_le {z w : Fin 3 → ℂ} {K c : ℝ} (_hK : 0 ≤ K) (hc : 0 < c)
    (hsym : ∑ j, ‖z j‖ ^ 2 ≤ K * ‖∑ j, z j ^ 2‖) (hz : ∑ j, z j ^ 2 ≠ 0) :
    ‖-((√(∑ j, ‖z j‖ ^ 2) : ℝ) : ℂ) * (∑ i, z i * w i) / ((∑ j, z j ^ 2) * (c : ℂ))‖ ^ 2 ≤
      (K / c) ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
  set N := ∑ j, ‖z j‖ ^ 2
  set P := ‖∑ j, z j ^ 2‖
  have hP : 0 < P := norm_pos_iff.2 hz
  have hN : 0 ≤ N := by positivity
  rw [norm_div, norm_mul, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_of_nonneg hc.le,
    div_pow, mul_pow, mul_pow, Real.sq_sqrt hN]
  have hD := norm_dot_sq_le z w
  set W := ∑ i, ‖w i‖ ^ 2
  have hW : 0 ≤ W := by positivity
  rw [div_le_iff₀ (by positivity)]
  calc N * ‖∑ i, z i * w i‖ ^ 2 ≤ N * (N * W) := by gcongr
    _ = N ^ 2 * W := by ring
    _ ≤ (K * P) ^ 2 * W := by gcongr
    _ = (K / c) ^ 2 * W * (P ^ 2 * c ^ 2) := by field_simp

/-! ### The box: integrability -/

theorem volume_box_lt_top {ℓ : ℝ} (hℓ : 0 < ℓ) : volume (boxSetND b ℓ) < (⊤ : ℝ≥0∞) := by
  have h := congrArg (fun m : Measure (UnitAddTorus (Fin 3)) => m univ) (map_boxToTorus b hℓ)
  simp only [Measure.map_apply (continuous_boxToTorus b ℓ).measurable MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply MeasurableSet.univ, univ_inter, smul_apply,
    smul_eq_mul] at h
  rw [h]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

theorem integrable_of_memLp_box {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) : Integrable f := by
  have : IsFiniteMeasure (volume.restrict (boxSetND b ℓ)) :=
    isFiniteMeasure_restrict.2 (volume_box_lt_top b hℓ).ne
  refine (integrableOn_iff_integrable_of_support_subset (s := boxSetND b ℓ)
    fun x hx => ?_).1 ((hf.restrict _).integrable (by norm_num))
  by_contra h; exact hx (hfs x h)

theorem memLp_mul_ew_kv {ℓ : ℝ} {f : R3 → ℂ} (hf : MemLp f 2) (n : Fin 3 → ℤ) :
    MemLp (fun x => f x * ew (kv b ℓ n) x) 2 :=
  hf.of_le (hf.aestronglyMeasurable.mul (continuous_ew _).aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, norm_ew_kv, mul_one])

/-- Parseval for norms in the half-shifted basis. -/
theorem hasSum_norm_tw {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) :
    HasSum (fun n => ‖∫ x, f x * ew (kv b ℓ n) x‖ ^ 2) (ℓ ^ 3 * ∫ x, ‖f x‖ ^ 2) := by
  have hhc : Continuous (half b ℓ) := by unfold half; fun_prop
  have hF : MemLp (fun x => f x * half b ℓ x) 2 :=
    hf.of_le (hf.aestronglyMeasurable.mul hhc.aestronglyMeasurable)
      (Eventually.of_forall fun x => by rw [norm_mul, norm_half, mul_one])
  have h := hasSum_box b hℓ hF (fun x hx => by simp [hfs x hx])
  simp only [norm_mul _ (half b ℓ _), norm_half, mul_one] at h
  convert h using 3 with n
  simp only [ew_kv, mul_assoc]

/-- The pairing `∫ f w = ℓ⁻³ Σₙ (∫ f e^{-iκₙ·x}) (∫ w e^{iκₙ·x})`. -/
theorem hasSum_pair {ℓ : ℝ} (hℓ : 0 < ℓ) {f w : R3 → ℂ} (hf : MemLp f 2) (hw : MemLp w 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (hws : ∀ x, x ∉ boxSetND b ℓ → w x = 0) :
    HasSum (fun n => (∫ x, f x * ew (kv b ℓ n) x) * ∫ x, w x * ew (-kv b ℓ n) x)
      (ℓ ^ 3 * ∫ x, f x * w x) := by
  have hw' : MemLp (fun x => conj (w x)) 2 := hw.star
  have h := hasSum_inner_tw b hℓ hw' hf (fun x hx => by simp [hws x hx]) hfs
  have hc : ∀ n, conj (∫ x, conj (w x) * ew (kv b ℓ n) x) = ∫ x, w x * ew (-kv b ℓ n) x :=
    fun n => by
      rw [← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [map_mul, Complex.conj_conj, ew_neg]
      congr 1
      have h1 := norm_ew_kv b ℓ n x
      have h2 : ew (kv b ℓ n) x * conj (ew (kv b ℓ n) x) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, h1]; norm_num
      exact (eq_inv_of_mul_eq_one_right h2)
  simp only [hc, Complex.conj_conj] at h
  convert h using 2 with n
  · ring
  · congr 1; funext x; ring

/-! ### Synthesis as a function of the coefficients -/

/-- A chosen `L²` function on the box with coefficients `ℓ³ c`. -/
def synth {ℓ : ℝ} (hℓ : 0 < ℓ) (c : L2Z) : R3 → ℂ := Classical.choose (exists_synth b hℓ c)

theorem synth_spec {ℓ : ℝ} (hℓ : 0 < ℓ) (c : L2Z) :
    MemLp (synth b hℓ c) 2 ∧ (∀ x, x ∉ boxSetND b ℓ → synth b hℓ c x = 0) ∧
      (∀ n, ∫ x, synth b hℓ c x * ew (kv b ℓ n) x = ℓ ^ 3 * c n) ∧
      ∫ x, ‖synth b hℓ c x‖ ^ 2 = ℓ ^ 3 * ‖c‖ ^ 2 :=
  Classical.choose_spec (exists_synth b hℓ c)

/-! ### Test functions -/

theorem test_eq_zero {χ : R3 → ℂ} {ℓ : ℝ} (hU : tsupport χ ⊆ openBox b ℓ) {x : R3}
    (hx : x ∉ boxSetND b ℓ) : χ x = 0 :=
  image_eq_zero_of_notMem_tsupport fun h => hx (openBox_subset b ℓ (hU h))

theorem test_fderiv_eq_zero {χ : R3 → ℂ} {ℓ : ℝ} (hU : tsupport χ ⊆ openBox b ℓ) {x : R3}
    (hx : x ∉ boxSetND b ℓ) (v : R3) : fderiv ℝ χ x v = 0 := by
  have : fderiv ℝ χ x = 0 := Function.notMem_support.1 fun h =>
    hx (openBox_subset b ℓ (hU (support_fderiv_subset ℝ h)))
  rw [this, zero_apply]

theorem memLp_mul_bounded {f w : R3 → ℂ} (hf : MemLp f 2) (hw : Continuous w)
    (hws : HasCompactSupport w) : MemLp (fun x => f x * w x) 2 := by
  obtain ⟨C, hC⟩ := hw.bounded_above_of_compact_support hws
  exact hf.of_le_mul (c := C) (hf.aestronglyMeasurable.mul hw.aestronglyMeasurable)
    (Eventually.of_forall fun x => by rw [norm_mul, mul_comm]; gcongr; exact hC x)

theorem integrable_mul_test {ℓ : ℝ} (hℓ : 0 < ℓ) {f w : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (hw : Continuous w) (hws : HasCompactSupport w) :
    Integrable fun x => f x * w x :=
  integrable_of_memLp_box b hℓ (memLp_mul_bounded hf hw hws) fun x hx => by simp [hfs x hx]

theorem integrable_mul_ew {ℓ : ℝ} (hℓ : 0 < ℓ) {f : R3 → ℂ} (hf : MemLp f 2)
    (hfs : ∀ x, x ∉ boxSetND b ℓ → f x = 0) (n : Fin 3 → ℤ) :
    Integrable fun x => f x * ew (kv b ℓ n) x :=
  integrable_of_memLp_box b hℓ (memLp_mul_ew_kv b hf n) fun x hx => by simp [hfs x hx]

/-! ### The coefficients of the twisted gradient -/

/-- The coefficients `(zₙⱼ/|zₙ|) aₙ` of the twisted gradient `Gⱼ`. -/
def gseq (ℓ τ : ℝ) (a : L2Z) (j : Fin 3) : L2Z :=
  ⟨fun n => modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ) * a n,
    memℓp_two_of_le (hasSum_sq a).summable fun n => by
      rw [norm_mul]
      have := norm_div_nz_le b ℓ τ n j
      calc (‖modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ)‖ * ‖a n‖) ^ 2 ≤ (1 * ‖a n‖) ^ 2 := by gcongr
        _ = ‖a n‖ ^ 2 := by ring⟩

theorem gseq_apply (ℓ τ : ℝ) (a : L2Z) (j : Fin 3) (n : Fin 3 → ℤ) :
    gseq b ℓ τ a j n = modeVec b ℓ τ n j / (nz b ℓ τ n : ℂ) * a n := rfl

theorem sum_norm_sq_gseq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) (n : Fin 3 → ℤ) :
    ∑ j, ‖gseq b ℓ τ a j n‖ ^ 2 = ‖a n‖ ^ 2 := by
  have h0 := nz_pos (ℓ := ℓ) b hτ n
  simp only [gseq_apply, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le,
    mul_pow, div_pow, ← Finset.sum_mul, ← Finset.sum_div, ← nz_sq]
  rw [div_self (pow_pos h0 2).ne', one_mul]

theorem hasSum_sum_gseq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) :
    HasSum (fun n => ∑ j, ‖gseq b ℓ τ a j n‖ ^ 2) (‖a‖ ^ 2) := by
  simp only [sum_norm_sq_gseq b hτ]; exact hasSum_sq a

/-- The twisted gradient `Gⱼ` built from the coefficients `a`. -/
def gfun {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) (a : L2Z) (j : Fin 3) : R3 → ℂ :=
  synth b hℓ (gseq b ℓ τ a j)

/-- The flux perturbation `H (ζ + G)`. -/
def fluxH (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ) (i : Fin 3)
    (x : R3) : ℂ := ∑ j, (H x i j : ℂ) * (ζ j + g j x)

section Flux

variable {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {R δ : ℝ}
  (hHm : ∀ i j, Measurable fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
  (hδ : 0 ≤ δ)
include hHm hHb hδ

theorem memLp_H_mul (i j : Fin 3) {g : R3 → ℂ} (hg : MemLp g 2) :
    MemLp (fun x => (H x i j : ℂ) * g x) 2 :=
  hg.of_le_mul (c := δ)
    ((Complex.measurable_ofReal.comp (hHm i j)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      gcongr; exact abs_entry_le hδ (hHb x) i j)

include hHs in
theorem memLp_H_const (i j : Fin 3) (c : ℂ) : MemLp (fun x => (H x i j : ℂ) * c) 2 := by
  have h1 : MemLp ((Metric.closedBall (0 : R3) R).indicator fun _ => (1 : ℂ)) 2 :=
    memLp_indicator_const 2 measurableSet_closedBall.nullMeasurableSet 1
      (Or.inr measure_closedBall_lt_top.ne)
  refine h1.of_le_mul (c := δ * ‖c‖)
    ((Complex.measurable_ofReal.comp (hHm i j)).mul_const c).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · rw [Set.indicator_of_mem hx, norm_one, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs]
    gcongr; exact abs_entry_le hδ (hHb x) i j
  · simp [hHs x hx]
    positivity

include hHs in
theorem memLp_fluxH (ζ : Fin 3 → ℂ) {g : Fin 3 → R3 → ℂ} (hg : ∀ j, MemLp (g j) 2) (i : Fin 3) :
    MemLp (fluxH H ζ g i) 2 := by
  unfold fluxH
  refine memLp_finsetSum _ fun j _ => ?_
  have e : (fun x => (H x i j : ℂ) * (ζ j + g j x)) =
      (fun x => (H x i j : ℂ) * ζ j) + fun x => (H x i j : ℂ) * g j x := by
    funext x; simp only [Pi.add_apply]; ring
  rw [e]
  exact (memLp_H_const hHm hHs hHb hδ i j _).add (memLp_H_mul hHm hHb hδ i j (hg j))

omit hHm hHb hδ in
include hHs in
theorem fluxH_eq_zero (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ) (i : Fin 3) {x : R3}
    (hx : x ∉ Metric.closedBall (0 : R3) R) : fluxH H ζ g i x = 0 := by
  simp [fluxH, hHs x hx]

omit hHm hHb hδ in
include hHs in
theorem fluxH_eq_zero_box {ℓ : ℝ} (hRℓ : 2 * R < ℓ) (ζ : Fin 3 → ℂ) (g : Fin 3 → R3 → ℂ)
    (i : Fin 3) {x : R3} (hx : x ∉ boxSetND b ℓ) : fluxH H ζ g i x = 0 :=
  fluxH_eq_zero hHs ζ g i fun h => hx (closedBall_subset_boxSetND hRℓ b h)

/-- `Σᵢ ∫ |Σⱼ Hᵢⱼ vⱼ|² ≤ δ² Σⱼ ∫ |vⱼ|²`. -/
theorem sum_integral_matvec_le {v : Fin 3 → R3 → ℂ} (hv : ∀ j, MemLp (v j) 2) :
    ∑ i, ∫ x, ‖∑ j, (H x i j : ℂ) * v j x‖ ^ 2 ≤ δ ^ 2 * ∑ j, ∫ x, ‖v j x‖ ^ 2 := by
  have hint : ∀ i, Integrable fun x => ‖∑ j, (H x i j : ℂ) * v j x‖ ^ 2 := fun i =>
    (memLp_finsetSum _ fun j _ => memLp_H_mul hHm hHb hδ i j (hv j)).integrable_norm_pow
      two_ne_zero
  have hintv : ∀ j, Integrable fun x => ‖v j x‖ ^ 2 := fun j =>
    (hv j).integrable_norm_pow two_ne_zero
  rw [← integral_finsetSum _ fun i _ => hint i, ← integral_finsetSum _ fun j _ => hintv j,
    ← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun i _ => hint i)
    ((integrable_finsetSum _ fun j _ => hintv j).const_mul _) fun x => ?_
  exact (sum_norm_sq_matvec_le (H x) fun j => v j x).trans
    (mul_le_mul_of_nonneg_right (hHb x) (by positivity))

end Flux

/-! ### The fixed point map -/

/-- The coefficients `F̂ᵢ(n)` of the flux perturbation `H (ζ + G(a))`. -/
def Fco (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) (a : L2Z) (i : Fin 3)
    (n : Fin 3 → ℤ) : ℂ :=
  ∫ x, fluxH H (nullVec b τ) (gfun b hℓ τ a) i x * ew (kv b ℓ n) x

/-- The fixed point map, coefficientwise: `−|z| (z·F̂) / ((z·z) ℓ³)`. -/
def Sfun (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) {ℓ : ℝ} (hℓ : 0 < ℓ) (τ : ℝ) (a : L2Z)
    (n : Fin 3 → ℤ) : ℂ :=
  -((√(∑ j, ‖modeVec b ℓ τ n j‖ ^ 2) : ℝ) : ℂ) * (∑ i, modeVec b ℓ τ n i * Fco b H hℓ τ a i n) /
    ((∑ j, modeVec b ℓ τ n j ^ 2) * ((ℓ ^ 3 : ℝ) : ℂ))

/-- The coefficients `aₙ / |zₙ|` of the corrector itself. -/
def psiseq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) : L2Z :=
  ⟨fun n => a n / (nz b ℓ τ n : ℂ),
    memℓp_two_of_le ((hasSum_sq a).summable.mul_left (τ ^ 2)⁻¹) fun n => by
      have h0 := nz_pos (ℓ := ℓ) b hτ n
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_pow,
        div_le_iff₀ (pow_pos h0 2)]
      have h1 : τ ^ 2 ≤ nz b ℓ τ n ^ 2 := pow_le_pow_left₀ hτ.le (tau_le_nz b hτ.le n) 2
      calc ‖a n‖ ^ 2 = (τ ^ 2)⁻¹ * ‖a n‖ ^ 2 * τ ^ 2 := by field_simp
        _ ≤ (τ ^ 2)⁻¹ * ‖a n‖ ^ 2 * nz b ℓ τ n ^ 2 := by gcongr⟩

section Contraction

variable {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {R δ ℓ τ : ℝ}
  (hHm : ∀ i j, Measurable fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
  (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hRℓ : 2 * R < ℓ)

theorem gfun_spec (a : L2Z) (j : Fin 3) :
    MemLp (gfun b hℓ τ a j) 2 ∧ (∀ x, x ∉ boxSetND b ℓ → gfun b hℓ τ a j x = 0) ∧
      (∀ n, ∫ x, gfun b hℓ τ a j x * ew (kv b ℓ n) x = ℓ ^ 3 * gseq b ℓ τ a j n) ∧
      ∫ x, ‖gfun b hℓ τ a j x‖ ^ 2 = ℓ ^ 3 * ‖gseq b ℓ τ a j‖ ^ 2 :=
  synth_spec b hℓ _

include hℓ in
theorem memLp_gfun (a : L2Z) : ∀ j, MemLp (gfun b hℓ τ a j) 2 := fun j =>
  (gfun_spec b hℓ a j).1

theorem gfun_supp (a : L2Z) (j : Fin 3) {x : R3} (hx : x ∉ boxSetND b ℓ) :
    gfun b hℓ τ a j x = 0 := (gfun_spec b hℓ a j).2.1 x hx

include hHm hHs hHb hδ hRℓ in
theorem hasSum_Fco (a : L2Z) (i : Fin 3) :
    HasSum (fun n => ‖Fco b H hℓ τ a i n‖ ^ 2)
      (ℓ ^ 3 * ∫ x, ‖fluxH H (nullVec b τ) (gfun b hℓ τ a) i x‖ ^ 2) :=
  hasSum_norm_tw b hℓ (memLp_fluxH hHm hHs hHb hδ _ (memLp_gfun b hℓ a) i)
    fun _ hx => fluxH_eq_zero_box b hHs hRℓ _ _ i hx

include hτ in
theorem Sfun_sq_le (a : L2Z) (n : Fin 3 → ℤ) :
    ‖Sfun b H hℓ τ a n‖ ^ 2 ≤ ((1 + τ * ℓ / Real.pi) / ℓ ^ 3) ^ 2 *
      ∑ i, ‖Fco b H hℓ τ a i n‖ ^ 2 :=
  norm_sq_quot_le (by positivity) (by positivity) (symbol_bound b hℓ hτ n)
    (symbol_ne_zero b hℓ hτ n)

include hτ in
theorem Sfun_sub_sq_le (a a' : L2Z) (n : Fin 3 → ℤ) :
    ‖Sfun b H hℓ τ a n - Sfun b H hℓ τ a' n‖ ^ 2 ≤ ((1 + τ * ℓ / Real.pi) / ℓ ^ 3) ^ 2 *
      ∑ i, ‖Fco b H hℓ τ a i n - Fco b H hℓ τ a' i n‖ ^ 2 := by
  have h := norm_sq_quot_le (w := fun i => Fco b H hℓ τ a i n - Fco b H hℓ τ a' i n)
    (c := ℓ ^ 3) (by positivity : (0 : ℝ) ≤ 1 + τ * ℓ / Real.pi) (by positivity)
    (symbol_bound b hℓ hτ n) (symbol_ne_zero b hℓ hτ n)
  convert h using 3
  simp only [Sfun, mul_sub, Finset.sum_sub_distrib]
  ring

include hHm hHs hHb hδ hRℓ hτ in
theorem memℓp_Sfun (a : L2Z) : Memℓp (Sfun b H hℓ τ a) 2 :=
  memℓp_two_of_le ((summable_sum fun i _ =>
      (hasSum_Fco b hHm hHs hHb hδ hℓ hRℓ a i).summable).mul_left _)
    fun n => Sfun_sq_le b hℓ hτ a n

theorem Fco_sub (hHmδ : ∀ a : L2Z, ∀ i n, Integrable fun x =>
      fluxH H (nullVec b τ) (gfun b hℓ τ a) i x * ew (kv b ℓ n) x)
    (a a' : L2Z) (i : Fin 3) (n : Fin 3 → ℤ) :
    Fco b H hℓ τ a i n - Fco b H hℓ τ a' i n =
      ∫ x, (∑ j, (H x i j : ℂ) * (gfun b hℓ τ a j x - gfun b hℓ τ a' j x)) *
        ew (kv b ℓ n) x := by
  rw [Fco, Fco, ← integral_sub (hHmδ a i n) (hHmδ a' i n)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [fluxH, ← sub_mul, ← Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

include hτ in
theorem sum_energy_sub (a a' : L2Z) :
    ∑ j, ∫ x, ‖gfun b hℓ τ a j x - gfun b hℓ τ a' j x‖ ^ 2 = ℓ ^ 3 * ‖a - a'‖ ^ 2 := by
  have hj : ∀ j, HasSum (fun n => (ℓ ^ 3) ^ 2 * ‖gseq b ℓ τ (a - a') j n‖ ^ 2)
      (ℓ ^ 3 * ∫ x, ‖gfun b hℓ τ a j x - gfun b hℓ τ a' j x‖ ^ 2) := fun j => by
    have h := hasSum_norm_tw b hℓ ((memLp_gfun b hℓ (τ := τ) a j).sub
      (memLp_gfun b hℓ (τ := τ) a' j))
      fun x hx => by simp [gfun_supp b hℓ a j hx, gfun_supp b hℓ a' j hx]
    convert h using 2 with n
    rw [show (fun x => (gfun b hℓ τ a j - gfun b hℓ τ a' j) x * ew (kv b ℓ n) x) =
        fun x => gfun b hℓ τ a j x * ew (kv b ℓ n) x - gfun b hℓ τ a' j x * ew (kv b ℓ n) x from
        funext fun x => by simp [sub_mul],
      integral_sub (integrable_mul_ew b hℓ (memLp_gfun b hℓ a j) (fun x hx => gfun_supp b hℓ a j hx) n)
        (integrable_mul_ew b hℓ (memLp_gfun b hℓ a' j) (fun x hx => gfun_supp b hℓ a' j hx) n),
      (gfun_spec b hℓ a j).2.2.1, (gfun_spec b hℓ a' j).2.2.1, ← mul_sub, norm_mul, mul_pow,
      gseq_apply, gseq_apply, gseq_apply, lp.coeFn_sub, Pi.sub_apply, mul_sub]
    simp [norm_pow, abs_of_pos hℓ]
  have hs := hasSum_sum (s := Finset.univ) fun j _ => hj j
  have hs2 := (hasSum_sum_gseq b (ℓ := ℓ) hτ (a - a')).mul_left ((ℓ ^ 3) ^ 2)
  simp only [← Finset.mul_sum] at hs
  have := hs.unique hs2
  have hl : (0 : ℝ) < ℓ ^ 3 := by positivity
  have h2 : ℓ ^ 3 * (∑ j, ∫ x, ‖gfun b hℓ τ a j x - gfun b hℓ τ a' j x‖ ^ 2) =
      ℓ ^ 3 * (ℓ ^ 3 * ‖a - a'‖ ^ 2) := by rw [this]; ring
  exact mul_left_cancel₀ hl.ne' h2

include hHm hHs hHb hδ hRℓ in
theorem integrable_fluxH_ew (a : L2Z) (i : Fin 3) (n : Fin 3 → ℤ) :
    Integrable fun x => fluxH H (nullVec b τ) (gfun b hℓ τ a) i x * ew (kv b ℓ n) x :=
  integrable_mul_ew b hℓ (memLp_fluxH hHm hHs hHb hδ _ (memLp_gfun b hℓ a) i)
    (fun _ hx => fluxH_eq_zero_box b hHs hRℓ _ _ i hx) n

include hHm hHs hHb hδ hRℓ hτ in
/-- **Contraction estimate.** `‖S a − S a'‖ ≤ K δ ‖a − a'‖`. -/
theorem norm_sq_S_sub_le (a a' x : L2Z)
    (hx : ∀ n, x n = Sfun b H hℓ τ a n - Sfun b H hℓ τ a' n) :
    ‖x‖ ^ 2 ≤ ((1 + τ * ℓ / Real.pi) * δ) ^ 2 * ‖a - a'‖ ^ 2 := by
  set K := 1 + τ * ℓ / Real.pi
  set v : Fin 3 → R3 → ℂ := fun j y => gfun b hℓ τ a j y - gfun b hℓ τ a' j y
  have hv : ∀ j, MemLp (v j) 2 := fun j =>
    (memLp_gfun b hℓ (τ := τ) a j).sub (memLp_gfun b hℓ (τ := τ) a' j)
  set D : Fin 3 → R3 → ℂ := fun i y => ∑ j, (H y i j : ℂ) * v j y
  have hD : ∀ i, MemLp (D i) 2 := fun i =>
    memLp_finsetSum _ fun j _ => memLp_H_mul hHm hHb hδ i j (hv j)
  have hDs : ∀ i y, y ∉ boxSetND b ℓ → D i y = 0 := fun i y hy => by
    simp [D, v, gfun_supp b hℓ a _ hy, gfun_supp b hℓ a' _ hy]
  have hB : ∀ i, HasSum (fun n => ‖Fco b H hℓ τ a i n - Fco b H hℓ τ a' i n‖ ^ 2)
      (ℓ ^ 3 * ∫ y, ‖D i y‖ ^ 2) := fun i => by
    have h := hasSum_norm_tw b hℓ (hD i) (hDs i)
    convert h using 3 with n
    rw [Fco_sub b hℓ (τ := τ) (integrable_fluxH_ew b hHm hHs hHb hδ hℓ hRℓ) a a' i n]
  have hC := (hasSum_sum (s := Finset.univ) fun i _ => hB i).mul_left ((K / ℓ ^ 3) ^ 2)
  have hA := hasSum_sq x
  simp only [hx] at hA
  have h1 := hasSum_le (fun n => Sfun_sub_sq_le b hℓ hτ a a' n) hA hC
  have h2 := sum_integral_matvec_le hHm hHb hδ hv
  have h3 := sum_energy_sub b hℓ hτ a a'
  simp only [v] at h2 h3
  rw [← Finset.mul_sum] at h1
  have hl : (0 : ℝ) < ℓ ^ 3 := by positivity
  calc ‖x‖ ^ 2 ≤ (K / ℓ ^ 3) ^ 2 * (ℓ ^ 3 * ∑ i, ∫ y, ‖D i y‖ ^ 2) := h1
    _ ≤ (K / ℓ ^ 3) ^ 2 * (ℓ ^ 3 * (δ ^ 2 * (ℓ ^ 3 * ‖a - a'‖ ^ 2))) := by
        gcongr; rw [← h3]; exact h2
    _ = (K * δ) ^ 2 * ‖a - a'‖ ^ 2 := by field_simp

include hHm hHs hHb hδ hRℓ hτ in
/-- The size of `S 0`: `‖S 0‖² ≤ K² ℓ⁻³ ‖H ζ‖²`. -/
theorem norm_sq_S_zero_le (x : L2Z) (hx : ∀ n, x n = Sfun b H hℓ τ 0 n) :
    ‖x‖ ^ 2 ≤ (1 + τ * ℓ / Real.pi) ^ 2 / ℓ ^ 3 *
      ∑ i, ∫ y, ‖∑ j, (H y i j : ℂ) * nullVec b τ j‖ ^ 2 := by
  set K := 1 + τ * ℓ / Real.pi
  have hz : ∀ j, ∀ᵐ y, gfun b hℓ τ 0 j y = 0 := fun j => by
    have h0 : gseq b ℓ τ 0 j = 0 := lp.ext (funext fun n => by simp [gseq_apply])
    have h1 := (gfun_spec b hℓ (τ := τ) 0 j).2.2.2
    rw [h0, norm_zero] at h1
    have h2 := (integral_eq_zero_iff_of_nonneg (fun y => by positivity)
      ((memLp_gfun b hℓ (τ := τ) 0 j).integrable_norm_pow two_ne_zero)).1 (by simpa using h1)
    filter_upwards [h2] with y hy
    simpa using hy
  have hF : ∀ i, ∫ y, ‖fluxH H (nullVec b τ) (gfun b hℓ τ 0) i y‖ ^ 2 =
      ∫ y, ‖∑ j, (H y i j : ℂ) * nullVec b τ j‖ ^ 2 := fun i =>
    integral_congr_ae ((ae_all_iff.2 hz).mono fun y hy => by simp [fluxH, hy])
  have hC := (hasSum_sum (s := Finset.univ) fun i _ =>
    hasSum_Fco b hHm hHs hHb hδ hℓ hRℓ (τ := τ) 0 i).mul_left ((K / ℓ ^ 3) ^ 2)
  have hA := hasSum_sq x
  simp only [hx] at hA
  have h1 := hasSum_le (fun n => Sfun_sq_le b hℓ hτ 0 n) hA hC
  simp only [hF, ← Finset.mul_sum] at h1
  have hl : (0 : ℝ) < ℓ ^ 3 := by positivity
  calc ‖x‖ ^ 2 ≤ _ := h1
    _ = _ := by field_simp

end Contraction

/-! ### Pieces of the weak form -/

theorem integral_fderiv_mul_ew (w : Fin 3 → ℂ) {χ : R3 → ℂ} (hχ : ContDiff ℝ 1 χ)
    (hχs : HasCompactSupport χ) (i : Fin 3) :
    ∫ x, fderiv ℝ χ x 𝐞(i) * ew w x = w i * ∫ x, χ x * ew w x := by
  have h := integral_ew_fderiv w hχ hχs i
  simp only [mul_comm (ew w _)] at h
  exact h

theorem sum_sq_modeVec_mul (ℓ τ : ℝ) (n : Fin 3 → ℤ) (a : ℂ) (F : Fin 3 → ℂ) {c : ℝ} (hc : c ≠ 0)
    (hτ : 0 < τ) (hℓ : 0 < ℓ)
    (ha : a = -((√(∑ j, ‖modeVec b ℓ τ n j‖ ^ 2) : ℝ) : ℂ) * (∑ i, modeVec b ℓ τ n i * F i) /
      ((∑ j, modeVec b ℓ τ n j ^ 2) * (c : ℂ))) :
    ∑ i, modeVec b ℓ τ n i * ((c : ℂ) * (modeVec b ℓ τ n i / (nz b ℓ τ n : ℂ) * a) + F i) = 0 := by
  have hz := symbol_ne_zero b hℓ hτ n
  have hn : (nz b ℓ τ n : ℂ) ≠ 0 := by exact_mod_cast (nz_pos b hτ n).ne'
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  have e : ∑ i, modeVec b ℓ τ n i * ((c : ℂ) * (modeVec b ℓ τ n i / (nz b ℓ τ n : ℂ) * a) + F i) =
      (c : ℂ) * (∑ j, modeVec b ℓ τ n j ^ 2) / (nz b ℓ τ n : ℂ) * a +
        ∑ i, modeVec b ℓ τ n i * F i := by
    rw [Finset.mul_sum, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ha]
  change (c : ℂ) * (∑ j, modeVec b ℓ τ n j ^ 2) / (nz b ℓ τ n : ℂ) *
      (-(nz b ℓ τ n : ℂ) * (∑ i, modeVec b ℓ τ n i * F i) /
        ((∑ j, modeVec b ℓ τ n j ^ 2) * (c : ℂ))) + ∑ i, modeVec b ℓ τ n i * F i = 0
  field_simp
  ring

theorem flux_expand (M : Matrix (Fin 3) (Fin 3) ℝ) (e : ℂ) (ζ G : Fin 3 → ℂ) (i : Fin 3) :
    ∑ j, ((1 + M) i j : ℂ) * (e * (ζ j + G j)) =
      e * (ζ i + G i + ∑ j, (M i j : ℂ) * (ζ j + G j)) := by
  simp only [Matrix.add_apply, Matrix.one_apply, ofReal_add, add_mul, Finset.sum_add_distrib]
  simp only [apply_ite, ofReal_one, ofReal_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have : ∑ x, (M i x : ℂ) * (e * (ζ x + G x)) = e * ∑ j, (M i j : ℂ) * (ζ j + G j) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]; ring

theorem norm_sq_psiseq_le {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) :
    ‖psiseq (ℓ := ℓ) b hτ a‖ ^ 2 ≤ (τ ^ 2)⁻¹ * ‖a‖ ^ 2 := by
  refine hasSum_le (fun n => ?_) (hasSum_sq _) ((hasSum_sq a).mul_left _)
  have h0 := nz_pos (ℓ := ℓ) b hτ n
  change ‖a n / (nz b ℓ τ n : ℂ)‖ ^ 2 ≤ (τ ^ 2)⁻¹ * ‖a n‖ ^ 2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg h0.le, div_pow,
    div_le_iff₀ (pow_pos h0 2)]
  have h1 : τ ^ 2 ≤ nz b ℓ τ n ^ 2 := pow_le_pow_left₀ hτ.le (tau_le_nz b hτ.le n) 2
  calc ‖a n‖ ^ 2 = (τ ^ 2)⁻¹ * ‖a n‖ ^ 2 * τ ^ 2 := by field_simp
    _ ≤ (τ ^ 2)⁻¹ * ‖a n‖ ^ 2 * nz b ℓ τ n ^ 2 := by gcongr

theorem sum_norm_sq_gseq_eq {ℓ τ : ℝ} (hτ : 0 < τ) (a : L2Z) :
    ∑ j, ‖gseq b ℓ τ a j‖ ^ 2 = ‖a‖ ^ 2 :=
  (hasSum_sum (s := Finset.univ) fun j _ => hasSum_sq (gseq b ℓ τ a j)).unique
    (hasSum_sum_gseq b hτ a)

/-! ### Existence -/

/-- **Exponential solutions with a corrector that is not compactly supported.** Let `b` be an
orthonormal basis, `ζ = τ (b₀ + i b₁)` with `τ > 0`, and `H` a measurable matrix field with
Frobenius norm at most `δ`, vanishing off the ball of radius `R`. On the box `T` of side `ℓ > 2R`
aligned with `b`, if `(1 + τℓ/π) δ ≤ 1/4`, there are `φ, G ∈ L²(T)` with `G - ζφ = ∇φ` weakly on
the open box, such that `u = e^{ζ·x} (1 + φ)`, whose gradient is `e^{ζ·x} (ζ + G)`, solves
`div ((1 + H) ∇u) = 0` weakly on the open box, and
`‖G‖² ≤ ((4/3)(1 + τℓ/π))² ‖Hζ‖²`, `‖φ‖² ≤ τ⁻² ‖G‖²` (all norms in `L²(T)`). -/
theorem exists_cgo_aniso {H : R3 → Matrix (Fin 3) (Fin 3) ℝ} {R δ ℓ τ : ℝ}
    (hHm : ∀ i j, Measurable fun x => H x i j)
    (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0) (hHb : ∀ x, frobSq (H x) ≤ δ ^ 2)
    (hδ : 0 ≤ δ) (hℓ : 0 < ℓ) (hτ : 0 < τ) (hRℓ : 2 * R < ℓ)
    (hsmall : (1 + τ * ℓ / Real.pi) * δ ≤ 1 / 4) :
    ∃ φ : R3 → ℂ, ∃ G : Fin 3 → R3 → ℂ,
      MemLp φ 2 ∧ (∀ j, MemLp (G j) 2) ∧ (∀ x, x ∉ boxSetND b ℓ → φ x = 0) ∧
      (∀ j x, x ∉ boxSetND b ℓ → G j x = 0) ∧
      IsWeakGradOn (openBox b ℓ) φ (fun j x => G j x - nullVec b τ j * φ x) ∧
      IsWeakDivFreeOn (openBox b ℓ) (fun i x => ∑ j, ((1 + H x) i j : ℂ) *
        ((ew (nullVec b τ) x)⁻¹ * (nullVec b τ j + G j x))) ∧
      ∑ j, ∫ x, ‖G j x‖ ^ 2 ≤ (4 / 3 * (1 + τ * ℓ / Real.pi)) ^ 2 *
        ∑ i, ∫ x, ‖∑ j, (H x i j : ℂ) * nullVec b τ j‖ ^ 2 ∧
      ∫ x, ‖φ x‖ ^ 2 ≤ (τ ^ 2)⁻¹ * ∑ j, ∫ x, ‖G j x‖ ^ 2 := by
  set K := 1 + τ * ℓ / Real.pi with hKdef
  set ζ := nullVec b τ with hζdef
  have hK0 : 0 ≤ K := by positivity
  have hl : (0 : ℝ) < ℓ ^ 3 := by positivity
  -- the contraction
  let S : L2Z → L2Z := fun a => ⟨Sfun b H hℓ τ a, memℓp_Sfun b hHm hHs hHb hδ hℓ hτ hRℓ a⟩
  have hSa : ∀ a n, S a n = Sfun b H hℓ τ a n := fun _ _ => rfl
  have hSsub : ∀ a a', ‖S a - S a'‖ ≤ 4⁻¹ * ‖a - a'‖ := fun a a' => by
    have h := norm_sq_S_sub_le b hHm hHs hHb hδ hℓ hτ hRℓ a a' (S a - S a')
      fun n => by rw [lp.coeFn_sub, Pi.sub_apply]
    have h2 : ‖S a - S a'‖ ≤ K * δ * ‖a - a'‖ :=
      (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 (by rw [mul_pow]; exact h)
    calc ‖S a - S a'‖ ≤ K * δ * ‖a - a'‖ := h2
      _ ≤ 4⁻¹ * ‖a - a'‖ := by gcongr; linarith
  have hcon : ContractingWith (4⁻¹ : ℝ≥0) S := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun a a' => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    push_cast
    exact hSsub a a'
  set a := ContractingWith.fixedPoint S hcon
  have hfix : S a = a := ContractingWith.fixedPoint_isFixedPt hcon
  have hfixn : ∀ n, a n = Sfun b H hℓ τ a n := fun n => by
    rw [← hSa]; exact (congrArg (fun y : L2Z => y n) hfix).symm
  -- the corrector
  set ψ := psiseq (ℓ := ℓ) b hτ a
  obtain ⟨hφm, hφs, hφc, hφn⟩ := synth_spec b hℓ ψ
  set φ := synth b hℓ ψ
  set G := gfun b hℓ τ a
  have hGm : ∀ j, MemLp (G j) 2 := memLp_gfun b hℓ a
  have hGs : ∀ j x, x ∉ boxSetND b ℓ → G j x = 0 := fun j x hx => gfun_supp b hℓ a j hx
  have hGc : ∀ j n, ∫ x, G j x * ew (kv b ℓ n) x = ℓ ^ 3 * gseq b ℓ τ a j n := fun j =>
    (gfun_spec b hℓ a j).2.2.1
  have hψ : ∀ n, ψ n = a n / (nz b ℓ τ n : ℂ) := fun _ => rfl
  have hgψ : ∀ j n, gseq b ℓ τ a j n = modeVec b ℓ τ n j * ψ n := fun j n => by
    rw [gseq_apply, hψ]; ring
  -- energy bounds
  have hGn : ∑ j, ∫ x, ‖G j x‖ ^ 2 = ℓ ^ 3 * ‖a‖ ^ 2 := by
    simp only [G, fun j => (gfun_spec b hℓ (τ := τ) a j).2.2.2, ← Finset.mul_sum,
      sum_norm_sq_gseq_eq b hτ a]
  have hS0 := norm_sq_S_zero_le b hHm hHs hHb hδ hℓ hτ hRℓ (S 0) fun n => rfl
  have ha : ‖a‖ ≤ 4 / 3 * ‖S 0‖ := by
    have h1 : ‖a‖ ≤ ‖S 0‖ + ‖S a - S 0‖ := by
      have := norm_add_le (S 0) (S a - S 0)
      rw [add_sub_cancel] at this
      calc ‖a‖ = ‖S a‖ := by rw [hfix]
        _ ≤ _ := this
    have h2 := hSsub a 0
    rw [sub_zero] at h2
    linarith
  refine ⟨φ, G, hφm, hGm, hφs, hGs, ?_, ?_, ?_, ?_⟩
  · -- weak gradient of the corrector
    intro χ hχ hχs hU i
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
    have hdχc : Continuous fun x => fderiv ℝ χ x 𝐞(i) :=
      (hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdχs : HasCompactSupport fun x => fderiv ℝ χ x 𝐞(i) := hχs.fderiv_apply (𝕜 := ℝ) _
    have hd : MemLp (fun x => G i x - ζ i * φ x) 2 := (hGm i).sub (hφm.const_mul _)
    have h1 := hasSum_pair b hℓ hφm (hdχc.memLp_of_hasCompactSupport hdχs) hφs
      fun x hx => test_fderiv_eq_zero b hU hx _
    have h2 := hasSum_pair b hℓ hd (hχ.continuous.memLp_of_hasCompactSupport hχs)
      (fun x hx => by simp [hGs i x hx, hφs x hx]) fun x hx => test_eq_zero b hU hx
    have hc : ∀ n, ∫ x, (G i x - ζ i * φ x) * ew (kv b ℓ n) x =
        ℓ ^ 3 * (kv b ℓ n i * ψ n) := fun n => by
      have e : (fun x => (G i x - ζ i * φ x) * ew (kv b ℓ n) x) =
          fun x => G i x * ew (kv b ℓ n) x - ζ i * (φ x * ew (kv b ℓ n) x) := by
        funext x; ring
      rw [e, integral_sub (integrable_mul_ew b hℓ (hGm i) (hGs i) n)
        ((integrable_mul_ew b hℓ hφm hφs n).const_mul _), integral_const_mul, hGc, hφc, hgψ,
        modeVec_eq, Pi.add_apply]
      ring
    simp only [hc, hφc, integral_fderiv_mul_ew _ hχ1 hχs] at h1 h2
    have h3 : HasSum (fun n => (ℓ ^ 3 * ψ n) * ((-kv b ℓ n) i * ∫ x, χ x * ew (-kv b ℓ n) x))
        (-(ℓ ^ 3 * ∫ x, (G i x - ζ i * φ x) * χ x)) := by
      convert h2.neg using 1
      funext n; simp only [Pi.neg_apply]; ring
    have h4 := h1.unique h3
    have hl' : ((ℓ : ℂ)) ^ 3 ≠ 0 := by exact_mod_cast hl.ne'
    have : (ℓ : ℂ) ^ 3 * ∫ x, φ x * fderiv ℝ χ x 𝐞(i) =
        (ℓ : ℂ) ^ 3 * -∫ x, (G i x - ζ i * φ x) * χ x := by rw [h4]; ring
    exact mul_left_cancel₀ hl' this
  · -- the weak equation
    intro χ hχ hχs hU
    have hχ1 : ContDiff ℝ 1 χ := hχ.of_le (by exact_mod_cast le_top)
    set F : Fin 3 → R3 → ℂ := fun i x => fluxH H ζ G i x
    have hFm : ∀ i, MemLp (F i) 2 := fun i => memLp_fluxH hHm hHs hHb hδ ζ hGm i
    have hFs : ∀ i x, x ∉ boxSetND b ℓ → F i x = 0 := fun i x hx =>
      fluxH_eq_zero_box b hHs hRℓ _ _ i hx
    have hdχc : ∀ i, Continuous fun x => fderiv ℝ χ x 𝐞(i) := fun i =>
      (hχ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hdχs : ∀ i, HasCompactSupport fun x => fderiv ℝ χ x 𝐞(i) := fun i =>
      hχs.fderiv_apply (𝕜 := ℝ) _
    set w : Fin 3 → R3 → ℂ := fun i x => ew (-ζ) x * fderiv ℝ χ x 𝐞(i)
    have hwc : ∀ i, Continuous (w i) := fun i => (continuous_ew _).mul (hdχc i)
    have hws : ∀ i, HasCompactSupport (w i) := fun i => (hdχs i).mul_left
    have hwz : ∀ i x, x ∉ boxSetND b ℓ → w i x = 0 := fun i x hx => by
      simp [w, test_fderiv_eq_zero b hU hx]
    have hf : ∀ i, MemLp (fun x => G i x + F i x) 2 := fun i => (hGm i).add (hFm i)
    have hfs : ∀ i x, x ∉ boxSetND b ℓ → G i x + F i x = 0 := fun i x hx => by
      simp [hGs i x hx, hFs i x hx]
    -- rewrite the flux
    have e1 : ∀ i, ∫ x, (∑ j, ((1 + H x) i j : ℂ) * ((ew ζ x)⁻¹ * (ζ j + G j x))) *
        fderiv ℝ χ x 𝐞(i) = ζ i * (∫ x, ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) +
          ∫ x, (G i x + F i x) * w i x := fun i => by
      have e : (fun x => (∑ j, ((1 + H x) i j : ℂ) * ((ew ζ x)⁻¹ * (ζ j + G j x))) *
          fderiv ℝ χ x 𝐞(i)) = fun x => ζ i * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) +
            (G i x + F i x) * w i x := by
        funext x
        rw [flux_expand (H x) _ ζ (fun j => G j x) i, ← ew_neg]
        simp only [w, F, fluxH]
        ring
      have i1 : Integrable (fun x => ζ i * (ew (-ζ) x * fderiv ℝ χ x 𝐞(i))) :=
        (((continuous_ew _).mul (hdχc i)).integrable_of_hasCompactSupport
          (hdχs i).mul_left).const_mul _
      have i2 : Integrable (fun x => (G i x + F i x) * w i x) :=
        integrable_mul_test b hℓ (hf i) (hfs i) (hwc i) (hws i)
      rw [e, integral_add i1 i2, integral_const_mul]
    rw [Finset.sum_congr rfl fun i _ => e1 i, Finset.sum_add_distrib]
    -- the constant part drops out because ζ·ζ = 0
    have hA : ∑ i, ζ i * (∫ x, ew (-ζ) x * fderiv ℝ χ x 𝐞(i)) = 0 := by
      simp only [integral_ew_fderiv _ hχ1 hχs, Pi.neg_apply, ← mul_assoc, ← Finset.sum_mul]
      have : ∑ i, ζ i * -ζ i = -∑ i, ζ i ^ 2 := by
        rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hζdef, sum_sq_nullVec, neg_zero, zero_mul]
    rw [hA, zero_add]
    -- the rest vanishes coefficient by coefficient
    have hP : ∀ i, HasSum (fun n => (ℓ ^ 3 * gseq b ℓ τ a i n + Fco b H hℓ τ a i n) *
        ((-modeVec b ℓ τ n) i * ∫ x, ew (-modeVec b ℓ τ n) x * χ x))
        (ℓ ^ 3 * ∫ x, (G i x + F i x) * w i x) := fun i => by
      have h := hasSum_pair b hℓ (hf i) ((hwc i).memLp_of_hasCompactSupport (hws i)) (hfs i)
        (hwz i)
      convert h using 2 with n
      · have e2 : ∫ x, (G i x + F i x) * ew (kv b ℓ n) x =
            ℓ ^ 3 * gseq b ℓ τ a i n + Fco b H hℓ τ a i n := by
          have e : (fun x => (G i x + F i x) * ew (kv b ℓ n) x) =
              fun x => G i x * ew (kv b ℓ n) x + F i x * ew (kv b ℓ n) x := by funext x; ring
          rw [e, integral_add (integrable_mul_ew b hℓ (hGm i) (hGs i) n)
            (integrable_mul_ew b hℓ (hFm i) (hFs i) n), hGc]
          rfl
        have e3 : ∫ x, w i x * ew (-kv b ℓ n) x =
            (-modeVec b ℓ τ n) i * ∫ x, ew (-modeVec b ℓ τ n) x * χ x := by
          rw [← integral_ew_fderiv _ hχ1 hχs]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          simp only [w, modeVec_eq, neg_add, ew_add]
          ring
        rw [e2, e3]
    have hT := hasSum_sum (s := Finset.univ) fun i _ => hP i
    have hz : ∀ n, ∑ i, (ℓ ^ 3 * gseq b ℓ τ a i n + Fco b H hℓ τ a i n) *
        ((-modeVec b ℓ τ n) i * ∫ x, ew (-modeVec b ℓ τ n) x * χ x) = 0 := fun n => by
      have key := sum_sq_modeVec_mul b ℓ τ n (a n) (fun i => Fco b H hℓ τ a i n)
        (c := ℓ ^ 3) hl.ne' hτ hℓ (by rw [hfixn n]; unfold Sfun; push_cast; ring)
      simp only [Pi.neg_apply, gseq_apply]
      have : ∑ i, (((ℓ ^ 3 : ℝ) : ℂ) * (modeVec b ℓ τ n i / (nz b ℓ τ n : ℂ) * a n) +
          Fco b H hℓ τ a i n) * (-modeVec b ℓ τ n i * ∫ x, ew (-modeVec b ℓ τ n) x * χ x) =
          -(∫ x, ew (-modeVec b ℓ τ n) x * χ x) * ∑ i, modeVec b ℓ τ n i *
            (((ℓ ^ 3 : ℝ) : ℂ) * (modeVec b ℓ τ n i / (nz b ℓ τ n : ℂ) * a n) +
              Fco b H hℓ τ a i n) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      push_cast at this key
      rw [this, key, mul_zero]
    simp only [hz] at hT
    have h0 := hT.unique hasSum_zero
    rw [← Finset.mul_sum] at h0
    have hl' : ((ℓ : ℂ)) ^ 3 ≠ 0 := by exact_mod_cast hl.ne'
    exact (mul_eq_zero.1 h0).resolve_left hl'
  · -- energy of the twisted gradient
    rw [hGn]
    have h1 : ‖a‖ ^ 2 ≤ (4 / 3) ^ 2 * ‖S 0‖ ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) ha 2
    calc ℓ ^ 3 * ‖a‖ ^ 2 ≤ ℓ ^ 3 * ((4 / 3) ^ 2 * (K ^ 2 / ℓ ^ 3 *
          ∑ i, ∫ y, ‖∑ j, (H y i j : ℂ) * ζ j‖ ^ 2)) := by gcongr; exact h1.trans (by gcongr)
      _ = _ := by field_simp
  · -- energy of the corrector
    rw [hφn, hGn]
    have := norm_sq_psiseq_le (ℓ := ℓ) b hτ a
    calc ℓ ^ 3 * ‖ψ‖ ^ 2 ≤ ℓ ^ 3 * ((τ ^ 2)⁻¹ * ‖a‖ ^ 2) := by gcongr
      _ = _ := by ring

end MathlibExt.Analysis.Scattering.AnisotropicCGOExistence3D
