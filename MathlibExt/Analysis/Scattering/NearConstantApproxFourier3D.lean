/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-!
# Recovering a symmetric matrix from its values on null frames

Linear-algebra core of `NearConstantFourier3D.fourier_quadratic`, without the hypotheses on the
conductivity. Let `M` be a complex symmetric `3 × 3` matrix with `κ·M = 0` for some `κ ≠ 0`. For
an orthonormal basis `b` put `τ = |κ|/√2`, `ζ = τ (b₀ + i b₁)` and `η = iκ - ζ`. If
`|η·Mζ| ≤ |κ|² E` for every `b` for which `η` is null with `|η| = |κ|`, then every entry of `M`
is at most `11 E`.

## Main results

* `frame_core`: one frame.
* `entries_le_of_frames`: the entry bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex
open scoped ENNReal ContDiff RealInnerProductSpace

namespace MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D

open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The hypothesis on the frame values at the frequency `κ`, with constant `E`. -/
def FrameValuesLe (M : Matrix (Fin 3) (Fin 3) ℂ) (κ : R3) (E : ℝ) : Prop :=
  ∀ b : OrthonormalBasis (Fin 3) ℝ R3,
    ∑ j, ((κ j : ℂ) * I - nullVec b (‖κ‖ / √2) j) ^ 2 = 0 →
    ∑ j, ‖(κ j : ℂ) * I - nullVec b (‖κ‖ / √2) j‖ ^ 2 = ‖κ‖ ^ 2 →
    ‖∑ i, ∑ j, ((κ i : ℂ) * I - nullVec b (‖κ‖ / √2) i) * M i j * nullVec b (‖κ‖ / √2) j‖ ≤
      ‖κ‖ ^ 2 * E

/-- One frame `a, c, e` at the frequency `κ = r e`. -/
theorem frame_core {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i) {r E : ℝ}
    (hr : 0 < r) {a c e : R3} (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (he : ‖e‖ = 1) (hac : ⟪a, c⟫ = 0)
    (hae : ⟪a, e⟫ = 0) (hce : ⟪c, e⟫ = 0) {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hdv : ∀ j, ∑ i, (e i : ℂ) * M i j = 0) (hP : FrameValuesLe M (r • e) E) :
    ‖bil M a a / 2 - bil M c c / 4 + σ * (I * (bil M a c / √2))‖ ≤ E := by
  have h2 : (0 : ℝ) < √2 := by positivity
  have h22 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc2 : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2.ne'
  have hre : ‖r • e‖ = r := by rw [norm_smul, he, mul_one, Real.norm_of_nonneg hr.le]
  set q : R3 := (√2)⁻¹ • (σ • c + e)
  have hsc : ‖σ • c + e‖ ^ 2 = 2 := by
    rw [norm_add_sq_real, norm_smul, inner_smul_left, hce, hc, he, mul_one, Real.norm_eq_abs,
      sq_abs, hσ]
    norm_num
  have hsc' : ‖e - σ • c‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, norm_smul, inner_smul_right, real_inner_comm, hce, hc, he, mul_one,
      Real.norm_eq_abs, sq_abs, hσ]
    norm_num
  have hq : ‖q‖ = 1 := by
    have : ‖q‖ ^ 2 = 1 := by
      simp only [q]
      rw [norm_smul, mul_pow, hsc, norm_inv, Real.norm_of_nonneg h2.le, inv_pow,
        Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [norm_nonneg q]
  have haq : ⟪a, q⟫ = 0 := by
    simp only [q, inner_smul_right, inner_add_right, hac, hae]; ring
  obtain ⟨b, hb0, hb1⟩ := exists_basis_pair ha hq haq
  set τ := r / √2
  have hτ2 : τ ^ 2 = r ^ 2 / 2 := by simp only [τ]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  have hz : ∀ j, nullVec b τ j = (τ : ℂ) * a j + ((r / 2 : ℝ) : ℂ) * (σ * c j + e j) * I := by
    intro j
    simp only [nullVec, cvec, hb0, hb1, q, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have : τ * ((√2)⁻¹ * (σ * c j + e j)) = r / 2 * (σ * c j + e j) := by
      calc τ * ((√2)⁻¹ * (σ * c j + e j)) = r / (√2 * √2) * (σ * c j + e j) := by
            simp only [τ]; ring
        _ = _ := by rw [h22]
    rw [this]; push_cast; ring
  have hη : ∀ j, (((r • e : R3) j : ℝ) : ℂ) * I - nullVec b τ j =
      cvec (-(τ • a)) ((r / 2) • (e - σ • c)) j := by
    intro j
    rw [hz]
    simp only [cvec, PiLp.smul_apply, PiLp.neg_apply, PiLp.sub_apply, smul_eq_mul]
    push_cast; ring
  have hn1 : ‖-(τ • a)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_neg, norm_smul, ha, mul_one, Real.norm_eq_abs, sq_abs, hτ2]
  have hn2 : ‖(r / 2) • (e - σ • c)‖ ^ 2 = r ^ 2 / 2 := by
    rw [norm_smul, mul_pow, hsc', Real.norm_eq_abs, sq_abs]; ring
  have hin : ⟪-(τ • a), (r / 2) • (e - σ • c)⟫ = 0 := by
    simp only [inner_neg_left, inner_smul_left, inner_smul_right, inner_sub_right, hac, hae]
    simp
  have hη' : ∀ j, (((r • e : R3) j : ℝ) : ℂ) * I - nullVec b (r / √2) j =
      cvec (-(τ • a)) ((r / 2) • (e - σ • c)) j := hη
  have hP' := hP b (by rw [hre]; simp only [hη']; rw [sum_sq_cvec, hn1, hn2, hin]; simp)
    (by rw [hre]; simp only [hη']; rw [sum_norm_sq_cvec, hn1, hn2]; ring)
  rw [hre] at hP'
  change ‖∑ i, ∑ j, ((((r • e : R3) i : ℝ) : ℂ) * I - nullVec b τ i) * M i j *
      nullVec b τ j‖ ≤ r ^ 2 * E at hP'
  have hval := frame_value hs (a := a) (c := c) hdv (τ : ℂ) ((r / 2 : ℝ) : ℂ) (σ : ℂ)
  have heq : ∑ i, ∑ j, ((((r • e : R3) i : ℝ) : ℂ) * I - nullVec b τ i) * M i j *
      nullVec b τ j = -((r : ℂ) ^ 2 * (bil M a a / 2 - bil M c c / 4 +
        σ * (I * (bil M a c / √2)))) := by
    have h3 : ∀ i, (((r • e : R3) i : ℝ) : ℂ) * I = 2 * ((r / 2 : ℝ) : ℂ) * e i * I := fun i => by
      simp only [PiLp.smul_apply, smul_eq_mul]; push_cast; ring
    simp only [hz, h3]
    rw [hval]
    have h4 : (τ : ℂ) ^ 2 = r ^ 2 / 2 := by exact_mod_cast hτ2
    have h5 : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ
    have h6 : (τ : ℂ) = r / √2 := by simp only [τ]; push_cast; rfl
    rw [h4, h5, h6]
    push_cast; field_simp; ring
  rw [heq, norm_neg, norm_mul, norm_pow, norm_real, Real.norm_of_nonneg hr.le] at hP'
  exact le_of_mul_le_mul_left hP' (pow_pos hr 2)

/-- **Entry bound from the frame values.** -/
theorem entries_le_of_frames {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i)
    {κ : R3} (hκ : κ ≠ 0) (hdv : ∀ j, ∑ i, (κ i : ℂ) * M i j = 0) {E : ℝ}
    (hP : FrameValuesLe M κ E) (i j : Fin 3) : ‖M i j‖ ≤ 11 * E := by
  have hr : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  obtain ⟨f, hf⟩ := exists_basis_last (e := ‖κ‖⁻¹ • κ) (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne'])
  have hκf : ‖κ‖ • f 2 = κ := by rw [hf, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have ho : ∀ k l, k ≠ l → ⟪f k, f l⟫ = 0 := fun k l h => f.orthonormal.2 h
  have h1 : ∀ k, ‖f k‖ = 1 := f.orthonormal.1
  have hdv' : ∀ j, ∑ i, (f 2 i : ℂ) * M i j = 0 := fun j => by
    have h := hdv j
    have h3 : ∀ i, (κ i : ℂ) = (‖κ‖ : ℂ) * f 2 i := fun i => by
      conv_lhs => rw [← hκf]
      simp
    simp only [h3, mul_assoc, ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (by exact_mod_cast hr.ne')
  have hP2 : FrameValuesLe M (‖κ‖ • f 2) E := by rw [hκf]; exact hP
  have key := fun (a c : R3) (ha : ‖a‖ = 1) (hc : ‖c‖ = 1) (hac : ⟪a, c⟫ = 0)
      (hae : ⟪a, f 2⟫ = 0) (hce : ⟪c, f 2⟫ = 0) (σ : ℝ) (hσ : σ ^ 2 = 1) =>
    frame_core hs hr ha hc (h1 2) hac hae hce hσ hdv' hP2
  have k1 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k2 := key (f 0) (f 1) (h1 0) (h1 1) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  have k3 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) 1 (by norm_num)
  have k4 := key (f 1) (f 0) (h1 1) (h1 0) (ho _ _ (by decide)) (ho _ _ (by decide))
    (ho _ _ (by decide)) (-1) (by norm_num)
  rw [bil_comm hs (f 1) (f 0)] at k3 k4
  simp only [ofReal_one, one_mul, ofReal_neg, neg_mul, ← sub_eq_add_neg] at k1 k2 k3 k4
  obtain ⟨hp, hq, hs'⟩ := abs_entries_of_frames k1 k2 k3 k4
  have hu : ∀ k l, ‖(f k l : ℂ)‖ ≤ 1 := fun k l => by
    rw [norm_real]; exact (PiLp.norm_apply_le (f k) l).trans_eq (h1 k)
  have hE : 0 ≤ E := (norm_nonneg _).trans k1
  have huu : ∀ k l m n, ‖(f k l : ℂ) * f m n‖ ≤ 1 := fun k l m n => by
    rw [norm_mul]
    exact (mul_le_mul (hu _ _) (hu _ _) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  rw [entry_expand hs f hdv' i j]
  calc _ ≤ ‖(f 0 i : ℂ) * f 0 j * bil M (f 0) (f 0)‖ +
        ‖((f 0 i : ℂ) * f 1 j + f 1 i * f 0 j) * bil M (f 0) (f 1)‖ +
        ‖(f 1 i : ℂ) * f 1 j * bil M (f 1) (f 1)‖ := norm_add₃_le
    _ ≤ 1 * (4 * E) + (1 + 1) * (3 / 2 * E) + 1 * (4 * E) := by
        rw [norm_mul (_ * _), norm_mul (_ + _), norm_mul (_ * _)]
        gcongr
        · exact huu _ _ _ _
        · exact (norm_add_le _ _).trans (add_le_add (huu _ _ _ _) (huu _ _ _ _))
        · exact huu _ _ _ _
    _ = _ := by ring

/-! ### With a divergence error -/

theorem norm_le_of_sum_sq {a : Fin 3 → ℂ} {r : ℝ} (hr : 0 ≤ r) (h : ∑ j, ‖a j‖ ^ 2 = r ^ 2)
    (i : Fin 3) : ‖a i‖ ≤ r := by
  have : ‖a i‖ ^ 2 ≤ r ^ 2 := h ▸ Finset.single_le_sum (f := fun j => ‖a j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hr two_ne_zero).1 this

/-- **Matrix recovery with a divergence error.** If `M` is symmetric, `|κ · M| ≤ β |κ|`
entrywise, and the frame values of `M` at `κ` are `≤ |κ|² E`, then `|M_ij| ≤ 11 (E + 45 β) + 5 β`.
The part `D = e ⊗ w + w ⊗ e - (e · w) e ⊗ e` (`e = κ/|κ|`, `w = e · M`) is removed first. -/
theorem entries_le_of_frames_div {M : Matrix (Fin 3) (Fin 3) ℂ} (hs : ∀ i j, M i j = M j i)
    {κ : R3} (hκ : κ ≠ 0) {β : ℝ} (hβ : 0 ≤ β)
    (hdv : ∀ j, ‖∑ i, (κ i : ℂ) * M i j‖ ≤ β * ‖κ‖) {E : ℝ}
    (hP : FrameValuesLe M κ E) (i j : Fin 3) : ‖M i j‖ ≤ 11 * (E + 45 * β) + 5 * β := by
  have hr : 0 < ‖κ‖ := norm_pos_iff.2 hκ
  set e : Fin 3 → ℂ := fun i => ((‖κ‖⁻¹ * κ i : ℝ) : ℂ) with he
  have hκe : ∀ i, (κ i : ℂ) = (‖κ‖ : ℂ) * e i := fun i => by
    simp only [he]
    rw [ofReal_mul, ← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hr.ne', ofReal_one, one_mul]
  have hee : ∑ i, e i * e i = 1 := by
    have h2 : ∑ i, (κ i) ^ 2 = ‖κ‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
      simp [Real.norm_eq_abs, sq_abs]
    have : ∑ i, e i * e i = ((‖κ‖⁻¹ ^ 2 * ∑ i, (κ i) ^ 2 : ℝ) : ℂ) := by
      simp only [he]; push_cast; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h2, ← mul_pow, inv_mul_cancel₀ hr.ne', one_pow, ofReal_one]
  have heb : ∀ i, ‖e i‖ ≤ 1 := fun i => by
    simp only [he, norm_real, Real.norm_eq_abs, abs_mul, abs_inv, abs_norm]
    rw [inv_mul_le_iff₀ hr, mul_one, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le κ i
  set w : Fin 3 → ℂ := fun j => ∑ i, e i * M i j with hw
  have hwb : ∀ j, ‖w j‖ ≤ β := fun j => by
    have h := hdv j
    simp only [hκe, mul_assoc, ← Finset.mul_sum, norm_mul, norm_real, norm_norm] at h
    have h' : ‖κ‖ * ‖w j‖ ≤ ‖κ‖ * β := by rw [mul_comm ‖κ‖ β]; exact h
    exact le_of_mul_le_mul_left h' hr
  set sw : ℂ := ∑ k, e k * w k with hsw
  have hswb : ‖sw‖ ≤ 3 * β := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k, ‖e k * w k‖ ≤ ∑ _k : Fin 3, β := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact (mul_le_mul (heb k) (hwb k) (norm_nonneg _) zero_le_one).trans
            (one_mul β).le
      _ = 3 * β := by simp
  set D : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun i j => e i * w j + w i * e j - e i * e j * sw with hD
  have hDb : ∀ i j, ‖D i j‖ ≤ 5 * β := fun i j => by
    have h1 : ‖e i * w j‖ ≤ β := by
      rw [norm_mul]; exact (mul_le_mul (heb i) (hwb j) (norm_nonneg _) zero_le_one).trans
        (one_mul β).le
    have h2 : ‖w i * e j‖ ≤ β := by
      rw [norm_mul]; exact (mul_le_mul (hwb i) (heb j) (norm_nonneg _) hβ).trans (mul_one β).le
    have h3 : ‖e i * e j * sw‖ ≤ 3 * β := by
      rw [norm_mul, norm_mul]
      calc ‖e i‖ * ‖e j‖ * ‖sw‖ ≤ 1 * 1 * (3 * β) := by
            gcongr
            · exact heb i
            · exact heb j
        _ = 3 * β := by ring
    calc ‖D i j‖ ≤ ‖e i * w j‖ + ‖w i * e j‖ + ‖e i * e j * sw‖ := by
          simp only [hD, Matrix.of_apply]; exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 5 * β := by linarith
  set M' : Matrix (Fin 3) (Fin 3) ℂ := M - D with hM'
  have hs' : ∀ i j, M' i j = M' j i := fun i j => by
    simp only [hM', Matrix.sub_apply, hD, Matrix.of_apply, hs i j]; ring
  have hdv' : ∀ j, ∑ i, (κ i : ℂ) * M' i j = 0 := fun j => by
    simp only [hκe, mul_assoc, ← Finset.mul_sum]
    refine mul_eq_zero_of_right _ ?_
    simp only [hM', Matrix.sub_apply, hD, Matrix.of_apply, mul_sub, mul_add,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have a1 : ∑ i, e i * (e i * w j) = w j := by
      simp only [← mul_assoc, ← Finset.sum_mul, hee, one_mul]
    have a2 : ∑ i, e i * (w i * e j) = sw * e j := by
      rw [hsw, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
    have a3 : ∑ i, e i * (e i * e j * sw) = sw * e j := by
      have : ∑ i, e i * (e i * e j * sw) = (∑ i, e i * e i) * (e j * sw) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hee]; ring
    rw [a1, a2, a3]
    simp only [hw]; ring
  have hP' : FrameValuesLe M' κ (E + 45 * β) := by
    intro b h1 h2
    have hPb := hP b h1 h2
    set η : Fin 3 → ℂ := fun j => (κ j : ℂ) * I - nullVec b (‖κ‖ / √2) j
    set ζ : Fin 3 → ℂ := fun j => nullVec b (‖κ‖ / √2) j
    have hηb : ∀ i, ‖η i‖ ≤ ‖κ‖ := norm_le_of_sum_sq hr.le h2
    have hζ2 : ∑ j, ‖ζ j‖ ^ 2 = ‖κ‖ ^ 2 := by
      simp only [ζ]
      rw [sum_norm_sq_nullVec, div_pow, Real.sq_sqrt (by norm_num)]; ring
    have hζb : ∀ j, ‖ζ j‖ ≤ ‖κ‖ := norm_le_of_sum_sq hr.le hζ2
    have hsplit : ∑ i, ∑ j, η i * M' i j * ζ j =
        ∑ i, ∑ j, η i * M i j * ζ j - ∑ i, ∑ j, η i * D i j * ζ j := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [hM', Matrix.sub_apply]; ring
    have hDv : ‖∑ i, ∑ j, η i * D i j * ζ j‖ ≤ ‖κ‖ ^ 2 * (45 * β) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i, ‖∑ j, η i * D i j * ζ j‖ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ‖κ‖ * (5 * β) * ‖κ‖ :=
            Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
              rw [norm_mul, norm_mul]
              gcongr
              · exact hηb i
              · exact hDb i j
              · exact hζb j)
        _ = ‖κ‖ ^ 2 * (45 * β) := by simp; ring
    change ‖∑ i, ∑ j, η i * M' i j * ζ j‖ ≤ ‖κ‖ ^ 2 * (E + 45 * β)
    rw [hsplit, mul_add]
    exact (norm_sub_le _ _).trans (add_le_add hPb hDv)
  have k := entries_le_of_frames hs' hκ hdv' hP' i j
  have : M i j = M' i j + D i j := by simp only [hM', Matrix.sub_apply]; ring
  rw [this]
  exact (norm_add_le _ _).trans (add_le_add k (hDb i j))

end MathlibExt.Analysis.Scattering.NearConstantApproxFourier3D
