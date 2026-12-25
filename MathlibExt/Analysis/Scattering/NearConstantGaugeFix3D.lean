/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
public import MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D
public import MathlibExt.Analysis.Scattering.CollarInterpolation3D
public import MathlibExt.Analysis.Scattering.GaugeRegularityAssembly3D

/-!
# A gauge that fixes the measured cube (rung T2-L4)

Paper `PAPER_PROOF_T2.md` §4 (two-sided follow-up to `log_stability`), in a simplified form:
the change of coordinates is `Φ = id + χ_η w`, where `w` is the `C⁶` representative of the
corrector and `χ_η` is a cutoff equal to `1` on `Q_{L-4η}` and to `0` wherever some
`|x_j| ≥ L/2 - η`. So `Φ` is the identity on a neighbourhood of `∂Q_L`.

* `SSmall`, `fixCut`: the cutoff at scale `η`, with `‖D^k χ_η‖ ≤ C η^{-k}`.
* `norm_iteratedFDeriv_cut_mul_le`: Leibniz, `χ_η w` is `C⁶`-small uniformly in `η` once the
  derivatives of `w` of order `k ≤ 5` are `O(η^{6-k})` on the transition collar.
* `srcDiv_eq_zero_of_cut_eq_one`: where `χ = 1` the source divergence vanishes (`Y_j` is a
  weak `(1 + P)`-solution), for any cutoff.
* `abs_srcDiv_le_gen`: a pointwise bound for the source divergence of `id + v`.

The divergence is bounded crudely (`|div| ≤ C δ` on a collar of volume `O(η)`); this costs the
exponent (`ε^{1/90}` here against `ε^{1/18}` on paper) but needs neither the vanishing of `P` to
high order on `∂Q_L` nor the classical form of the corrector equation.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module Topology
open scoped ENNReal NNReal RealInnerProductSpace Matrix ContDiff

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D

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
open MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D (hatH)
open MathlibExt.Analysis.Scattering.NearConstantPushGap3D (divCol continuous_divCol
  sum_integral_eq_neg_divCol norm_sum_hatH_le_of_ball abs_bilin_push_sub_one_le)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- The standard basis of `ℝ³`. -/
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### The cutoff at scale `η` -/

section Cutoff
/-- `f` is smooth with `‖D^k f‖ ≤ c ι^k` for `k ≤ n` (a cutoff at scale `1/ι`). -/
def SSmall (n : ℕ) (c ι : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ c * ι ^ k

theorem SSmall.mul {n : ℕ} {a b ι : ℝ} {f g : R3 → ℝ} (hf : SSmall n a ι f) (hg : SSmall n b ι g)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hι : 0 ≤ ι) :
    SSmall n (2 ^ n * (a * b)) ι (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun k hk x => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast le_top)).trans ?_
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
      ‖iteratedFDeriv ℝ (k - i) g x‖ ≤ (k.choose i : ℝ) * (a * b * ι ^ k) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h1 := hf.2 i (hi'.trans hk) x
    have h2 := hg.2 (k - i) ((Nat.sub_le k i).trans hk) x
    have hp : ι ^ i * ι ^ (k - i) = ι ^ k := by rw [← pow_add, Nat.add_sub_cancel' hi']
    have := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖
        = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (k - i) g x‖) := by ring
      _ ≤ (k.choose i : ℝ) * (a * ι ^ i * (b * ι ^ (k - i))) :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = (k.choose i : ℝ) * (a * b * ι ^ k) := by rw [← hp]; ring
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hs]
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
  have h0 : 0 ≤ a * b * ι ^ k := by positivity
  nlinarith

/-- The derivatives of `smoothTransition` are bounded. -/
theorem exists_bound_smoothTransition (n : ℕ) :
    ∃ S : ℝ, 1 ≤ S ∧ ∀ k ≤ n, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ S := by
  have hk : ∀ k : ℕ, ∃ C : ℝ, ∀ t, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ C := by
    intro k
    have hc : Continuous (iteratedFDeriv ℝ k Real.smoothTransition) :=
      (Real.smoothTransition.contDiff (n := ⊤)).continuous_iteratedFDeriv
        (by exact_mod_cast le_top)
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      hc.continuousOn
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · refine ⟨1, fun t => ?_⟩
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
        abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact Real.smoothTransition.le_one t
    refine ⟨max C 0, fun t => ?_⟩
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · exact (hC t ht).trans (le_max_left _ _)
    · have hz : iteratedFDeriv ℝ k Real.smoothTransition t = 0 := by
        rcases not_and_or.1 ht with h | h
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds h) fun u hu =>
              Real.smoothTransition.zero_of_nonpos (le_of_lt hu)
          rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0.ne']
          rfl
        · push Not at h
          have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds h) fun u hu =>
              Real.smoothTransition.one_of_one_le (le_of_lt hu)
          rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne hk0.ne']
          rfl
      rw [hz, norm_zero]; exact le_max_right _ _
  choose C hC using hk
  refine ⟨∑ k ∈ Finset.range (n + 1), max (C k) 0 + 1, ?_, fun k hk t => ?_⟩
  · have := Finset.sum_nonneg (s := Finset.range (n + 1)) fun k _ => le_max_right (C k) 0
    linarith
  · have hs := Finset.single_le_sum (f := fun i => max (C i) 0) (fun _ _ => le_max_right _ _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    have := (hC k t).trans (le_max_left (C k) 0)
    linarith

/-- One factor `x ↦ smoothTransition (α + β x_j)` of the cube cutoff. -/
theorem sSmall_factor {n : ℕ} {S : ℝ}
    (hS : ∀ k ≤ n, ∀ t : ℝ, ‖iteratedFDeriv ℝ k Real.smoothTransition t‖ ≤ S)
    (α β ι : ℝ) (hβ : |β| ≤ ι) (j : Fin 3) :
    SSmall n S ι (fun x : R3 => Real.smoothTransition (α + β * x j)) := by
  set g : R3 →L[ℝ] ℝ := β • (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)
  have hg : ‖g‖ ≤ ι := by
    refine (norm_smul_le β (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)).trans ?_
    have h1 : ‖(EuclideanSpace.proj j : R3 →L[ℝ] ℝ)‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
        rw [one_mul]
        exact PiLp.norm_apply_le x j
    rw [Real.norm_eq_abs]
    nlinarith [abs_nonneg β, norm_nonneg (EuclideanSpace.proj j : R3 →L[ℝ] ℝ)]
  have hs : ContDiff ℝ ∞ fun u : ℝ => Real.smoothTransition (α + u) :=
    (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.add contDiff_id)
  have heq : (fun x : R3 => Real.smoothTransition (α + β * x j)) =
      (fun u : ℝ => Real.smoothTransition (α + u)) ∘ g := by
    funext x; simp [g]
  rw [heq]
  refine ⟨hs.comp g.contDiff, fun k hk x => ?_⟩
  rw [g.iteratedFDeriv_comp_right hs x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hι : 0 ≤ ι := (abs_nonneg β).trans hβ
  exact mul_le_mul (hS k hk _) (pow_le_pow_left₀ (norm_nonneg _) hg k) (by positivity)
    ((norm_nonneg _).trans (hS k hk 0))


/-- **Leibniz with a cutoff at scale `1/ι`.** If `χ` is locally constant off `Z` and on `Z` the
derivatives of `w` of order `k ≤ 5` are at most `M ι^{k-6}`, then `χ w` is `C⁶`-small with
constant `64 c (A + M)`, independent of `ι ≥ 1`. -/
theorem norm_iteratedFDeriv_cut_mul_le {c ι A M : ℝ} {χ w : R3 → ℝ} (hχ : SSmall 6 c ι χ)
    (hι : 1 ≤ ι) (hw : ContDiff ℝ 6 w) (hA : ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k w x‖ ≤ A)
    {Z : Set R3} (hloc : ∀ x, x ∉ Z → ∀ k, 1 ≤ k → iteratedFDeriv ℝ k χ x = 0)
    (hZ : ∀ x ∈ Z, ∀ k ≤ 5, ‖iteratedFDeriv ℝ k w x‖ * ι ^ (6 - k) ≤ M)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hA0 : 0 ≤ A) :
    ∀ k ≤ 6, ∀ x, ‖iteratedFDeriv ℝ k (fun x => χ x * w x) x‖ ≤ 64 * (c * (A + M)) := by
  intro k hk x
  have hχ6 : ContDiff ℝ 6 χ := hχ.1.of_le (by simp)
  refine (norm_iteratedFDeriv_mul_le hχ6 hw x (by exact_mod_cast hk)).trans ?_
  have hι0 : 0 ≤ ι := by linarith
  have hterm : ∀ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ x‖ *
      ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ (k.choose i : ℝ) * (c * (A + M)) := by
    intro i hi
    have hi' : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hch : (0 : ℝ) ≤ k.choose i := by positivity
    suffices h : ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ c * (A + M) by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h hch
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · have h1 := hχ.2 0 (by norm_num) x
      rw [pow_zero, mul_one] at h1
      have h2 := hA (k - 0) (by omega) x
      calc _ ≤ c * A := mul_le_mul h1 h2 (norm_nonneg _) hc
        _ ≤ c * (A + M) := mul_le_mul_of_nonneg_left (by linarith) hc
    by_cases hx : x ∈ Z
    · have h1 := hχ.2 i (hi'.trans hk) x
      have h2 := hZ x hx (k - i) (by omega)
      have hpow : ι ^ i ≤ ι ^ (6 - (k - i)) := pow_le_pow_right₀ hι (by omega)
      have h3 : ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖ ≤ M :=
        (mul_le_mul_of_nonneg_right hpow (norm_nonneg _)).trans (by rw [mul_comm]; exact h2)
      calc ‖iteratedFDeriv ℝ i χ x‖ * ‖iteratedFDeriv ℝ (k - i) w x‖
          ≤ c * ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = c * (ι ^ i * ‖iteratedFDeriv ℝ (k - i) w x‖) := by ring
        _ ≤ c * M := mul_le_mul_of_nonneg_left h3 hc
        _ ≤ c * (A + M) := mul_le_mul_of_nonneg_left (by linarith) hc
    · rw [hloc x hx i hi0, norm_zero, zero_mul]; positivity
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  have hs : ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) = 2 ^ k := by
    exact_mod_cast Nat.sum_range_choose k
  rw [hs]
  have h2 : (2 : ℝ) ^ k ≤ 2 ^ 6 := pow_le_pow_right₀ (by norm_num) hk
  have h0 : 0 ≤ c * (A + M) := by positivity
  nlinarith

/-- The two-sided edge `t ↦ s((c - t)/η) s((c + t)/η)` in coordinate `j`. -/
noncomputable def slabCut (c η : ℝ) (j : Fin 3) (x : R3) : ℝ :=
  Real.smoothTransition (c / η + (-(1 / η)) * x j) *
    Real.smoothTransition (c / η + (1 / η) * x j)

/-- **The boundary-fixing cutoff**: `1` where every `|x_j| ≤ c - η`, `0` where some `|x_j| ≥ c`. -/
noncomputable def fixCut (c η : ℝ) (x : R3) : ℝ := slabCut c η 0 x * slabCut c η 1 x * slabCut c η 2 x

theorem exists_sSmall_fixCut :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ c η : ℝ, 0 < η → SSmall 6 C (1 / η) (fixCut c η) := by
  obtain ⟨S, hS1, hS⟩ := exists_bound_smoothTransition 6
  have hS0 : 0 ≤ S := by linarith
  refine ⟨2 ^ 6 * (2 ^ 6 * (2 ^ 6 * (S * S) * (2 ^ 6 * (S * S))) * (2 ^ 6 * (S * S))),
    by positivity, fun c η hη => ?_⟩
  have hι : 0 ≤ 1 / η := by positivity
  have hb1 : |(-(1 / η))| ≤ 1 / η := by rw [abs_neg, abs_of_nonneg hι]
  have hb2 : |1 / η| ≤ 1 / η := (abs_of_nonneg hι).le
  have hslab : ∀ j, SSmall 6 (2 ^ 6 * (S * S)) (1 / η) (slabCut c η j) := fun j =>
    (sSmall_factor hS (c / η) _ _ hb1 j).mul (sSmall_factor hS (c / η) _ _ hb2 j) hS0 hS0 hι
  have h2 := (hslab 0).mul (hslab 1) (by positivity) (by positivity) hι
  exact h2.mul (hslab 2) (by positivity) (by positivity) hι

theorem slabCut_eq_one {c η : ℝ} (hη : 0 < η) {x : R3} {j : Fin 3} (hx : |x j| ≤ c - η) :
    slabCut c η j x = 1 := by
  have h := abs_le.1 (hx.trans le_rfl)
  unfold slabCut
  rw [Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, mul_one]
  · rw [show c / η + 1 / η * x j = (c + x j) / η by ring, le_div_iff₀ hη]
    linarith [(abs_le.1 hx).1]
  · rw [show c / η + -(1 / η) * x j = (c - x j) / η by ring, le_div_iff₀ hη]
    linarith [(abs_le.1 hx).2]

theorem slabCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3} {j : Fin 3} (hx : c ≤ |x j|) :
    slabCut c η j x = 0 := by
  unfold slabCut
  rcases le_abs'.1 hx with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := c / η + 1 / η * x j), mul_zero]
    rw [show c / η + 1 / η * x j = (c + x j) / η by ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  · rw [Real.smoothTransition.zero_of_nonpos (x := c / η + -(1 / η) * x j), zero_mul]
    rw [show c / η + -(1 / η) * x j = (c - x j) / η by ring]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le

theorem fixCut_eq_one {c η : ℝ} (hη : 0 < η) {x : R3} (hx : ∀ j, |x j| ≤ c - η) :
    fixCut c η x = 1 := by
  simp [fixCut, slabCut_eq_one hη (hx _)]

theorem fixCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3} (hx : ∃ j, c ≤ |x j|) :
    fixCut c η x = 0 := by
  obtain ⟨j, hj⟩ := hx
  have h := slabCut_eq_zero hη hj
  unfold fixCut
  fin_cases j <;> simp_all

theorem isOpen_lt_all (a : ℝ) : IsOpen {x : R3 | ∀ j : Fin 3, |x j| < a} := by
  have : {x : R3 | ∀ j : Fin 3, |x j| < a} = ⋂ j : Fin 3, {x : R3 | |x j| < a} := by
    ext x; simp
  rw [this]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs continuous_const

theorem isOpen_gt_some (a : ℝ) : IsOpen {x : R3 | ∃ j : Fin 3, a < |x j|} := by
  have : {x : R3 | ∃ j : Fin 3, a < |x j|} = ⋃ j : Fin 3, {x : R3 | a < |x j|} := by
    ext x; simp
  rw [this]
  exact isOpen_iUnion fun j =>
    isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs

/-- Off the transition collar the cutoff is locally constant, so its derivatives vanish. -/
theorem iteratedFDeriv_fixCut_eq_zero {c η : ℝ} (hη : 0 < η) {x : R3}
    (hx : ¬ ((∃ j, c - η ≤ |x j|) ∧ ∀ j, |x j| ≤ c)) {k : ℕ} (hk : 1 ≤ k) :
    iteratedFDeriv ℝ k (fixCut c η) x = 0 := by
  rw [not_and_or] at hx
  rcases hx with h | h
  · push Not at h
    have hev : fixCut c η =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_lt_all (c - η)).mem_nhds h) fun y hy =>
        fixCut_eq_one hη fun j => (hy j).le
    rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl
  · push Not at h
    have hev : fixCut c η =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem ((isOpen_gt_some c).mem_nhds h) fun y hy => by
        obtain ⟨j, hj⟩ := hy
        exact fixCut_eq_zero hη ⟨j, hj.le⟩
    rw [(EventuallyEq.iteratedFDeriv ℝ hev k).eq_of_nhds, iteratedFDeriv_const_of_ne (by omega)]
    rfl

end Cutoff

/-! ### The source divergence vanishes where the cutoff is `1` -/

section Inner

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- **Weak `(1+P)`-harmonicity of `F_j` where the cutoff is `1`** (any cutoff `χ`, any open
`U ⊆ Q_{L+3/4}` on which `χ = 1`). Same proof as `weak_colMat_inner`. -/
theorem weak_colMat_of_cut {L' : ℝ} (D : CubeDiffeo L') {χ : R3 → ℝ} (hχ2 : ContDiff ℝ 2 χ)
    {U : Set R3} (hU : IsOpen U) (hUs : U ⊆ boxSetND b3 (L + 3 / 4)) (hχ1 : ∀ x ∈ U, χ x = 1)
    {w : Fin 3 → R3 → ℝ} (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => χ y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (φ : R3 → ℝ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ U) (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∑ i, ∫ x, colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i = 0 := by
  have hφ2 : ContDiff ℝ 2 φ := hφ.of_le (by simp)
  have hvd : ∀ l, Differentiable ℝ fun y => χ y * w l y := fun l =>
    (hχ2.mul (hw2 l)).differentiable (by norm_num)
  have hev : ∀ x ∈ U, ∀ f : R3 → ℝ, (fun y => χ y * f y) =ᶠ[𝓝 x] f := fun x hx f => by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hχ1 y hy, one_mul]
  have hjac : ∀ x ∈ U, ∀ k, D.jac x j k =
      (if j = k then 1 else 0) + gradVec (w j) x k := fun x hx k => by
    rw [jac_eq D hvd hF x, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
      (hev x hx (w j)).fderiv_eq]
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
  have hφd : ∀ i, Continuous fun x => gradVec φ x i :=
    continuous_gradVec_coord_h1 (hφ.of_le (by simp))
  have i1 : ∀ i, Integrable fun x => colMat D (A := fun x => 1 + P x) j x i j * gradVec φ x i :=
    fun i => ((hq i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i]
  simp only [hpt]
  have hsub1 : boxSetND b3 (L + 3 / 4) ⊆ boxSetND b3 (L + 1) := boxSetND_mono (by linarith)
  set e := embH1 (L + 1) (pos_succ hL) φ (hφ2.of_le (by norm_num))
  have he : e ∈ H10Box3 (L + 1) (pos_succ hL) :=
    embH1_mem_H10Box3 (pos_succ hL) hφ2 (vanishes_of_tsupport (hφs.trans hUs))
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
    · rw [hx4 (hUs (hφs hxs))]
      simp only [hdens, bilinDensity, jet4, dotProduct, Matrix.mulVec, PiLp.add_apply,
        Fin.cases_succ, gradVec_coordFn]
      exact Finset.sum_congr rfl fun i _ => by
        congr 1
        exact Finset.sum_congr rfl fun k _ => by ring
    · rw [bilinDensity_of_grad_zero_left _ _ _ x fun i => by
        simp [jet4, gradVec_eq_zero_of_notMem_tsupport hxs]]
      simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]
  · have hxs : x ∉ tsupport φ := fun h => hx (hsub1 (hUs (hφs h)))
    simp [hdens, gradVec_eq_zero_of_notMem_tsupport hxs]

/-- **The source divergence vanishes where the cutoff is `1`.** -/
theorem srcDiv_eq_zero_of_cut {L' : ℝ} (D : CubeDiffeo L') {χ : R3 → ℝ} (hχ2 : ContDiff ℝ 2 χ)
    {U : Set R3} (hU : IsOpen U) (hUs : U ⊆ boxSetND b3 (L + 3 / 4)) (hχ1 : ∀ x ∈ U, χ x = 1)
    {w : Fin 3 → R3 → ℝ} (hw2 : ∀ l, ContDiff ℝ 2 (w l))
    (hF : D.F = fun x => x + vecOf (fun l y => χ y * w l y) x) (j : Fin 3)
    (hwa : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 (w j) x)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) :
    ∀ x ∈ U, srcDiv D (A := fun x => 1 + P x) j x = 0 :=
  divCol_eq_zero_on' (contDiff_colMat D hA1 j) j hU
    fun φ hφ hφc hφs => weak_colMat_of_cut hL hPc hE D hχ2 hU hUs hχ1 hw2 hF j hwa φ hφ hφc hφs hA1

end Inner

/-! ### A pointwise bound for the source divergence -/

section Pointwise

/-- **Pointwise bound for the source divergence of `id + v`**:
`|div((1 + P) ∇F_j)| ≤ 9 ((1 + a₀) ‖D²v_j‖ + a₁ (1 + ‖Dv_j‖))` with `|P| ≤ a₀`, `‖DP‖ ≤ a₁`. -/
theorem abs_srcDiv_le_gen {L' : ℝ} (D : CubeDiffeo L') {v : Fin 3 → R3 → ℝ}
    (hv2 : ∀ l, ContDiff ℝ 2 (v l)) (hF : D.F = fun x => x + vecOf v x)
    {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} (hP1 : ∀ i k, ContDiff ℝ 1 fun x => P x i k) (j : Fin 3)
    (x : R3) {a0 a1 b1 b2 : ℝ} (ha0 : ∀ i k, |P x i k| ≤ a0)
    (ha1 : ∀ i k, ‖fderiv ℝ (fun y => P y i k) x‖ ≤ a1) (hb1 : ‖fderiv ℝ (v j) x‖ ≤ b1)
    (hb2 : ‖iteratedFDeriv ℝ 2 (v j) x‖ ≤ b2) :
    |srcDiv D (A := fun x => 1 + P x) j x| ≤ 9 * ((1 + a0) * b2 + a1 * (1 + b1)) := by
  have hvd : ∀ l, Differentiable ℝ (v l) := fun l => (hv2 l).differentiable (by norm_num)
  have hd2 : Differentiable ℝ (fderiv ℝ (v j)) :=
    ((hv2 j).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hPd : ∀ i k, Differentiable ℝ fun y => P y i k := fun i k =>
    (hP1 i k).differentiable (by norm_num)
  -- the column field, entry by entry
  have hcol : ∀ i, (fun y => colMat D (A := fun x => 1 + P x) j y i j) = fun y =>
      ∑ k, ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P y i k) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) y (𝐞 k)) := fun i => by
    funext y
    simp only [colMat, Matrix.of_apply, jac_eq D hvd hF y, Matrix.add_apply]
  set G : Fin 3 → R3 →L[ℝ] ℝ := fun k => fderiv ℝ (fun y => fderiv ℝ (v j) y (𝐞 k)) x
  have hG : ∀ k, HasFDerivAt (fun y => fderiv ℝ (v j) y (𝐞 k)) (G k) x := fun k =>
    ((hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 k) x)).differentiableAt.hasFDerivAt
  have hGi : ∀ i k, |G k (𝐞 i)| ≤ b2 := fun i k => by
    have h := (hd2 x).hasFDerivAt.clm_apply (hasFDerivAt_const (𝐞 k) x)
    have he : G k (𝐞 i) = iteratedFDeriv ℝ 2 (v j) x ![𝐞 i, 𝐞 k] := by
      simp only [G]
      rw [h.fderiv, iteratedFDeriv_two_apply]
      simp
    rw [he, ← Real.norm_eq_abs]
    refine ((iteratedFDeriv ℝ 2 (v j) x).le_opNorm _).trans ?_
    simpa [Fin.prod_univ_two, norm_single_eq_one] using hb2
  have hterm : ∀ i k, HasFDerivAt (fun y => ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P y i k) *
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) y (𝐞 k)))
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) • G k +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) •
          fderiv ℝ (fun y => P y i k) x) x := fun i k => by
    have h1 := ((hPd i k) x).hasFDerivAt.const_add ((1 : Matrix (Fin 3) (Fin 3) ℝ) i k)
    have h2 := (hG k).const_add ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k)
    convert h1.mul h2 using 1
  have hgrad : ∀ i, gradVec (fun y => colMat D (A := fun x => 1 + P x) j y i j) x i =
      ∑ k, (((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) * G k (𝐞 i) +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) *
          fderiv ℝ (fun y => P y i k) x (𝐞 i)) := fun i => by
    rw [gradVec, hcol i, (HasFDerivAt.fun_sum (u := Finset.univ) fun k _ => hterm i k).fderiv]
    simp
  have hone : ∀ i k, |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k| ≤ 1 := fun i k => by
    rw [Matrix.one_apply]; split_ifs <;> simp
  have hbd : ∀ i k, |(((1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k) * G k (𝐞 i) +
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)) *
          fderiv ℝ (fun y => P y i k) x (𝐞 i))| ≤ (1 + a0) * b2 + a1 * (1 + b1) := by
    intro i k
    have e1 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) i k + P x i k| ≤ 1 + a0 :=
      (abs_add_le _ _).trans (add_le_add (hone i k) (ha0 i k))
    have e2 : |(1 : Matrix (Fin 3) (Fin 3) ℝ) j k + fderiv ℝ (v j) x (𝐞 k)| ≤ 1 + b1 := by
      refine (abs_add_le _ _).trans (add_le_add (hone j k) ?_)
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (v j) x).le_opNorm _).trans (by rw [norm_single_eq_one, mul_one]; exact hb1)
    have e3 : |fderiv ℝ (fun y => P y i k) x (𝐞 i)| ≤ a1 := by
      rw [← Real.norm_eq_abs]
      exact ((fderiv ℝ (fun y => P y i k) x).le_opNorm _).trans
        (by rw [norm_single_eq_one, mul_one]; exact ha1 i k)
    have hb20 : 0 ≤ b2 := (abs_nonneg _).trans (hGi i k)
    have ha10 : 0 ≤ a1 := (abs_nonneg _).trans e3
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have := mul_le_mul e1 (hGi i k) (abs_nonneg _) ((abs_nonneg _).trans e1)
    have := mul_le_mul e2 e3 (abs_nonneg _) ((abs_nonneg _).trans e2)
    nlinarith
  unfold srcDiv divCol
  simp only [hgrad]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hbd i k).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  linarith

end Pointwise

/-! ### The volume of the transition collar -/

section Volume

theorem volume_real_cube_pi (s : Set ℝ) (hs : MeasurableSet s) :
    volume.real {x : R3 | ∀ j : Fin 3, x j ∈ s} = (volume.real s) ^ 3 := by
  have hpre : {x : R3 | ∀ j : Fin 3, x j ∈ s} = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => s) := by
    ext x; simp
  rw [hpre, measureReal_def, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (MeasurableSet.univ_pi fun _ => hs).nullMeasurableSet, volume_pi_pi, Fin.prod_univ_three,
    ENNReal.toReal_mul, ENNReal.toReal_mul, measureReal_def]
  ring

/-- `|Q̄_L ∖ Q_{L-4η}| ≤ 12 L² η` for `0 ≤ 4η ≤ L`. -/
theorem volume_real_collar_le {L η : ℝ} (hη : 0 ≤ η) (hηL : 4 * η ≤ L) :
    volume.real {x : R3 | (∃ j, L / 2 - 2 * η ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2} ≤
      12 * L ^ 2 * η := by
  set a := L / 2 - 2 * η
  have ha : 0 ≤ a := by simp only [a]; linarith
  have haL : a ≤ L / 2 := by simp only [a]; linarith
  set Sc := {x : R3 | ∀ j : Fin 3, x j ∈ Icc (-(L / 2)) (L / 2)}
  set So := {x : R3 | ∀ j : Fin 3, x j ∈ Ioo (-a) a}
  have heq : {x : R3 | (∃ j, a ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2} = Sc \ So := by
    ext x
    simp only [Sc, So, mem_ofPred_eq, Set.mem_sdiff, mem_Icc, mem_Ioo, not_forall, ← abs_le,
      ← abs_lt, not_lt]
    tauto
  have hsub : So ⊆ Sc := fun x hx j => by
    have h := hx j
    simp only [mem_Ioo] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hSo : MeasurableSet So := by
    have : So = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => Ioo (-a) a) := by ext x; simp [So]
    rw [this]
    exact (MeasurableSet.univ_pi fun _ => measurableSet_Ioo).preimage (by fun_prop)
  have hfin : volume Sc ≠ ⊤ := by
    have : Sc = (WithLp.ofLp) ⁻¹' (Set.univ.pi fun _ => Icc (-(L / 2)) (L / 2)) := by
      ext x; simp only [Sc, mem_ofPred_eq, mem_preimage, mem_univ_pi]
    rw [this, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (MeasurableSet.univ_pi fun _ => measurableSet_Icc).nullMeasurableSet, volume_pi_pi]
    exact ENNReal.prod_ne_top fun _ _ => by simp
  rw [heq, measureReal_sdiff hsub hSo hfin, volume_real_cube_pi _ measurableSet_Icc,
    volume_real_cube_pi _ measurableSet_Ioo, Real.volume_real_Icc, Real.volume_real_Ioo,
    max_eq_left (by linarith), max_eq_left (by linarith)]
  simp only [a]
  nlinarith [sq_nonneg η, mul_nonneg hη (mul_nonneg hη (by linarith : (0 : ℝ) ≤ 3 * L - 4 * η))]

end Volume

/-! ### The clauses shared by every gauge that fixes `∂Q_L` -/

section Clauses

open MathlibExt.Analysis.Scattering.NearConstantStability3D (GaugeWithError)

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

/-- For a cube diffeomorphism that is the identity wherever some `|x_j| ≥ L/2` and whose
push-forward error is `C⁵`-small, every clause of the gauge input except the divergence follows
as in `gauge_with_error`; the divergence clause follows from an `L¹` bound `M` on the source
divergence. -/
theorem clauses_of_gauge (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc oneMat_cont hE isAnisoElliptic_oneMat' ε)
    (D : CubeDiffeo (L + 1)) (hfix : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x)
    (hK : ∀ y ∈ D.K, ∀ i, |y i| < (L + 1 / 2) / 2) {a : ℝ}
    (hH5 : MSmall 5 a fun y => D.push (fun x => 1 + P x) y - 1) (ha : a ≤ 1 / 6)
    (hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k) {M : ℝ}
    (hM : ∀ k, ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ M) :
    (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → D.push (fun x => 1 + P x) y - 1 = 0) ∧
      (∀ y, (D.push (fun x => 1 + P x) y - 1).IsSymm) ∧
      (∀ (κ : R3) (k : Fin 3), ‖∑ i, (κ i : ℂ) *
        hatH (fun y => D.push (fun x => 1 + P x) y - 1) κ i k‖ ≤ ‖κ‖ * (L + 1) * M) ∧
      ∀ u v : H1Box3 (L + 1),
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
          h1AnisoBilin (L + 1) (fun x => 1 + (D.push (fun x => 1 + P x) x - 1)) u e = 0) →
        (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
        |h1AnisoBilin (L + 1) (fun y => D.push (fun x => 1 + P x) y - 1) u v| ≤
          liftConst (L + 1) ^ 2 * ε * ‖u‖ * ‖v‖ := by
  set H : R3 → Matrix (Fin 3) (Fin 3) ℝ := fun y => D.push (fun x => 1 + P x) y - 1 with hHdef
  have hpush : ∀ y, D.push (fun x => 1 + P x) y = 1 + H y := fun y => by simp [hHdef]
  have hKset : ∀ y, y ∉ boxSetND b3 (L + 1 / 2) → y ∉ D.K := fun y hy hyK => by
    apply hy
    rw [mem_boxSetND_iff]
    intro i
    have h := abs_lt.1 (hK y hyK i)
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
      (fun y i k => ((hH5 i k).abs_le y).trans ha)
    have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
    rw [he]; exact h
  have hgap' := gapLe_succ hL hPc hE hP0 hε hgap
  refine ⟨hH0, hsym, fun κ k => ?_, fun u v hu hv => ?_⟩
  · have hR : ∀ y, y ∉ Metric.closedBall (0 : R3) (L + 1) →
        D.push (fun x => 1 + P x) y - 1 = 0 :=
      fun y hy => hH0 y fun hb => hy (by
        rw [Metric.mem_closedBall, dist_zero_right]; exact norm_le_of_mem_boxSetND hL.le hb)
    exact norm_sum_hatH_push_le D hA1 (by linarith) hR k (hM k) κ
  · have hu' : ∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
        h1AnisoBilin (L + 1) (D.push fun x => 1 + P x) u e = 0 := by
      have he : (D.push fun x => 1 + P x) = fun y => 1 + H y := funext hpush
      rw [he]; exact hu
    have hDfix : ∀ x : R3, (∃ j, (L + 1) / 2 ≤ |x j|) → D.F x = x := fun x ⟨j, hj⟩ =>
      hfix x ⟨j, by linarith⟩
    have hPA : ∀ i j, Continuous fun x => D.push (fun x => 1 + P x) x i j := fun i j =>
      (D.contDiff_push hA1 i j).continuous
    exact abs_bilin_push_sub_one_le (pos_succ hL) (by norm_num) D hDfix hPc hE hPA hEP
      isAnisoElliptic_oneMat' hgap' hu' hv

end Clauses

/-! ### Exponent bookkeeping -/

section Exponents

/-- `(min 1 (r^{1/90}))^6 = min 1 (r^{1/15})`. -/
theorem min_rpow_pow_six {r : ℝ} (hr : 0 ≤ r) :
    (min 1 (r ^ ((1 : ℝ) / 90))) ^ 6 = min 1 (r ^ ((1 : ℝ) / 15)) := by
  have he : (r ^ ((1 : ℝ) / 90)) ^ 6 = r ^ ((1 : ℝ) / 15) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr]; norm_num
  have h0 : 0 ≤ r ^ ((1 : ℝ) / 90) := Real.rpow_nonneg hr _
  rcases le_total 1 (r ^ ((1 : ℝ) / 90)) with h | h
  · rw [min_eq_left h, one_pow, min_eq_left]
    rw [← he]; exact one_le_pow₀ h
  · rw [min_eq_right h, he, min_eq_right]
    rw [← he]; exact pow_le_one₀ h0 h

/-- `δ (ε/δ)^{1/90} ≤ ε^{1/90}` for `0 < δ ≤ 1`. -/
theorem mul_div_rpow_le {δ ε : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hε : 0 ≤ ε) :
    δ * (ε / δ) ^ ((1 : ℝ) / 90) ≤ ε ^ ((1 : ℝ) / 90) := by
  rw [Real.div_rpow hε hδ.le, mul_div_assoc', div_le_iff₀ (Real.rpow_pos_of_pos hδ _), mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hε _)
  exact (NearConstantLogStabilityFix3D.rpow90_facts hδ.le).2.2.1 hδ1

end Exponents

/-! ### The named collar input and the assembly -/

section Assembly

open MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D (GaugeWithErrorFix)

open MathlibExt.Analysis.Scattering.CollarInterpolation3D (collarW innerZ)

/-- **Named input (paper §2-§3, (3.1)).** The `C⁶` representative `w` of the corrector `v_j`
vanishes on the exterior collar when `ε = 0`, and on the inner collar of width `2η` its
derivatives of order `k ≤ 5` are at most `K δ ((ε/δ)^{1/15} + η^{6-k})` (capped at `K δ`). -/
def CollarRegularity (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ η₀ : ℝ, 0 < η₀ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
      (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
      δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
      GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
      ∀ j : Fin 3, ∃ w : R3 → ℝ, Small 6 (K * δ) w ∧
        (∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
          ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x) ∧
        (ε = 0 → ∀ x ∈ collarW L, w x = 0) ∧
        ∀ η : ℝ, 0 < η → η ≤ η₀ → ∀ k ≤ 5, ∀ x ∈ innerZ L η,
          ‖iteratedFDeriv ℝ k w x‖ ≤
            K * δ * (min 1 ((ε / δ) ^ ((1 : ℝ) / 15)) + η ^ (6 - k))

/-- The source divergence of `id + χ v` vanishes at `x` when `v` vanishes near `x` and `P = 0`
near `x`. -/
theorem srcDiv_eq_zero_of_eventually {L L' : ℝ} {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (D : CubeDiffeo L') {v : Fin 3 → R3 → ℝ} (hv2 : ∀ l, ContDiff ℝ 2 (v l))
    (hF : D.F = fun x => x + vecOf v x) (hP0 : ∀ x, x ∉ boxSetND b3 L → P x = 0) (j : Fin 3)
    {x : R3} (hx : ∃ i, L / 2 < |x i|) (hz : v j =ᶠ[𝓝 x] fun _ => 0) :
    srcDiv D (A := fun x => 1 + P x) j x = 0 := by
  have h := abs_srcDiv_le_outer D hv2 hF hP0 j (x := x) hx
  have h0 : iteratedFDeriv ℝ 2 (v j) x = 0 := by
    rw [(EventuallyEq.iteratedFDeriv ℝ hz 2).eq_of_nhds]
    simp
  rw [h0, norm_zero, mul_zero] at h
  exact abs_nonpos_iff.1 h

/-- The conclusion of `GaugeWithErrorFix` for one `P`, with constant `K`. -/
def FixConcl (L : ℝ) (hL : 0 < L) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ) (K δ ε : ℝ) : Prop :=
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

theorem FixConcl.mono {L : ℝ} {hL : 0 < L} {P : R3 → Matrix (Fin 3) (Fin 3) ℝ} {K K' δ ε : ℝ}
    (h : FixConcl L hL P K δ ε) (hK : K ≤ K') (hδ : 0 ≤ δ) (hε : 0 ≤ ε) :
    FixConcl L hL P K' δ ε := by
  obtain ⟨D, hD, H, hp, h5, h0, hs, hf, ht⟩ := h
  refine ⟨D, hD, H, hp, h5.mono (mul_le_mul_of_nonneg_right hK hδ), h0, hs, fun κ k => ?_,
    fun u v hu hv => ?_⟩
  · refine (hf κ k).trans ?_
    have := Real.rpow_nonneg hε ((1 : ℝ) / 90)
    have := norm_nonneg κ
    gcongr
  · refine (ht u v hu hv).trans ?_
    have := norm_nonneg u; have := norm_nonneg v
    gcongr

set_option maxHeartbeats 1600000 in
/-- **The boundary-fixing gauge for `ε > 0`** (paper §4, crude divergence bound). -/
theorem gauge_fix_pos {L : ℝ} (hL : 0 < L) (hCR : CollarRegularity L hL) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
        (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
        δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 < ε →
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
        FixConcl L hL P K δ ε := by
  obtain ⟨δ₁, hδ₁, η₁, hη₁, K₁, hK₁, hcr⟩ := hCR
  obtain ⟨Cχ, hCχ0, hCχ⟩ := exists_sSmall_fixCut
  set η₀ : ℝ := min η₁ (min (L / 4) 1) with hη₀def
  have hη₀ : 0 < η₀ := lt_min hη₁ (lt_min (by linarith) one_pos)
  set X : ℝ := (1 / η₀) ^ 6 + 1 with hXdef
  have hX : 0 ≤ X := by positivity
  set c' : ℝ := 64 * (Cχ * (K₁ + K₁ * X)) + 1 with hc'def
  have hc'1 : 1 ≤ c' := by have : 0 ≤ 64 * (Cχ * (K₁ + K₁ * X)) := by positivity
                           linarith
  have hc'0 : 0 < c' := by linarith
  set Λ := liftConst (L + 1)
  set KF : ℝ := (L + 1) * (12 * L ^ 2 * η₀ * (18 * (c' + 1)))
  have hKF : 0 ≤ KF := by positivity
  refine ⟨min δ₁ (1 / (10 ^ 10 * c')), lt_min hδ₁ (by positivity),
    10 ^ 9 * c' + KF + Λ ^ 2 + 1, by positivity, ?_⟩
  intro δ ε P hPc h1c hE hE1 hδ hP hP0 hε hgap
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  have hδa : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hcδ : 10 ^ 10 * (c' * δ) ≤ 1 := by
    have h := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  have hδ1 : δ ≤ 1 := by nlinarith
  have hcδ1 : c' * δ ≤ 1 := by nlinarith [mul_nonneg hc'0.le hδ0]
  choose w hw using fun j => hcr δ ε P hPc h1c hE hE1 hδa hP hP0 hε.le hgap j
  -- the scale `η = η₀ s`, `s = min 1 ((ε/δ)^{1/90})`
  set s : ℝ := if δ = 0 then 1 else min 1 ((ε / δ) ^ ((1 : ℝ) / 90)) with hsdef
  have hs0 : 0 < s := by
    simp only [hsdef]; split_ifs with h
    · exact one_pos
    · exact lt_min one_pos (Real.rpow_pos_of_pos (div_pos hε (lt_of_le_of_ne hδ0 (Ne.symm h))) _)
  have hs1 : s ≤ 1 := by
    simp only [hsdef]; split_ifs
    · exact le_rfl
    · exact min_le_left _ _
  set η : ℝ := η₀ * s with hηdef
  have hη0 : 0 < η := mul_pos hη₀ hs0
  have hηη₀ : η ≤ η₀ := by
    simp only [hηdef]; nlinarith
  have hη1 : η ≤ η₁ := hηη₀.trans (min_le_left _ _)
  have hηle1 : η ≤ 1 := hηη₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hη4 : 4 * η ≤ L := by
    have := hηη₀.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith
  have hι : 1 ≤ 1 / η := by rw [le_div_iff₀ hη0]; linarith
  set χ : R3 → ℝ := fixCut (L / 2 - η) η with hχdef
  have hχ : SSmall 6 Cχ (1 / η) χ := hCχ _ η hη0
  have hχ2 : ContDiff ℝ 2 χ := hχ.1.of_le (by simp)
  -- the collar bound, in the form needed by the Leibniz lemma
  set Z : Set R3 := {x | (∃ j, L / 2 - η - η ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2 - η}
  have hloc : ∀ x, x ∉ Z → ∀ k, 1 ≤ k → iteratedFDeriv ℝ k χ x = 0 :=
    fun x hx k hk => iteratedFDeriv_fixCut_eq_zero hη0 hx hk
  have hZ : ∀ l, ∀ x ∈ Z, ∀ k ≤ 5,
      ‖iteratedFDeriv ℝ k (w l) x‖ * (1 / η) ^ (6 - k) ≤ K₁ * δ * X := by
    intro l x hx k hk
    have hxZ : x ∈ innerZ L η := ⟨by
      obtain ⟨j, hj⟩ := hx.1; exact ⟨j, by linarith⟩, fun j => by linarith [hx.2 j]⟩
    have hb := (hw l).2.2.2 η hη0 hη1 k hk x hxZ
    have hp0 : 0 ≤ (1 / η) ^ (6 - k) := by positivity
    by_cases hd : δ = 0
    · have : ‖iteratedFDeriv ℝ k (w l) x‖ ≤ 0 := by simpa [hd] using hb
      have h0 : ‖iteratedFDeriv ℝ k (w l) x‖ = 0 := le_antisymm this (norm_nonneg _)
      rw [h0, zero_mul]; positivity
    have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hd)
    have hss : s = min 1 ((ε / δ) ^ ((1 : ℝ) / 90)) := by simp [hsdef, hd]
    have ht6 : min 1 ((ε / δ) ^ ((1 : ℝ) / 15)) = s ^ 6 := by
      rw [hss, min_rpow_pow_six (div_nonneg hε.le hδ0)]
    rw [ht6] at hb
    have hpow : (1 / η) ^ (6 - k) ≤ (1 / η) ^ 6 := pow_le_pow_right₀ hι (by omega)
    have hηk : η ^ (6 - k) * (1 / η) ^ (6 - k) = 1 := by
      rw [← mul_pow, mul_one_div_cancel hη0.ne', one_pow]
    have hs6 : s ^ 6 * (1 / η) ^ 6 = (1 / η₀) ^ 6 := by
      simp only [hηdef]; field_simp
    calc ‖iteratedFDeriv ℝ k (w l) x‖ * (1 / η) ^ (6 - k)
        ≤ K₁ * δ * (s ^ 6 + η ^ (6 - k)) * (1 / η) ^ (6 - k) :=
          mul_le_mul_of_nonneg_right hb hp0
      _ = K₁ * δ * (s ^ 6 * (1 / η) ^ (6 - k) + η ^ (6 - k) * (1 / η) ^ (6 - k)) := by ring
      _ ≤ K₁ * δ * (s ^ 6 * (1 / η) ^ 6 + 1) := by
          rw [hηk]
          have : s ^ 6 * (1 / η) ^ (6 - k) ≤ s ^ 6 * (1 / η) ^ 6 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
          have := mul_nonneg hK₁.le hδ0
          nlinarith
      _ = K₁ * δ * X := by rw [hs6]
  -- `v_l = χ w_l` is `C⁶`-small
  have hv : ∀ l, Small 6 (c' * δ) fun x => χ x * w l x := by
    intro l
    have hbd := norm_iteratedFDeriv_cut_mul_le hχ hι (hw l).1.1 (fun k hk x => (hw l).1.2 k hk x)
      hloc (hZ l) hCχ0 (by positivity) (by positivity)
    refine ⟨hχ.1.of_le (by simp) |>.mul (hw l).1.1, fun k hk x => (hbd k hk x).trans ?_⟩
    have : 64 * (Cχ * (K₁ * δ + K₁ * δ * X)) = (c' - 1) * δ := by simp only [hc'def]; ring
    rw [this]; nlinarith
  have h0 : ∀ l x, (∃ j, L / 2 ≤ |x j|) → χ x * w l x = 0 := fun l x ⟨j, hj⟩ => by
    rw [hχdef, fixCut_eq_zero hη0 ⟨j, by linarith⟩, zero_mul]
  obtain ⟨D, hF, hK, -, hGc, hb⟩ :=
    exists_cubeDiffeo (L := L) hv (by norm_num [Nat.factorial]; nlinarith) h0
  have hfix : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x := by
    intro x hx
    rw [hF]
    have : vecOf (fun l y => χ y * w l y) x = 0 := by
      ext l; rw [vecOf_apply, h0 l x hx]; rfl
    dsimp only
    rw [this, add_zero]
  have hKs : ∀ y ∈ D.K, ∀ i, |y i| < (L + 1 / 2) / 2 := fun y hy i => by
    rw [hK] at hy
    have := (mem_closedBox3_iff.1 hy) i
    linarith
  have hP5 : MSmall 5 (c' * δ) P :=
    (mSmall_of_le hP (by norm_num)).mono (by nlinarith)
  have hH5 := mSmall_push D hv hF (hGc.of_le (by norm_num))
    (fun k hk1 hk5 x => hb k hk1 (by omega) x) hP5 (by nlinarith)
  have hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k := fun i k => by
    simp only [Matrix.add_apply]
    exact contDiff_const.add ((hP i k).1.of_le (by norm_num))
  have hP1 : ∀ i k, ContDiff ℝ 1 fun x => P x i k := fun i k => (hP i k).1.of_le (by norm_num)
  have hv2 : ∀ l, ContDiff ℝ 2 fun y => χ y * w l y := fun l => (hv l).1.of_le (by norm_num)
  have hw2 : ∀ l, ContDiff ℝ 2 (w l) := fun l => (hw l).1.1.of_le (by norm_num)
  -- the divergence: zero inside and outside, `≤ B` on the collar
  set S : Set R3 := {x | (∃ j, L / 2 - 2 * η ≤ |x j|) ∧ ∀ j, |x j| ≤ L / 2}
  set B : ℝ := 9 * ((1 + δ) * (c' * δ) + δ * (1 + c' * δ))
  have hB0 : 0 ≤ B := by positivity
  have hBle : B ≤ 18 * (c' + 1) * δ := by nlinarith [mul_nonneg hc'0.le hδ0]
  have hSc : IsClosed S := by
    have hA : IsClosed {x : R3 | ∃ j : Fin 3, L / 2 - 2 * η ≤ |x j|} := by
      have : {x : R3 | ∃ j : Fin 3, L / 2 - 2 * η ≤ |x j|} =
          ⋃ j : Fin 3, {x : R3 | L / 2 - 2 * η ≤ |x j|} := by ext x; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun j =>
        isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs
    have hB : IsClosed {x : R3 | ∀ j : Fin 3, |x j| ≤ L / 2} := by
      have : {x : R3 | ∀ j : Fin 3, |x j| ≤ L / 2} = ⋂ j : Fin 3, {x : R3 | |x j| ≤ L / 2} := by
        ext x; simp
      rw [this]
      exact isClosed_iInter fun j =>
        isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) j : R3 →L[ℝ] ℝ).continuous.abs continuous_const
    exact hA.inter hB
  have hSfin : volume S < ⊤ := by
    refine lt_of_le_of_lt (measure_mono fun x hx => ?_)
      (InteriorGaugeKernelSubCube3D.isCompact_closedBox3 L).measure_lt_top
    exact mem_closedBox3_iff.2 hx.2
  have hpt : ∀ k x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ S.indicator (fun _ => B) x := by
    intro k x
    have hind0 : 0 ≤ S.indicator (fun _ => B) x := indicator_nonneg (fun _ _ => hB0) x
    by_cases h1 : ∀ j, |x j| < L / 2 - 2 * η
    · have hUs : {y : R3 | ∀ j : Fin 3, |y j| < L / 2 - 2 * η} ⊆ boxSetND b3 (L + 3 / 4) :=
        fun y hy => by
          rw [mem_boxSetND_iff]; intro i
          have h := abs_lt.1 (hy i)
          constructor <;> linarith [h.1, h.2]
      rw [srcDiv_eq_zero_of_cut hL hPc hE D hχ2 (isOpen_lt_all _) hUs
        (fun y hy => fixCut_eq_one hη0 fun j => by have := hy j; linarith) hw2 hF k
        (hw k).2.1 hA1 x h1, abs_zero]
      exact hind0
    by_cases h2 : ∃ j, L / 2 < |x j|
    · rw [srcDiv_eq_zero_of_eventually D hv2 hF hP0 k h2 ?_, abs_zero]
      · exact hind0
      · obtain ⟨j, hj⟩ := h2
        filter_upwards [(isOpen_gt_some (L / 2 - η)).mem_nhds ⟨j, by linarith⟩] with y hy
        obtain ⟨i, hi⟩ := hy
        rw [hχdef, fixCut_eq_zero hη0 ⟨i, hi.le⟩, zero_mul]
    have hxS : x ∈ S := by
      push Not at h1 h2
      exact ⟨h1, h2⟩
    rw [indicator_of_mem hxS]
    have hn1 : ∀ (f : R3 → ℝ) (y : R3), ‖fderiv ℝ f y‖ = ‖iteratedFDeriv ℝ 1 f y‖ := fun f y => by
      rw [norm_iteratedFDeriv_one]
    refine abs_srcDiv_le_gen D hv2 hF hP1 k x (a0 := δ) (a1 := δ)
      (fun i j => (hP i j).abs_le x) (fun i j => by rw [hn1]; exact (hP i j).2 1 (by norm_num) x)
      (by rw [hn1]; exact (hv k).2 1 (by norm_num) x) ((hv k).2 2 (by norm_num) x)
  have hint : ∀ k, ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ 12 * L ^ 2 * η * B := by
    intro k
    have hcont : Continuous (srcDiv D (A := fun x => 1 + P x) k) := continuous_srcDiv D hA1 k
    calc ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ ∫ x, S.indicator (fun _ => B) x := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) ?_
            (Eventually.of_forall (hpt k))
          exact (integrable_indicator_iff hSc.measurableSet).2 (integrableOn_const hSfin.ne)
      _ = volume.real S * B := by
          rw [integral_indicator_const _ hSc.measurableSet, smul_eq_mul]
      _ ≤ 12 * L ^ 2 * η * B :=
          mul_le_mul_of_nonneg_right (volume_real_collar_le hη0.le hη4) hB0
  obtain ⟨hH0, hsym, hfour, htr⟩ := clauses_of_gauge hL hPc hE hP0 hε.le hgap D hfix hKs hH5
    (by nlinarith) hA1 hint
  refine ⟨D, hfix, fun y => D.push (fun x => 1 + P x) y - 1, fun y => (add_sub_cancel _ _).symm,
    hH5.mono (by nlinarith [mul_nonneg hKF hδ0, sq_nonneg Λ, hδ0]), hH0, hsym, fun κ k => ?_,
    fun u v hu hv' => (htr u v hu hv').trans ?_⟩
  · refine (hfour κ k).trans ?_
    have hδs : δ * s ≤ ε ^ ((1 : ℝ) / 90) := by
      by_cases hd : δ = 0
      · rw [hd, zero_mul]; exact Real.rpow_nonneg hε.le _
      have hδp : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm hd)
      have hss : s ≤ (ε / δ) ^ ((1 : ℝ) / 90) := by simp only [hsdef, hd, ite_false]; exact min_le_right _ _
      exact (mul_le_mul_of_nonneg_left hss hδ0).trans (mul_div_rpow_le hδp hδ1 hε.le)
    have hκ := norm_nonneg κ
    have he := Real.rpow_nonneg hε.le ((1 : ℝ) / 90)
    have key : 12 * L ^ 2 * η * B ≤ 12 * L ^ 2 * η₀ * (18 * (c' + 1)) * ε ^ ((1 : ℝ) / 90) := by
      have h1 : η * B ≤ η₀ * (18 * (c' + 1)) * (δ * s) := by
        have : η * B ≤ η * (18 * (c' + 1) * δ) := mul_le_mul_of_nonneg_left hBle hη0.le
        simp only [hηdef] at this ⊢; nlinarith
      have h2 : η₀ * (18 * (c' + 1)) * (δ * s) ≤ η₀ * (18 * (c' + 1)) * ε ^ ((1 : ℝ) / 90) :=
        mul_le_mul_of_nonneg_left hδs (by positivity)
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity : (0 : ℝ) ≤ 12 * L ^ 2)
      nlinarith
    calc ‖κ‖ * (L + 1) * (12 * L ^ 2 * η * B)
        ≤ ‖κ‖ * (L + 1) * (12 * L ^ 2 * η₀ * (18 * (c' + 1)) * ε ^ ((1 : ℝ) / 90)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = KF * ε ^ ((1 : ℝ) / 90) * ‖κ‖ := by simp only [KF]; ring
      _ ≤ (10 ^ 9 * c' + KF + Λ ^ 2 + 1) * ε ^ ((1 : ℝ) / 90) * ‖κ‖ := by
          gcongr; nlinarith [sq_nonneg Λ]
  · have := norm_nonneg u; have := norm_nonneg v
    have h : Λ ^ 2 ≤ 10 ^ 9 * c' + KF + Λ ^ 2 + 1 := by nlinarith
    gcongr

set_option maxHeartbeats 800000 in
/-- **The boundary-fixing gauge for `ε = 0`**: the gauge of `gauge_with_error` (cutoff
`gaugeCut`, equal to `1` on `Q_{L+3/8}`) already fixes `∂Q_L`, because the corrector vanishes on
the exterior collar; and its divergence vanishes everywhere. -/
theorem gauge_fix_zero {L : ℝ} (hL : 0 < L) (hCR : CollarRegularity L hL) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
      ∀ (δ : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
        (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
        (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
        (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
        (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
        δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) →
        GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 0 →
        FixConcl L hL P K δ 0 := by
  obtain ⟨δ₁, hδ₁, η₁, -, K₁, hK₁, hcr⟩ := hCR
  obtain ⟨cg, hcg0, hcg⟩ := exists_small_cubeCut (cutA_pos hL) (cutA_lt_cutB L) 6
  set c' : ℝ := 64 * (cg * K₁) + 1 with hc'def
  have hc'1 : 1 ≤ c' := by have : 0 ≤ 64 * (cg * K₁) := by positivity
                           linarith
  have hc'0 : 0 < c' := by linarith
  set Λ := liftConst (L + 1)
  refine ⟨min δ₁ (1 / (10 ^ 10 * c')), lt_min hδ₁ (by positivity), 10 ^ 9 * c' + Λ ^ 2 + 1,
    by positivity, ?_⟩
  intro δ P hPc h1c hE hE1 hδ hP hP0 hgap
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  have hδa : δ ≤ δ₁ := hδ.trans (min_le_left _ _)
  have hcδ : 10 ^ 10 * (c' * δ) ≤ 1 := by
    have h := hδ.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h; linarith
  choose w hw using fun j => hcr δ 0 P hPc h1c hE hE1 hδa hP hP0 le_rfl hgap j
  have hwz : ∀ l, ∀ x ∈ collarW L, w l x = 0 := fun l => (hw l).2.2.1 rfl
  have hv : ∀ l, Small 6 (c' * δ) fun y => gaugeCut hL y * w l y := fun l =>
    (hcg.mul (hw l).1).mono (by
      have := mul_nonneg hK₁.le hδ0
      have := mul_nonneg hcg0 this
      simp only [hc'def]; nlinarith)
  have h0' : ∀ l x, (∃ j, (L + 7 / 16) / 2 ≤ |x j|) → gaugeCut hL x * w l x = 0 :=
    fun l x hx => by
      unfold gaugeCut; rw [cubeCut_eq_zero _ _ (by simpa [cutB] using hx), zero_mul]
  obtain ⟨D', hF, hK, -, hGc, hb⟩ :=
    exists_cubeDiffeo (L := L + 7 / 16) hv (by norm_num [Nat.factorial]; nlinarith) h0'
  have hin : ∀ x ∈ D'.K, ∀ i : Fin 3, |x i| < (L + 1) / 2 := fun x hx i => by
    rw [hK] at hx
    have := (mem_closedBox3_iff.1 hx) i
    linarith
  set D : CubeDiffeo (L + 1) := D'.shrink hin
  have hFD : D.F = fun x => x + vecOf (fun l y => gaugeCut hL y * w l y) x := hF
  have hvz : ∀ l x, (∃ j, L / 2 ≤ |x j|) → gaugeCut hL x * w l x = 0 := by
    intro l x ⟨j, hj⟩
    by_cases hall : ∀ i, |x i| ≤ (L + 1 / 2) / 2
    · rw [hwz l x ⟨⟨j, hj⟩, hall⟩, mul_zero]
    · push Not at hall
      obtain ⟨i, hi⟩ := hall
      unfold gaugeCut; rw [cubeCut_eq_zero _ _ ⟨i, by unfold cutB; linarith⟩, zero_mul]
  have hfix : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x := by
    intro x hx
    rw [hFD]
    have : vecOf (fun l y => gaugeCut hL y * w l y) x = 0 := by
      ext l; rw [vecOf_apply, hvz l x hx]; rfl
    dsimp only
    rw [this, add_zero]
  have hKs : ∀ y ∈ D.K, ∀ i, |y i| < (L + 1 / 2) / 2 := fun y hy i => by
    change y ∈ D'.K at hy
    rw [hK] at hy
    have := (mem_closedBox3_iff.1 hy) i
    linarith
  have hP5 : MSmall 5 (c' * δ) P :=
    (mSmall_of_le hP (by norm_num)).mono (by nlinarith)
  have hH5 := mSmall_push D hv hFD (hGc.of_le (by norm_num))
    (fun k hk1 hk5 x => hb k hk1 (by omega) x) hP5 (by nlinarith)
  have hA1 : ∀ i k, ContDiff ℝ 1 fun x => (1 + P x) i k := fun i k => by
    simp only [Matrix.add_apply]
    exact contDiff_const.add ((hP i k).1.of_le (by norm_num))
  have hv2 : ∀ l, ContDiff ℝ 2 fun y => gaugeCut hL y * w l y := fun l =>
    (hv l).1.of_le (by norm_num)
  have hw2 : ∀ l, ContDiff ℝ 2 (w l) := fun l => (hw l).1.1.of_le (by norm_num)
  have hzero : ∀ k x, srcDiv D (A := fun x => 1 + P x) k x = 0 := by
    intro k x
    by_cases h1 : x ∈ innerCube L
    · exact srcDiv_eq_zero_inner hL hPc hE D hw2 hFD k (hw k).2.1 hA1 x h1
    have h1' : ∃ i, cutA L ≤ |x i| := by
      have : ¬ ∀ i : Fin 3, |x i| < cutA L := h1
      push Not at this; exact this
    have h2 : ∃ i, L / 2 < |x i| := by
      obtain ⟨i, hi⟩ := h1'; exact ⟨i, by unfold cutA at hi; linarith⟩
    refine srcDiv_eq_zero_of_eventually D hv2 hFD hP0 k h2 ?_
    by_cases hB : ∃ i, cutB L < |x i|
    · filter_upwards [(isOpen_gt_some (cutB L)).mem_nhds hB] with y hy
      obtain ⟨i, hi⟩ := hy
      unfold gaugeCut; rw [cubeCut_eq_zero _ _ ⟨i, hi.le⟩, zero_mul]
    · push Not at hB
      have hx : x ∈ {y : R3 | ∃ i : Fin 3, L / 2 < |y i|} ∩
          {y : R3 | ∀ i : Fin 3, |y i| < (L + 1 / 2) / 2} :=
        ⟨h2, fun i => by have := hB i; unfold cutB at this; linarith⟩
      filter_upwards [((isOpen_gt_some (L / 2)).inter (isOpen_lt_all _)).mem_nhds hx] with y hy
      rw [hwz k y ⟨by obtain ⟨i, hi⟩ := hy.1; exact ⟨i, hi.le⟩, fun i => (hy.2 i).le⟩, mul_zero]
  have hint : ∀ k, ∫ x, |srcDiv D (A := fun x => 1 + P x) k x| ≤ 0 := fun k => by
    simp [hzero k]
  obtain ⟨hH0, hsym, hfour, htr⟩ := clauses_of_gauge hL hPc hE hP0 le_rfl hgap D hfix hKs hH5
    (by nlinarith) hA1 hint
  refine ⟨D, hfix, fun y => D.push (fun x => 1 + P x) y - 1, fun y => (add_sub_cancel _ _).symm,
    hH5.mono (by nlinarith [sq_nonneg Λ, hδ0]), hH0, hsym, fun κ k => ?_,
    fun u v hu hv' => (htr u v hu hv').trans ?_⟩
  · refine (hfour κ k).trans ?_
    rw [Real.zero_rpow (by norm_num)]; simp
  · simp

/-- **Rung T2-L4: the boundary-fixing gauge input `GaugeWithErrorFix`, from the named collar
input.** -/
theorem gauge_with_error_fix {L : ℝ} (hL : 0 < L) (hCR : CollarRegularity L hL) :
    GaugeWithErrorFix L hL := by
  obtain ⟨δp, hδp, Kp, hKp, hp⟩ := gauge_fix_pos hL hCR
  obtain ⟨δz, hδz, Kz, hKz, hz⟩ := gauge_fix_zero hL hCR
  refine ⟨min δp δz, lt_min hδp hδz, Kp + Kz, by positivity, ?_⟩
  intro δ ε P hPc h1c hE hE1 hδ hP hP0 hε hgap
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  rcases hε.eq_or_lt with h0 | hpos
  · subst h0
    exact (hz δ P hPc h1c hE hE1 (hδ.trans (min_le_right _ _)) hP hP0 hgap).mono
      (by linarith) hδ0 le_rfl
  · exact (hp δ ε P hPc h1c hE hE1 (hδ.trans (min_le_left _ _)) hP hP0 hpos hgap).mono
      (by linarith) hδ0 hε

end Assembly

/-! ### The collar input from interpolation and ray transfer (rung T2-L4b) -/

section CollarInput

open MathlibExt.Analysis.Scattering.CollarInterpolation3D

variable {L : ℝ} (hL : 0 < L) {P : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
  (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)

theorem collarW_subset (L : ℝ) : collarW L ⊆ boxSetND b3 (L + 3 / 4) := fun y hy => by
  rw [mem_boxSetND_iff]; intro i
  have h := abs_le.1 (hy.2 i)
  constructor <;> linarith [h.1, h.2]

/-- Almost every point of the closed collar lies off the half-open cube `Q_L`. -/
theorem ae_collarW_notMem (L : ℝ) :
    ∀ᵐ y ∂(volume.restrict (collarW L)), y ∉ boxSetND b3 L := by
  have hnull : volume (⋃ j : Fin 3, {y : R3 | y j = L / 2}) = 0 :=
    measure_iUnion_null fun j => BoxC2Dense3D.volume_coord_eq j _
  have h := measure_eq_zero_iff_ae_notMem.1 hnull
  filter_upwards [ae_restrict_of_ae h,
    ae_restrict_mem (isCompact_collarW L).isClosed.measurableSet] with y h1 h2 hB
  apply h1
  obtain ⟨⟨j, hj⟩, -⟩ := h2
  have hb := mem_boxSetND_iff.1 hB j
  refine mem_iUnion.2 ⟨j, ?_⟩
  show y j = L / 2
  rcases le_abs'.1 hj with h' | h' <;> linarith [hb.1, hb.2]

/-- The `L²` mass of `w` on the exterior collar is at most `‖ψ_j‖²`. -/
theorem integral_collarW_sq_le (j : Fin 3) {w : R3 → ℝ}
    (hw : ∀ᵐ x ∂(volume.restrict (boxSetND b3 (L + 3 / 4))),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 x : EuclideanSpace ℝ (Fin 4)) = jet4 w x) :
    ∫ y in collarW L, w y ^ 2 ≤ ‖gaugePsi hL hPc hE j‖ ^ 2 := by
  set ψ := gaugePsi hL hPc hE j
  have hs : MeasurableSet (collarW L) := (isCompact_collarW L).isClosed.measurableSet
  have hsub := collarW_subset L
  have hsub1 : collarW L ⊆ boxSetND b3 (L + 1) := hsub.trans (boxSetND_mono (by linarith))
  have hμ : volume.restrict (collarW L) = (μBox3 (L + 1)).restrict (collarW L) := by
    rw [Measure.restrict_restrict hs, inter_eq_left.2 hsub1]
  have h1 : ∀ᵐ y ∂(volume.restrict (collarW L)),
      ((dirCorr hL hPc hE j : H1Box3 (L + 1)).1 y : EuclideanSpace ℝ (Fin 4)) = jet4 w y :=
    ae_restrict_of_ae_restrict_of_subset hsub hw
  have h2 : ∀ᵐ y ∂(volume.restrict (collarW L)), y ∉ boxSetND b3 L →
      ((ψ.1 y : EuclideanSpace ℝ (Fin 4))) = (dirCorr hL hPc hE j).1 y := by
    rw [hμ]; exact ae_restrict_of_ae (ae_gaugePsi_eq hL hPc hE j)
  have hint : Integrable (fun y => ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2)
      (volume.restrict (collarW L)) := by
    rw [hμ]; exact (integrable_norm_sq ψ).restrict
  calc ∫ y in collarW L, w y ^ 2
      ≤ ∫ y in collarW L, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y => sq_nonneg _) hint ?_
        filter_upwards [h1, h2, ae_collarW_notMem L] with y hy1 hy2 hy3
        have hwy : w y = (ψ.1 y : EuclideanSpace ℝ (Fin 4)) 0 := by
          rw [hy2 hy3, hy1]; rfl
        rw [hwy]
        have := PiLp.norm_apply_le (ψ.1 y : EuclideanSpace ℝ (Fin 4)) 0
        rw [← sq_abs, ← Real.norm_eq_abs]
        exact pow_le_pow_left₀ (norm_nonneg _) this 2
    _ = ∫ y, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂((μBox3 (L + 1)).restrict
          (collarW L)) := by rw [hμ]
    _ ≤ ∫ y, ‖(ψ.1 y : EuclideanSpace ℝ (Fin 4))‖ ^ 2 ∂(μBox3 (L + 1)) :=
        setIntegral_le_integral (integrable_norm_sq ψ)
          (Eventually.of_forall fun y => sq_nonneg _)
    _ = ‖ψ‖ ^ 2 := (norm_sq_eq_integral ψ).symm

/-- `S^{2/5} M^{3/5} = M (S/M)^{2/5}`. -/
theorem rpow_two_fifths_aux {S M : ℝ} (hS : 0 ≤ S) (hM : 0 < M) :
    S ^ ((2 : ℝ) / 5) * M ^ ((3 : ℝ) / 5) = M * (S / M) ^ ((2 : ℝ) / 5) := by
  rw [Real.div_rpow hS hM.le]
  have hp : 0 < M ^ ((2 : ℝ) / 5) := Real.rpow_pos_of_pos hM _
  rw [mul_div_assoc', eq_div_iff hp.ne', mul_assoc, ← Real.rpow_add hM]
  norm_num
  ring

/-- **On the exterior collar the corrector is small (paper §2, Corollary).** With `t = min 1
((ε/δ)^{1/15})`, the derivatives of order `m ≤ 5` of `w` are at most `B δ t` there, from the
exterior energy bound (`‖ψ_j‖ ≤ C ε`), Lemma S and Lemma K. -/
theorem collar_bound {δ ε CS CK CK' K₁ Cψ : ℝ} (hδ0 : 0 ≤ δ) (hε : 0 ≤ ε) (hK₁ : 0 < K₁)
    (hCψ : 0 < Cψ) (hCS : 0 < CS) (hCK : 0 < CK) {w : R3 → ℝ} (hw6 : Small 6 (K₁ * δ) w)
    (hsup : ∀ x ∈ collarW L, |w x| ≤
      CS * ((Cψ * ε) ^ ((2 : ℝ) / 5) * (K₁ * δ) ^ ((3 : ℝ) / 5) + Cψ * ε))
    (hKs : ∀ (g : R3 → ℝ) (M₀ M₆ : ℝ), ContDiff ℝ 6 g →
      (∀ x ∈ collarW L, |g x| ≤ M₀) → (∀ x ∈ collarW L, ‖iteratedFDeriv ℝ 6 g x‖ ≤ M₆) →
      ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ k ≤ 5, ∀ x ∈ collarW L,
        ‖iteratedFDeriv ℝ k g x‖ * l ^ k ≤ CK * (M₀ + M₆ * l ^ 6))
    (hKf : ∀ (g : R3 → ℝ) (M₀ M₆ : ℝ), ContDiff ℝ 6 g → 0 ≤ M₀ → 0 ≤ M₆ →
      (∀ x ∈ collarW L, |g x| ≤ M₀) → (∀ x ∈ collarW L, ‖iteratedFDeriv ℝ 6 g x‖ ≤ M₆) →
      ∀ k ≤ 5, ∀ x ∈ collarW L,
        ‖iteratedFDeriv ℝ k g x‖ ≤ CK' * (M₀ ^ (1 - (k : ℝ) / 6) * M₆ ^ ((k : ℝ) / 6) + M₀)) :
    ∀ m ≤ 5, ∀ y ∈ collarW L, ‖iteratedFDeriv ℝ m w y‖ ≤
      (CK * (CS * (K₁ * (Cψ / K₁) ^ ((2 : ℝ) / 5) + Cψ) + K₁) + K₁) * δ *
        min 1 ((ε / δ) ^ ((1 : ℝ) / 15)) := by
  intro m hm y hy
  set A₀ := CS * (K₁ * (Cψ / K₁) ^ ((2 : ℝ) / 5) + Cψ) with hA₀
  set A₁ := CK * (A₀ + K₁) with hA₁
  have hA₀0 : 0 ≤ A₀ := by positivity
  have hA₁0 : 0 ≤ A₁ := by positivity
  have h6 : ∀ x, ‖iteratedFDeriv ℝ 6 w x‖ ≤ K₁ * δ := fun x => hw6.2 6 le_rfl x
  have hsmall : ‖iteratedFDeriv ℝ m w y‖ ≤ K₁ * δ := hw6.2 m (by omega) y
  rcases hδ0.eq_or_lt with hd | hd
  · subst hd
    have : ‖iteratedFDeriv ℝ m w y‖ ≤ 0 := by simpa using hsmall
    simp only [mul_zero, zero_mul]; exact this
  rcases hε.eq_or_lt with he | he
  · -- `ε = 0`: `w = 0` on the collar, so all its derivatives there vanish
    subst he
    have hz : ∀ x ∈ collarW L, |w x| ≤ 0 := fun x hx => by
      have h := hsup x hx
      rwa [mul_zero, Real.zero_rpow (by norm_num), zero_mul, add_zero, mul_zero] at h
    have h := hKf w 0 (K₁ * δ) hw6.1 le_rfl (by positivity) hz (fun x _ => h6 x) m hm y hy
    have hm6 : (1 - (m : ℝ) / 6) ≠ 0 := by
      have : (m : ℝ) ≤ 5 := by exact_mod_cast hm
      intro h0; linarith
    rw [Real.zero_rpow hm6, zero_mul, add_zero, mul_zero] at h
    rw [zero_div, Real.zero_rpow (by norm_num), min_eq_right zero_le_one, mul_zero]
    exact h
  set r := ε / δ with hr
  have hr0 : 0 < r := div_pos he hd
  rcases le_or_gt 1 r with hr1 | hr1
  · -- `ε ≥ δ`: the `C⁶` bound is enough
    have h1 : 1 ≤ r ^ ((1 : ℝ) / 15) := Real.one_le_rpow hr1 (by norm_num)
    rw [min_eq_left h1, mul_one]
    refine hsmall.trans (mul_le_mul_of_nonneg_right ?_ hδ0)
    linarith
  -- `ε < δ`: `ρ = r^{1/15}`, `ε = δ ρ^{15}`, `sup |w| ≤ A₀ δ ρ⁶`
  set ρ := r ^ ((1 : ℝ) / 15) with hρ
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hr0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one hr0.le hr1.le (by norm_num)
  have hρ15 : ρ ^ 15 = r := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hρ6 : r ^ ((2 : ℝ) / 5) = ρ ^ 6 := by
    rw [hρ, ← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; norm_num
  have hερ : ε = δ * ρ ^ 15 := by rw [hρ15, hr]; field_simp
  rw [min_eq_right hρ1]
  have hM : 0 < K₁ * δ := mul_pos hK₁ hd
  have hsup' : ∀ x ∈ collarW L, |w x| ≤ A₀ * δ * ρ ^ 6 := by
    intro x hx
    refine (hsup x hx).trans ?_
    rw [rpow_two_fifths_aux (by positivity) hM]
    have hq : Cψ * ε / (K₁ * δ) = Cψ / K₁ * r := by rw [hr]; field_simp
    rw [hq, Real.mul_rpow (by positivity) hr0.le, hρ6]
    have h15 : ρ ^ 15 ≤ ρ ^ 6 := pow_le_pow_of_le_one hρ0.le hρ1 (by norm_num)
    have : Cψ * ε ≤ Cψ * δ * ρ ^ 6 := by
      rw [hερ]; nlinarith [mul_pos hCψ hd]
    have : K₁ * δ * ((Cψ / K₁) ^ ((2 : ℝ) / 5) * ρ ^ 6) + Cψ * ε ≤
        (K₁ * (Cψ / K₁) ^ ((2 : ℝ) / 5) + Cψ) * δ * ρ ^ 6 := by nlinarith
    calc CS * (K₁ * δ * ((Cψ / K₁) ^ ((2 : ℝ) / 5) * ρ ^ 6) + Cψ * ε)
        ≤ CS * ((K₁ * (Cψ / K₁) ^ ((2 : ℝ) / 5) + Cψ) * δ * ρ ^ 6) :=
          mul_le_mul_of_nonneg_left this hCS.le
      _ = A₀ * δ * ρ ^ 6 := by rw [hA₀]; ring
  have h := hKs w (A₀ * δ * ρ ^ 6) (K₁ * δ) hw6.1 hsup' (fun x _ => h6 x) ρ hρ0 hρ1 m hm y hy
  have hsplit : ρ ^ 6 = ρ ^ m * ρ ^ (6 - m) := by rw [← pow_add]; congr 1; omega
  have h' : ‖iteratedFDeriv ℝ m w y‖ * ρ ^ m ≤ A₁ * δ * ρ ^ (6 - m) * ρ ^ m := by
    refine h.trans (le_of_eq ?_)
    rw [hA₁, hsplit]; ring
  have hpm : 0 < ρ ^ m := pow_pos hρ0 m
  have h'' := le_of_mul_le_mul_right h' hpm
  have hpow : ρ ^ (6 - m) ≤ ρ := by
    calc ρ ^ (6 - m) ≤ ρ ^ 1 := pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
      _ = ρ := pow_one ρ
  calc ‖iteratedFDeriv ℝ m w y‖ ≤ A₁ * δ * ρ ^ (6 - m) := h''
    _ ≤ A₁ * δ * ρ := mul_le_mul_of_nonneg_left hpow (by positivity)
    _ ≤ (A₁ + K₁) * δ * ρ := by nlinarith [mul_pos hd hρ0]

omit hL hPc hE in
set_option maxHeartbeats 800000 in
/-- **Rung T2-L4b: the named collar input holds**, from `GaugeRegularity` (proved in
`GaugeRegularityAssembly3D`), the exterior energy bound, Lemma S, Lemma K and ray transfer. -/
theorem collarRegularity {L : ℝ} (hL : 0 < L) : CollarRegularity L hL := by
  obtain ⟨δ₁, hδ₁, K₁, hK₁, hreg⟩ := GaugeRegularityAssembly3D.gaugeRegularity L hL
  obtain ⟨CS, hCS, hS⟩ := sup_le_of_sq_integral hL
  obtain ⟨CK, hCK, hKs⟩ := norm_iteratedFDeriv_mul_pow_le hL
  obtain ⟨CK', -, hKf⟩ := norm_iteratedFDeriv_le_interp hL
  set Nc : ℝ := ∑ j : Fin 3, ‖embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)‖
  have hNc0 : 0 ≤ Nc := Finset.sum_nonneg fun _ _ => norm_nonneg _
  set Λ := liftConst (L + 1)
  have hΛ := liftConst_pos (L + 1)
  set Cψ : ℝ := (1 + (L + 1) ^ 2 / 12) * (Λ * Nc) + 1 with hCψdef
  have hCψ : 0 < Cψ := by positivity
  set B : ℝ := CK * (CS * (K₁ * (Cψ / K₁) ^ ((2 : ℝ) / 5) + Cψ) + K₁) + K₁ with hBdef
  have hB0 : 0 ≤ B := by positivity
  set K : ℝ := 6 * B + 6 ^ 6 * K₁ + K₁ + 1 with hKdef
  refine ⟨δ₁, hδ₁, min (1 / 64) (L / 16), by positivity, K, by positivity, ?_⟩
  intro δ ε P hPc h1c hE hE1 hδ hP hP0 hε hgap j
  obtain ⟨w, hw6, hwa⟩ := hreg δ P hPc hE hδ hP hP0 j
  have hδ0 : 0 ≤ δ := (hP 0 0).nonneg
  -- the exterior energy bound `‖ψ_j‖ ≤ Cψ ε`
  have hψ : ‖gaugePsi hL hPc hE j‖ ≤ Cψ * ε := by
    have h := norm_gaugePsi_le hL hPc hE hP0 hε hgap j
    have hY : ‖restrH1 (lt_succ L).le hL (dirCoord hL hPc hE j)‖ ≤ Λ * Nc := by
      refine (norm_restrH1_le _ hL _).trans ?_
      have h := norm_lift_le (pos_succ hL) (by norm_num : (0 : ℝ) < 1 / 2) hPc hE
        (embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j))
      refine h.trans (mul_le_mul_of_nonneg_left ?_ hΛ.le)
      exact Finset.single_le_sum (f := fun j : Fin 3 =>
        ‖embH1 (L + 1) (pos_succ hL) (coordFn j) (contDiff_coordFn j)‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ j)
    refine h.trans ?_
    have := mul_le_mul_of_nonneg_left hY (by positivity : (0 : ℝ) ≤ (1 + (L + 1) ^ 2 / 12) * ε)
    nlinarith [mul_nonneg hε (by positivity : (0 : ℝ) ≤ (1 + (L + 1) ^ 2 / 12) * (Λ * Nc))]
  have hL2 : ∫ y in collarW L, w y ^ 2 ≤ (Cψ * ε) ^ 2 :=
    (integral_collarW_sq_le hL hPc hE j hwa).trans
      (pow_le_pow_left₀ (norm_nonneg _) hψ 2)
  have hfd : ∀ z, ‖fderiv ℝ w z‖ ≤ K₁ * δ := fun z => by
    rw [← norm_iteratedFDeriv_one]; exact hw6.2 1 (by norm_num) z
  have hlip : ∀ x ∈ collarW L, ∀ y ∈ collarW L, |w x - w y| ≤ K₁ * δ * ‖x - y‖ :=
    fun x _ y _ => by
      have h := convex_univ.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := w)
        (fun z _ => (hw6.1.differentiable (by norm_num)) z) (fun z _ => hfd z)
        (mem_univ y) (mem_univ x)
      rwa [Real.norm_eq_abs] at h
  have hintg : IntegrableOn (fun x => w x ^ 2) (collarW L) :=
    (hw6.1.continuous.pow 2).continuousOn.integrableOn_compact (isCompact_collarW L)
  have hsup := hS w (K₁ * δ) (Cψ * ε) (by positivity) (by positivity) hlip hintg hL2
  have hcol := collar_bound hδ0 hε hK₁ hCψ hCS hCK hw6 hsup hKs hKf
  refine ⟨w, hw6.mono (mul_le_mul_of_nonneg_right (by linarith) hδ0), hwa, ?_, ?_⟩
  · intro h0 x hx
    have h := hsup x hx
    rw [h0, mul_zero, Real.zero_rpow (by norm_num), zero_mul, add_zero, mul_zero] at h
    exact abs_nonpos_iff.1 h
  · intro η hη0 hη k hk x hx
    set t := min 1 ((ε / δ) ^ ((1 : ℝ) / 15)) with ht
    have ht0 : 0 ≤ t := le_min zero_le_one (Real.rpow_nonneg (div_nonneg hε hδ0) _)
    obtain ⟨hx', -, -⟩ := ray_geometry hL hη0 hη hx
    have hray := norm_iteratedFDeriv_le_ray hL hη0 hη hx hw6.1 (K := K₁ * δ)
      (fun y _ => hw6.2 6 le_rfl y) k (by omega)
    set d := 3 * Real.sqrt 3 * η with hd
    have hη1 : η ≤ 1 / 64 := hη.trans (min_le_left _ _)
    have hd0 : 0 ≤ d := by positivity
    have hd6 : d ≤ 6 * η := by
      have := sqrt_three_le_two; simp only [hd]; nlinarith
    have hd1 : d ≤ 1 := by linarith
    have hsum : ∑ l ∈ Finset.range (6 - k),
        ‖iteratedFDeriv ℝ (k + l) w (((L / 2 + η) / supAbs x) • x)‖ * d ^ l ≤ 6 * (B * δ * t) := by
      have hterm : ∀ l ∈ Finset.range (6 - k),
          ‖iteratedFDeriv ℝ (k + l) w (((L / 2 + η) / supAbs x) • x)‖ * d ^ l ≤ B * δ * t := by
        intro l hl
        have hl' := Finset.mem_range.1 hl
        have h1 := hcol (k + l) (by omega) _ hx'
        have h2 : d ^ l ≤ 1 := pow_le_one₀ hd0 hd1
        calc _ ≤ B * δ * t * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = B * δ * t := mul_one _
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have : ((6 - k : ℕ) : ℝ) ≤ 6 := by exact_mod_cast Nat.sub_le 6 k
      exact mul_le_mul_of_nonneg_right this (by positivity)
    have hdpow : d ^ (6 - k) ≤ 6 ^ 6 * η ^ (6 - k) := by
      calc d ^ (6 - k) ≤ (6 * η) ^ (6 - k) := pow_le_pow_left₀ hd0 hd6 _
        _ = 6 ^ (6 - k) * η ^ (6 - k) := mul_pow _ _ _
        _ ≤ 6 ^ 6 * η ^ (6 - k) := mul_le_mul_of_nonneg_right
            (pow_le_pow_right₀ (by norm_num) (Nat.sub_le 6 k)) (by positivity)
    have hηp : 0 ≤ η ^ (6 - k) := by positivity
    calc ‖iteratedFDeriv ℝ k w x‖ ≤ 6 * (B * δ * t) + K₁ * δ * d ^ (6 - k) :=
          hray.trans (add_le_add hsum le_rfl)
      _ ≤ 6 * (B * δ * t) + K₁ * δ * (6 ^ 6 * η ^ (6 - k)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hdpow (by positivity))
      _ ≤ K * δ * (t + η ^ (6 - k)) := by
          simp only [hKdef]
          have h1 : 0 ≤ δ * t := mul_nonneg hδ0 ht0
          have h2 : 0 ≤ δ * η ^ (6 - k) := mul_nonneg hδ0 hηp
          nlinarith [mul_nonneg hB0 h1, mul_nonneg hK₁.le h2, mul_nonneg hK₁.le h1,
            mul_nonneg hB0 h2]

end CollarInput

/-! ### The theorem (rung T2-L5) -/

section Final

open MathlibExt.Analysis.Scattering.NearConstantLogStabilityFix3D (log_stability_fix)
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D (frobSq)

/-- **Logarithmic stability near the identity with a gauge that fixes the measured cube
(Theorem B, unconditional).** For every `C¹⁸`-small symmetric perturbation `P` supported in `Q_L`
whose weak DtN data on `Q_L` are `ε`-close to those of `1`, there is a `C⁶` change of
coordinates `D`, the identity wherever some `|x_j| ≥ L/2` (so it fixes `∂Q_L` pointwise and maps
`Q_L` onto itself), with `ε = 0 ⇒ D_*(1 + P) = 1` and, for `ε < 1`,
`∫ |D_*(1 + P) - 1|² ≤ C ε^{1/90} + C δ² / log(1/ε)⁵`. -/
theorem log_stability_fix_uncond {L : ℝ} (hL : 0 < L) :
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
            C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) :=
  log_stability_fix hL (gauge_with_error_fix hL (collarRegularity hL))

end Final

end MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D
