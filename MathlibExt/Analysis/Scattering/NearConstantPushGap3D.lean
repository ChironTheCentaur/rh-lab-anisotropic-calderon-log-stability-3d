/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
public import MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
public import MathlibExt.Analysis.Scattering.NearConstantFourier3D
public import MathlibExt.Analysis.Scattering.BoxC2Dense3D

/-!
# The data gap after a change of coordinates, and the divergence of the pushed conductivity

Steps 9 and 10 of rung A2 (the gauge step) toward log stability for the anisotropic Calderón
problem near the identity. Everything here is generic in a diffeomorphism `D : CubeDiffeo L'`;
the assembly plugs in its own `D`.

## Step 10: gauge transfer

* `dtnGap_push`: if `D` fixes every point with some `L/2 ≤ |x j|`, then pushing `A` forward by `D`
  does not change the data gap against any `B`, on all of `H¹(Q_L)`. (Equal `C²` data from
  `hasEqual_push`, continuity of the pairing, and `C²` density `boxC2Dense`.)
* `abs_bilin_push_sub_le`: for a `D.push A`-solution `u` and a `B`-solution `v`,
  `|∫ (D.push A - B) ∇u · ∇v| ≤ ε ‖u‖ ‖v‖` whenever the data gap of `(A, B)` is `≤ ε`.
  `abs_bilin_push_sub_one_le` is the case `B = 1`, `H = D.push A - 1`.

## Step 9: the divergence error (Piola)

* `divFree_push_on`: if the columns `A ∇F_j` are weakly divergence free on an open set `U`
  (i.e. `F_j` is `A`-harmonic there), then column `j` of `D.push A` is weakly divergence free on
  `D.F '' U`.
* `divCol`: the pointwise column divergence `h_k = Σ_i ∂_i H_ik`.
  `divCol_push_sub_eq_zero`: `div (D.push A - 1) = 0` pointwise on `D.F '' U`.
* `integral_divCol_eq_zero`: `∫ div H = 0` for a compactly supported `C¹` field.
* `norm_sum_hatH_le`: `|Σ_i κ_i Ĥ_ik(κ)| ≤ |κ| ∫ |x| |h_k(x)|`, and
  `norm_sum_hatH_le_of_ball`: `≤ |κ| R ∫ |h_k|` when `H = 0` off the ball of radius `R`. The error
  term is the explicit `L¹` quantity `∫ |h_k|`; its smallness is supplied by the assembly.

Status: paper proof with one independent read, not refereed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module Complex
open scoped ENNReal NNReal ContDiff RealInnerProductSpace Matrix Topology

namespace MathlibExt.Analysis.Scattering.NearConstantPushGap3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantLocalUniqueness3D
open MathlibExt.Analysis.Scattering.NearConstantCoordinates3D
open MathlibExt.Analysis.Scattering.NearConstantCorrector3D
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.BoxC2Dense3D

local notation "R3" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞" => fun i : Fin 3 => (EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin 3))

/-! ### Step 10a: the gap does not see the change of coordinates -/

/-- **Gauge transfer for the gap.** A diffeomorphism fixing every point with some
`L/2 ≤ |x j|` does not change the data gap against any `B`, for all `g h ∈ H¹(Q_L)`. -/
theorem dtnGap_push {L L' c C : ℝ} (hL : 0 < L) (hc : 0 < c) (D : CubeDiffeo L')
    (hD : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) {A B : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hPA : ∀ i j, Continuous fun x => D.push A x i j) (hEP : IsAnisoElliptic c C (D.push A))
    (hB : ∀ i j, Continuous fun x => B x i j) (hEB : IsAnisoElliptic c C B) (g h : H1Box3 L) :
    dtnGap hL hc hPA hB hEP hEB g h = dtnGap hL hc hA hB hE hEB g h := by
  have h0 := dtnGap_eq_zero_of_hasEqual hL hc hPA hA hEP hE (boxC2Dense L hL)
    (hasEqual_push hL hc D hD hA hE hPA hEP) g h
  unfold dtnGap at *
  linarith

/-- The pushed data are `ε`-close to `B`'s whenever `A`'s are. -/
theorem gapLe_push {L L' c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) (D : CubeDiffeo L')
    (hD : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) {A B : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hPA : ∀ i j, Continuous fun x => D.push A x i j) (hEP : IsAnisoElliptic c C (D.push A))
    (hB : ∀ i j, Continuous fun x => B x i j) (hEB : IsAnisoElliptic c C B)
    (hgap : GapLe hL hc hA hB hE hEB ε) : GapLe hL hc hPA hB hEP hEB ε := fun g h => by
  rw [dtnGap_push hL hc D hD hA hE hPA hEP hB hEB]
  exact hgap g h

/-! ### Step 10b: the transfer bound -/

/-- **Transfer bound.** For a `D.push A`-solution `u` and a `B`-solution `v` on `Q_L`,
`|∫ (D.push A - B) ∇u · ∇v| ≤ ε ‖u‖ ‖v‖` (full `H¹` norms) whenever the data gap of `(A, B)`
is at most `ε`. -/
theorem abs_bilin_push_sub_le {L L' c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) (D : CubeDiffeo L')
    (hD : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) {A B : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hPA : ∀ i j, Continuous fun x => D.push A x i j) (hEP : IsAnisoElliptic c C (D.push A))
    (hB : ∀ i j, Continuous fun x => B x i j) (hEB : IsAnisoElliptic c C B)
    (hgap : GapLe hL hc hA hB hE hEB ε) {u v : H1Box3 L}
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (D.push A) u e = 0)
    (hv : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L B v e = 0) :
    |h1AnisoBilin L (fun x => D.push A x - B x) u v| ≤ ε * ‖u‖ * ‖v‖ := by
  rw [← dtnGap_of_solutions' hL hc hPA hB hEP hEB hu hv,
    dtnGap_push hL hc D hD hA hE hPA hEP hB hEB]
  exact hgap u v

/-- The constant identity conductivity. -/
def oneMat : AnisoMatR 3 := fun _ => 1

theorem continuous_oneMat : ∀ i j : Fin 3, Continuous fun x => oneMat x i j :=
  fun _ _ => continuous_const

/-- The case `B = 1`: with `H = D.push A - 1`, a `(1 + H)`-solution `u` and a harmonic `v`
satisfy `|∫ H ∇u · ∇v| ≤ ε ‖u‖ ‖v‖`. -/
theorem abs_bilin_push_sub_one_le {L L' c C ε : ℝ} (hL : 0 < L) (hc : 0 < c) (D : CubeDiffeo L')
    (hD : ∀ x : R3, (∃ j, L / 2 ≤ |x j|) → D.F x = x) {A : AnisoMatR 3}
    (hA : ∀ i j, Continuous fun x => A x i j) (hE : IsAnisoElliptic c C A)
    (hPA : ∀ i j, Continuous fun x => D.push A x i j) (hEP : IsAnisoElliptic c C (D.push A))
    (hE1 : IsAnisoElliptic c C oneMat)
    (hgap : GapLe hL hc hA continuous_oneMat hE hE1 ε) {u v : H1Box3 L}
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L (D.push A) u e = 0)
    (hv : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L oneMat v e = 0) :
    |h1AnisoBilin L (fun x => D.push A x - 1) u v| ≤ ε * ‖u‖ * ‖v‖ :=
  abs_bilin_push_sub_le hL hc D hD hA hE hPA hEP continuous_oneMat hE1 hgap hu hv

/-! ### Step 9: the Piola divergence on an open set -/

/-- A `C¹` field that is weakly divergence free on an open set `U` is so against `C¹` test
functions supported in `U`. -/
theorem weak_div_on {q : Fin 3 → R3 → ℝ} (hq : ∀ i, ContDiff ℝ 1 (q i)) {U : Set R3}
    (hU : IsOpen U)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ x, q i x * gradVec φ x i = 0)
    {ψ : R3 → ℝ} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) (hψU : tsupport ψ ⊆ U) :
    ∑ i, ∫ x, q i x * gradVec ψ x i = 0 := by
  have hdc : ∀ i, Continuous fun x => fderiv ℝ (q i) x (𝐞 i) := fun i =>
    ((hq i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  have ibp : ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      ∑ i, ∫ x, q i x * gradVec φ x i = -∫ x, φ x * ∑ i, fderiv ℝ (q i) x (𝐞 i) := by
    intro φ hφ hφc
    have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
    have i1 : ∀ i, Integrable fun x => fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
    have h1 : ∀ i, ∫ x, q i x * gradVec φ x i = -∫ x, fderiv ℝ (q i) x (𝐞 i) * φ x := fun i =>
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (i1 i)
        (((hq i).continuous.mul (hφd i)).integrable_of_hasCompactSupport
          (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
        (((hq i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
        (fun x _ => (hq i).differentiable (by norm_num) x)
        (fun x _ => hφ.differentiable (by norm_num) x)
    simp only [h1, Finset.sum_neg_distrib]
    rw [← integral_finsetSum _ fun i _ => i1 i]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hz := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (f := fun x => ∑ i, fderiv ℝ (q i) x (𝐞 i))
    ((continuous_finsetSum _ fun i _ => hdc i).locallyIntegrable.locallyIntegrableOn _)
    fun φ hφ hφc hφU => by
      have h1 := ibp φ (hφ.of_le (by simp)) hφc
      rw [h φ hφ hφc hφU] at h1
      simpa using h1.symm
  rw [ibp ψ hψ hψc, neg_eq_zero]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hz] with x hx
  by_cases hxU : x ∈ U
  · simp [hx hxU]
  · have : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h' => hxU (hψU h')
    simp [this]

/-- **Piola on an open set (paper §3b).** If `div (A ∇F_j) = 0` weakly on an open set `U`
(the coordinate function `F_j` is `A`-harmonic there), then column `j` of `D.push A` is weakly
divergence free on `D.F '' U`. -/
theorem divFree_push_on {L : ℝ} (D : CubeDiffeo L) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) (j : Fin 3) {U : Set R3} (hU : IsOpen U)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ x, (∑ k, A x i k * D.jac x j k) * gradVec φ x i = 0)
    {φ : R3 → ℝ} (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφU : tsupport φ ⊆ D.F '' U) :
    ∑ i, ∫ y, D.push A y i j * gradVec φ y i = 0 := by
  have hq : ∀ i, ContDiff ℝ 1 fun x => ∑ k, A x i k * D.jac x j k := fun i =>
    ContDiff.sum fun k _ => (hA i k).mul ((D.contDiff_jac j k).of_le (by norm_num))
  let e : R3 ≃ₜ R3 := ⟨⟨D.F, D.G, D.left_inv, D.right_inv⟩, D.smooth_F.continuous,
    D.smooth_G.continuous⟩
  have hψ : ContDiff ℝ 1 (φ ∘ D.F) := hφ.comp (D.smooth_F.of_le (by norm_num))
  have hψc : HasCompactSupport (φ ∘ D.F) := hφc.comp_homeomorph e
  have hψU : tsupport (φ ∘ D.F) ⊆ U := by
    refine (tsupport_comp_subset_preimage φ D.smooth_F.continuous).trans fun x hx => ?_
    obtain ⟨x', hx', hxx⟩ := hφU hx
    rwa [← e.injective hxx]
  have h0 := weak_div_on hq hU h hψ hψc hψU
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
  have i1 : ∀ i, Integrable fun y => D.push A y i j * gradVec φ y i := fun i =>
    ((D.contDiff_push hA i j).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have i2 : ∀ i, Integrable fun x => (∑ k, A x i k * D.jac x j k) * gradVec (φ ∘ D.F) x i :=
    fun i => ((hq i).continuous.mul
      (continuous_gradVec_coord_h1 hψ i)).integrable_of_hasCompactSupport
      (hψc.fderiv_apply (𝕜 := ℝ) _).mul_left
  rw [← integral_finsetSum _ fun i _ => i1 i]
  rw [← integral_finsetSum _ fun i _ => i2 i] at h0
  have hcv := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure R3)
    MeasurableSet.univ (f := D.F) (f' := fderiv ℝ D.F)
    (fun x _ => (D.differentiable_F x).hasFDerivAt.hasFDerivWithinAt) e.injective.injOn
    (fun y => ∑ i, D.push A y i j * gradVec φ y i)
  have hr : range D.F = univ := e.surjective.range_eq
  rw [image_univ, hr, Measure.restrict_univ] at hcv
  rw [hcv, ← h0]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have hgrad : ∀ i, gradVec (φ ∘ D.F) x i = ∑ k, gradVec φ (D.F x) k * D.jac x k i := by
    intro i
    have hc := ((hφ.differentiable (by norm_num) (D.F x)).hasFDerivAt.comp x
      (D.differentiable_F x).hasFDerivAt).fderiv
    rw [gradVec, hc, ContinuousLinearMap.comp_apply]
    set w := fderiv ℝ D.F x (EuclideanSpace.single i 1) with hw
    have hw' : w = ∑ k, D.jac x k i • 𝐞 k := by
      ext l
      simp only [D.jac_apply, ← hw]
      fin_cases l <;> simp [Fin.sum_univ_three]
    rw [hw', map_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hdet : |(fderiv ℝ D.F x).det| = |(D.jac x).det| := by
    rw [CubeDiffeo.jac, clmToMat_det_eq]
  have hd := abs_pos.2 (D.det_jac_ne x)
  simp only [smul_eq_mul, hdet, D.push_F, pushforwardMatAt, hgrad, Matrix.smul_apply,
    Matrix.mul_apply, Matrix.transpose_apply]
  generalize |(D.jac x).det| = t at hd
  have ht : ∀ a, t * (t⁻¹ * a) = a := fun a => by rw [← mul_assoc, mul_inv_cancel₀ hd.ne', one_mul]
  rw [Finset.mul_sum]
  simp only [mul_assoc, ht, Fin.sum_univ_three]
  ring

/-! ### The pointwise column divergence -/

/-- The column divergence `h_k(x) = Σ_i ∂_i H_ik(x)`. -/
def divCol (H : R3 → Matrix (Fin 3) (Fin 3) ℝ) (k : Fin 3) (x : R3) : ℝ :=
  ∑ i, gradVec (fun y => H y i k) x i

theorem continuous_divCol {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j) (k : Fin 3) : Continuous (divCol H k) :=
  continuous_finsetSum _ fun i _ => continuous_gradVec_coord_h1 (hH i k) i

/-- Weak form of the column divergence: `Σ_i ∫ H_ik ∂_i φ = -∫ φ h_k`. -/
theorem sum_integral_eq_neg_divCol {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j) (k : Fin 3) {φ : R3 → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, H x i k * gradVec φ x i = -∫ x, φ x * divCol H k x := by
  have hdc : ∀ i, Continuous fun x => gradVec (fun y => H y i k) x i := fun i =>
    continuous_gradVec_coord_h1 (hH i k) i
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
  have i1 : ∀ i, Integrable fun x => gradVec (fun y => H y i k) x i * φ x := fun i =>
    ((hdc i).mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have h1 : ∀ i, ∫ x, H x i k * gradVec φ x i =
      -∫ x, gradVec (fun y => H y i k) x i * φ x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (i1 i)
      (((hH i k).continuous.mul (hφd i)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      (((hH i k).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (hH i k).differentiable (by norm_num) x)
      (fun x _ => hφ.differentiable (by norm_num) x)
  simp only [h1, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => i1 i]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [divCol, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A `C¹` field weakly divergence free on an open set `V` has zero pointwise divergence on `V`. -/
theorem divCol_eq_zero_on {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j) (k : Fin 3) {V : Set R3} (hV : IsOpen V)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ V →
      ∑ i, ∫ x, H x i k * gradVec φ x i = 0) :
    ∀ x ∈ V, divCol H k x = 0 := by
  have hz := hV.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (f := divCol H k)
    ((continuous_divCol hH k).locallyIntegrable.locallyIntegrableOn _)
    fun φ hφ hφc hφV => by
      have h1 := sum_integral_eq_neg_divCol hH k (hφ.of_le (by simp)) hφc
      rw [h φ (hφ.of_le (by simp)) hφc hφV] at h1
      simpa using h1.symm
  have hae : divCol H k =ᵐ[volume.restrict V] fun _ => 0 := by
    rw [EventuallyEq, ae_restrict_iff' hV.measurableSet]
    filter_upwards [hz] with x hx hxV using hx hxV
  exact fun x hx => Measure.eqOn_open_of_ae_eq hae hV (continuous_divCol hH k).continuousOn
    continuousOn_const hx

/-- `div (D.push A - 1) = 0` pointwise on `D.F '' U` when the coordinates are `A`-harmonic on
`U` (paper §3b, first half). -/
theorem divCol_push_sub_eq_zero {L : ℝ} (D : CubeDiffeo L) {A : AnisoMatR 3}
    (hA : ∀ i j, ContDiff ℝ 1 fun x => A x i j) (k : Fin 3) {U : Set R3} (hU : IsOpen U)
    (h : ∀ φ : R3 → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∑ i, ∫ x, (∑ l, A x i l * D.jac x k l) * gradVec φ x i = 0) :
    ∀ y ∈ D.F '' U, divCol (fun y => D.push A y - 1) k y = 0 := by
  have hH : ∀ i j, ContDiff ℝ 1 fun x => (D.push A x - 1) i j := fun i j => by
    simp only [Matrix.sub_apply]
    exact (D.contDiff_push hA i j).sub contDiff_const
  have hV : IsOpen (D.F '' U) := by
    have : D.F '' U = D.G ⁻¹' U := by
      ext y
      exact ⟨fun ⟨x, hx, hxy⟩ => by rw [← hxy, Set.mem_preimage, D.left_inv]; exact hx,
        fun hy => ⟨D.G y, hy, D.right_inv y⟩⟩
    rw [this]
    exact hU.preimage D.smooth_G.continuous
  refine divCol_eq_zero_on hH k hV fun φ hφ hφc hφV => ?_
  have h1 := divFree_push_on D hA k hU h hφ hφc hφV
  have hφd : ∀ i, Continuous fun x => gradVec φ x i := continuous_gradVec_coord_h1 hφ
  have hint : ∀ i, Integrable fun y => (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * gradVec φ y i :=
    fun i => (continuous_const.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  have hint2 : ∀ i, Integrable fun y => D.push A y i k * gradVec φ y i := fun i =>
    ((D.contDiff_push hA i k).continuous.mul (hφd i)).integrable_of_hasCompactSupport
      (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left
  -- the constant column contributes `∫ ∂_k φ = 0`
  have h2 : ∑ i, ∫ y, (1 : Matrix (Fin 3) (Fin 3) ℝ) i k * gradVec φ y i = 0 := by
    have := sum_integral_eq_neg_divCol (H := fun _ => (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun i j => contDiff_const) k hφ hφc
    rw [this]
    simp [divCol, gradVec]
  simp only [Matrix.sub_apply, sub_mul]
  simp only [fun i => integral_sub (hint2 i) (hint i), Finset.sum_sub_distrib, h1, h2, sub_zero]

/-! ### `∫ div H = 0`, and the Fourier bound -/

/-- `∫ ∂_i f = 0` for a compactly supported `C¹` function. -/
theorem integral_gradVec_eq_zero {f : R3 → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f)
    (i : Fin 3) : ∫ x, gradVec f x i = 0 := by
  have i1 : Integrable fun x => fderiv ℝ f x (EuclideanSpace.single i 1) * (1 : ℝ) := by
    simpa [gradVec] using (continuous_gradVec_coord_h1 hf i).integrable_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) _)
  have i2 : Integrable fun x => f x *
      fderiv ℝ (fun _ : R3 => (1 : ℝ)) x (EuclideanSpace.single i 1) := by simp
  have i3 : Integrable fun x => f x * (1 : ℝ) := by
    simpa using hf.continuous.integrable_of_hasCompactSupport hfc
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℝ) (μ := volume)
    i1 i2 i3 (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => differentiableAt_const _)
  have hz : ∀ x : R3, fderiv ℝ (fun _ : R3 => (1 : ℝ)) x = 0 := fun x => by simp
  simp only [hz, mul_one] at h
  simp only [zero_apply, mul_zero, integral_zero] at h
  unfold gradVec
  linarith

/-- `∫ h_k = 0` for a compactly supported `C¹` field (paper §3c). -/
theorem integral_divCol_eq_zero {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
    (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j)
    (hHc : ∀ i j, HasCompactSupport fun x => H x i j) (k : Fin 3) :
    ∫ x, divCol H k x = 0 := by
  unfold divCol
  rw [integral_finsetSum _ fun i _ => (continuous_gradVec_coord_h1 (hH i k) i
    ).integrable_of_hasCompactSupport ((hHc i k).fderiv_apply (𝕜 := ℝ) _)]
  exact Finset.sum_eq_zero fun i _ => integral_gradVec_eq_zero (hH i k) (hHc i k) i

/-- The weak equation `div F = -t` at one frequency (as `IsotropicBootstrap3D.coeff_div_rhs`). -/
theorem coeff_div_rhs {F : Fin 3 → R3 → ℂ} {t : R3 → ℂ} {R : ℝ}
    (h : ∀ φ : R3 → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∑ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = ∫ x, t x * φ x)
    (hF : ∀ i x, x ∉ Metric.closedBall (0 : R3) R → F i x = 0)
    (ht : ∀ x, x ∉ Metric.closedBall (0 : R3) R → t x = 0) (z : Fin 3 → ℂ) :
    ∑ i, z i * ∫ x, F i x * ew z x = -∫ x, t x * ew z x := by
  obtain ⟨φ, h1, h2, h3⟩ := exists_cutoff_ew z R
  have hh := h φ h1 h2
  have e : ∀ i, ∫ x, F i x * fderiv ℝ φ x (𝐞 i) = -(z i * ∫ x, F i x * ew z x) := fun i => by
    rw [← neg_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ Metric.closedBall (0 : R3) R
    · simp only [(h3 x hx).2 i]; ring
    · simp [hF i x hx]
  have e2 : ∫ x, t x * φ x = ∫ x, t x * ew z x :=
    integral_congr_ae (Eventually.of_forall fun x => by
      by_cases hx : x ∈ Metric.closedBall (0 : R3) R
      · simp only [(h3 x hx).1]
      · simp [ht x hx])
  simp only [e, Finset.sum_neg_distrib, e2] at hh
  rw [← hh, neg_neg]

theorem fderiv_ofReal_apply {f : R3 → ℝ} {x : R3} (hf : DifferentiableAt ℝ f x) (v : R3) :
    fderiv ℝ (fun y => (f y : ℂ)) x v = (fderiv ℝ f x v : ℂ) := by
  have := (ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  change fderiv ℝ (ofRealCLM ∘ f) x v = _
  rw [this]
  rfl

theorem ew_imag_eq (κ x : R3) : ew (cvec 0 (-κ)) x = cexp (I * ((⟪κ, x⟫ : ℝ) : ℂ)) := by
  unfold ew cvec
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    PiLp.zero_apply, PiLp.neg_apply]
  push_cast
  ring

theorem norm_ew_sub_one_le (κ x : R3) : ‖ew (cvec 0 (-κ)) x - 1‖ ≤ ‖κ‖ * ‖x‖ := by
  rw [ew_imag_eq]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs]
  exact abs_real_inner_le_norm κ x

section Fourier

variable {R : ℝ} {H : R3 → Matrix (Fin 3) (Fin 3) ℝ}
  (hH : ∀ i j, ContDiff ℝ 1 fun x => H x i j)
  (hHs : ∀ x, x ∉ Metric.closedBall (0 : R3) R → H x = 0)
include hH hHs

omit hH in
theorem hasCompactSupport_entry (i j : Fin 3) : HasCompactSupport fun x => H x i j :=
  HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => by simp [hHs x hx]

omit hH in
theorem entry_eventually_zero {x : R3} (hx : x ∉ Metric.closedBall (0 : R3) R) (i j : Fin 3) :
    (fun y => H y i j) =ᶠ[𝓝 x] fun _ => 0 := by
  have ho : IsOpen (Metric.closedBall (0 : R3) R)ᶜ := Metric.isClosed_closedBall.isOpen_compl
  filter_upwards [ho.mem_nhds hx] with y hy
  simp [hHs y hy]

omit hH in
theorem divCol_eq_zero_of_notMem {x : R3} (hx : x ∉ Metric.closedBall (0 : R3) R) (k : Fin 3) :
    divCol H k x = 0 := by
  unfold divCol gradVec
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [(entry_eventually_zero hHs hx i k).fderiv_eq]
  simp

omit hHs in
/-- The weak form of `div H = h`, against complex test functions. -/
theorem weak_divCol_complex (k : Fin 3) (φ : R3 → ℂ) (hφ : ContDiff ℝ ∞ φ)
    (hφc : HasCompactSupport φ) :
    ∑ i, ∫ x, (H x i k : ℂ) * fderiv ℝ φ x (𝐞 i) = ∫ x, -(divCol H k x : ℂ) * φ x := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hdc : ∀ i, Continuous fun x => gradVec (fun y => H y i k) x i := fun i =>
    continuous_gradVec_coord_h1 (hH i k) i
  have hder : ∀ i x, fderiv ℝ (fun y => (H y i k : ℂ)) x (𝐞 i) =
      (gradVec (fun y => H y i k) x i : ℂ) := fun i x =>
    fderiv_ofReal_apply ((hH i k).differentiable (by norm_num) x) _
  have hφd : ∀ i, Continuous fun x => fderiv ℝ φ x (𝐞 i) := fun i =>
    (hφ1.continuous_fderiv (by norm_num)).clm_apply continuous_const
  have i1 : ∀ i, Integrable fun x => fderiv ℝ (fun y => (H y i k : ℂ)) x (𝐞 i) * φ x := fun i => by
    simp only [hder]
    exact ((continuous_ofReal.comp (hdc i)).mul hφ.continuous).integrable_of_hasCompactSupport
      hφc.mul_left
  have h1 : ∀ i, ∫ x, (H x i k : ℂ) * fderiv ℝ φ x (𝐞 i) =
      -∫ x, fderiv ℝ (fun y => (H y i k : ℂ)) x (𝐞 i) * φ x := fun i =>
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (𝕜 := ℂ) (i1 i)
      (((continuous_ofReal.comp (hH i k).continuous).mul (hφd i)).integrable_of_hasCompactSupport
        (hφc.fderiv_apply (𝕜 := ℝ) _).mul_left)
      (((continuous_ofReal.comp (hH i k).continuous).mul hφ.continuous
        ).integrable_of_hasCompactSupport hφc.mul_left)
      (fun x _ => (ofRealCLM.differentiable.comp ((hH i k).differentiable (by norm_num))) x)
      (fun x _ => hφ1.differentiable (by norm_num) x)
  simp only [h1, hder, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun i _ => by simpa only [hder] using i1 i, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [divCol, ofReal_sum, Finset.sum_mul, neg_mul]

/-- `Σ_i κ_i Ĥ_ik(κ) = -I ∫ h_k e^{iκ·x}` (signs as in `hatH`). -/
theorem sum_hatH_eq (κ : R3) (k : Fin 3) :
    ∑ i, (κ i : ℂ) * hatH H κ i k = I * ∫ x, (divCol H k x : ℂ) * ew (cvec 0 (-κ)) x := by
  have h := coeff_div_rhs (F := fun i x => (H x i k : ℂ)) (t := fun x => -(divCol H k x : ℂ))
    (R := R) (weak_divCol_complex hH k) (fun i x hx => by simp [hHs x hx])
    (fun x hx => by simp [divCol_eq_zero_of_notMem hHs hx k]) (cvec 0 (-κ))
  simp only [neg_mul, integral_neg, neg_neg] at h
  have h2 : ∑ i, cvec 0 (-κ) i * ∫ x, (H x i k : ℂ) * ew (cvec 0 (-κ)) x =
      -I * ∑ i, (κ i : ℂ) * hatH H κ i k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [cvec, hatH, Matrix.of_apply, PiLp.zero_apply, PiLp.neg_apply, ofReal_zero,
      ofReal_neg]
    ring
  rw [h2] at h
  have : ∑ i, (κ i : ℂ) * hatH H κ i k = I * (-I * ∑ i, (κ i : ℂ) * hatH H κ i k) := by
    rw [← mul_assoc]; simp
  rw [this, h]

/-- **The Fourier bound with a divergence error (paper §3c).** `|Σ_i κ_i Ĥ_ik(κ)| ≤
|κ| ∫ |x| |h_k(x)|`, where `h_k = div` of column `k`; uses `∫ h_k = 0`. -/
theorem norm_sum_hatH_le (κ : R3) (k : Fin 3) :
    ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ ‖κ‖ * ∫ x, ‖x‖ * |divCol H k x| := by
  have hc := continuous_divCol hH k
  have hcs : HasCompactSupport (divCol H k) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx =>
      divCol_eq_zero_of_notMem hHs hx k
  have hint : Integrable fun x => (divCol H k x : ℂ) :=
    (continuous_ofReal.comp hc).integrable_of_hasCompactSupport (hcs.comp_left ofReal_zero)
  have hint2 : Integrable fun x => (divCol H k x : ℂ) * ew (cvec 0 (-κ)) x :=
    ((continuous_ofReal.comp hc).mul (contDiff_ew _).continuous).integrable_of_hasCompactSupport
      (hcs.comp_left ofReal_zero).mul_right
  have h0 : ∫ x, (divCol H k x : ℂ) = 0 := by
    rw [integral_complex_ofReal, integral_divCol_eq_zero hH (hasCompactSupport_entry hHs) k,
      ofReal_zero]
  have hsub : ∫ x, (divCol H k x : ℂ) * ew (cvec 0 (-κ)) x =
      ∫ x, (divCol H k x : ℂ) * (ew (cvec 0 (-κ)) x - 1) := by
    simp only [mul_sub, mul_one]
    rw [integral_sub hint2 hint, h0, sub_zero]
  have hw : Integrable fun x => ‖x‖ * |divCol H k x| :=
    (continuous_norm.mul hc.abs).integrable_of_hasCompactSupport hcs.abs.mul_left
  rw [sum_hatH_eq hH hHs, norm_mul, norm_I, one_mul, hsub, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
    (Eventually.of_forall fun _ => norm_nonneg _) (hw.const_mul _)
    (Eventually.of_forall fun x => ?_))
  dsimp only
  rw [norm_mul, norm_real, Real.norm_eq_abs]
  calc |divCol H k x| * ‖ew (cvec 0 (-κ)) x - 1‖ ≤ |divCol H k x| * (‖κ‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (norm_ew_sub_one_le κ x) (abs_nonneg _)
    _ = ‖κ‖ * (‖x‖ * |divCol H k x|) := by ring

/-- The same with the support radius pulled out: `|Σ_i κ_i Ĥ_ik(κ)| ≤ |κ| R ∫ |h_k|`. -/
theorem norm_sum_hatH_le_of_ball (κ : R3) (k : Fin 3) :
    ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ ‖κ‖ * R * ∫ x, |divCol H k x| := by
  have hc := continuous_divCol hH k
  have hcs : HasCompactSupport (divCol H k) :=
    HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx =>
      divCol_eq_zero_of_notMem hHs hx k
  refine (norm_sum_hatH_le hH hHs κ k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ => by positivity)
    ((hc.abs.integrable_of_hasCompactSupport hcs.abs).const_mul _)
    (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ Metric.closedBall (0 : R3) R
  · exact mul_le_mul_of_nonneg_right (by simpa using hx) (abs_nonneg _)
  · simp [divCol_eq_zero_of_notMem hHs hx k]

end Fourier

end MathlibExt.Analysis.Scattering.NearConstantPushGap3D
