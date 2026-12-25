/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-!
# AH93 piece 3: equal weak DtN maps give the Alessandrini identity for ALL harmonic pairs

The abstract `EqualData : Prop` of `HabermanW13Calderon3D` is instantiated here with the real
weak `H¹(Q_L)` Dirichlet-to-Neumann data of AH64 (`BoxSobolevH1DtNMeasurable3D`) for isotropic
bounded measurable conductivities `isoMat3 γ_i` (this covers `W^{1,3}` conductivities bounded
above and below, Haberman's class).

`HasEqualWeakH1MeasurableAnisoDtN` only compares the pairings on `C²` boundary traces. Brown's
identity (Haberman Lemma 7.1) needs the Alessandrini identity
`∫_{Q_L} (γ₁ - γ₂) ∇u₁ · ∇u₂ = 0` for the CGO-built solutions `u_i = γ_i^{-1/2} v_i`, which are
weakly `γ_i`-harmonic elements of `H¹(Q_L)` but not lifts of `C²` traces. This file proves:

* `weakAnisoDtNPairingMeas_eq_of_dense`: if `C²` functions are dense in `H¹(Q_L)`
  (`BoxC2Dense`, a named hypothesis: true for the cube, Meyers–Serrin up to the boundary of a
  Lipschitz domain, not yet in the repository), equal DtN data on `C²` traces give equal DtN
  pairings on ALL of `H¹(Q_L) × H¹(Q_L)` (continuity + symmetry,
  `eq_of_dense_of_symm_of_continuous`).
* `weakAnisoDirichletLiftMeas_eq_self`: a weakly `A`-harmonic `u ∈ H¹(Q_L)` is its own lift.
* `weak_alessandrini_zero_of_harmonic` (anisotropic) and
  `habermanBoxAlessandriniZero_of_equalDtN` (isotropic, the AH93 interface
  `HabermanBoxAlessandriniZero`): equal data ⇒ `∫ (A₁ - A₂) ∇u₂ · ∇u₁ = 0` for every pair of
  weakly harmonic `u₁, u₂ ∈ H¹(Q_L)`, and its scalar form
  `∫ (γ₁ - γ₂) ∑ᵢ ∂ᵢu₂ ∂ᵢu₁ = 0` (`habermanBoxAlessandriniZero_integral`).

Interface (agreed with the Brown-identity thread): `EqualData → HabermanBoxAlessandriniZero`
(this file) `→ HabermanBrownIdentityR` (next rung: restriction of the `ℝ³` solutions to the box
with `γ₁ = γ₂` near `∂Q_L`) `→ HabermanCGOModel` (Brown thread).
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D

open MeasureTheory Filter Topology Matrix
open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D
open MathlibExt.Analysis.Scattering.CalderonEndToEndDtN3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtNMeasurable3D

/-! ## Section 1: generic density extension -/

/-- Two symmetric forms, continuous in the second slot, that agree on `S × S` for a dense `S`,
agree everywhere. -/
theorem eq_of_dense_of_symm_of_continuous {X : Type*} [TopologicalSpace X]
    (P₁ P₂ : X → X → ℝ) (S : Set X) (hS : Dense S)
    (hsymm₁ : ∀ g h, P₁ g h = P₁ h g) (hsymm₂ : ∀ g h, P₂ g h = P₂ h g)
    (hc₁ : ∀ g, Continuous (P₁ g)) (hc₂ : ∀ g, Continuous (P₂ g))
    (hS_eq : ∀ g ∈ S, ∀ h ∈ S, P₁ g h = P₂ g h) (g h : X) : P₁ g h = P₂ g h := by
  have step1 : ∀ g ∈ S, ∀ h, P₁ g h = P₂ g h := by
    intro g hg
    have hcl : IsClosed {h | P₁ g h = P₂ g h} := isClosed_eq (hc₁ g) (hc₂ g)
    have hsub : S ⊆ {h | P₁ g h = P₂ g h} := fun h hh => hS_eq g hg h hh
    have := hcl.closure_subset_iff.2 hsub
    rw [hS.closure_eq] at this
    exact fun h => this (Set.mem_univ h)
  have hcl : IsClosed {g' | P₁ h g' = P₂ h g'} := isClosed_eq (hc₁ h) (hc₂ h)
  have hsub : S ⊆ {g' | P₁ h g' = P₂ h g'} := fun g' hg' => by
    change P₁ h g' = P₂ h g'
    rw [hsymm₁, hsymm₂]; exact step1 g' hg' h
  have := hcl.closure_subset_iff.2 hsub
  rw [hS.closure_eq] at this
  have h' : P₁ h g = P₂ h g := this (Set.mem_univ g)
  rwa [hsymm₁, hsymm₂] at h'

/-- Pointwise isotropic algebra: `pᵀ (a I - b I) q = (a - b) ∑ pᵢ qᵢ`. -/
theorem dot_iso_sub_mulVec (a b : ℝ) (p q : Fin 3 → ℝ) :
    dotProduct p ((a • (1 : Matrix (Fin 3) (Fin 3) ℝ) - b • 1).mulVec q) =
      (a - b) * ∑ i, p i * q i := by
  rw [← sub_smul, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  rfl

/-! ## Section 2: from `C²` traces to all of `H¹(Q_L)` -/

/-- **Named hypothesis (density).** `C²` functions are dense in `H¹(Q_L)`. True for the cube
(Lipschitz domain); not yet proved in the repository. -/
def BoxC2Dense (L : ℝ) (hL : 0 < L) : Prop :=
  Dense {u : H1Box3 L | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
    u = embH1 L hL g (hg.of_le (by norm_num))}

/-- Weak `A`-harmonicity of `u ∈ H¹(Q_L)` (no boundary condition). -/
def IsWeakHarmonicMeas (L : ℝ) (hL : 0 < L) (A : AnisoMatR 3) (u : H1Box3 L) : Prop :=
  ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0

theorem continuous_weakAnisoDtNPairingMeas_right {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) (g : H1Box3 L) :
    Continuous (weakAnisoDtNPairingMeas hL hc_min hE g) :=
  continuous_h1AnisoBilin_right_meas hL hc_min hE (weakAnisoDirichletLiftMeas hL hc_min hE g)

/-- Equal weak DtN data on `C²` traces + `BoxC2Dense` ⇒ equal DtN pairings on all of
`H¹(Q_L) × H¹(Q_L)`. -/
theorem weakAnisoDtNPairingMeas_eq_of_dense {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) (hD : BoxC2Dense L hL)
    (g h : H1Box3 L) :
    weakAnisoDtNPairingMeas hL hc_min hE₁ g h = weakAnisoDtNPairingMeas hL hc_min hE₂ g h := by
  refine eq_of_dense_of_symm_of_continuous _ _ _ hD
    (weakAnisoDtNPairingMeas_symm hL hc_min hE₁) (weakAnisoDtNPairingMeas_symm hL hc_min hE₂)
    (continuous_weakAnisoDtNPairingMeas_right hL hc_min hE₁)
    (continuous_weakAnisoDtNPairingMeas_right hL hc_min hE₂) ?_ g h
  rintro _ ⟨g', hg', rfl⟩ _ ⟨h', hh', rfl⟩
  exact hdtn g' h' hg' hh'

/-- A weakly `A`-harmonic `u ∈ H¹(Q_L)` is its own weak Dirichlet lift. -/
theorem weakAnisoDirichletLiftMeas_eq_self {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A : AnisoMatR 3}
    (hE : IsMeasurableAnisoElliptic L c_min C_max A) {u : H1Box3 L}
    (hu : IsWeakHarmonicMeas L hL A u) :
    weakAnisoDirichletLiftMeas hL hc_min hE u = u :=
  (weakAnisoDirichletLiftMeas_unique hL hc_min hE (g := u)
    (by rw [sub_self]; exact (H10Box3 L hL).zero_mem) hu).symm

/-- **Alessandrini zero for all harmonic pairs (anisotropic, measurable `L∞`).** -/
theorem weak_alessandrini_zero_of_harmonic {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {A₁ A₂ : AnisoMatR 3}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max A₁}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max A₂}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) (hD : BoxC2Dense L hL)
    {u₁ u₂ : H1Box3 L} (hu₁ : IsWeakHarmonicMeas L hL A₁ u₁)
    (hu₂ : IsWeakHarmonicMeas L hL A₂ u₂) :
    h1AnisoBilin L (fun x => A₁ x - A₂ x) u₂ u₁ = 0 := by
  have key := weak_aniso_alessandrini_H1_meas hL hc_min hE₁ hE₂ u₁ u₂
  rw [weakAnisoDirichletLiftMeas_eq_self hL hc_min hE₂ hu₂,
    weakAnisoDirichletLiftMeas_eq_self hL hc_min hE₁ hu₁,
    weakAnisoDtNPairingMeas_eq_of_dense hL hc_min hdtn hD u₁ u₂, sub_self] at key
  exact key.symm

/-! ## Section 3: the isotropic AH93 interface -/

/-- **AH93 interface `HabermanBoxAlessandriniZero`.** For every pair of weakly
`γ_i`-harmonic `u_i ∈ H¹(Q_L)`, `∫_{Q_L} ∇u₂ᵀ (γ₁ - γ₂) I ∇u₁ = 0`. -/
def HabermanBoxAlessandriniZero (L : ℝ) (hL : 0 < L) (γ₁ γ₂ : R3 → ℝ) : Prop :=
  ∀ u₁ u₂ : H1Box3 L, IsWeakHarmonicMeas L hL (isoMat3 γ₁) u₁ →
    IsWeakHarmonicMeas L hL (isoMat3 γ₂) u₂ →
    h1AnisoBilin L (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x) u₂ u₁ = 0

/-- **AH93 piece 3 (CONDITIONAL on `BoxC2Dense` only).** Equal weak `H¹(Q_L)` DtN maps of the
isotropic bounded measurable conductivities `γ₁, γ₂` give `HabermanBoxAlessandriniZero`. -/
theorem habermanBoxAlessandriniZero_of_equalDtN {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) (hD : BoxC2Dense L hL) :
    HabermanBoxAlessandriniZero L hL γ₁ γ₂ := fun _ _ hu₁ hu₂ =>
  weak_alessandrini_zero_of_harmonic hL hc_min hdtn hD hu₁ hu₂

/-- Scalar form of the isotropic Alessandrini bilinear form:
`h1AnisoBilin (isoMat3 γ₁ - isoMat3 γ₂) u v = ∫ (γ₁ - γ₂) ∑ᵢ ∂ᵢu ∂ᵢv`. -/
theorem h1AnisoBilin_isoMat3_sub (L : ℝ) (γ₁ γ₂ : R3 → ℝ) (u v : H1Box3 L) :
    h1AnisoBilin L (fun x => isoMat3 γ₁ x - isoMat3 γ₂ x) u v =
      ∫ x, (γ₁ x - γ₂ x) * ∑ i : Fin 3, (u.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (v.1 x : EuclideanSpace ℝ (Fin 4)) i.succ ∂(μBox3 L) := by
  unfold h1AnisoBilin
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact dot_iso_sub_mulVec (γ₁ x) (γ₂ x) _ _

/-- **AH93 piece 3, scalar form.** Equal DtN data + `BoxC2Dense` ⇒
`∫_{Q_L} (γ₁ - γ₂) ∇u₂ · ∇u₁ = 0` for all weakly harmonic pairs. -/
theorem habermanBoxAlessandriniZero_integral {L c_min C_max : ℝ} (hL : 0 < L)
    (hc_min : 0 < c_min) {γ₁ γ₂ : R3 → ℝ}
    {hE₁ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₁)}
    {hE₂ : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ₂)}
    (hdtn : HasEqualWeakH1MeasurableAnisoDtN hL hc_min hE₁ hE₂) (hD : BoxC2Dense L hL)
    {u₁ u₂ : H1Box3 L} (hu₁ : IsWeakHarmonicMeas L hL (isoMat3 γ₁) u₁)
    (hu₂ : IsWeakHarmonicMeas L hL (isoMat3 γ₂) u₂) :
    ∫ x, (γ₁ x - γ₂ x) * ∑ i : Fin 3, (u₂.1 x : EuclideanSpace ℝ (Fin 4)) i.succ *
        (u₁.1 x : EuclideanSpace ℝ (Fin 4)) i.succ ∂(μBox3 L) = 0 := by
  rw [← h1AnisoBilin_isoMat3_sub]
  exact habermanBoxAlessandriniZero_of_equalDtN hL hc_min hdtn hD u₁ u₂ hu₁ hu₂

/-- Non-vacuity: equal conductivities satisfy the data hypothesis (`refl`), so
`habermanBoxAlessandriniZero_of_equalDtN` applies to every bounded measurable `γ`. -/
theorem habermanBoxAlessandriniZero_self {L c_min C_max : ℝ} (hL : 0 < L) (hc_min : 0 < c_min)
    {γ : R3 → ℝ} (hE : IsMeasurableAnisoElliptic L c_min C_max (isoMat3 γ))
    (hD : BoxC2Dense L hL) : HabermanBoxAlessandriniZero L hL γ γ :=
  habermanBoxAlessandriniZero_of_equalDtN hL hc_min
    (hasEqualWeakH1MeasurableAnisoDtN_refl hL hc_min hE) hD

end MathlibExt.Analysis.Scattering.HabermanW13DtNLink3D
