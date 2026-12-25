/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

/-!
# The gap between two weak Dirichlet-to-Neumann pairings

For two conductivities `A, B` on the cube `Q_L` the *data gap* is the difference of their weak
`H¹` Dirichlet-to-Neumann pairings, as a function of two `H¹(Q_L)` functions:

  `dtnGap A B g h = ⟨Λ_A g, h⟩ - ⟨Λ_B g, h⟩`.

This file is the first rung (A1) of a quantitative version of the local uniqueness theorem in
`NearConstantLocalUniqueness3D`: there the two pairings agree on `C²` data; here the gap is only
small, `|dtnGap A B g h| ≤ ε ‖g‖ ‖h‖` for every `g h ∈ H¹(Q_L)` (`GapLe`). The gap ranges over all
of `H¹(Q_L)`, not only over `C²` data, because the later rungs feed it `H¹` solutions.

## Main results

* `dtnGap_eq_bilin`: Alessandrini's identity: the gap is `∫ (A - B) ∇u_A(g) · ∇u_B(h)`.
* `dtnGap_of_solutions`: for an `A`-solution `u` and a `B`-solution `v` the gap is
  `∫ (A - B) ∇v · ∇u`, with no lifts left.
* `dtnGap_add_const_left`, `dtnGap_add_const_right`: the gap does not see added constants.
* `gradNorm_lift_le`: the energy bound `c ‖∇u_A(g)‖ ≤ C ‖∇g‖` for the Dirichlet lift.
* `abs_dtnGap_le`: an a priori bound on the gap in terms of `‖A - B‖`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Module
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace MathlibExt.Analysis.Scattering.NearConstantDtNGap3D

open MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering
open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.BoxGreensAlessandriniDtN
open MathlibExt.Analysis.Scattering.CalderonLiouvilleEIT
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RoughAnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3

variable {L c C : ℝ} (hL : 0 < L) (hc : 0 < c)

/-! ### The gap -/

/-- The gap `⟨Λ_A g, h⟩ - ⟨Λ_B g, h⟩` between two weak DtN pairings on `H¹(Q_L)`. -/
def dtnGap {A B : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous fun x => A x i j)
    (hB : ∀ i j : Fin 3, Continuous fun x => B x i j) (hEA : IsAnisoElliptic c C A)
    (hEB : IsAnisoElliptic c C B) (g h : H1Box3 L) : ℝ :=
  weakAnisoDtNPairing hL hc hA hEA g h - weakAnisoDtNPairing hL hc hB hEB g h

/-- The data of `A` and `B` are `ε`-close in the weak `H¹` sense. -/
def GapLe {A B : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous fun x => A x i j)
    (hB : ∀ i j : Fin 3, Continuous fun x => B x i j) (hEA : IsAnisoElliptic c C A)
    (hEB : IsAnisoElliptic c C B) (ε : ℝ) : Prop :=
  ∀ g h : H1Box3 L, |dtnGap hL hc hA hB hEA hEB g h| ≤ ε * ‖g‖ * ‖h‖

variable {A B : AnisoMatR 3} (hA : ∀ i j : Fin 3, Continuous fun x => A x i j)
  (hB : ∀ i j : Fin 3, Continuous fun x => B x i j) (hEA : IsAnisoElliptic c C A)
  (hEB : IsAnisoElliptic c C B)

/-- **Alessandrini's identity** on `H¹(Q_L)`. -/
theorem dtnGap_eq_bilin (g h : H1Box3 L) :
    dtnGap hL hc hA hB hEA hEB g h =
      h1AnisoBilin L (fun x => A x - B x) (weakAnisoDirichletLift hL hc hB hEB h)
        (weakAnisoDirichletLift hL hc hA hEA g) :=
  weak_aniso_alessandrini_H1 hL hc hA hB hEA hEB g h

/-- An `A`-solution is its own Dirichlet lift. -/
theorem lift_eq_self {u : H1Box3 L} (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0) :
    weakAnisoDirichletLift hL hc hA hEA u = u :=
  (weakAnisoDirichletLift_unique hL hc hA hEA (by simp) hu).symm

/-- Alessandrini's identity for solutions: no lifts are left. -/
theorem dtnGap_of_solutions {u v : H1Box3 L}
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0)
    (hv : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L B v e = 0) :
    dtnGap hL hc hA hB hEA hEB u v = h1AnisoBilin L (fun x => A x - B x) v u := by
  rw [dtnGap_eq_bilin, lift_eq_self hL hc hA hEA hu, lift_eq_self hL hc hB hEB hv]

/-- The same, with the two arguments of the bilinear form in the other order. -/
theorem dtnGap_of_solutions' {u v : H1Box3 L}
    (hu : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L A u e = 0)
    (hv : ∀ e ∈ H10Box3 L hL, h1AnisoBilin L B v e = 0) :
    dtnGap hL hc hA hB hEA hEB u v = h1AnisoBilin L (fun x => A x - B x) u v := by
  rw [dtnGap_of_solutions hL hc hA hB hEA hEB hu hv,
    h1AnisoBilin_symm fun x => ((hEA x).1.sub (hEB x).1)]

/-! ### Constants -/

/-- The constant function `k` as an element of `H¹(Q_L)`. -/
def constH1 (k : ℝ) : H1Box3 L := embH1 L hL (fun _ => k) contDiff_const

theorem h1GradNormSq_constH1 (k : ℝ) : h1GradNormSq L (constH1 hL k) = 0 := by
  unfold constH1
  rw [h1GradNormSq_embH1]
  have : ∀ x : R3, ∑ i : Fin 3, (gradVec (fun _ : R3 => k) x i) ^ 2 = 0 := fun x => by
    simp [gradVec]
  simp [this]

include hc hA hEA in
/-- Any bilinear form of the family vanishes when one argument is a constant. -/
theorem bilin_constH1_right (u : H1Box3 L) (k : ℝ) :
    h1AnisoBilin L A u (constH1 hL k) = 0 := by
  have h := abs_h1AnisoBilin_le hc hA hEA u (constH1 hL k)
  rw [h1GradNormSq_constH1, Real.sqrt_zero, mul_zero] at h
  exact abs_nonpos_iff.1 h

include hc hA hEA in
theorem bilin_constH1_left (u : H1Box3 L) (k : ℝ) :
    h1AnisoBilin L A (constH1 hL k) u = 0 := by
  rw [h1AnisoBilin_symm fun x => (hEA x).1]
  exact bilin_constH1_right hL hc hA hEA u k

/-- A constant is `A`-harmonic, so it is its own lift. -/
theorem lift_constH1 (k : ℝ) :
    weakAnisoDirichletLift hL hc hA hEA (constH1 hL k) = constH1 hL k :=
  lift_eq_self hL hc hA hEA fun e _ => bilin_constH1_left hL hc hA hEA e k

theorem pairing_add_const_left (g h : H1Box3 L) (k : ℝ) :
    weakAnisoDtNPairing hL hc hA hEA (g + constH1 hL k) h =
      weakAnisoDtNPairing hL hc hA hEA g h := by
  unfold weakAnisoDtNPairing
  rw [weakAnisoDirichletLift_add, lift_constH1, h1AnisoBilin_add_left hc hA hEA,
    bilin_constH1_left hL hc hA hEA, add_zero]

theorem pairing_add_const_right (g h : H1Box3 L) (k : ℝ) :
    weakAnisoDtNPairing hL hc hA hEA g (h + constH1 hL k) =
      weakAnisoDtNPairing hL hc hA hEA g h := by
  unfold weakAnisoDtNPairing
  rw [h1AnisoBilin_add_right hc hA hEA, bilin_constH1_right hL hc hA hEA, add_zero]

/-- The gap does not see a constant added to the first argument. -/
theorem dtnGap_add_const_left (g h : H1Box3 L) (k : ℝ) :
    dtnGap hL hc hA hB hEA hEB (g + constH1 hL k) h = dtnGap hL hc hA hB hEA hEB g h := by
  unfold dtnGap
  rw [pairing_add_const_left, pairing_add_const_left]

/-- The gap does not see a constant added to the second argument. -/
theorem dtnGap_add_const_right (g h : H1Box3 L) (k : ℝ) :
    dtnGap hL hc hA hB hEA hEB g (h + constH1 hL k) = dtnGap hL hc hA hB hEA hEB g h := by
  unfold dtnGap
  rw [pairing_add_const_right, pairing_add_const_right]

/-! ### Energy bounds -/

/-- The lift solves the Dirichlet problem, so `B_A(u, u) = B_A(u, g)`. -/
theorem bilin_lift_self (g : H1Box3 L) :
    h1AnisoBilin L A (weakAnisoDirichletLift hL hc hA hEA g)
        (weakAnisoDirichletLift hL hc hA hEA g) =
      h1AnisoBilin L A (weakAnisoDirichletLift hL hc hA hEA g) g := by
  have h0 := weakAnisoDirichletLift_harmonic hL hc hA hEA g _
    (weakAnisoDirichletLift_sub_mem hL hc hA hEA g)
  rw [h1AnisoBilin_sub_right hc hA hEA] at h0
  linarith

/-- **Energy bound for the lift**: `c ‖∇u_A(g)‖ ≤ C ‖∇g‖`. -/
theorem gradNorm_lift_le (g : H1Box3 L) :
    c * Real.sqrt (h1GradNormSq L (weakAnisoDirichletLift hL hc hA hEA g)) ≤
      C * Real.sqrt (h1GradNormSq L g) := by
  set u := weakAnisoDirichletLift hL hc hA hEA g
  have h1 := h1AnisoBilin_ge_elliptic hc hA hEA u
  have h2 := abs_h1AnisoBilin_le hc hA hEA u g
  rw [← bilin_lift_self hL hc hA hEA g] at h2
  have h3 := (le_abs_self _).trans h2
  set a := Real.sqrt (h1GradNormSq L u)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hsq : h1GradNormSq L u = a ^ 2 := by
    rw [Real.sq_sqrt]; unfold h1GradNormSq; positivity
  rw [hsq] at h1
  rcases ha.eq_or_lt with h | h
  · rw [← h, mul_zero]
    have hCnn : 0 ≤ C := by
      have h1 := ((hEA 0).2 ![1, 0, 0]).1; have h2 := ((hEA 0).2 ![1, 0, 0]).2
      simp [Fin.sum_univ_three] at h1 h2; linarith
    positivity
  · have : c * a * a ≤ C * Real.sqrt (h1GradNormSq L g) * a := by nlinarith
    nlinarith

/-- The gradient seminorm is at most the `H¹` norm. -/
theorem sqrt_gradNormSq_le_norm (g : H1Box3 L) : Real.sqrt (h1GradNormSq L g) ≤ ‖g‖ := by
  have : 0 ≤ h1ValNormSq L g := by unfold h1ValNormSq; positivity
  have h : h1GradNormSq L g ≤ ‖g‖ ^ 2 := by rw [h1_norm_sq_eq]; linarith
  calc Real.sqrt (h1GradNormSq L g) ≤ Real.sqrt (‖g‖ ^ 2) := Real.sqrt_le_sqrt h
    _ = ‖g‖ := Real.sqrt_sq (norm_nonneg _)

/-! ### Dirichlet principle and monotonicity -/

/-- **Dirichlet principle**: the lift has the least energy among functions with its trace. -/
theorem bilin_lift_le (g : H1Box3 L) {w : H1Box3 L} (hw : w - g ∈ H10Box3 L hL) :
    h1AnisoBilin L A (weakAnisoDirichletLift hL hc hA hEA g)
        (weakAnisoDirichletLift hL hc hA hEA g) ≤ h1AnisoBilin L A w w := by
  set u := weakAnisoDirichletLift hL hc hA hEA g
  have hmem : w - u ∈ H10Box3 L hL := by
    have := (H10Box3 L hL).sub_mem hw (weakAnisoDirichletLift_sub_mem hL hc hA hEA g)
    simpa using this
  have h0 : h1AnisoBilin L A u (w - u) = 0 :=
    weakAnisoDirichletLift_harmonic hL hc hA hEA g _ hmem
  have hpos : 0 ≤ h1AnisoBilin L A (w - u) (w - u) := by
    have := h1AnisoBilin_ge_elliptic hc hA hEA (w - u)
    have : 0 ≤ h1GradNormSq L (w - u) := by unfold h1GradNormSq; positivity
    nlinarith
  have hsplit : w = u + (w - u) := by abel
  have hsym := h1AnisoBilin_symm (L := L) (fun x => (hEA x).1) (w - u) u
  rw [hsplit, h1AnisoBilin_add_left hc hA hEA, h1AnisoBilin_add_right hc hA hEA,
    h1AnisoBilin_add_right hc hA hEA, h0, hsym, h0]
  linarith

/-- **Monotonicity**: the diagonal gap lies between the energies of `A - B` on the two lifts. -/
theorem bilin_lift_le_dtnGap (g : H1Box3 L) :
    h1AnisoBilin L (fun x => A x - B x) (weakAnisoDirichletLift hL hc hA hEA g)
        (weakAnisoDirichletLift hL hc hA hEA g) ≤ dtnGap hL hc hA hB hEA hEB g g := by
  unfold dtnGap
  rw [weakAnisoDtNPairing_eq_energy, weakAnisoDtNPairing_eq_energy,
    h1AnisoBilin_sub_mat hc hA hB hEA hEB]
  have := bilin_lift_le hL hc hB hEB g (weakAnisoDirichletLift_sub_mem hL hc hA hEA g)
  linarith

theorem dtnGap_le_bilin_lift (g : H1Box3 L) :
    dtnGap hL hc hA hB hEA hEB g g ≤
      h1AnisoBilin L (fun x => A x - B x) (weakAnisoDirichletLift hL hc hB hEB g)
        (weakAnisoDirichletLift hL hc hB hEB g) := by
  unfold dtnGap
  rw [weakAnisoDtNPairing_eq_energy, weakAnisoDtNPairing_eq_energy,
    h1AnisoBilin_sub_mat hc hA hB hEA hEB]
  have := bilin_lift_le hL hc hA hEA g (weakAnisoDirichletLift_sub_mem hL hc hB hEB g)
  linarith

/-! ### Continuity of the pairing, and equal `C²` data give zero gap -/

theorem lift_smul (a : ℝ) (g : H1Box3 L) :
    weakAnisoDirichletLift hL hc hA hEA (a • g) = a • weakAnisoDirichletLift hL hc hA hEA g := by
  refine (weakAnisoDirichletLift_unique hL hc hA hEA ?_ fun e he => ?_).symm
  · have := (H10Box3 L hL).smul_mem a (weakAnisoDirichletLift_sub_mem hL hc hA hEA g)
    rwa [smul_sub] at this
  · rw [h1AnisoBilin_smul_left hc hA hEA, weakAnisoDirichletLift_harmonic hL hc hA hEA g e he,
      mul_zero]

/-- The weak DtN pairing as a bilinear map. -/
def pairingₗ : H1Box3 L →ₗ[ℝ] H1Box3 L →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (weakAnisoDtNPairing hL hc hA hEA)
    (fun g₁ g₂ h => by
      unfold weakAnisoDtNPairing
      rw [weakAnisoDirichletLift_add, h1AnisoBilin_add_left hc hA hEA])
    (fun a g h => by
      unfold weakAnisoDtNPairing
      rw [lift_smul, h1AnisoBilin_smul_left hc hA hEA, smul_eq_mul])
    (fun g h₁ h₂ => by
      unfold weakAnisoDtNPairing
      rw [h1AnisoBilin_add_right hc hA hEA])
    (fun a g h => by
      unfold weakAnisoDtNPairing
      rw [h1AnisoBilin_smul_right hc hA hEA, smul_eq_mul])

/-- `|⟨Λ_A g, h⟩| ≤ (C² / c) ‖g‖ ‖h‖`. -/
theorem abs_pairing_le (g h : H1Box3 L) :
    |weakAnisoDtNPairing hL hc hA hEA g h| ≤ C ^ 2 / c * ‖g‖ * ‖h‖ := by
  have hCnn : 0 ≤ C := by
    have h1 := ((hEA 0).2 ![1, 0, 0]).1; have h2 := ((hEA 0).2 ![1, 0, 0]).2
    simp [Fin.sum_univ_three] at h1 h2; linarith
  have h1 := abs_h1AnisoBilin_le hc hA hEA (weakAnisoDirichletLift hL hc hA hEA g) h
  have h2 := gradNorm_lift_le hL hc hA hEA g
  have hg := sqrt_gradNormSq_le_norm g
  have hh := sqrt_gradNormSq_le_norm h
  have hu : Real.sqrt (h1GradNormSq L (weakAnisoDirichletLift hL hc hA hEA g)) ≤ C / c * ‖g‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    nlinarith [Real.sqrt_nonneg (h1GradNormSq L g)]
  unfold weakAnisoDtNPairing
  calc _ ≤ _ := h1
    _ ≤ C * (C / c * ‖g‖) * ‖h‖ := by
        gcongr
    _ = C ^ 2 / c * ‖g‖ * ‖h‖ := by ring

/-- The weak DtN pairing as a continuous bilinear map. -/
def pairingL : H1Box3 L →L[ℝ] H1Box3 L →L[ℝ] ℝ :=
  (pairingₗ hL hc hA hEA).mkContinuous₂ (C ^ 2 / c) fun g h => by
    rw [Real.norm_eq_abs]
    exact abs_pairing_le hL hc hA hEA g h

theorem pairingL_apply (g h : H1Box3 L) :
    pairingL hL hc hA hEA g h = weakAnisoDtNPairing hL hc hA hEA g h := rfl

theorem continuous_pairing :
    Continuous fun p : H1Box3 L × H1Box3 L => weakAnisoDtNPairing hL hc hA hEA p.1 p.2 :=
  (pairingL hL hc hA hEA).continuous₂

/-- **Equal `C²` data give zero gap on all of `H¹(Q_L)`**, given density of `C²` in `H¹(Q_L)`
(proved as `boxC2Dense`). -/
theorem dtnGap_eq_zero_of_hasEqual
    (hd : Dense {u : H1Box3 L | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      u = embH1 L hL g (hg.of_le (by norm_num))})
    (heq : HasEqualWeakH1AnisoDtN hL hc hA hB hEA hEB) (g h : H1Box3 L) :
    dtnGap hL hc hA hB hEA hEB g h = 0 := by
  have hcont := (continuous_pairing hL hc hA hEA).sub (continuous_pairing hL hc hB hEB)
  have hext := Continuous.ext_on (hd.prod hd) hcont continuous_const
    (fun p hp => by
      obtain ⟨⟨g₁, hg₁, e₁⟩, ⟨h₁, hh₁, e₂⟩⟩ := hp
      change weakAnisoDtNPairing hL hc hA hEA p.1 p.2 - weakAnisoDtNPairing hL hc hB hEB p.1 p.2 = 0
      rw [e₁, e₂, heq g₁ h₁ hg₁ hh₁, sub_self])
  exact congrFun hext (g, h)

/-- Equal `C²` data is the case `ε = 0` of `GapLe`. -/
theorem gapLe_zero_of_hasEqual
    (hd : Dense {u : H1Box3 L | ∃ (g : R3 → ℝ) (hg : ContDiff ℝ 2 g),
      u = embH1 L hL g (hg.of_le (by norm_num))})
    (heq : HasEqualWeakH1AnisoDtN hL hc hA hB hEA hEB) : GapLe hL hc hA hB hEA hEB 0 :=
  fun g h => by rw [dtnGap_eq_zero_of_hasEqual hL hc hA hB hEA hEB hd heq]; simp

/-- Conversely, zero gap gives equal `C²` data. -/
theorem hasEqual_of_gapLe_zero (h0 : GapLe hL hc hA hB hEA hEB 0) :
    HasEqualWeakH1AnisoDtN hL hc hA hB hEA hEB := fun g h hg hh => by
  have := h0 (embH1 L hL g (hg.of_le (by norm_num))) (embH1 L hL h (hh.of_le (by norm_num)))
  simp only [zero_mul, abs_nonpos_iff] at this
  unfold dtnGap at this
  linarith

end MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
