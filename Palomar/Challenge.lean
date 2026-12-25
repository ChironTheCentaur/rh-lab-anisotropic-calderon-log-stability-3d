/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: 3D Anisotropic Calderón Logarithmic Stability Near the Identity, Modulo Boundary-Fixing Gauge
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicCalderonLogStability3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev Rd (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ
abbrev AnisoMatR (d : ℕ) := Rd d → Matrix (Fin d) (Fin d) ℝ

def boxCoordEquiv {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) : (Fin d → ℝ) ≃ᵐ Rd d :=
  (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
def boxCube (d : ℕ) (L : ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun _ : Fin d => Set.Ioc (-L / 2) (L / 2)
def boxPoint {m : ℕ} (b : OrthonormalBasis (Fin (m + 1)) ℝ (Rd (m + 1))) (j : Fin (m + 1))
    (t : ℝ) (y : Fin m → ℝ) : Rd (m + 1) :=
  boxCoordEquiv b (j.insertNth t y)
def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (Rd d)) (L : ℝ) : Set (Rd d) :=
  {x : Rd d | ∀ j : Fin d, ⟪b j, x⟫ ∈ Set.Ioc (-L / 2) (L / 2)}
noncomputable def gradVec {d : ℕ} (u : Rd d → ℝ) (x : Rd d) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)
def VanishesBoxBdryR (L : ℝ) (e : R3 → ℝ) : Prop :=
  ∀ (j : Fin 3) (y : Fin 2 → ℝ), y ∈ boxCube 2 L →
    e (boxPoint b3 j (L / 2) y) = 0 ∧ e (boxPoint b3 j (-L / 2) y) = 0

noncomputable abbrev μBox3 (L : ℝ) : Measure R3 := volume.restrict (boxSetND b3 L)
noncomputable abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

noncomputable def jet4 (u : R3 → ℝ) (x : R3) : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 (fun k : Fin 4 => Fin.cases (u x) (fun j : Fin 3 => gradVec u x j) k)
def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  (U : R3 → EuclideanSpace ℝ (Fin 4)) =ᵐ[μBox3 L] jet4 u

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  { U : H1Ambient L |
    ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0 }

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure { U : H1Ambient L |
    ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U }

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ x, (A x).IsSymm ∧ ∀ v : Fin d → ℝ,
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

def HasWeakH1DtNGapLe (L : ℝ) (A B : AnisoMatR 3) (ε : ℝ) : Prop :=
  ∀ G H U₁ U₂ : H1Ambient L,
    G ∈ H1Box3 L → H ∈ H1Box3 L →
    IsWeakH1AnisoHarmonic L A U₁ → U₁ - G ∈ H10Box3 L →
    IsWeakH1AnisoHarmonic L B U₂ → U₂ - G ∈ H10Box3 L →
    |h1AnisoBilin L A U₁ H - h1AnisoBilin L B U₂ H| ≤ ε * ‖G‖ * ‖H‖

def Small (n : ℕ) (δ : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ n f ∧ ∀ k ≤ n, ∀ x, ‖iteratedFDeriv ℝ k f x‖ ≤ δ

def MSmall (n : ℕ) (δ : ℝ) (M : AnisoMatR 3) : Prop :=
  ∀ i j, Small n δ fun x => M x i j

noncomputable def clmToMat (T : R3 →L[ℝ] R3) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => T (EuclideanSpace.single j 1) i

noncomputable def pushforwardMatAt (J M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  |J.det|⁻¹ • (J * M * Jᵀ)

noncomputable def pushforwardAniso (G F : R3 → R3) (A : AnisoMatR 3) (y : R3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  pushforwardMatAt (clmToMat (fderiv ℝ F (G y))) (A (G y))

def IsCubeDiffeo (L : ℝ) (F G : R3 → R3) : Prop :=
  ContDiff ℝ 3 F ∧ ContDiff ℝ 3 G ∧ (∀ x, G (F x) = x) ∧ (∀ x, F (G x) = x) ∧
  ∃ K : Set R3, IsCompact K ∧ (∀ x ∈ K, ∀ i : Fin 3, |x i| < L / 2) ∧ (∀ x, x ∉ K → F x = x)

def frobSq (M : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := ∑ i, ∑ j, M i j ^ 2

/-- **Theorem B (Unconditional Boundary-Fixing Gauge): 3D Anisotropic Calderón Log Stability Near `1`:**
For every `L > 0` there exist `δ₁, C > 0` such that for every `C¹⁸`-small perturbation `P` (`δ ≤ δ₁`)
vanishing outside `Q_L` with `1 + P` uniformly elliptic `(1/2, 2)` and weak `H¹(Q_L)` DtN gap `≤ ε`
against `1`, there exists a `C³` diffeomorphism `(F, G)` of `Q_{L+1}` **fixing the measured boundary `∂Q_L`
pointwise (`∀ x, (∃ j, L / 2 ≤ |x j|) → F x = x`, mapping `Q_L` onto itself)** such that the squared
Frobenius defect `|F_*(1 + P) - 1|_F²` is Lebesgue integrable on `ℝ³`, `ε = 0 ⇒ F_*(1 + P) = 1`
everywhere, and `ε < 1 ⇒ ∫ |F_*(1 + P) - 1|_F² ≤ C ε^{1/90} + C δ² / (log(1/ε))⁵`. -/
theorem anisotropic_calderon_log_stability_boundary_fixing_gauge_3d {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (δ ε : ℝ) (P : AnisoMatR 3),
        (∀ i j, Continuous fun x => (1 + P x) i j) →
        IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) →
        δ ≤ δ₁ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε →
        ∃ F G : R3 → R3, IsCubeDiffeo (L + 1) F G ∧
          (∀ x : R3, (∃ j, L / 2 ≤ |x j|) → F x = x) ∧
          Integrable (fun y => frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1)) volume ∧
          (ε = 0 → ∀ y, pushforwardAniso G F (fun x => 1 + P x) y = 1) ∧
          (ε < 1 → ∫ y, frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1) ≤
            C * ε ^ ((1 : ℝ) / 90) + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
  sorry

/-- **Theorem A (Unconditional, Linear-in-`ε` Term vs. Theorem B's `ε^{1/90}` Term): 3D Anisotropic Calderón Log Stability Near `1`:**
With a gauge diffeomorphism fixing the outside of `Q_{L+1/2}`, yields integrability of the squared
Frobenius defect and the upper bound `∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵`
(linear in `ε`, compared to Theorem B's `ε^{1/90}` term; and `ε = 0 ⇒ F_*(1 + P) = 1`). -/
theorem anisotropic_calderon_log_stability_near_identity_3d {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (δ ε : ℝ) (P : AnisoMatR 3),
        (∀ i j, Continuous fun x => (1 + P x) i j) →
        IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) →
        δ ≤ δ₁ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε →
        ∃ F G : R3 → R3, IsCubeDiffeo (L + 1) F G ∧
          (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → F x = x) ∧
          Integrable (fun y => frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1)) volume ∧
          (ε = 0 → ∀ y, pushforwardAniso G F (fun x => 1 + P x) y = 1) ∧
          (ε < 1 → ∫ y, frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
  sorry

/-- **Non-Vacuity of Hypotheses:** for every `L > 0` and `δ > 0` there exist a perturbation `P`
(constructed in the proof as a smooth scalar bump) certifying entrywise `C¹⁸` regularity (`MSmall 18 δ P`),
continuity of `1 + P`, `(1/2, 2)` ellipticity, `P 0 ≠ 0`, vanishing outside `Q_L`, and a noise level
`0 < ε < 1` with weak `H¹(Q_L)` DtN gap `≤ ε`. -/
theorem anisotropic_calderon_log_stability_hypotheses_nonvacuous_3d {L : ℝ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : AnisoMatR 3) (ε : ℝ),
      (∀ i j, Continuous fun x => (1 + P x) i j) ∧
      IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) ∧
      P 0 ≠ 0 ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
      HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε := by
  sorry

/-- **Non-Trivial Example Applying the Logarithmic Stability Estimate:** for every `L > 0` and
`0 < δ ≤ δ₁` there exist `P` (constructed in the proof as a smooth scalar bump) certifying entrywise
`C¹⁸` regularity (`MSmall 18 δ P`), continuity and `(1/2, 2)` ellipticity of `1 + P`, `P 0 ≠ 0`,
vanishing outside `Q_L`, weak `H¹(Q_L)` DtN gap `≤ ε` (`0 < ε < 1`), and a gauge diffeomorphism `(F, G)`
fixing the outside of `Q_{L+1/2}` whose squared Frobenius defect `|F_*(1 + P) - 1|_F²` is Lebesgue
integrable on `ℝ³` and satisfies `∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵`. -/
theorem anisotropic_calderon_log_stability_nontrivial_example_3d {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∃ (P : AnisoMatR 3) (ε : ℝ),
        (∀ i j, Continuous fun x => (1 + P x) i j) ∧
        IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) ∧
        P 0 ≠ 0 ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
        HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε ∧
        ∃ F G : R3 → R3, IsCubeDiffeo (L + 1) F G ∧
          (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → F x = x) ∧
          Integrable (fun y => frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1)) volume ∧
          ∫ y, frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5 := by
  sorry

end AnisotropicCalderonLogStability3DChallenge
end
