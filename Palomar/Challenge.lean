/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

/-!
# Challenge: 3D Anisotropic Calderón Logarithmic Stability Near the Identity, Modulo Gauge
-/

set_option autoImplicit false
@[expose] public section

noncomputable section
namespace AnisotropicCalderonLogStability3DChallenge
open MeasureTheory Metric Set Matrix Real
open scoped BigOperators RealInnerProductSpace

abbrev R3 := EuclideanSpace ℝ (Fin 3)
abbrev AnisoMatR (d : ℕ) := EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ
abbrev b3 : OrthonormalBasis (Fin 3) ℝ R3 := EuclideanSpace.basisFun (Fin 3) ℝ

def boxSetND {d : ℕ} (b : OrthonormalBasis (Fin d) ℝ (EuclideanSpace ℝ (Fin d))) (L : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ j : Fin d, ⟪b j, x⟫ ∈ Ioc (-L / 2) (L / 2)}

noncomputable def gradVec {d : ℕ} (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun i => fderiv ℝ u x (EuclideanSpace.single i 1)

def IsAnisoElliptic {d : ℕ} (c_min C_max : ℝ) (A : AnisoMatR d) : Prop :=
  ∀ x, (A x).IsSymm ∧ ∀ v : Fin d → ℝ,
    c_min * (∑ i : Fin d, v i ^ 2) ≤ dotProduct v ((A x).mulVec v) ∧
    dotProduct v ((A x).mulVec v) ≤ C_max * (∑ i : Fin d, v i ^ 2)

noncomputable def μBox3 (L : ℝ) : Measure R3 := Measure.restrict volume (boxSetND b3 L)
abbrev H1Ambient (L : ℝ) := Lp (EuclideanSpace ℝ (Fin 4)) 2 (μBox3 L)

def VanishesBoxBdryR (L : ℝ) (φ : R3 → ℝ) : Prop :=
  ∀ x : R3, (∀ i, |x i| ≤ L / 2) → (∃ i, |x i| = L / 2) → φ x = 0

def IsH1Jet (L : ℝ) (u : R3 → ℝ) (U : H1Ambient L) : Prop :=
  ∀ᵐ x ∂(μBox3 L), U x = WithLp.toLp 2 ![u x, gradVec u x 0, gradVec u x 1, gradVec u x 2]

def H1Box3 (L : ℝ) : Set (H1Ambient L) :=
  {U | ∀ (φ : R3 → ℝ), ContDiff ℝ 2 φ → VanishesBoxBdryR L φ → ∀ j : Fin 3,
    ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 * gradVec φ x j +
      (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x) ∂(μBox3 L) = 0}

def H10Box3 (L : ℝ) : Set (H1Ambient L) :=
  closure {U : H1Ambient L | ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e U}

noncomputable def h1AnisoBilin (L : ℝ) (A : AnisoMatR 3) (U V : H1Ambient L) : ℝ :=
  ∫ x, dotProduct (fun i : Fin 3 => (U x : EuclideanSpace ℝ (Fin 4)) i.succ)
    ((A x).mulVec (fun j : Fin 3 => (V x : EuclideanSpace ℝ (Fin 4)) j.succ)) ∂(μBox3 L)

def IsWeakH1AnisoHarmonic (L : ℝ) (A : AnisoMatR 3) (U : H1Ambient L) : Prop :=
  U ∈ H1Box3 L ∧ ∀ E ∈ H10Box3 L, h1AnisoBilin L A U E = 0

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

/-- **Unconditional 3D Anisotropic Calderón Logarithmic Stability Near the Identity, Modulo Gauge:**
For every `L > 0` there exist `δ₁, C > 0` such that for every `C¹⁸`-small perturbation `P` (`δ ≤ δ₁`)
vanishing outside `Q_L` with `1 + P` uniformly elliptic `(1/2, 2)` and weak `H¹(Q_L)` DtN data within `ε`
of the identity metric, there exists a `C³` diffeomorphism `(F, G)` of `Q_{L+1}` equal to `id` outside
`Q_{L+1/2}` such that:
- `ε = 0 ⇒ F_*(1 + P) = 1` everywhere, and
- `ε < 1 ⇒ ∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵`. -/
theorem anisotropic_calderon_log_stability_near_identity_3d {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (δ ε : ℝ) (P : AnisoMatR 3),
        (∀ i j, Continuous fun x => (1 + P x) i j) →
        IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) →
        δ ≤ δ₁ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
        HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε →
        ∃ F G : R3 → R3, IsCubeDiffeo (L + 1) F G ∧
          (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → F x = x) ∧
          (ε = 0 → ∀ y, pushforwardAniso G F (fun x => 1 + P x) y = 1) ∧
          (ε < 1 → ∫ y, frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5) := by
  sorry

/-- **Non-Vacuity of Hypotheses:** for every `L > 0` and `δ > 0` there exist a smooth compactly
supported bump perturbation `P` with `P 0 ≠ 0` and a noise level `0 < ε < 1` meeting every hypothesis
of `anisotropic_calderon_log_stability_near_identity_3d`. -/
theorem anisotropic_calderon_log_stability_hypotheses_nonvacuous_3d {L : ℝ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : AnisoMatR 3) (ε : ℝ),
      (∀ i j, Continuous fun x => (1 + P x) i j) ∧
      IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) ∧
      P 0 ≠ 0 ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
      HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε := by
  sorry

/-- **Non-Trivial Example Applying the Logarithmic Stability Estimate:** for every `L > 0` and
`0 < δ ≤ δ₁` there exist `P` with `P 0 ≠ 0`, `0 < ε < 1`, and a gauge diffeomorphism `(F, G)`
satisfying `∫ |F_*(1 + P) - 1|_F² ≤ C ε + C δ² / (log(1/ε))⁵`. -/
theorem anisotropic_calderon_log_stability_nontrivial_example_3d {L : ℝ} (hL : 0 < L) :
    ∃ δ₁ : ℝ, 0 < δ₁ ∧ ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ δ₁ →
      ∃ (P : AnisoMatR 3) (ε : ℝ), P 0 ≠ 0 ∧ 0 < ε ∧ ε < 1 ∧
        ∃ F G : R3 → R3, IsCubeDiffeo (L + 1) F G ∧
          (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → F x = x) ∧
          ∫ y, frobSq (pushforwardAniso G F (fun x => 1 + P x) y - 1) ≤
            C * ε + C * δ ^ 2 / Real.log ε⁻¹ ^ 5 := by
  sorry

end AnisotropicCalderonLogStability3DChallenge
end
