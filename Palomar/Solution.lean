/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib
import MathlibExt.Analysis.Scattering.NearConstantLogStability3D
import MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D
import MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
import MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D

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

section H1Bridge

private lemma inner_vec_ibpTestVec (v : EuclideanSpace ℝ (Fin 4))
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ) (j : Fin 3)
    (x : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3) :
    ⟪v, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec φ j x⟫ =
      v 0 * MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
      v j.succ * φ x := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  have h1 : (1 : Fin 4) = Fin.succ 0 := rfl
  have h2 : (2 : Fin 4) = Fin.succ 1 := rfl
  have h3 : (3 : Fin 4) = Fin.succ 2 := rfl
  simp only [star_trivial, dotProduct, Fin.sum_univ_four,
    MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestVec, WithLp.ofLp_toLp, h1, h2, h3]
  fin_cases j <;> simp [Fin.succ] <;> ring

private lemma inner_ibpTestLp_eq (L : ℝ)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)
    (φ : MathlibExt.Analysis.Scattering.HelmholtzVolumeScattering.R3 → ℝ)
    (hφ : ContDiff ℝ 2 φ) (j : Fin 3) :
    ⟪U, MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp L φ
          (hφ.of_le (by norm_num)) j⟫ =
      ∫ x, ((U x : EuclideanSpace ℝ (Fin 4)) 0 *
            MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.gradVec φ x j +
            (U x : EuclideanSpace ℝ (Fin 4)) j.succ * φ x)
        ∂(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.μBox3 L) := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_ibpTestVec
      (hφ.of_le (by norm_num)) j)).coeFn_toLp] with x hx
  dsimp only [MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.ibpTestLp]
  rw [hx, inner_vec_ibpTestVec]

private lemma mem_H1Box3_iff (L : ℝ) (U : H1Ambient L) :
    U ∈ H1Box3 L ↔ U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  constructor
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).trans (hU φ hφ hb j)
  · intro hU φ hφ hb j; exact (inner_ibpTestLp_eq L U' φ hφ j).symm.trans (hU φ hφ hb j)

private lemma isH1Jet_embH1 {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u) :
    IsH1Jet L u (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.memLp_two_μBox3_of_continuous L
    (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.continuous_jet4 hu)).coeFn_toLp

private lemma eq_embH1_of_isH1Jet {L : ℝ} (hL : 0 < L) {u : R3 → ℝ} (hu : ContDiff ℝ 1 u)
    {U : H1Ambient L} (hU : IsH1Jet L u U) :
    U = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL u hu).1 :=
  Lp.ext (hU.trans (isH1Jet_embH1 hL hu).symm)

private lemma mem_closure_ext_h10Pre_iff {L : ℝ} (hL : 0 < L)
    (U : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L) :
    U ∈ closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  have hcl : closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) =
      Subtype.val '' closure (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    apply Set.Subset.antisymm
    · have hclosed_img : IsClosed (Subtype.val '' closure
          (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) := by
        obtain ⟨t, ht_closed, ht_eq⟩ := isClosed_induced_iff.mp
          (isClosed_closure (s := (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
            Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))))
        have himg_eq : Subtype.val '' closure
            (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) =
            t ∩ (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L :
              Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L)) := by
          rw [← ht_eq]; ext x; constructor
          · rintro ⟨⟨y, hy⟩, hyt, rfl⟩; exact ⟨hyt, hy⟩
          · rintro ⟨hxt, hx⟩; exact ⟨⟨x, hx⟩, hxt, rfl⟩
        rw [himg_eq]
        exact ht_closed.inter (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isClosed_H1Box3 L)
      exact hclosed_img.closure_subset_iff.mpr (Set.image_mono subset_closure)
    · exact image_closure_subset_closure_image continuous_subtype_val
  rw [hcl]; constructor
  · rintro ⟨⟨V, hV⟩, hmem, rfl⟩; exact ⟨hV, hmem⟩
  · rintro ⟨hU, hmem⟩; exact ⟨⟨U, hU⟩, hmem, rfl⟩

private lemma mem_H10Box3_iff {L : ℝ} (hL : 0 < L) (U : H1Ambient L) :
    U ∈ H10Box3 L ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U, hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
  let U' : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L := U
  have hset : ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L)) := by
    ext V; constructor
    · rintro ⟨e, he, hb, hjet⟩
      refine ⟨MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.embH1 L hL e (he.of_le (by norm_num)),
        ⟨e, he, hb, rfl⟩, (eq_embH1_of_isH1Jet hL (he.of_le (by norm_num)) hjet).symm⟩
    · rintro ⟨W, ⟨e, he, hb, rfl⟩, rfl⟩
      exact ⟨e, he, hb, isH1Jet_embH1 hL (he.of_le (by norm_num))⟩
  have hcl_eq : closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) =
      closure (Subtype.val '' (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h10Pre L hL :
        Set (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L))) :=
    congrArg closure hset
  have hiff : U' ∈ closure ({ V : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Ambient L |
        ∃ (e : R3 → ℝ), ContDiff ℝ 2 e ∧ VanishesBoxBdryR L e ∧ IsH1Jet L e V }) ↔
      ∃ hU : U' ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        (⟨U', hU⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) ∈
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL := by
    rw [hcl_eq]; exact mem_closure_ext_h10Pre_iff hL U'
  exact hiff

private lemma isWeakH1AnisoHarmonic_iff {L : ℝ} (hL : 0 < L) (A : AnisoMatR 3) (U : H1Ambient L) :
    IsWeakH1AnisoHarmonic L A U ↔
      ∃ hU : U ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L,
        ∀ e ∈ MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H10Box3 L hL,
          MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.h1AnisoBilin L A ⟨U, hU⟩ e = 0 := by
  constructor
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mp hU, fun e he => hharm e.1 ((mem_H10Box3_iff hL e.1).mpr ⟨e.2, he⟩)⟩
  · rintro ⟨hU, hharm⟩
    refine ⟨(mem_H1Box3_iff L U).mpr hU, fun E hE => ?_⟩
    obtain ⟨hE1, hE0⟩ := (mem_H10Box3_iff hL E).mp hE
    exact hharm ⟨E, hE1⟩ hE0

private lemma gapLe_iff {L c C : ℝ} (hL : 0 < L) (hc : 0 < c) {A B : AnisoMatR 3}
    (hA : ∀ i j : Fin 3, Continuous fun x => A x i j)
    (hB : ∀ i j : Fin 3, Continuous fun x => B x i j)
    (hEA : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic c C A)
    (hEB : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic c C B)
    (ε : ℝ) :
    HasWeakH1DtNGapLe L A B ε ↔
      MathlibExt.Analysis.Scattering.NearConstantDtNGap3D.GapLe hL hc hA hB hEA hEB ε := by
  constructor
  · intro hgap g h
    let U₁ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA hEA g
    let U₂ := MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hB hEB g
    exact hgap g.1 h.1 U₁.1 U₂.1
      ((mem_H1Box3_iff L g.1).mpr g.2) ((mem_H1Box3_iff L h.1).mpr h.2)
      ((isWeakH1AnisoHarmonic_iff hL A U₁.1).mpr ⟨U₁.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hA hEA g⟩)
      ((mem_H10Box3_iff hL (U₁.1 - g.1)).mpr ⟨(U₁ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hA hEA g⟩)
      ((isWeakH1AnisoHarmonic_iff hL B U₂.1).mpr ⟨U₂.2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_harmonic hL hc hB hEB g⟩)
      ((mem_H10Box3_iff hL (U₂.1 - g.1)).mpr ⟨(U₂ - g).2,
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift_sub_mem hL hc hB hEB g⟩)
  · intro hgap G H U₁ U₂ hG hH hU₁ hsub₁ hU₂ hsub₂
    let g : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := ⟨G, (mem_H1Box3_iff L G).mp hG⟩
    let h : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L := ⟨H, (mem_H1Box3_iff L H).mp hH⟩
    obtain ⟨hU1m, hU1h⟩ := (isWeakH1AnisoHarmonic_iff hL A U₁).mp hU₁
    obtain ⟨hU2m, hU2h⟩ := (isWeakH1AnisoHarmonic_iff hL B U₂).mp hU₂
    obtain ⟨_, hsub1m⟩ := (mem_H10Box3_iff hL (U₁ - G)).mp hsub₁
    obtain ⟨_, hsub2m⟩ := (mem_H10Box3_iff hL (U₂ - G)).mp hsub₂
    have hU1eq : (⟨U₁, hU1m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA hEA g :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.exists_unique_weakAnisoDirichletLift
        hL hc hA hEA g).choose_spec.2 ⟨U₁, hU1m⟩ ⟨hsub1m, hU1h⟩
    have hU2eq : (⟨U₂, hU2m⟩ : MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.H1Box3 L) =
        MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hB hEB g :=
      (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.exists_unique_weakAnisoDirichletLift
        hL hc hB hEB g).choose_spec.2 ⟨U₂, hU2m⟩ ⟨hsub2m, hU2h⟩
    have h1v : U₁ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hA hEA g).1 :=
      congrArg Subtype.val hU1eq
    have h2v : U₂ = (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.weakAnisoDirichletLift hL hc hB hEB g).1 :=
      congrArg Subtype.val hU2eq
    rw [h1v, h2v]
    exact hgap g h

private lemma fromExtCubeDiffeo {L : ℝ}
    (D : MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo L) :
    IsCubeDiffeo L D.F D.G :=
  ⟨D.smooth_F, D.smooth_G, D.left_inv, D.right_inv, D.K, D.compact, D.inside, D.fix⟩

private lemma cont_finset_sum {ι : Type*} (s : Finset ι) {f : ι → R3 → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integrable_frobSq_push_sub_one {L δ : ℝ} {P : AnisoMatR 3}
    (hMS : MSmall 18 δ P) (hsupp : ∀ x, x ∉ boxSetND b3 L → P x = 0)
    (D : MathlibExt.Analysis.Scattering.CubeDiffeoPush3D.CubeDiffeo (L + 1)) :
    Integrable (fun y => frobSq (pushforwardAniso D.G D.F (fun x => 1 + P x) y - 1)) volume := by
  have hcd : ∀ i j : Fin 3, ContDiff ℝ 1 (fun x => ((1 : Matrix (Fin 3) (Fin 3) ℝ) + P x) i j) :=
    fun i j => contDiff_const.add ((hMS i j).1.of_le (by norm_num))
  have hcont : Continuous (fun y => frobSq (D.push (fun x => 1 + P x) y - 1)) := by
    unfold frobSq
    refine cont_finset_sum _ fun i _ => cont_finset_sum _ fun j _ => ?_
    exact ((D.contDiff_push hcd i j).continuous.sub continuous_const).pow 2
  have hcs : HasCompactSupport (fun y => frobSq (D.push (fun x => 1 + P x) y - 1)) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (D.compact.union (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.isCompact_closedBox3 L))
      fun y hy => ?_
    by_contra hnot
    have hnotK : y ∉ D.K := fun h => hnot (Or.inl h)
    have hnotB : y ∉ boxSetND b3 L := fun h =>
      hnot (Or.inr (MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D.boxSetND_subset_closedBox3 L h))
    have hval : D.push (fun x => 1 + P x) y = 1 := by
      rw [D.push_of_not_mem (fun x => 1 + P x) hnotK, hsupp y hnotB, add_zero]
    exact hy (by simp [hval, sub_self, frobSq])
  exact hcont.integrable_of_hasCompactSupport hcs

end H1Bridge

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
  obtain ⟨δ₁, hδ₁, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.NearConstantGaugeFix3D.log_stability_fix_uncond hL
  refine ⟨δ₁, hδ₁, C, hC, fun δ ε P hPc hE hδ hMS hsupp hε hgap => ?_⟩
  have h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun _ _ => continuous_const
  have hE1 : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic (1 / 2) 2
      (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.isAnisoElliptic_one'
  obtain ⟨D, hfix, hzero, hlog⟩ :=
    hmain δ ε P hPc h1c hE hE1 hδ hMS hsupp hε
      ((gapLe_iff hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε).mp hgap)
  exact ⟨D.F, D.G, fromExtCubeDiffeo D, hfix, integrable_frobSq_push_sub_one hMS hsupp D, hzero, hlog⟩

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
  obtain ⟨δ₁, hδ₁, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_uncond hL
  refine ⟨δ₁, hδ₁, C, hC, fun δ ε P hPc hE hδ hMS hsupp hε hgap => ?_⟩
  have h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j :=
    fun _ _ => continuous_const
  have hE1 : MathlibExt.Analysis.Scattering.AnisotropicCalderon3D.IsAnisoElliptic (1 / 2) 2
      (fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ)) :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.isAnisoElliptic_one'
  obtain ⟨D, hfix, hzero, hlog⟩ :=
    hmain δ ε P hPc h1c hE hE1 hδ hMS hsupp hε
      ((gapLe_iff hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε).mp hgap)
  exact ⟨D.F, D.G, fromExtCubeDiffeo D, hfix, integrable_frobSq_push_sub_one hMS hsupp D, hzero, hlog⟩

theorem anisotropic_calderon_log_stability_hypotheses_nonvacuous_3d {L : ℝ} (hL : 0 < L)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : AnisoMatR 3) (ε : ℝ),
      (∀ i j, Continuous fun x => (1 + P x) i j) ∧
      IsAnisoElliptic (1 / 2) 2 (fun x => 1 + P x) ∧
      P 0 ≠ 0 ∧ MSmall 18 δ P ∧ (∀ x, x ∉ boxSetND b3 L → P x = 0) ∧ 0 < ε ∧ ε < 1 ∧
      HasWeakH1DtNGapLe L (fun x => 1 + P x) (fun _ => 1) ε := by
  obtain ⟨P, hPc, h1c, hE, hE1, ε, hP0, hMS, hsupp, hε0, hε1, hgap⟩ :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.hypotheses_nonvacuous hL hδ
  exact ⟨P, ε, hPc, hE, hP0, hMS, hsupp, hε0, hε1,
    (gapLe_iff hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε).mpr hgap⟩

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
  obtain ⟨δ₁, hδ₁, C, hC, hmain⟩ :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.log_stability_uncond hL
  refine ⟨δ₁, hδ₁, C, hC, fun δ hδ hδ₁' => ?_⟩
  obtain ⟨P, hPc, h1c, hE, hE1, ε, hP0, hMS, hsupp, hε0, hε1, hgap⟩ :=
    MathlibExt.Analysis.Scattering.NearConstantLogStability3D.hypotheses_nonvacuous hL hδ
  obtain ⟨D, hfix, _, hlog⟩ := hmain δ ε P hPc h1c hE hE1 hδ₁' hMS hsupp hε0.le hgap
  exact ⟨P, ε, hPc, hE, hP0, hMS, hsupp, hε0, hε1,
    (gapLe_iff hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε).mpr hgap,
    D.F, D.G, fromExtCubeDiffeo D, hfix, integrable_frobSq_push_sub_one hMS hsupp D, hlog hε1⟩

end AnisotropicCalderonLogStability3DChallenge
end
