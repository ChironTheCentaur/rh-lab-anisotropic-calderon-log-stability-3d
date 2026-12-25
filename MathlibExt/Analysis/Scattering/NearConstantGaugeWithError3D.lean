/-
Copyright (c) 2026 ATLAS Formalization Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ATLAS Formalization Project
-/
module

public import MathlibExt.Analysis.Scattering.NearConstantGaugeAssembly3D
public import MathlibExt.Analysis.Scattering.GaugeRegularityAssembly3D
public import MathlibExt.Analysis.Scattering.HarmonicInterior3D

/-!
# The gauge step with an error linear in `ε` (rung A2), unconditional

`GaugeWithError L hL` is the statement the capstone (rung A4) takes as its named input, copied
verbatim from the A4 file `NearConstantStability3D`. `gaugeWithError` proves it for every
`L > 0` with no hypotheses: `NearConstantGaugeAssembly3D.gauge_with_error` proves it from the two
named inputs `GaugeRegularity L hL` and `HarmonicInterior`, which
`GaugeRegularityAssembly3D.gaugeRegularity` and `HarmonicInterior3D.harmonicInterior` prove.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open MeasureTheory Set Filter Complex

namespace MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D
open scoped ENNReal ContDiff RealInnerProductSpace

open MathlibExt.Analysis.Scattering.FaddeevCGOInversionND
open MathlibExt.Analysis.Scattering.NearConstantFourier3D
open MathlibExt.Analysis.Scattering.NearConstantSmallNorm3D
open MathlibExt.Analysis.Scattering.NearConstantDtNGap3D
open MathlibExt.Analysis.Scattering.NearConstantGaugeError3D
open MathlibExt.Analysis.Scattering.CubeDiffeoPush3D
open MathlibExt.Analysis.Scattering.InteriorGaugeKernelSubCube3D
open MathlibExt.Analysis.Scattering.BoxSobolevH1DtN3D hiding closedBox3
open MathlibExt.Analysis.Scattering.AnisotropicCalderon3D
open MathlibExt.Analysis.Scattering.RealAnalyticAnisotropicCalderon3D (b3)

/-- `ℝ³` as Euclidean space. -/
local notation "R3" => EuclideanSpace ℝ (Fin 3)

/-- **Named input (rung A2, paper §1c, §2, §3).** For `P` small in `C¹⁸`, zero off `Q_L`, whose
weak DtN data are `ε`-close to those of `1` on `Q_L`, there is a coordinate change `D`, the
identity off `Q_{L+1/2}`, such that `H = D_*(1 + P) - 1` is `C⁵`-small, zero off `Q_{L+1/2}`,
symmetric, has `|κ · Ĥ(κ)| ≤ K ε |κ|`, and pairs weak `(1 + H)`-solutions `u` with weak harmonic `v` on
`Q_{L+1}` with an error: `|∫ H ∇u · ∇v| ≤ K ε ‖u‖ ‖v‖` (full `H¹(Q_{L+1})` norms). -/
def GaugeWithError (L : ℝ) (hL : 0 < L) : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∃ K : ℝ, 0 < K ∧
    ∀ (δ ε : ℝ) (P : R3 → Matrix (Fin 3) (Fin 3) ℝ)
      (hPc : ∀ i j, Continuous fun x => (1 + P x) i j)
      (h1c : ∀ i j : Fin 3, Continuous fun _ : R3 => (1 : Matrix (Fin 3) (Fin 3) ℝ) i j)
      (hE : IsAnisoElliptic (1 / 2) 2 fun x => 1 + P x)
      (hE1 : IsAnisoElliptic (1 / 2) 2 fun _ : R3 => 1),
      δ ≤ δ₀ → MSmall 18 δ P → (∀ x, x ∉ boxSetND b3 L → P x = 0) → 0 ≤ ε →
      GapLe hL (by norm_num : (0 : ℝ) < 1 / 2) hPc h1c hE hE1 ε →
      ∃ D : CubeDiffeo (L + 1), (∀ x : R3, (∃ j, (L + 1 / 2) / 2 ≤ |x j|) → D.F x = x) ∧
        ∃ H : R3 → Matrix (Fin 3) (Fin 3) ℝ,
          (∀ y, D.push (fun x => 1 + P x) y = 1 + H y) ∧
          MSmall 5 (K * δ) H ∧ (∀ y, y ∉ boxSetND b3 (L + 1 / 2) → H y = 0) ∧
          (∀ y, (H y).IsSymm) ∧
          (∀ (κ : R3) (k : Fin 3), ‖∑ i, (κ i : ℂ) * hatH H κ i k‖ ≤ K * ε * ‖κ‖) ∧
          ∀ u v : H1Box3 (L + 1),
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL),
              h1AnisoBilin (L + 1) (fun x => 1 + H x) u e = 0) →
            (∀ e ∈ H10Box3 (L + 1) (pos_succ hL), h1AnisoBilin (L + 1) (fun _ => 1) v e = 0) →
            |h1AnisoBilin (L + 1) H u v| ≤ K * ε * ‖u‖ * ‖v‖


/-- **Rung A2 from the two named inputs.** -/
theorem gaugeWithError_of {L : ℝ} (hL : 0 < L) (hGR : GaugeRegularity L hL)
    (hHI : HarmonicInterior) : GaugeWithError L hL :=
  NearConstantGaugeAssembly3D.gauge_with_error hL hGR hHI

/-- **Rung A2, unconditional.** -/
theorem gaugeWithError (L : ℝ) (hL : 0 < L) : GaugeWithError L hL :=
  gaugeWithError_of hL (GaugeRegularityAssembly3D.gaugeRegularity L hL)
    HarmonicInterior3D.harmonicInterior

end MathlibExt.Analysis.Scattering.NearConstantGaugeWithError3D
