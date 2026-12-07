import GEMLANS.MixedRatioBridge

/-!
# GEMLA-NS Scale Certificate Bridge — discharging H_Λ

Requires the upstream field `NominalConeAssembly.Certificate.scale_stable`
(`stabilityScale ε K ≤ Λ` for the chosen axis stage). Since
`stabilityScale ε K = 1 + 500 (J₀ + J₁) K`, it gives `J₁ K / Λ < 1/500 < 3`,
which is the named scale hypothesis H_Λ of Task 1S-g3a.

1. `scaleHypothesis_holds`: H_Λ holds for the actual construction.
2. `mixed_ratio_limit_unconditional`: the mixed transport-ratio limit of
   Task 1S-g4 with no named hypothesis.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.ScaleCertificateBridge

open CorrectionInitialization
open AxisLevelBridge
open AxisSandwichBridge
open RadialSlopeBridge
open CurvatureLeadBridge
open SelectedCurvatureBridge
open MixedRatioBridge

/-- **H_Λ holds** for the actual construction. -/
theorem scaleHypothesis_holds : ScaleHypothesis := by
  have hs := ActualPrimary.certificate.scale_stable
  have hε := stage.preparation.inputs.coefficients.epsilon_pos
  have hJ0 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 0
  have hJ1 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have hK := NaturalEntrance.profileErrorConstant_nonneg stage.preparation.inputs
  have hΛ := stage.scale_pos
  unfold AxisReference.stabilityScale at hs
  show AxisEvaluation.jetBound stage.preparation.inputs.coefficients.epsilon 5 1 0 *
      NaturalProfile.profileErrorConstant stage.preparation.inputs / stage.scale < 3
  rw [div_lt_iff₀ hΛ]
  nlinarith [mul_nonneg hJ0 hK, mul_nonneg hJ1 hK]

/-- **Mixed transport-ratio limit, unconditional.** -/
theorem mixed_ratio_limit_unconditional {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) {ν : ℝ} (hν : 0 < ν) :
    0 < cref * Rcurv ^ 2 / (ν * levLength (4 / 5 * cref)) ∧
      Tendsto (fun τ => Kmix a ν τ) (𝓝[>] 0)
        (𝓝 (cref * Rcurv ^ 2 / (ν * levLength (4 / 5 * cref)))) :=
  mixed_ratio_limit ha scaleHypothesis_holds hν

end GEMLANS.ScaleCertificateBridge
