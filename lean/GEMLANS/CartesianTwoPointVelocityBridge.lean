import GEMLANS.CartesianCombinedAdmissibilityBridge
import GEMLANS.AxialTwoPointNonvanishingBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianTwoPointVelocityBridge

open ExplicitCartesianExteriorWitnessBridge

/--
The selected final velocity agrees with the actual slow base
at both explicit axially separated Cartesian witnesses
for all sufficiently small positive physical scales.
-/
theorem pair_eventually_selected_eq_base
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      (LocalAngularGrowth.selectedVelocity a
          (positivePoint Q) =
        FinalSlowBase.velocity
          CorrectionInitialization.ActualPrimary.certificate
          CorrectionInitialization.ActualPrimary.modulation
          CorrectionInitialization.ActualPrimary.upper
          ActualCandidateConstruction.selectedBudget
          (positivePoint Q)) ∧
      (LocalAngularGrowth.selectedVelocity a
          (negativePoint Q) =
        FinalSlowBase.velocity
          CorrectionInitialization.ActualPrimary.certificate
          CorrectionInitialization.ActualPrimary.modulation
          CorrectionInitialization.ActualPrimary.upper
          ActualCandidateConstruction.selectedBudget
          (negativePoint Q)) := by

  let Nr :=
    ActualCandidateConstruction.residualBand
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold

  have hAdmissible :=
    CartesianCombinedAdmissibilityBridge.pair_eventually_admissible
      a Nr

  filter_upwards [hAdmissible] with Q hQ

  rcases hQ with
    ⟨⟨hExtP, hExtM⟩,
     ⟨hPlatP, hPlatM⟩,
     ⟨hTimeP, hTimeM⟩,
     ⟨hCutP, hCutM⟩⟩

  constructor

  · exact
      AxialTwoPointNonvanishingBridge.selectedVelocity_eq_base_at_exterior
        ha hExtP hCutP hTimeP hPlatP

  · exact
      AxialTwoPointNonvanishingBridge.selectedVelocity_eq_base_at_exterior
        ha hExtM hCutM hTimeM hPlatM

end GEMLANS.CartesianTwoPointVelocityBridge