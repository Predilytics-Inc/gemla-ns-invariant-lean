import NavierStokes.LocalAngularGrowth

noncomputable section

open Filter
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxialTwoPointNonvanishingBridge

/--
General transfer from the final selected velocity to the actual
slow base at an exterior point inside the localization plateau.

No axial coordinate restriction is imposed.
-/
theorem selectedVelocity_eq_base_at_exterior
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {t : ℝ} {x : Space}
    (hw : (t, x) ∈
      ActualExteriorPrefix.exteriorDomain
        (ActualCandidateConstruction.residualBand
          ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold))
    (hsmall :
      |(a 0 : ℝ) *
        PhysicalWaveSum.physicalQ
          CorrectionInitialization.ActualPrimary.h (t, x)| < 1 / 2)
    (ht : 3 / 4 ≤ t)
    (hx : x ∈ SpatialLocalization.plateau) :
    LocalAngularGrowth.selectedVelocity a (t, x) =
      FinalSlowBase.velocity
        CorrectionInitialization.ActualPrimary.certificate
        CorrectionInitialization.ActualPrimary.modulation
        CorrectionInitialization.ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget (t, x) := by
  rw [LocalAngularGrowth.selectedVelocity,
    LocalAngularGrowth.localized_eq_raw ht hx]
  exact LocalAngularGrowth.rawVelocity_eq_base
    (ActualCandidateAssembly.exteriorStages
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    ha hw hsmall

/--
Nonvanishing of the slow base transfers to the final selected
velocity at every eligible exterior point.
-/
theorem selectedVelocity_ne_zero_of_base_ne_zero
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {t : ℝ} {x : Space}
    (hw : (t, x) ∈
      ActualExteriorPrefix.exteriorDomain
        (ActualCandidateConstruction.residualBand
          ActualCandidateConstruction.selectedBudget
          ActualCandidateConstruction.selectedThreshold))
    (hsmall :
      |(a 0 : ℝ) *
        PhysicalWaveSum.physicalQ
          CorrectionInitialization.ActualPrimary.h (t, x)| < 1 / 2)
    (ht : 3 / 4 ≤ t)
    (hx : x ∈ SpatialLocalization.plateau)
    (hbase :
      FinalSlowBase.velocity
        CorrectionInitialization.ActualPrimary.certificate
        CorrectionInitialization.ActualPrimary.modulation
        CorrectionInitialization.ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget (t, x) ≠ 0) :
    LocalAngularGrowth.selectedVelocity a (t, x) ≠ 0 := by
  rw [selectedVelocity_eq_base_at_exterior
    ha hw hsmall ht hx]
  exact hbase

end GEMLANS.AxialTwoPointNonvanishingBridge