import GEMLANS.CartesianProfileCoordinateBridge
import GEMLANS.AxialWitnessBridge
import NavierStokes.SimilarityHomogeneity

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianPhysicalProfileBridge

open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

/-- Exact Cartesian-to-physical chart identity, positive axial point. -/
theorem positive_profile_eq_chart
    (Q : ℝ) (hQ : 0 ≤ Q) :
    AxisymmetricFields.profilePoint
      (positivePoint Q).1 (positivePoint Q).2 =
    SimilarityHomogeneity.chartToPhysical
      CorrectionInitialization.ActualPrimary.h Q
      (GEMLANS.AxialWitnessBridge.positivePoint exteriorRadius) := by
  apply Prod.ext
  · change 1 - 3 * Q / 4 = 1 - Q * (3 / 4 : ℝ)
    ring
  · apply Prod.ext
    · change
        AxisymmetricFields.radialEnergy (positivePosition Q) =
          Q * (exteriorRadius ^ 2 / 2)
      rw [CartesianProfileCoordinateBridge.positive_radialEnergy Q hQ]
      ring
    · change
        positivePosition Q 2 =
          Q ^ CoordinateAlgebra.D
            CorrectionInitialization.ActualPrimary.h * (1 / 2 : ℝ)
      rw [positive_axial]
      ring

/-- Exact Cartesian-to-physical chart identity, negative axial point. -/
theorem negative_profile_eq_chart
    (Q : ℝ) (hQ : 0 ≤ Q) :
    AxisymmetricFields.profilePoint
      (negativePoint Q).1 (negativePoint Q).2 =
    SimilarityHomogeneity.chartToPhysical
      CorrectionInitialization.ActualPrimary.h Q
      (GEMLANS.AxialWitnessBridge.negativePoint exteriorRadius) := by
  apply Prod.ext
  · change 1 - 3 * Q / 4 = 1 - Q * (3 / 4 : ℝ)
    ring
  · apply Prod.ext
    · change
        AxisymmetricFields.radialEnergy (negativePosition Q) =
          Q * (exteriorRadius ^ 2 / 2)
      rw [CartesianProfileCoordinateBridge.negative_radialEnergy Q hQ]
      ring
    · change
        negativePosition Q 2 =
          Q ^ CoordinateAlgebra.D
            CorrectionInitialization.ActualPrimary.h * (-1 / 2 : ℝ)
      rw [negative_axial]
      ring

end GEMLANS.CartesianPhysicalProfileBridge