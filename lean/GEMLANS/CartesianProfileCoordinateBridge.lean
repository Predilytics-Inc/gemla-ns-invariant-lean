import GEMLANS.ExplicitCartesianExteriorWitnessBridge
import NavierStokes.SimilarityHomogeneity

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianProfileCoordinateBridge

open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

/--
The positive Cartesian witness has the exact radial energy
required by the physical similarity chart.
-/
theorem positive_radialEnergy
    (Q : ℝ) (hQ : 0 ≤ Q) :
    AxisymmetricFields.radialEnergy (positivePosition Q) =
      Q * exteriorRadius ^ 2 / 2 := by
  simp [AxisymmetricFields.radialEnergy,
    positivePosition, coordinateVector,
    mul_pow, Real.sq_sqrt hQ]

/--
The negative Cartesian witness has the same radial energy.
Changing the axial sign does not change the radial coordinate.
-/
theorem negative_radialEnergy
    (Q : ℝ) (hQ : 0 ≤ Q) :
    AxisymmetricFields.radialEnergy (negativePosition Q) =
      Q * exteriorRadius ^ 2 / 2 := by
  simp [AxisymmetricFields.radialEnergy,
    negativePosition, coordinateVector,
    mul_pow, Real.sq_sqrt hQ]

end GEMLANS.CartesianProfileCoordinateBridge