import GEMLANS.ExplicitExteriorRadiusBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.ExplicitCartesianExteriorWitnessBridge

open CorrectionInitialization

/-- Common physical time of both witnesses. -/
noncomputable def witnessTime (Q : ℝ) : ℝ :=
  1 - 3 * Q / 4

/-- Positive-axial Cartesian witness. -/
noncomputable def positivePosition (Q : ℝ) : Space :=
  (Real.sqrt Q *
    ExplicitExteriorRadiusBridge.exteriorRadius) •
      coordinateVector 0 +
  (Q ^ CoordinateAlgebra.D ActualPrimary.h / 2) •
      coordinateVector 2

/-- Negative-axial Cartesian witness. -/
noncomputable def negativePosition (Q : ℝ) : Space :=
  (Real.sqrt Q *
    ExplicitExteriorRadiusBridge.exteriorRadius) •
      coordinateVector 0 -
  (Q ^ CoordinateAlgebra.D ActualPrimary.h / 2) •
      coordinateVector 2

/-- Positive physical spacetime witness. -/
noncomputable def positivePoint (Q : ℝ) : SpaceTime :=
  (witnessTime Q, positivePosition Q)

/-- Negative physical spacetime witness. -/
noncomputable def negativePoint (Q : ℝ) : SpaceTime :=
  (witnessTime Q, negativePosition Q)

/-- Both witnesses share exactly the same physical time. -/
theorem common_time (Q : ℝ) :
    (positivePoint Q).1 = (negativePoint Q).1 := by
  rfl

/-- The positive witness has the intended axial coordinate. -/
theorem positive_axial (Q : ℝ) :
    positivePosition Q 2 =
      Q ^ CoordinateAlgebra.D ActualPrimary.h / 2 := by
  simp [positivePosition, coordinateVector]

/-- The negative witness has the opposite axial coordinate. -/
theorem negative_axial (Q : ℝ) :
    negativePosition Q 2 =
      -(Q ^ CoordinateAlgebra.D ActualPrimary.h / 2) := by
  simp [negativePosition, coordinateVector]

/-- Exact axial separation of the two Cartesian witnesses. -/
theorem axial_difference (Q : ℝ) :
    positivePosition Q 2 - negativePosition Q 2 =
      Q ^ CoordinateAlgebra.D ActualPrimary.h := by
  rw [positive_axial, negative_axial]
  ring

end GEMLANS.ExplicitCartesianExteriorWitnessBridge