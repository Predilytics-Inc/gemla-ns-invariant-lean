import GEMLANS.CartesianProfileCoordinateBridge
import NavierStokes.SpatialLocalization

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianPlateauWitnessBridge

open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

/--
The positive witness has exact squared radial distance
Q times the squared exterior radius.
-/
theorem positive_radialSquare
    (Q : ℝ) (hQ : 0 ≤ Q) :
    SpatialLocalization.radialSquare
      (positivePosition Q) =
      Q * exteriorRadius ^ 2 := by
  have hidentity :
      SpatialLocalization.radialSquare
        (positivePosition Q) =
      2 * AxisymmetricFields.radialEnergy
        (positivePosition Q) := by
    simp only [SpatialLocalization.radialSquare,
      AxisymmetricFields.radialEnergy]
    ring
  rw [hidentity,
    CartesianProfileCoordinateBridge.positive_radialEnergy Q hQ]
  ring

/-- The negative witness has identical squared radial distance. -/
theorem negative_radialSquare
    (Q : ℝ) (hQ : 0 ≤ Q) :
    SpatialLocalization.radialSquare
      (negativePosition Q) =
      Q * exteriorRadius ^ 2 := by
  have hidentity :
      SpatialLocalization.radialSquare
        (negativePosition Q) =
      2 * AxisymmetricFields.radialEnergy
        (negativePosition Q) := by
    simp only [SpatialLocalization.radialSquare,
      AxisymmetricFields.radialEnergy]
    ring
  rw [hidentity,
    CartesianProfileCoordinateBridge.negative_radialEnergy Q hQ]
  ring

/--
Both points belong to the spatial localization plateau
whenever the explicit radial and axial bounds hold.
-/
theorem pair_mem_plateau
    {Q : ℝ}
    (hQ : 0 < Q)
    (hrad :
      Q * exteriorRadius ^ 2 < 1 / 32)
    (haxial :
      Q ^ CoordinateAlgebra.D
        CorrectionInitialization.ActualPrimary.h / 2 < 1 / 8) :
    positivePosition Q ∈ SpatialLocalization.plateau ∧
      negativePosition Q ∈ SpatialLocalization.plateau := by
  have hpow :
      0 ≤ Q ^ CoordinateAlgebra.D
        CorrectionInitialization.ActualPrimary.h :=
    Real.rpow_nonneg hQ.le _
  have hhalf :
      0 ≤ Q ^ CoordinateAlgebra.D
        CorrectionInitialization.ActualPrimary.h / 2 :=
    div_nonneg hpow (by norm_num)
  constructor
  · change
      SpatialLocalization.radialSquare
        (positivePosition Q) < 1 / 32 ∧
      |positivePosition Q 2| < 1 / 8
    constructor
    · rw [positive_radialSquare Q hQ.le]
      exact hrad
    · rw [positive_axial, abs_of_nonneg hhalf]
      exact haxial
  · change
      SpatialLocalization.radialSquare
        (negativePosition Q) < 1 / 32 ∧
      |negativePosition Q 2| < 1 / 8
    constructor
    · rw [negative_radialSquare Q hQ.le]
      exact hrad
    · rw [negative_axial, abs_neg, abs_of_nonneg hhalf]
      exact haxial

end GEMLANS.CartesianPlateauWitnessBridge