import GEMLANS.CartesianPhysicalProfileBridge
import GEMLANS.ExplicitAxialExteriorWitnessBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianSimilarityScaleBridge

open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

private theorem h_pos :
    0 < CorrectionInitialization.ActualPrimary.h :=
  NavierStokes.LocalAngularGrowth.selected_exponent_small.1

private theorem h_lt_half :
    CorrectionInitialization.ActualPrimary.h < 1 / 2 := by
  have hs :=
    NavierStokes.LocalAngularGrowth.selected_exponent_small
  linarith

theorem positive_physicalQ (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.q
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (positivePoint Q).1 (positivePoint Q).2) = Q := by
  rw [CartesianPhysicalProfileBridge.positive_profile_eq_chart Q hQ.le]
  exact ExplicitAxialExteriorWitnessBridge.positive_physicalQ_eq
    h_pos h_lt_half hQ exteriorRadius

theorem negative_physicalQ (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.q
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (negativePoint Q).1 (negativePoint Q).2) = Q := by
  rw [CartesianPhysicalProfileBridge.negative_profile_eq_chart Q hQ.le]
  exact ExplicitAxialExteriorWitnessBridge.negative_physicalQ_eq
    h_pos h_lt_half hQ exteriorRadius

theorem positive_physicalX (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.X
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (positivePoint Q).1 (positivePoint Q).2) =
      LocalAngularGrowth.innerRadius := by
  rw [CartesianPhysicalProfileBridge.positive_profile_eq_chart Q hQ.le]
  rw [ExplicitAxialExteriorWitnessBridge.positive_physicalX_eq
    h_pos h_lt_half hQ exteriorRadius]
  exact ExplicitExteriorRadiusBridge.exteriorRadius_squared

theorem negative_physicalX (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.X
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (negativePoint Q).1 (negativePoint Q).2) =
      LocalAngularGrowth.innerRadius := by
  rw [CartesianPhysicalProfileBridge.negative_profile_eq_chart Q hQ.le]
  rw [ExplicitAxialExteriorWitnessBridge.negative_physicalX_eq
    h_pos h_lt_half hQ exteriorRadius]
  exact ExplicitExteriorRadiusBridge.exteriorRadius_squared

end GEMLANS.CartesianSimilarityScaleBridge