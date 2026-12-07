import GEMLANS.CartesianSimilarityScaleBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianAxialCoordinateBridge

open ExplicitCartesianExteriorWitnessBridge

private theorem h_pos :
    0 < CorrectionInitialization.ActualPrimary.h :=
  LocalAngularGrowth.selected_exponent_small.1

private theorem h_lt_half :
    CorrectionInitialization.ActualPrimary.h < 1 / 2 := by
  have hs := LocalAngularGrowth.selected_exponent_small
  linarith

/-- Positive reference chart has normalized axial coordinate 1/2. -/
theorem positive_chartEta
    (R : ℝ) :
    SimilarityHomogeneity.chartEta
      CorrectionInitialization.ActualPrimary.h
      (GEMLANS.AxialWitnessBridge.positivePoint R) =
        (1 / 2 : ℝ) := by
  change
    (1 / 2 : ℝ) /
      (SimilarityHomogeneity.chartQ
        CorrectionInitialization.ActualPrimary.h
        (GEMLANS.AxialWitnessBridge.positivePoint R)) ^
          ((1 - 2 * CorrectionInitialization.ActualPrimary.h) / 2)
      = 1 / 2
  rw [ExplicitAxialExteriorWitnessBridge.positive_chartQ_eq_one
    h_pos h_lt_half R]
  norm_num

/-- Negative reference chart has normalized axial coordinate -1/2. -/
theorem negative_chartEta
    (R : ℝ) :
    SimilarityHomogeneity.chartEta
      CorrectionInitialization.ActualPrimary.h
      (GEMLANS.AxialWitnessBridge.negativePoint R) =
        (-1 / 2 : ℝ) := by
  change
    (-1 / 2 : ℝ) /
      (SimilarityHomogeneity.chartQ
        CorrectionInitialization.ActualPrimary.h
        (GEMLANS.AxialWitnessBridge.negativePoint R)) ^
          ((1 - 2 * CorrectionInitialization.ActualPrimary.h) / 2)
      = -1 / 2
  rw [ExplicitAxialExteriorWitnessBridge.negative_chartQ_eq_one
    h_pos h_lt_half R]
  norm_num

/-- Physical normalized axial coordinate of the positive witness. -/
theorem positive_physicalEta
    (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.eta
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (positivePoint Q).1 (positivePoint Q).2) =
        (1 / 2 : ℝ) := by
  rw [CartesianPhysicalProfileBridge.positive_profile_eq_chart Q hQ.le]
  rw [SimilarityHomogeneity.eta_chartToPhysical
    h_pos h_lt_half hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.positivePoint])]
  exact positive_chartEta ExplicitExteriorRadiusBridge.exteriorRadius

/-- Physical normalized axial coordinate of the negative witness. -/
theorem negative_physicalEta
    (Q : ℝ) (hQ : 0 < Q) :
    SimilarityProfile.eta
      CorrectionInitialization.ActualPrimary.h
      (AxisymmetricFields.profilePoint
        (negativePoint Q).1 (negativePoint Q).2) =
        (-1 / 2 : ℝ) := by
  rw [CartesianPhysicalProfileBridge.negative_profile_eq_chart Q hQ.le]
  rw [SimilarityHomogeneity.eta_chartToPhysical
    h_pos h_lt_half hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.negativePoint])]
  exact negative_chartEta ExplicitExteriorRadiusBridge.exteriorRadius

/-- Full normalized Cartesian chart of the positive witness. -/
theorem positive_cartesianChart
    (Q : ℝ) (hQ : 0 < Q) :
    SlowBorelBase.cartesianChart
      CorrectionInitialization.ActualPrimary.h (positivePoint Q) =
      (Q, (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ))) := by
  apply Prod.ext
  · change
      SimilarityProfile.q
        CorrectionInitialization.ActualPrimary.h
        (AxisymmetricFields.profilePoint
          (positivePoint Q).1 (positivePoint Q).2) = Q
    exact CartesianSimilarityScaleBridge.positive_physicalQ Q hQ
  · apply Prod.ext
    · change
        SimilarityProfile.X
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (positivePoint Q).1 (positivePoint Q).2) =
          LocalAngularGrowth.innerRadius
      exact CartesianSimilarityScaleBridge.positive_physicalX Q hQ
    · change
        SimilarityProfile.eta
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (positivePoint Q).1 (positivePoint Q).2) = 1 / 2
      exact positive_physicalEta Q hQ

/-- Full normalized Cartesian chart of the negative witness. -/
theorem negative_cartesianChart
    (Q : ℝ) (hQ : 0 < Q) :
    SlowBorelBase.cartesianChart
      CorrectionInitialization.ActualPrimary.h (negativePoint Q) =
      (Q, (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ))) := by
  apply Prod.ext
  · change
      SimilarityProfile.q
        CorrectionInitialization.ActualPrimary.h
        (AxisymmetricFields.profilePoint
          (negativePoint Q).1 (negativePoint Q).2) = Q
    exact CartesianSimilarityScaleBridge.negative_physicalQ Q hQ
  · apply Prod.ext
    · change
        SimilarityProfile.X
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (negativePoint Q).1 (negativePoint Q).2) =
          LocalAngularGrowth.innerRadius
      exact CartesianSimilarityScaleBridge.negative_physicalX Q hQ
    · change
        SimilarityProfile.eta
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (negativePoint Q).1 (negativePoint Q).2) = -1 / 2
      exact negative_physicalEta Q hQ

end GEMLANS.CartesianAxialCoordinateBridge