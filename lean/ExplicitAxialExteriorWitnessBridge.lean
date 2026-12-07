import GEMLANS.AxialWitnessBridge
import NavierStokes.SimilarityHomogeneity

noncomputable section

open NavierStokes

namespace GEMLANS.ExplicitAxialExteriorWitnessBridge

/-- The positive reference witness has unit normalized scale. -/
theorem positive_chartQ_eq_one
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (R : ℝ) :
    SimilarityHomogeneity.chartQ h
      (GEMLANS.AxialWitnessBridge.positivePoint R) = 1 := by
  have hq :
      (1 : ℝ) =
        SimilarityCoordinates.coordinateQ (2 * h)
          ((3 / 4 : ℝ), (1 / 2 : ℝ)) := by
    apply SimilarityCoordinates.eq_coordinateQ
      (by linarith) (by linarith)
      (by norm_num) (by norm_num)
    norm_num [SimilarityCoordinates.forwardScalar]
  simpa [SimilarityHomogeneity.chartQ,
    GEMLANS.AxialWitnessBridge.positivePoint] using hq.symm

/-- The negative reference witness has unit normalized scale. -/
theorem negative_chartQ_eq_one
    {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (R : ℝ) :
    SimilarityHomogeneity.chartQ h
      (GEMLANS.AxialWitnessBridge.negativePoint R) = 1 := by
  have hq :
      (1 : ℝ) =
        SimilarityCoordinates.coordinateQ (2 * h)
          ((3 / 4 : ℝ), (-1 / 2 : ℝ)) := by
    apply SimilarityCoordinates.eq_coordinateQ
      (by linarith) (by linarith)
      (by norm_num) (by norm_num)
    norm_num [SimilarityCoordinates.forwardScalar]
  simpa [SimilarityHomogeneity.chartQ,
    GEMLANS.AxialWitnessBridge.negativePoint] using hq.symm

/-- Exact physical similarity scale of the positive witness. -/
theorem positive_physicalQ_eq
    {h Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (R : ℝ) :
    SimilarityProfile.q h
      (SimilarityHomogeneity.chartToPhysical h Q
        (GEMLANS.AxialWitnessBridge.positivePoint R)) = Q := by
  rw [SimilarityHomogeneity.q_chartToPhysical
    hh hh1 hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.positivePoint])]
  rw [positive_chartQ_eq_one hh hh1]
  ring

/-- Exact physical similarity scale of the negative witness. -/
theorem negative_physicalQ_eq
    {h Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (R : ℝ) :
    SimilarityProfile.q h
      (SimilarityHomogeneity.chartToPhysical h Q
        (GEMLANS.AxialWitnessBridge.negativePoint R)) = Q := by
  rw [SimilarityHomogeneity.q_chartToPhysical
    hh hh1 hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.negativePoint])]
  rw [negative_chartQ_eq_one hh hh1]
  ring

/-- The positive witness retains normalized radial coordinate R²/2. -/
theorem positive_physicalX_eq
    {h Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (R : ℝ) :
    SimilarityProfile.X h
      (SimilarityHomogeneity.chartToPhysical h Q
        (GEMLANS.AxialWitnessBridge.positivePoint R)) =
      R ^ 2 / 2 := by
  rw [SimilarityHomogeneity.X_chartToPhysical
    hh hh1 hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.positivePoint])]
  change
    (R ^ 2 / 2) /
      SimilarityHomogeneity.chartQ h
        (GEMLANS.AxialWitnessBridge.positivePoint R) =
      R ^ 2 / 2
  rw [positive_chartQ_eq_one hh hh1]
  ring

/-- The negative witness retains normalized radial coordinate R²/2. -/
theorem negative_physicalX_eq
    {h Q : ℝ}
    (hh : 0 < h) (hh1 : h < 1 / 2)
    (hQ : 0 < Q) (R : ℝ) :
    SimilarityProfile.X h
      (SimilarityHomogeneity.chartToPhysical h Q
        (GEMLANS.AxialWitnessBridge.negativePoint R)) =
      R ^ 2 / 2 := by
  rw [SimilarityHomogeneity.X_chartToPhysical
    hh hh1 hQ
    (by norm_num [GEMLANS.AxialWitnessBridge.negativePoint])]
  change
    (R ^ 2 / 2) /
      SimilarityHomogeneity.chartQ h
        (GEMLANS.AxialWitnessBridge.negativePoint R) =
      R ^ 2 / 2
  rw [negative_chartQ_eq_one hh hh1]
  ring

end GEMLANS.ExplicitAxialExteriorWitnessBridge