import GEMLANS.AxialWitnessBridge
import GEMLANS.AxialGeometryBridge

/-!
# GEMLA-NS Physical Axial Witness Bridge

Task 1M

Transfer the explicit normalized reference witnesses
to a common physical time and compute their exact
physical axial separation.

No final velocity-support membership is asserted.
-/

noncomputable section

namespace GEMLANS.PhysicalAxialWitnessBridge

open NavierStokes

/-- Both reference witnesses map to the same physical time. -/
theorem witness_common_physical_time
    (h Q R : ℝ) :
    (SimilarityHomogeneity.chartToPhysical h Q
      (AxialWitnessBridge.positivePoint R)).1 =
    (SimilarityHomogeneity.chartToPhysical h Q
      (AxialWitnessBridge.negativePoint R)).1 := by
  rfl

/-- Exact physical axial separation of the explicit pair. -/
theorem witness_physical_axial_separation
    (h : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (R : ℝ) :
    |(SimilarityHomogeneity.chartToPhysical h Q
        (AxialWitnessBridge.positivePoint R)).2.2 -
      (SimilarityHomogeneity.chartToPhysical h Q
        (AxialWitnessBridge.negativePoint R)).2.2| =
      Q ^ CoordinateAlgebra.D h := by
  rw [AxialGeometryBridge.physical_axial_separation
    h hQ
    (AxialWitnessBridge.positivePoint R)
    (AxialWitnessBridge.negativePoint R)]
  rw [AxialWitnessBridge.reference_pair_separation]
  ring

/-- The common physical time is exactly 1 - 3Q/4. -/
theorem witness_physical_time_formula
    (h Q R : ℝ) :
    (SimilarityHomogeneity.chartToPhysical h Q
      (AxialWitnessBridge.positivePoint R)).1 =
      1 - Q * (3 / 4 : ℝ) := by
  rfl

end GEMLANS.PhysicalAxialWitnessBridge