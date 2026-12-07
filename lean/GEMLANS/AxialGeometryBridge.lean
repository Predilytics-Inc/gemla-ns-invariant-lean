import NavierStokes.SimilarityHomogeneity
import NavierStokes.PositiveRepresentatives

/-!
# GEMLA-NS Axial Geometry Bridge

Phase I - Task 1K

Establish the exact axial coordinate scaling and
separation formula from OpenAI's physical chart.

No claim is made that separated witnesses exist
in the final velocity support.
-/

noncomputable section

namespace GEMLANS.AxialGeometryBridge

open NavierStokes

/-- Exact physical axial coordinate under the
OpenAI similarity chart map. -/
theorem physical_axial_coordinate
    (h Q : ℝ)
    (p : SimilarityHomogeneity.ChartPoint) :
    (SimilarityHomogeneity.chartToPhysical h Q p).2.2 =
      Q ^ CoordinateAlgebra.D h * p.2.1 := by
  rfl

/-- Exact physical axial separation for two chart points
mapped with the same positive band scale Q. -/
theorem physical_axial_separation
    (h : ℝ) {Q : ℝ} (hQ : 0 < Q)
    (p p' : SimilarityHomogeneity.ChartPoint) :
    |(SimilarityHomogeneity.chartToPhysical h Q p).2.2 -
      (SimilarityHomogeneity.chartToPhysical h Q p').2.2| =
      Q ^ CoordinateAlgebra.D h * |p.2.1 - p'.2.1| := by
  rw [physical_axial_coordinate,
      physical_axial_coordinate]
  rw [← mul_sub, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hQ _)]

/-- A proven normalized separation transfers to a
physical lower bound. Existence of such a pair is
a separate geometric proof obligation. -/
theorem physical_axial_separation_lower
    (h : ℝ) {Q d : ℝ}
    (hQ : 0 < Q) (hd : 0 < d)
    (p p' : SimilarityHomogeneity.ChartPoint)
    (hsep : d ≤ |p.2.1 - p'.2.1|) :
    d * Q ^ CoordinateAlgebra.D h ≤
      |(SimilarityHomogeneity.chartToPhysical h Q p).2.2 -
       (SimilarityHomogeneity.chartToPhysical h Q p').2.2| := by
  rw [physical_axial_separation h hQ p p']
  have hpow : 0 ≤ Q ^ CoordinateAlgebra.D h :=
    (Real.rpow_pos_of_pos hQ _).le
  nlinarith

end GEMLANS.AxialGeometryBridge