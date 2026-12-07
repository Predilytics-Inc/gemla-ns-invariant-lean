import GEMLANS.CartesianPlateauWitnessBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianEventualPlateauBridge

open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

private theorem exponent_pos :
    0 < CoordinateAlgebra.D
      CorrectionInitialization.ActualPrimary.h := by
  have hs := LocalAngularGrowth.selected_exponent_small
  unfold CoordinateAlgebra.D
  linarith

/--
Both Cartesian witnesses eventually belong to the spatial
localization plateau as Q approaches zero from above.
-/
theorem pair_eventually_mem_plateau :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      positivePosition Q ∈ SpatialLocalization.plateau ∧
      negativePosition Q ∈ SpatialLocalization.plateau := by

  have hradContinuous :
      ContinuousAt
        (fun Q : ℝ => Q * exteriorRadius ^ 2)
        (0 : ℝ) :=
    continuousAt_id.mul continuousAt_const

  have hradLim :
      Tendsto
        (fun Q : ℝ => Q * exteriorRadius ^ 2)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hradContinuous.tendsto

  have hradSmall :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        Q * exteriorRadius ^ 2 < 1 / 32 :=
    hradLim.eventually
      (eventually_lt_nhds (by norm_num))

  have hpowLim :
      Tendsto
        (fun Q : ℝ =>
          Q ^ CoordinateAlgebra.D
            CorrectionInitialization.ActualPrimary.h)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc :=
      (Real.continuousAt_rpow_const
        (0 : ℝ)
        (CoordinateAlgebra.D
          CorrectionInitialization.ActualPrimary.h)
        (Or.inr exponent_pos.le)).tendsto
    simpa [Real.zero_rpow exponent_pos.ne'] using hc

  have hhalfLim :
      Tendsto
        (fun Q : ℝ =>
          Q ^ CoordinateAlgebra.D
            CorrectionInitialization.ActualPrimary.h / 2)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hpowLim.div_const 2

  have haxialSmall :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        Q ^ CoordinateAlgebra.D
          CorrectionInitialization.ActualPrimary.h / 2 < 1 / 8 :=
    hhalfLim.eventually
      (eventually_lt_nhds (by norm_num))

  have hpositive :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  filter_upwards
    [hradSmall.filter_mono nhdsWithin_le_nhds,
     haxialSmall.filter_mono nhdsWithin_le_nhds,
     hpositive]
    with Q hr ha hp

  exact CartesianPlateauWitnessBridge.pair_mem_plateau hp hr ha

end GEMLANS.CartesianEventualPlateauBridge