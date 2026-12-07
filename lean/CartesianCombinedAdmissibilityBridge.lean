import GEMLANS.CartesianExteriorMembershipBridge
import GEMLANS.CartesianEventualPlateauBridge
import GEMLANS.CartesianTimeCutoffBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianCombinedAdmissibilityBridge

open ExplicitCartesianExteriorWitnessBridge

/--
Both Cartesian witnesses eventually satisfy all geometric,
localization, temporal, and zeroth-stage cutoff conditions
required for selected-to-base velocity transfer.
-/
theorem pair_eventually_admissible
    (a : ℕ → ℕ) (Nr : ℕ) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      (positivePoint Q ∈
          ActualExteriorPrefix.exteriorDomain Nr ∧
       negativePoint Q ∈
          ActualExteriorPrefix.exteriorDomain Nr) ∧
      (positivePosition Q ∈ SpatialLocalization.plateau ∧
       negativePosition Q ∈ SpatialLocalization.plateau) ∧
      (3 / 4 ≤ (positivePoint Q).1 ∧
       3 / 4 ≤ (negativePoint Q).1) ∧
      (|(a 0 : ℝ) *
          PhysicalWaveSum.physicalQ
            CorrectionInitialization.ActualPrimary.h
            (positivePoint Q)| < 1 / 2 ∧
       |(a 0 : ℝ) *
          PhysicalWaveSum.physicalQ
            CorrectionInitialization.ActualPrimary.h
            (negativePoint Q)| < 1 / 2) := by

  have hQsmall :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        Q < ChartScales.Q Nr :=
    Iio_mem_nhds (ChartScales.Q_pos Nr)

  have htime :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        Q < 1 / 3 :=
    Iio_mem_nhds (by norm_num)

  have hcutlim :
      Tendsto
        (fun Q : ℝ => |(a 0 : ℝ) * Q|)
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc :
        ContinuousAt
          (fun Q : ℝ => |(a 0 : ℝ) * Q|)
          (0 : ℝ) :=
      (continuousAt_const.mul continuousAt_id).abs
    simpa using hc.tendsto

  have hcut :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        |(a 0 : ℝ) * Q| < 1 / 2 :=
    hcutlim.eventually
      (eventually_lt_nhds (by norm_num))

  have hpos :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  have hplateau :=
    CartesianEventualPlateauBridge.pair_eventually_mem_plateau

  filter_upwards
    [hQsmall.filter_mono nhdsWithin_le_nhds,
     htime.filter_mono nhdsWithin_le_nhds,
     hcut.filter_mono nhdsWithin_le_nhds,
     hpos,
     hplateau]
    with Q hscale ht hsmall hpositive hp

  exact
    ⟨CartesianExteriorMembershipBridge.pair_exterior
        hpositive hscale,
     hp,
     CartesianTimeCutoffBridge.pair_late_time ht.le,
     CartesianTimeCutoffBridge.pair_cutoff
       hpositive hsmall⟩

end GEMLANS.CartesianCombinedAdmissibilityBridge