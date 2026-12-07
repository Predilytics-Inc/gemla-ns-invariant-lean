import NavierStokes.LocalAngularGrowth

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxialExteriorWitnessBridge

/--
A physical point strictly inside the left radial boundary of the
active correction annulus belongs to the exterior domain,
provided its time and physical similarity scale are admissible.
-/
theorem exterior_of_inner_radial_chart
    {Nr : ℕ}
    {w : SpaceTime}
    (ht : w ∈ PhysicalWaveSum.preterminal)
    (hq :
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h w <
          ChartScales.Q Nr)
    (hinner :
      (SlowBorelBase.cartesianChart
        CorrectionInitialization.ActualPrimary.h w).2.1 <
          NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal) :
    w ∈ ActualExteriorPrefix.exteriorDomain Nr := by
  apply ActualExteriorPrefix.mem_exteriorDomain.mpr
  refine ⟨ht, hq, ?_⟩
  intro hactive
  change
    (SlowBorelBase.cartesianChart
      CorrectionInitialization.ActualPrimary.h w).2.1 ∈
        Set.Icc
          (NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal)
          (NominalConeAssembly.activeRight
            CorrectionInitialization.ActualPrimary.nominal)
    at hactive
  exact (not_le_of_gt hinner) hactive.1

/--
Exterior-domain membership for two physical points at once.
The points may have distinct axial coordinates.
-/
theorem exterior_pair_of_inner_radial_chart
    {Nr : ℕ}
    {wPlus wMinus : SpaceTime}
    (htPlus : wPlus ∈ PhysicalWaveSum.preterminal)
    (htMinus : wMinus ∈ PhysicalWaveSum.preterminal)
    (hqPlus :
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h wPlus <
          ChartScales.Q Nr)
    (hqMinus :
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h wMinus <
          ChartScales.Q Nr)
    (hrPlus :
      (SlowBorelBase.cartesianChart
        CorrectionInitialization.ActualPrimary.h wPlus).2.1 <
          NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal)
    (hrMinus :
      (SlowBorelBase.cartesianChart
        CorrectionInitialization.ActualPrimary.h wMinus).2.1 <
          NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal) :
    wPlus ∈ ActualExteriorPrefix.exteriorDomain Nr ∧
      wMinus ∈ ActualExteriorPrefix.exteriorDomain Nr := by
  constructor
  · exact exterior_of_inner_radial_chart htPlus hqPlus hrPlus
  · exact exterior_of_inner_radial_chart htMinus hqMinus hrMinus

end GEMLANS.AxialExteriorWitnessBridge