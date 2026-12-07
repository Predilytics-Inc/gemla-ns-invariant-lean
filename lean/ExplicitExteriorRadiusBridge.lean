import NavierStokes.LocalAngularGrowth

noncomputable section

open NavierStokes

namespace GEMLANS.ExplicitExteriorRadiusBridge

/-- The radial coordinate used for the exterior axial witnesses. -/
noncomputable def exteriorRadius : ℝ :=
  Real.sqrt (2 * LocalAngularGrowth.innerRadius)

/-- The selected physical radius is strictly positive. -/
theorem exteriorRadius_pos : 0 < exteriorRadius := by
  unfold exteriorRadius
  exact Real.sqrt_pos.mpr
    (mul_pos (by norm_num) LocalAngularGrowth.innerRadius_pos)

/-- Its squared similarity radius is exactly the selected inner radius. -/
theorem exteriorRadius_squared :
    exteriorRadius ^ 2 / 2 =
      LocalAngularGrowth.innerRadius := by
  unfold exteriorRadius
  rw [Real.sq_sqrt (by
    exact (mul_pos (by norm_num)
      LocalAngularGrowth.innerRadius_pos).le)]
  ring

/-- The selected normalized radius is outside the active annulus. -/
theorem exteriorRadius_below_active :
    exteriorRadius ^ 2 / 2 <
      NominalConeAssembly.activeLeft
        CorrectionInitialization.ActualPrimary.nominal := by
  rw [exteriorRadius_squared]
  exact LocalAngularGrowth.innerRadius_lt_left

end GEMLANS.ExplicitExteriorRadiusBridge