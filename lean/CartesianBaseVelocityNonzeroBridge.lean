import NavierStokes.LocalAngularGrowth

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement
open CorrectionInitialization

namespace GEMLANS.CartesianBaseVelocityNonzeroBridge

/--
Nonzero normalized swirl at a positive-radius, positive-scale
physical point forces the actual slow-base Cartesian velocity
to be nonzero.
-/
theorem baseVelocity_ne_zero_of_swirl_ne_zero
    {t : ℝ} {x : Space}
    (ht : t < 1)
    (hr : 0 < AxisymmetricFields.radialEnergy x)
    (hq :
      0 <
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)).1)
    (hswirl :
      SlowBorelBase.normalizedSwirl
        (FinalSlowBase.scales
          ActualPrimary.certificate
          ActualPrimary.modulation
          ActualPrimary.upper
          ActualCandidateConstruction.selectedBudget)
        ActualPrimary.h
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)) ≠ 0) :
    FinalSlowBase.velocity
      ActualPrimary.certificate
      ActualPrimary.modulation
      ActualPrimary.upper
      ActualCandidateConstruction.selectedBudget
      (t, x) ≠ 0 := by

  have hmoment :=
    SlowBorelBase.angularMoment_eq_normalizedSwirl
      (FinalSlowBase.scales_strictMono
        ActualPrimary.certificate
        ActualPrimary.modulation
        ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget)
      ActualPrimary.outgoing.data.h_pos
      ActualPrimary.outgoing.data.h_lt_half
      (FinalSlowBase.coefficients_smooth
        ActualPrimary.certificate
        ActualPrimary.modulation)
      ActualPrimary.nominal.axis.normalization
      ht x

  change
    -x 1 *
      FinalSlowBase.velocity
        ActualPrimary.certificate
        ActualPrimary.modulation
        ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget
        (t, x) 0 +
    x 0 *
      FinalSlowBase.velocity
        ActualPrimary.certificate
        ActualPrimary.modulation
        ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget
        (t, x) 1 =
    Real.sqrt (2 * AxisymmetricFields.radialEnergy x) *
      (SlowBorelBase.cartesianChart
        ActualPrimary.h (t, x)).1 ^
          (-CoordinateAlgebra.A ActualPrimary.h) *
      SlowBorelBase.normalizedSwirl
        (FinalSlowBase.scales
          ActualPrimary.certificate
          ActualPrimary.modulation
          ActualPrimary.upper
          ActualCandidateConstruction.selectedBudget)
        ActualPrimary.h
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)) at hmoment

  have hrad : 0 < 2 * AxisymmetricFields.radialEnergy x := by
    linarith

  have hfactor :
      Real.sqrt (2 * AxisymmetricFields.radialEnergy x) *
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)).1 ^
            (-CoordinateAlgebra.A ActualPrimary.h) ≠ 0 := by
    exact mul_ne_zero
      (Real.sqrt_pos.mpr hrad).ne'
      (Real.rpow_pos_of_pos hq _).ne'

  have hright :
      Real.sqrt (2 * AxisymmetricFields.radialEnergy x) *
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)).1 ^
            (-CoordinateAlgebra.A ActualPrimary.h) *
        SlowBorelBase.normalizedSwirl
          (FinalSlowBase.scales
            ActualPrimary.certificate
            ActualPrimary.modulation
            ActualPrimary.upper
            ActualCandidateConstruction.selectedBudget)
          ActualPrimary.h
          ActualPrimary.nominal.axis.normalization
          (FinalSlowBase.coefficients
            ActualPrimary.certificate
            ActualPrimary.modulation)
          (SlowBorelBase.cartesianChart
            ActualPrimary.h (t, x)) ≠ 0 := by
    exact mul_ne_zero hfactor hswirl

  intro hv
  have hz := hmoment
  rw [hv] at hz
  have hzero :
      Real.sqrt (2 * AxisymmetricFields.radialEnergy x) *
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (t, x)).1 ^
            (-CoordinateAlgebra.A ActualPrimary.h) *
        SlowBorelBase.normalizedSwirl
          (FinalSlowBase.scales
            ActualPrimary.certificate
            ActualPrimary.modulation
            ActualPrimary.upper
            ActualCandidateConstruction.selectedBudget)
          ActualPrimary.h
          ActualPrimary.nominal.axis.normalization
          (FinalSlowBase.coefficients
            ActualPrimary.certificate
            ActualPrimary.modulation)
          (SlowBorelBase.cartesianChart
            ActualPrimary.h (t, x)) = 0 := by
    simpa using hz.symm

  exact hright hzero

end GEMLANS.CartesianBaseVelocityNonzeroBridge