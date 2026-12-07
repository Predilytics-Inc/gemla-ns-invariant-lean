import NavierStokes.LocalAngularGrowth

noncomputable section

open NavierStokes

namespace GEMLANS.CartesianLeadingSwirlPositivityBridge

open CorrectionInitialization

/--
The actual selected slow-base construction has positive
leading normalized swirl at every positive radial similarity
coordinate and every axial similarity coordinate in [-1, 1].
-/
theorem leadingSwirl_pos
    {X eta : ℝ}
    (hX : 0 < X)
    (heta : |eta| ≤ 1) :
    0 <
      SlowBorelBase.leadingSwirl
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (X, eta) := by

  have hnorm :
      0 < ActualPrimary.nominal.axis.normalization :=
    ActualPrimary.nominal.axis.normalization_pos

  have hf :
      0 < ActualPrimary.modulation.profiles.f (X, eta) :=
    ActualPrimary.modulation.positive_f
      hX (abs_le.mp heta)

  have hcoeff :
      (FinalSlowBase.coefficients
        ActualPrimary.certificate
        ActualPrimary.modulation).phi 0 (X, eta) =
      ActualPrimary.nominal.axis.normalization *
        ActualPrimary.modulation.profiles.f (X, eta) := by
    change
      (EntranceAlignedBase.modulatedCoefficients
        ActualPrimary.certificate
        ActualPrimary.modulation).phi 0 (X, eta) =
      ActualPrimary.nominal.axis.normalization *
        ActualPrimary.modulation.profiles.f (X, eta)
    exact
      (EntranceAlignedBase.modulated_zero_fields
        ActualPrimary.certificate
        ActualPrimary.modulation
        hX.le heta).1

  change
    0 <
      Real.sqrt (2 * X) /
        ActualPrimary.nominal.axis.normalization *
      (FinalSlowBase.coefficients
        ActualPrimary.certificate
        ActualPrimary.modulation).phi 0 (X, eta)

  rw [hcoeff]

  apply mul_pos
  · exact div_pos
      (Real.sqrt_pos.mpr (by positivity))
      hnorm
  · exact mul_pos hnorm hf

/-- Positivity at the positive axial witness coordinate. -/
theorem positive_witness_leadingSwirl_pos :
    0 <
      SlowBorelBase.leadingSwirl
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ)) := by
  exact leadingSwirl_pos
    LocalAngularGrowth.innerRadius_pos
    (by norm_num)

/-- Positivity at the negative axial witness coordinate. -/
theorem negative_witness_leadingSwirl_pos :
    0 <
      SlowBorelBase.leadingSwirl
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ)) := by
  exact leadingSwirl_pos
    LocalAngularGrowth.innerRadius_pos
    (by norm_num)

/-- The two leading angular amplitudes are strictly positive. -/
theorem pair_witness_leadingSwirl_pos :
    (0 <
      SlowBorelBase.leadingSwirl
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ))) ∧
    (0 <
      SlowBorelBase.leadingSwirl
        ActualPrimary.nominal.axis.normalization
        (FinalSlowBase.coefficients
          ActualPrimary.certificate
          ActualPrimary.modulation)
        (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ))) := by
  exact ⟨positive_witness_leadingSwirl_pos,
    negative_witness_leadingSwirl_pos⟩

end GEMLANS.CartesianLeadingSwirlPositivityBridge