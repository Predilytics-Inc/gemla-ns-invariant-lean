import GEMLANS.CartesianAxialCoordinateBridge
import GEMLANS.CartesianEventualSwirlPositivityBridge
import GEMLANS.CartesianBaseVelocityNonzeroBridge
import GEMLANS.CartesianProfileCoordinateBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianTwoPointBaseNonzeroBridge

open CorrectionInitialization
open ExplicitCartesianExteriorWitnessBridge
open ExplicitExteriorRadiusBridge

private noncomputable def selectedBase :=
  FinalSlowBase.velocity
    ActualPrimary.certificate
    ActualPrimary.modulation
    ActualPrimary.upper
    ActualCandidateConstruction.selectedBudget

/-- Both physical witnesses have strictly positive radial energy. -/
theorem pair_radialEnergy_pos
    {Q : ℝ} (hQ : 0 < Q) :
    0 < AxisymmetricFields.radialEnergy (positivePosition Q) ∧
    0 < AxisymmetricFields.radialEnergy (negativePosition Q) := by
  have hr : 0 < exteriorRadius ^ 2 :=
    pow_pos exteriorRadius_pos 2
  constructor
  · rw [CartesianProfileCoordinateBridge.positive_radialEnergy Q hQ.le]
    exact div_pos (mul_pos hQ hr) (by norm_num)
  · rw [CartesianProfileCoordinateBridge.negative_radialEnergy Q hQ.le]
    exact div_pos (mul_pos hQ hr) (by norm_num)

/--
For sufficiently small positive Q, the actual slow-base velocity
is nonzero at both axially separated Cartesian witnesses.
-/
theorem pair_eventually_base_nonzero :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      selectedBase (positivePoint Q) ≠ 0 ∧
      selectedBase (negativePoint Q) ≠ 0 := by

  have hswirl :=
    CartesianEventualSwirlPositivityBridge.pair_eventually_positive

  have hpositive :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  filter_upwards [hswirl, hpositive]
    with Q hs hQ

  obtain ⟨hsPlus, hsMinus⟩ := hs
  obtain ⟨hrPlus, hrMinus⟩ :=
    pair_radialEnergy_pos hQ

  have ht : witnessTime Q < 1 := by
    unfold witnessTime
    linarith

  have hqPlus :
      0 <
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (positivePoint Q)).1 := by
    rw [CartesianAxialCoordinateBridge.positive_cartesianChart Q hQ]
    exact hQ

  have hqMinus :
      0 <
        (SlowBorelBase.cartesianChart
          ActualPrimary.h (negativePoint Q)).1 := by
    rw [CartesianAxialCoordinateBridge.negative_cartesianChart Q hQ]
    exact hQ

  have hswPlus :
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
          ActualPrimary.h (positivePoint Q)) ≠ 0 := by
    rw [CartesianAxialCoordinateBridge.positive_cartesianChart Q hQ]
    change 0 <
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
        (Q, (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ)))
      at hsPlus
    exact ne_of_gt hsPlus

  have hswMinus :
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
          ActualPrimary.h (negativePoint Q)) ≠ 0 := by
    rw [CartesianAxialCoordinateBridge.negative_cartesianChart Q hQ]
    change 0 <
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
        (Q, (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ)))
      at hsMinus
    exact ne_of_gt hsMinus

  constructor
  · exact
      CartesianBaseVelocityNonzeroBridge.baseVelocity_ne_zero_of_swirl_ne_zero
        ht hrPlus hqPlus hswPlus
  · exact
      CartesianBaseVelocityNonzeroBridge.baseVelocity_ne_zero_of_swirl_ne_zero
        ht hrMinus hqMinus hswMinus

end GEMLANS.CartesianTwoPointBaseNonzeroBridge