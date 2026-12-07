import GEMLANS.CartesianTwoPointSwirlBoundBridge
import GEMLANS.CartesianLeadingSwirlPositivityBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes

namespace GEMLANS.CartesianEventualSwirlPositivityBridge

open CorrectionInitialization

private noncomputable def scales :=
  FinalSlowBase.scales
    ActualPrimary.certificate
    ActualPrimary.modulation
    ActualPrimary.upper
    ActualCandidateConstruction.selectedBudget

private noncomputable def coefficients :=
  FinalSlowBase.coefficients
    ActualPrimary.certificate
    ActualPrimary.modulation

private noncomputable def leadingPlus : ℝ :=
  SlowBorelBase.leadingSwirl
    ActualPrimary.nominal.axis.normalization
    coefficients
    (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ))

private noncomputable def leadingMinus : ℝ :=
  SlowBorelBase.leadingSwirl
    ActualPrimary.nominal.axis.normalization
    coefficients
    (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ))

private noncomputable def swirlPlus (Q : ℝ) : ℝ :=
  SlowBorelBase.normalizedSwirl
    scales ActualPrimary.h
    ActualPrimary.nominal.axis.normalization
    coefficients
    (Q, (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ)))

private noncomputable def swirlMinus (Q : ℝ) : ℝ :=
  SlowBorelBase.normalizedSwirl
    scales ActualPrimary.h
    ActualPrimary.nominal.axis.normalization
    coefficients
    (Q, (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ)))

/-- A positive leading value dominates a strictly smaller error. -/
theorem positive_of_small_error
    {u e err : ℝ}
    (he : 0 < e)
    (herr : |u - e| ≤ err)
    (hsmall : err < e) :
    0 < u := by
  have hlow := (abs_le.mp herr).1
  linarith

/--
Both actual normalized swirl profiles are eventually positive
at the two fixed axial similarity coordinates.
-/
theorem pair_eventually_positive :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      0 < swirlPlus Q ∧ 0 < swirlMinus Q := by

  obtain ⟨C, hC, hb⟩ :=
    CartesianTwoPointSwirlBoundBridge.pair_normalized_swirl_bound

  have hePlus : 0 < leadingPlus := by
    exact
      CartesianLeadingSwirlPositivityBridge.positive_witness_leadingSwirl_pos

  have heMinus : 0 < leadingMinus := by
    exact
      CartesianLeadingSwirlPositivityBridge.negative_witness_leadingSwirl_pos

  have hexp : 0 < 2 * ActualPrimary.h := by
    have hs := LocalAngularGrowth.selected_exponent_small
    linarith

  have hpowLim :
      Tendsto
        (fun Q : ℝ => Q ^ (2 * ActualPrimary.h))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc :=
      (Real.continuousAt_rpow_const
        (0 : ℝ) (2 * ActualPrimary.h)
        (Or.inr hexp.le)).tendsto
    simpa [Real.zero_rpow hexp.ne'] using hc

  have herrorLim :
      Tendsto
        (fun Q : ℝ => C * Q ^ (2 * ActualPrimary.h))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hpowLim.const_mul C

  have hsmallPlus :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        C * Q ^ (2 * ActualPrimary.h) < leadingPlus :=
    herrorLim.eventually (eventually_lt_nhds hePlus)

  have hsmallMinus :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ),
        C * Q ^ (2 * ActualPrimary.h) < leadingMinus :=
    herrorLim.eventually (eventually_lt_nhds heMinus)

  have hQone :
      ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q < 1 :=
    Iio_mem_nhds (by norm_num)

  have hpositive :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  filter_upwards
    [hsmallPlus.filter_mono nhdsWithin_le_nhds,
     hsmallMinus.filter_mono nhdsWithin_le_nhds,
     hQone.filter_mono nhdsWithin_le_nhds,
     hpositive]
    with Q hsPlus hsMinus hQone' hQ

  obtain ⟨hbPlus, hbMinus⟩ := hb Q hQ hQone'.le

  have herrPlus :
      |swirlPlus Q - leadingPlus| ≤
        C * Q ^ (2 * ActualPrimary.h) := by
    simpa [swirlPlus, leadingPlus, scales, coefficients]
      using hbPlus

  have herrMinus :
      |swirlMinus Q - leadingMinus| ≤
        C * Q ^ (2 * ActualPrimary.h) := by
    simpa [swirlMinus, leadingMinus, scales, coefficients]
      using hbMinus

  exact
    ⟨positive_of_small_error hePlus herrPlus hsPlus,
     positive_of_small_error heMinus herrMinus hsMinus⟩

end GEMLANS.CartesianEventualSwirlPositivityBridge