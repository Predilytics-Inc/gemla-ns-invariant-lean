import GEMLANS.CartesianLeadingSwirlPositivityBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianTwoPointSwirlBoundBridge

open CorrectionInitialization

/--
A single positive constant controls the normalized swirl error
at both fixed axial similarity coordinates.
-/
theorem pair_normalized_swirl_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ Q : ℝ, 0 < Q → Q ≤ 1 →
        (|SlowBorelBase.normalizedSwirl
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
            (Q, (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ))) -
          SlowBorelBase.leadingSwirl
            ActualPrimary.nominal.axis.normalization
            (FinalSlowBase.coefficients
              ActualPrimary.certificate
              ActualPrimary.modulation)
            (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ))|
          ≤ C * Q ^ (2 * ActualPrimary.h)) ∧
        (|SlowBorelBase.normalizedSwirl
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
            (Q, (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ))) -
          SlowBorelBase.leadingSwirl
            ActualPrimary.nominal.axis.normalization
            (FinalSlowBase.coefficients
              ActualPrimary.certificate
              ActualPrimary.modulation)
            (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ))|
          ≤ C * Q ^ (2 * ActualPrimary.h)) := by

  obtain ⟨C, hC, hb⟩ :=
    SlowBorelBase.normalized_tangential_bounds
      LocalAngularGrowth.selected_exponent_small.1
      LocalAngularGrowth.innerRadius_pos
      (FinalSlowBase.coefficients_smooth
        ActualPrimary.certificate
        ActualPrimary.modulation)
      (FinalSlowBase.scales_admissible_on
        ActualPrimary.certificate
        ActualPrimary.modulation
        ActualPrimary.upper
        ActualCandidateConstruction.selectedBudget
        (lo := LocalAngularGrowth.innerRadius)
        (hi := LocalAngularGrowth.innerRadius)
        (LocalAngularGrowth.innerRadius_pos.le)
        LocalAngularGrowth.innerRadius_le_boxRadius)
      0

  refine ⟨C, hC, ?_⟩
  intro Q hQ hQ1

  have hp :
      (LocalAngularGrowth.innerRadius, (1 / 2 : ℝ)) ∈
        SlowBorelBase.innerBox
          LocalAngularGrowth.innerRadius
          LocalAngularGrowth.innerRadius := by
    constructor
    · exact ⟨le_rfl, le_rfl⟩
    · constructor <;> norm_num

  have hm :
      (LocalAngularGrowth.innerRadius, (-1 / 2 : ℝ)) ∈
        SlowBorelBase.innerBox
          LocalAngularGrowth.innerRadius
          LocalAngularGrowth.innerRadius := by
    constructor
    · exact ⟨le_rfl, le_rfl⟩
    · constructor <;> norm_num

  have hPlus := (hb Q hQ hQ1 _ hp).1
  have hMinus := (hb Q hQ hQ1 _ hm).1

  constructor
  · simpa only
      [SlowBorelBase.blownJet,
       norm_iteratedFDeriv_zero,
       Function.comp_apply,
       SlowBorelBase.scaleMap_apply,
       mul_one,
       Real.norm_eq_abs]
      using hPlus
  · simpa only
      [SlowBorelBase.blownJet,
       norm_iteratedFDeriv_zero,
       Function.comp_apply,
       SlowBorelBase.scaleMap_apply,
       mul_one,
       Real.norm_eq_abs]
      using hMinus

end GEMLANS.CartesianTwoPointSwirlBoundBridge