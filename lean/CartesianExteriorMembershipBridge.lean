import GEMLANS.CartesianSimilarityScaleBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianExteriorMembershipBridge

open ExplicitCartesianExteriorWitnessBridge

/-- The positive Cartesian witness belongs to the exterior domain. -/
theorem positive_exterior
    {Nr : ℕ} {Q : ℝ}
    (hQ : 0 < Q)
    (hQsmall : Q < ChartScales.Q Nr) :
    positivePoint Q ∈
      ActualExteriorPrefix.exteriorDomain Nr := by
  apply ActualExteriorPrefix.mem_exteriorDomain.mpr
  refine ⟨?_, ?_, ?_⟩
  · change witnessTime Q < 1
    unfold witnessTime
    linarith
  · change
      SimilarityProfile.q
        CorrectionInitialization.ActualPrimary.h
        (AxisymmetricFields.profilePoint
          (positivePoint Q).1 (positivePoint Q).2) <
        ChartScales.Q Nr
    rw [CartesianSimilarityScaleBridge.positive_physicalQ Q hQ]
    exact hQsmall
  · intro hactive
    have hr :
        (SlowBorelBase.cartesianChart
          CorrectionInitialization.ActualPrimary.h
          (positivePoint Q)).2.1 =
          LocalAngularGrowth.innerRadius := by
      change
        SimilarityProfile.X
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (positivePoint Q).1 (positivePoint Q).2) =
          LocalAngularGrowth.innerRadius
      exact CartesianSimilarityScaleBridge.positive_physicalX Q hQ
    change
      (SlowBorelBase.cartesianChart
        CorrectionInitialization.ActualPrimary.h
        (positivePoint Q)).2.1 ∈
        Set.Icc
          (NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal)
          (NominalConeAssembly.activeRight
            CorrectionInitialization.ActualPrimary.nominal)
      at hactive
    rw [hr] at hactive
    exact (not_le_of_gt
      LocalAngularGrowth.innerRadius_lt_left) hactive.1

/-- The negative Cartesian witness belongs to the exterior domain. -/
theorem negative_exterior
    {Nr : ℕ} {Q : ℝ}
    (hQ : 0 < Q)
    (hQsmall : Q < ChartScales.Q Nr) :
    negativePoint Q ∈
      ActualExteriorPrefix.exteriorDomain Nr := by
  apply ActualExteriorPrefix.mem_exteriorDomain.mpr
  refine ⟨?_, ?_, ?_⟩
  · change witnessTime Q < 1
    unfold witnessTime
    linarith
  · change
      SimilarityProfile.q
        CorrectionInitialization.ActualPrimary.h
        (AxisymmetricFields.profilePoint
          (negativePoint Q).1 (negativePoint Q).2) <
        ChartScales.Q Nr
    rw [CartesianSimilarityScaleBridge.negative_physicalQ Q hQ]
    exact hQsmall
  · intro hactive
    have hr :
        (SlowBorelBase.cartesianChart
          CorrectionInitialization.ActualPrimary.h
          (negativePoint Q)).2.1 =
          LocalAngularGrowth.innerRadius := by
      change
        SimilarityProfile.X
          CorrectionInitialization.ActualPrimary.h
          (AxisymmetricFields.profilePoint
            (negativePoint Q).1 (negativePoint Q).2) =
          LocalAngularGrowth.innerRadius
      exact CartesianSimilarityScaleBridge.negative_physicalX Q hQ
    change
      (SlowBorelBase.cartesianChart
        CorrectionInitialization.ActualPrimary.h
        (negativePoint Q)).2.1 ∈
        Set.Icc
          (NominalConeAssembly.activeLeft
            CorrectionInitialization.ActualPrimary.nominal)
          (NominalConeAssembly.activeRight
            CorrectionInitialization.ActualPrimary.nominal)
      at hactive
    rw [hr] at hactive
    exact (not_le_of_gt
      LocalAngularGrowth.innerRadius_lt_left) hactive.1

/-- Both exterior memberships hold at the same physical scale. -/
theorem pair_exterior
    {Nr : ℕ} {Q : ℝ}
    (hQ : 0 < Q)
    (hQsmall : Q < ChartScales.Q Nr) :
    positivePoint Q ∈ ActualExteriorPrefix.exteriorDomain Nr ∧
    negativePoint Q ∈ ActualExteriorPrefix.exteriorDomain Nr := by
  exact ⟨positive_exterior hQ hQsmall,
    negative_exterior hQ hQsmall⟩

end GEMLANS.CartesianExteriorMembershipBridge