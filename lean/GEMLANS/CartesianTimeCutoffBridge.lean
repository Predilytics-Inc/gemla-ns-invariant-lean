import GEMLANS.CartesianSimilarityScaleBridge

noncomputable section

open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianTimeCutoffBridge

open ExplicitCartesianExteriorWitnessBridge

/-- Both witnesses satisfy the late-time condition when Q is small. -/
theorem pair_late_time
    {Q : ℝ} (hQ : Q ≤ 1 / 3) :
    3 / 4 ≤ (positivePoint Q).1 ∧
    3 / 4 ≤ (negativePoint Q).1 := by
  have ht : 3 / 4 ≤ witnessTime Q := by
    unfold witnessTime
    linarith
  exact ⟨ht, ht⟩

/-- The physical zeroth-stage cutoffs reduce to the same Q bound. -/
theorem pair_cutoff
    {a : ℕ → ℕ} {Q : ℝ}
    (hQ : 0 < Q)
    (hsmall : |(a 0 : ℝ) * Q| < 1 / 2) :
    |(a 0 : ℝ) *
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h
        (positivePoint Q)| < 1 / 2 ∧
    |(a 0 : ℝ) *
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h
        (negativePoint Q)| < 1 / 2 := by
  constructor
  · rw [show
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h
        (positivePoint Q) = Q from
      CartesianSimilarityScaleBridge.positive_physicalQ Q hQ]
    exact hsmall
  · rw [show
      PhysicalWaveSum.physicalQ
        CorrectionInitialization.ActualPrimary.h
        (negativePoint Q) = Q from
      CartesianSimilarityScaleBridge.negative_physicalQ Q hQ]
    exact hsmall

end GEMLANS.CartesianTimeCutoffBridge