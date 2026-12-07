import GEMLANS.CartesianAxialSupportExtentBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianAxialDiameterBridge

open ExplicitCartesianExteriorWitnessBridge

/--
Extended axial diameter of the nonzero-velocity set.

Using ENNReal allows the diameter to be infinite.
-/
noncomputable def axialSupportDiameter
    (u : VelocityField) (t : ℝ) : ENNReal :=
  sSup {d : ENNReal |
    ∃ xPlus xMinus : Space,
      u (t, xPlus) ≠ 0 ∧
      u (t, xMinus) ≠ 0 ∧
      d = ENNReal.ofReal
        |xPlus 2 - xMinus 2|}

/--
For any sequence satisfying the required convergence
hypothesis, the final selected velocity has axial
support diameter at least Q^D(h), eventually as
Q approaches zero from above.
-/
theorem eventually_axial_diameter_lower
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal
        (Q ^ CoordinateAlgebra.D
          CorrectionInitialization.ActualPrimary.h) ≤
      axialSupportDiameter
        (LocalAngularGrowth.selectedVelocity a)
        (witnessTime Q) := by

  have hnonzero :=
    CartesianTwoPointFinalNonzeroBridge.pair_eventually_final_nonzero ha

  have hpositive :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  filter_upwards [hnonzero, hpositive]
    with Q hn hQ

  rcases hn with ⟨hp, hm⟩

  apply le_sSup

  refine ⟨positivePosition Q, negativePosition Q,
    ?_, ?_, ?_⟩

  · simpa only [positivePoint] using hp

  · simpa only [negativePoint] using hm

  · rw [axial_difference]
    rw [abs_of_nonneg (Real.rpow_nonneg hQ.le _)]

end GEMLANS.CartesianAxialDiameterBridge