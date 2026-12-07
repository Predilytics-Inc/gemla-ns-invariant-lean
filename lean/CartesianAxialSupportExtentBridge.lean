import GEMLANS.CartesianTwoPointFinalNonzeroBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianAxialSupportExtentBridge

open ExplicitCartesianExteriorWitnessBridge

/--
The nonzero-velocity set has an axial pair separated
by at least d at physical time t.
-/
def AxialSupportExtentAtLeast
    (u : VelocityField) (t d : ℝ) : Prop :=
  ∃ xPlus xMinus : Space,
    u (t, xPlus) ≠ 0 ∧
    u (t, xMinus) ≠ 0 ∧
    d ≤ |xPlus 2 - xMinus 2|

/--
The actual selected velocity has an axial nonzero-support
extent at least Q^D(h), eventually as Q tends to zero
from above.
-/
theorem eventually_axial_support_extent
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      AxialSupportExtentAtLeast
        (LocalAngularGrowth.selectedVelocity a)
        (witnessTime Q)
        (Q ^ CoordinateAlgebra.D
          CorrectionInitialization.ActualPrimary.h) := by

  have hnonzero :=
    CartesianTwoPointFinalNonzeroBridge.pair_eventually_final_nonzero ha

  have hpositive :
      ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), 0 < Q :=
    self_mem_nhdsWithin

  filter_upwards [hnonzero, hpositive]
    with Q hn hQ

  rcases hn with ⟨hp, hm⟩

  refine
    ⟨positivePosition Q, negativePosition Q,
      ?_, ?_, ?_⟩

  · simpa only [positivePoint] using hp

  · simpa only [negativePoint] using hm

  · rw [axial_difference]
    rw [abs_of_nonneg (Real.rpow_nonneg hQ.le _)]

end GEMLANS.CartesianAxialSupportExtentBridge