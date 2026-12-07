import GEMLANS.CartesianTwoPointBaseNonzeroBridge
import GEMLANS.CartesianTwoPointVelocityBridge

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CartesianTwoPointFinalNonzeroBridge

open ExplicitCartesianExteriorWitnessBridge

/--
For any admissible selected sequence, the final localized
velocity is nonzero at both axially separated witnesses
for every sufficiently small positive physical scale Q.
-/
theorem pair_eventually_final_nonzero
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      LocalAngularGrowth.selectedVelocity a
        (positivePoint Q) ≠ 0 ∧
      LocalAngularGrowth.selectedVelocity a
        (negativePoint Q) ≠ 0 := by

  have hbase :=
    CartesianTwoPointBaseNonzeroBridge.pair_eventually_base_nonzero

  have heq :=
    CartesianTwoPointVelocityBridge.pair_eventually_selected_eq_base ha

  filter_upwards [hbase, heq] with Q hb he

  rcases hb with ⟨hbPlus, hbMinus⟩
  rcases he with ⟨hePlus, heMinus⟩

  constructor
  · rw [hePlus]
    exact hbPlus
  · rw [heMinus]
    exact hbMinus

end GEMLANS.CartesianTwoPointFinalNonzeroBridge