import GEMLANS.TransportInvariant
import GEMLANS.AxialPeriodicityBridge
import NavierStokes.R3CompactCandidate
import NavierStokes.PeriodicLocalization

/-!
# GEMLA-NS Setting Bridge — same transport invariant in the R³ and R³/Z³ settings

Baseline: gemla-ns-invariant (Tasks 1R, 1Q-N1 verified). Upstream: f9e8bc5.

Upstream builds two fields from the same selected potentials:
* `R3CompactCandidate.velocity A B` — compactly supported; this is the
  selected field `LocalAngularGrowth.selectedVelocity a` of Tasks 1Q-K to 1R
  (whole-space breakdown, Clay alternative (C));
* `R3CompactCandidate.periodicVelocity A B` — the periodic candidate
  (`R3/ActualCandidate.of_localized_fields` derives the R³ data from it;
  periodic breakdown, Clay alternative (D)).

They agree near every point of `innerCube (1/4) = {x | ∀ i, |x i| < 3/4}`
(`R3CompactCandidate.velocity_locally_eq`). The axis point and, for small Q,
both witnesses lie in that cube, so the exact witness ratio K_W transfers.

Results:
* `periodicSelected_periodic`: the periodic companion has unit spatial periods.
* `periodic_witness_ratio_exact`: eventually, the periodic companion is nonzero
  at both witnesses and has the same exact ratio j (4/3)^A exteriorRadius².
* `periodic_axialSupportDiameter_eq_top`: its covering-space axial diameter is
  infinite at the witness times (1Q-N1c), while the transport ratio agrees.
-/

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.SettingBridge

open CorrectionInitialization
open ExplicitCartesianExteriorWitnessBridge
open TransportInvariant

/-- The periodic companion of the selected field. -/
def periodicSelected (a : ℕ → ℕ) : VelocityField :=
  R3CompactCandidate.periodicVelocity (LocalAngularGrowth.selectedPotential a)
    (LocalAngularGrowth.selectedDirect a)

/-- The periodic companion has unit spatial periods at every time. -/
theorem periodicSelected_periodic (a : ℕ → ℕ) (times : Set ℝ) :
    UnitSpatialPeriodsOn times (periodicSelected a) := by
  unfold periodicSelected R3CompactCandidate.periodicVelocity
  apply TimeLocalization.activatedVelocity_periodic
  intro t ht x i
  simp only [SpatialLocalization.periodicVelocity_periodic
      (LocalAngularGrowth.selectedPotential a) times t ht x i,
    PeriodicLocalization.unitSpatialPeriodsOn_periodize
      (SpatialLocalization.cutPotential (LocalAngularGrowth.selectedDirect a)) times t ht x i]

/-- On the inner cube the two fields coincide pointwise. -/
theorem periodicSelected_eq_selected (a : ℕ → ℕ) (z : SpaceTime)
    (hz : z.2 ∈ PeriodicLocalization.innerCube (1 / 4)) :
    periodicSelected a z = LocalAngularGrowth.selectedVelocity a z :=
  (R3CompactCandidate.velocity_locally_eq (LocalAngularGrowth.selectedPotential a)
    (LocalAngularGrowth.selectedDirect a) z hz).eq_of_nhds

theorem zero_mem_innerCube : (0 : Space) ∈ PeriodicLocalization.innerCube (1 / 4) := by
  intro i
  norm_num

theorem D_pos_actual : 0 < CoordinateAlgebra.D ActualPrimary.h :=
  CoordinateAlgebra.D_pos ActualPrimary.outgoing.data.h_lt_half

theorem radial_tendsto :
    Tendsto (fun Q : ℝ => Real.sqrt Q * ExplicitExteriorRadiusBridge.exteriorRadius)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h : Tendsto (fun Q : ℝ => Real.sqrt Q * ExplicitExteriorRadiusBridge.exteriorRadius)
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt 0 * ExplicitExteriorRadiusBridge.exteriorRadius)) :=
    ((Real.continuous_sqrt.tendsto 0).mul_const
      ExplicitExteriorRadiusBridge.exteriorRadius).mono_left nhdsWithin_le_nhds
  simpa using h

theorem axial_tendsto :
    Tendsto (fun Q : ℝ => Q ^ CoordinateAlgebra.D ActualPrimary.h / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hc := (Real.continuousAt_rpow_const 0 (CoordinateAlgebra.D ActualPrimary.h)
    (Or.inr D_pos_actual.le)).tendsto
  have h : Tendsto (fun Q : ℝ => Q ^ CoordinateAlgebra.D ActualPrimary.h / 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ CoordinateAlgebra.D ActualPrimary.h / 2)) :=
    (hc.div_const 2).mono_left nhdsWithin_le_nhds
  simpa [Real.zero_rpow D_pos_actual.ne'] using h

theorem positivePosition_tendsto :
    Tendsto positivePosition (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (radial_tendsto.smul_const (coordinateVector 0)).add
    (axial_tendsto.smul_const (coordinateVector 2))
  have h0 : (0 : ℝ) • coordinateVector 0 + (0 : ℝ) • coordinateVector 2 = (0 : Space) := by
    simp
  rw [h0] at h
  exact h

theorem negativePosition_tendsto :
    Tendsto negativePosition (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have h := (radial_tendsto.smul_const (coordinateVector 0)).sub
    (axial_tendsto.smul_const (coordinateVector 2))
  have h0 : (0 : ℝ) • coordinateVector 0 - (0 : ℝ) • coordinateVector 2 = (0 : Space) := by
    simp
  rw [h0] at h
  exact h

theorem eventually_positive_mem :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), positivePosition Q ∈ PeriodicLocalization.innerCube (1 / 4) :=
  positivePosition_tendsto.eventually_mem
    ((PeriodicLocalization.isOpen_innerCube _).mem_nhds zero_mem_innerCube)

theorem eventually_negative_mem :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), negativePosition Q ∈ PeriodicLocalization.innerCube (1 / 4) :=
  negativePosition_tendsto.eventually_mem
    ((PeriodicLocalization.isOpen_innerCube _).mem_nhds zero_mem_innerCube)

/-- **Setting bridge.** The periodic companion (R³/Z³ setting) is eventually
nonzero at both witnesses and has exactly the same witness-anchored ratio as
the selected R³ field. -/
theorem periodic_witness_ratio_exact {a : ℕ → ℕ}
    (ha : LocalScheduleWitness.Selected a) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      periodicSelected a (positivePoint Q) ≠ 0 ∧
      periodicSelected a (negativePoint Q) ≠ 0 ∧
      K ‖periodicSelected a (witnessTime Q, 0)‖
        (Real.sqrt Q * ExplicitExteriorRadiusBridge.exteriorRadius)
        (positivePosition Q 2 - negativePosition Q 2) 1
      = ActualPrimary.nominal.axis.j *
          (4 / 3 : ℝ) ^ CoordinateAlgebra.A ActualPrimary.h *
          ExplicitExteriorRadiusBridge.exteriorRadius ^ 2 := by
  filter_upwards [selected_witness_ratio_exact ha, eventually_positive_mem,
    eventually_negative_mem] with Q hQ hp hn
  obtain ⟨h1, h2, h3⟩ := hQ
  rw [periodicSelected_eq_selected a (positivePoint Q) hp,
    periodicSelected_eq_selected a (negativePoint Q) hn,
    periodicSelected_eq_selected a (witnessTime Q, 0) zero_mem_innerCube]
  exact ⟨h1, h2, h3⟩

/-- In the covering space the periodic companion's axial diameter is
infinite at the witness times, while its transport ratio equals K_W. -/
theorem periodic_axialSupportDiameter_eq_top {a : ℕ → ℕ}
    (ha : LocalScheduleWitness.Selected a) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      CartesianAxialDiameterBridge.axialSupportDiameter (periodicSelected a)
        (witnessTime Q) = ⊤ := by
  filter_upwards [periodic_witness_ratio_exact ha] with Q hQ
  exact AxialPeriodicityBridge.periodic_axialSupportDiameter_eq_top
    (periodicSelected_periodic a Set.univ) (Set.mem_univ _)
    (x₀ := positivePosition Q) hQ.1

end GEMLANS.SettingBridge
