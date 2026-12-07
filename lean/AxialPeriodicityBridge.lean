import GEMLANS.CartesianAxialDiameterBridge
import NavierStokes.R3CompactCandidate
import NavierStokes.SpatialLocalization

/-!
# GEMLA-NS Axial Periodicity Bridge — Task 1Q-N1

Baseline: gemla-ns-invariant @ 406d82b. Upstream: NavierStokesAndEuler f9e8bc5.

Finding. The final selected field of Tasks 1Q-K/1Q-M is
`LocalAngularGrowth.selectedVelocity a = R3CompactCandidate.velocity …`.
Upstream `R3CompactCandidate.velocity_supported` shows it vanishes outside
`SpatialLocalization.supportCylinder = {radialSquare ≤ 1/16, |x₂| ≤ 1/4}`.
So the selected field is compactly supported, not axially periodic, and its
global axial support diameter is FINITE, at most 1/2.

The infinite-diameter statement (draft Proposition 5.1) holds for the
periodic companion `SpatialLocalization.localizedVelocity`, which carries
unit spatial periods (`localizedVelocity_periodic`).

Results:
* 1Q-N1a `selected_axialSupportDiameter_le`: diameter ≤ 1/2 at every time.
* 1Q-N1b `eventually_axial_diameter_sandwich`: Q^D ≤ diameter ≤ 1/2 eventually.
* 1Q-N1c `periodic_axialSupportDiameter_eq_top`: any nonzero axially
  periodic field has infinite diameter; instance for `localizedVelocity`.

Consequence for Task 1S: the global diameter is finite but bounded below by a
constant-free Q^D and above by the constant 1/2, so it does not contract at
the rate τ^D. A contracting intrinsic length still needs the level-set or
moment construction of Task 1S.
-/

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxialPeriodicityBridge

open CartesianAxialDiameterBridge
open ExplicitCartesianExteriorWitnessBridge

/-! ## 1Q-N1a — the selected field has finite axial diameter -/

/-- A point where the compact candidate is nonzero lies in the support
cylinder. -/
theorem mem_supportCylinder_of_ne_zero {A B : VelocityField} {t : ℝ} {x : Space}
    (hx : R3CompactCandidate.velocity A B (t, x) ≠ 0) :
    x ∈ SpatialLocalization.supportCylinder := by
  by_contra hn
  exact hx (R3CompactCandidate.velocity_supported A B t x hn)

/-- Nonzero points of the compact candidate satisfy `|x₂| ≤ 1/4`. -/
theorem axial_abs_le_of_ne_zero {A B : VelocityField} {t : ℝ} {x : Space}
    (hx : R3CompactCandidate.velocity A B (t, x) ≠ 0) :
    |x 2| ≤ 1 / 4 := by
  have hmem := mem_supportCylinder_of_ne_zero hx
  simp only [SpatialLocalization.supportCylinder, Set.mem_ofPred_eq] at hmem
  exact hmem.2

/-- The compact candidate's axial support diameter is at most `1/2` at
every time. -/
theorem compact_axialSupportDiameter_le (A B : VelocityField) (t : ℝ) :
    axialSupportDiameter (R3CompactCandidate.velocity A B) t ≤
      ENNReal.ofReal (1 / 2) := by
  apply sSup_le
  rintro d ⟨xP, xM, hP, hM, rfl⟩
  apply ENNReal.ofReal_le_ofReal
  obtain ⟨hP1, hP2⟩ := abs_le.mp (axial_abs_le_of_ne_zero hP)
  obtain ⟨hM1, hM2⟩ := abs_le.mp (axial_abs_le_of_ne_zero hM)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **1Q-N1a.** The final selected velocity has axial support diameter at
most `1/2` at every time; in particular it is finite. -/
theorem selected_axialSupportDiameter_le (a : ℕ → ℕ) (t : ℝ) :
    axialSupportDiameter (LocalAngularGrowth.selectedVelocity a) t ≤
      ENNReal.ofReal (1 / 2) :=
  compact_axialSupportDiameter_le _ _ t

theorem selected_axialSupportDiameter_ne_top (a : ℕ → ℕ) (t : ℝ) :
    axialSupportDiameter (LocalAngularGrowth.selectedVelocity a) t ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (selected_axialSupportDiameter_le a t)

/-- **1Q-N1b.** Two-sided bound at the witness times:
`Q^D ≤ D_z(t(Q)) ≤ 1/2`, eventually as `Q → 0⁺`. -/
theorem eventually_axial_diameter_sandwich {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      ENNReal.ofReal
          (Q ^ CoordinateAlgebra.D CorrectionInitialization.ActualPrimary.h) ≤
        axialSupportDiameter (LocalAngularGrowth.selectedVelocity a) (witnessTime Q) ∧
      axialSupportDiameter (LocalAngularGrowth.selectedVelocity a) (witnessTime Q) ≤
        ENNReal.ofReal (1 / 2) := by
  filter_upwards [eventually_axial_diameter_lower ha] with Q hQ
  exact ⟨hQ, selected_axialSupportDiameter_le a _⟩

/-! ## 1Q-N1c — periodic fields have infinite axial diameter (draft Prop. 5.1) -/

/-- Iterating a unit axial period. -/
theorem periodic_axial_shift {g : VelocityField} {times : Set ℝ}
    (hg : UnitSpatialPeriodsOn times g) {t : ℝ} (ht : t ∈ times)
    (x : Space) (n : ℕ) :
    g (t, x + (n : ℝ) • coordinateVector 2) = g (t, x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : x + ((n + 1 : ℕ) : ℝ) • coordinateVector 2 =
        (x + (n : ℝ) • coordinateVector 2) + coordinateVector 2 := by
      push_cast
      rw [add_smul, one_smul, add_assoc]
    rw [hstep, hg t ht _ 2, ih]

/-- The axial coordinate moves by exactly `n` under `n` unit shifts. -/
theorem axial_shift_coord (x : Space) (n : ℕ) :
    (x + (n : ℝ) • coordinateVector 2) 2 - x 2 = n := by
  simp [coordinateVector]

/-- **1Q-N1c.** A field with unit spatial periods that is nonzero somewhere
at time `t` has infinite axial support diameter at `t`. -/
theorem periodic_axialSupportDiameter_eq_top {g : VelocityField} {times : Set ℝ}
    (hg : UnitSpatialPeriodsOn times g) {t : ℝ} (ht : t ∈ times)
    {x₀ : Space} (hx₀ : g (t, x₀) ≠ 0) :
    axialSupportDiameter g t = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (r : ℝ)
  have hshift := periodic_axial_shift hg ht x₀ n
  calc (r : ENNReal) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal |(x₀ + (n : ℝ) • coordinateVector 2) 2 - x₀ 2| := by
        apply ENNReal.ofReal_le_ofReal
        rw [axial_shift_coord, abs_of_nonneg (Nat.cast_nonneg n)]
        exact hn
    _ ≤ axialSupportDiameter g t :=
        le_sSup ⟨_, _, by rw [hshift]; exact hx₀, hx₀, rfl⟩

/-- Instance for the periodic localized field. -/
theorem localized_axialSupportDiameter_eq_top (A : VelocityField) {t : ℝ}
    {x₀ : Space} (hx₀ : SpatialLocalization.localizedVelocity A (t, x₀) ≠ 0) :
    axialSupportDiameter (SpatialLocalization.localizedVelocity A) t = ⊤ :=
  periodic_axialSupportDiameter_eq_top
    (SpatialLocalization.localizedVelocity_periodic A Set.univ) (Set.mem_univ t) hx₀

end GEMLANS.AxialPeriodicityBridge
