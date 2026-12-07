import NavierStokes.LocalAngularGrowth
import NavierStokes.LocalScheduleWitness

/-!
# GEMLA-NS: OpenAI Profile Bridge

Phase I - Task 1D
Connect the selected OpenAI construction to GEMLA.
-/

noncomputable section

open Filter
open scoped Topology

namespace GEMLANS.OpenAIProfileBridge

open NavierStokes
open NavierStokes.CorrectionInitialization.ActualPrimary

/-- Transfer OpenAI's selected-schedule axial blowup theorem. -/
theorem selected_axis_blowup
    {a : ℕ → ℕ}
    (ha : NavierStokes.LocalScheduleWitness.Selected a) :
    Filter.Tendsto
      (fun t : ℝ =>
        ‖NavierStokes.MixedPeriodicAssembly.velocity
          (NavierStokes.LocalScheduleWitness.potentialSum a)
          (NavierStokes.LocalScheduleWitness.directSum a)
          (t, 0)‖)
      (nhdsWithin 1 (Set.Iio 1))
      Filter.atTop := by
  exact NavierStokes.LocalScheduleWitness.selected_origin_blowup ha


/-- The selected mixed velocity eventually retains the
exact axial-axis formula of the constructed slow base. -/
theorem selected_axis_formula_eventually
    {a : ℕ → ℕ}
    (ha : NavierStokes.LocalScheduleWitness.Selected a) :
    (fun t : ℝ =>
      NavierStokes.MixedPeriodicAssembly.velocity
        (NavierStokes.LocalScheduleWitness.potentialSum a)
        (NavierStokes.LocalScheduleWitness.directSum a)
        (t, 0)) =ᶠ[𝓝[<] (1 : ℝ)]
    (fun t : ℝ =>
      ((1 - t) ^
          (-NavierStokes.CoordinateAlgebra.A
            NavierStokes.CorrectionInitialization.ActualPrimary.h) *
        NavierStokes.CorrectionInitialization.ActualPrimary.nominal.axis.j) •
        NavierStokes.ProblemStatement.coordinateVector 2) := by
  obtain ⟨_, _, _, _, hat, _, _, _⟩ := ha
  have he := GermCandidateAssembly.origin_eventually_base
    certificate modulation upper
    ActualCandidateConstruction.selectedBudget
    (ActualCandidateConstruction.qbig_pos
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (ActualCandidateAssembly.initialPotential
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (ActualCandidateAssembly.positivePotential
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    (ActualCandidateAssembly.directData
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    (ActualCandidateAssembly.initialPotential_axisZeroOn
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold)
    (ActualCandidateAssembly.positivePotential_axisZeroOn
      ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry)
    hat
  change
    (fun t : ℝ =>
      MixedPeriodicAssembly.velocity
        (LocalScheduleWitness.potentialSum a)
        (LocalScheduleWitness.directSum a) (t, 0))
      =ᶠ[𝓝[<] (1 : ℝ)]
    (fun t : ℝ =>
      FinalSlowBase.velocity certificate modulation upper
        ActualCandidateConstruction.selectedBudget (t, 0)) at he
  filter_upwards
    [he, self_mem_nhdsWithin
      (a := (1 : ℝ)) (s := Set.Iio 1)]
    with t he ht
  rw [he, FinalSlowBase.origin
    certificate modulation upper
    ActualCandidateConstruction.selectedBudget ht]


/-- Eventually, the selected velocity has an exact
normalized axial magnitude equal to the axis datum. -/
theorem selected_normalized_axis_amplitude
    {a : ℕ → ℕ}
    (ha : NavierStokes.LocalScheduleWitness.Selected a) :
    (fun t : ℝ =>
      (1 - t) ^
        NavierStokes.CoordinateAlgebra.A
          NavierStokes.CorrectionInitialization.ActualPrimary.h *
      ‖NavierStokes.MixedPeriodicAssembly.velocity
        (NavierStokes.LocalScheduleWitness.potentialSum a)
        (NavierStokes.LocalScheduleWitness.directSum a)
        (t, 0)‖)
      =ᶠ[𝓝[<] (1 : ℝ)]
    (fun _ => NavierStokes.CorrectionInitialization.ActualPrimary.nominal.axis.j) := by
  filter_upwards
    [selected_axis_formula_eventually ha,
      self_mem_nhdsWithin
        (a := (1 : ℝ)) (s := Set.Iio 1)]
    with t ht htime
  rw [ht, norm_smul]
  simp only [NavierStokes.ProblemStatement.coordinateVector,
    PiLp.norm_single, norm_one, mul_one,
    Real.norm_eq_abs]
  have hpos : 0 < (1 - t) ^
      (-NavierStokes.CoordinateAlgebra.A
        NavierStokes.CorrectionInitialization.ActualPrimary.h) *
      NavierStokes.CorrectionInitialization.ActualPrimary.nominal.axis.j :=
    mul_pos
      (Real.rpow_pos_of_pos (sub_pos.mpr htime) _)
      NavierStokes.CorrectionInitialization.ActualPrimary.nominal.axis.small.j_pos
  rw [abs_of_pos hpos]
  rw [← mul_assoc, ← Real.rpow_add (sub_pos.mpr htime)]
  simp


/-- The final R3-localized velocity agrees eventually
with the selected raw velocity at the spatial origin. -/
theorem selected_localized_axis_eventually
    {a : ℕ → ℕ}
    (ha : NavierStokes.LocalScheduleWitness.Selected a) :
    (fun t : ℝ =>
      NavierStokes.R3CompactCandidate.velocity
        (NavierStokes.LocalScheduleWitness.potentialSum a)
        (NavierStokes.LocalScheduleWitness.directSum a)
        (t, 0)) =ᶠ[𝓝[<] (1 : ℝ)]
    (fun t : ℝ =>
      NavierStokes.MixedPeriodicAssembly.velocity
        (NavierStokes.LocalScheduleWitness.potentialSum a)
        (NavierStokes.LocalScheduleWitness.directSum a)
        (t, 0)) := by
  have hlate : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ),
      (3 / 4 : ℝ) ≤ t := by
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards
      [Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)]
      with t ht
    exact le_of_lt ht
  filter_upwards [hlate] with t ht
  exact NavierStokes.LocalAngularGrowth.localized_eq_raw
    ht NavierStokes.SpatialLocalization.zero_mem_plateau


/-- The localized R3 velocity preserves the exact
normalized axial amplitude near the blowup time. -/
theorem selected_localized_normalized_amplitude
    {a : ℕ → ℕ}
    (ha : NavierStokes.LocalScheduleWitness.Selected a) :
    (fun t : ℝ =>
      (1 - t) ^
        NavierStokes.CoordinateAlgebra.A
          NavierStokes.CorrectionInitialization.ActualPrimary.h *
      ‖NavierStokes.R3CompactCandidate.velocity
        (NavierStokes.LocalScheduleWitness.potentialSum a)
        (NavierStokes.LocalScheduleWitness.directSum a)
        (t, 0)‖)
      =ᶠ[𝓝[<] (1 : ℝ)]
    (fun _ =>
      NavierStokes.CorrectionInitialization.ActualPrimary.nominal.axis.j) := by
  filter_upwards
    [selected_localized_axis_eventually ha,
     selected_normalized_axis_amplitude ha]
    with t hloc hnorm
  rw [hloc]
  exact hnorm

end GEMLANS.OpenAIProfileBridge
