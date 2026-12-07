import GEMLANS.WindowTransferBridge
import NavierStokes.LocalAngularGrowth

/-!
# GEMLA-NS Window Profile Bound Bridge — Task 1S-e

Uniform O(q^(2h)) control of the final selected velocity on the window
away from the axis strip, `lo ≤ X ≤ X_c`, `|η| ≤ η_c`.

1. `window_cartesianChart`: a window point has similarity chart `(Q, (R²/2, η))`.
2. `window_base_bounds`: upstream `SlowBorelBase.normalized_tangential_bounds`,
   instantiated for the actual slow base on `[lo, X_c] × [-1, 1]` (admissible
   because `X_c < activeLeft < activeRight ≤ boxRadius`): the normalized swirl
   and the axial slow sum are within `B·Q^(2h)` of their leading profiles,
   with one constant `B` for the whole box.
3. `window_selected_angularMoment`, `window_selected_axial`: on the window, the
   selected velocity's angular moment and axial component are exactly
   `√(2s)·Q^(-A)·(normalized swirl)` and `Q^(-A)·(axial slow sum)`, by Task 1S-d
   and the upstream identities `angularMoment_eq_normalizedSwirl`, `baseVelocity_axial`.

Together these are hypothesis (H1) for the swirl and axial components on the
window minus the axis strip.
-/

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.WindowProfileBoundBridge

open CorrectionInitialization
open WindowTransferBridge

/-- Shorthand for the actual slow-base data. -/
abbrev S : ℕ → ℕ :=
  FinalSlowBase.scales ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget

abbrev Cn : ℝ := ActualPrimary.nominal.axis.normalization

abbrev dd :=
  FinalSlowBase.coefficients ActualPrimary.certificate ActualPrimary.modulation

/-! ## The window chart -/

theorem window_chartEta {η : ℝ} (hη : |η| < 1) (R : ℝ) :
    SimilarityHomogeneity.chartEta ActualPrimary.h (windowChart R η) = η := by
  have hq : SimilarityCoordinates.coordinateQ (2 * ActualPrimary.h) (1 - η ^ 2, η) = 1 := by
    have := windowChart_Q_eq_one hη R
    simpa [SimilarityHomogeneity.chartQ, windowChart] using this
  change η / SimilarityCoordinates.coordinateQ (2 * ActualPrimary.h) (1 - η ^ 2, η) ^
    ((1 - 2 * ActualPrimary.h) / 2) = η
  rw [hq, Real.one_rpow, div_one]

/-- The similarity chart of a window point. -/
theorem window_cartesianChart {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    SlowBorelBase.cartesianChart ActualPrimary.h (1 - Q * (1 - η ^ 2), windowPosition Q R η) =
      (Q, (R ^ 2 / 2, η)) := by
  have hp : 0 < (windowChart R η).2.2 := one_sub_sq_pos hη
  apply Prod.ext
  · change SimilarityProfile.q ActualPrimary.h
      (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) = Q
    rw [window_profile_eq_chart hQ.le, chart_physicalQ_eq hQ hη]
  · apply Prod.ext
    · change SimilarityProfile.X ActualPrimary.h
        (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) =
        R ^ 2 / 2
      exact window_physicalX hQ hη R
    · change SimilarityProfile.eta ActualPrimary.h
        (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) = η
      rw [window_profile_eq_chart hQ.le,
        SimilarityHomogeneity.eta_chartToPhysical h_pos h_lt_half hQ hp, window_chartEta hη]

/-! ## Uniform base bounds on the window box -/

theorem Xc_le_boxRadius :
    Xc ≤ FinalSlowBase.boxRadius ActualPrimary.nominal ActualPrimary.upper := by
  have hord : NominalConeAssembly.activeLeft ActualPrimary.nominal <
      NominalConeAssembly.activeRight ActualPrimary.nominal :=
    (Real.log_lt_log_iff (NominalConeAssembly.activeLeft_pos ActualPrimary.nominal)
      (FinalSlowBase.terminal_pos ActualPrimary.nominal)).mp
      (LeadingStressWeights.edges_ordered ActualPrimary.nominal)
  exact Xc_lt_activeLeft.le.trans (hord.le.trans (le_max_right _ _))

/-- **Uniform base bounds.** One constant `B` controls the normalized swirl and
the axial slow sum on the whole box `[lo, X_c] × [-1, 1]`, for `0 < Q ≤ 1`. -/
theorem window_base_bounds {lo : ℝ} (hlo : 0 < lo) :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 0 < Q → Q ≤ 1 → ∀ X η : ℝ, lo ≤ X → X ≤ Xc → |η| ≤ 1 →
      |SlowBorelBase.normalizedSwirl S ActualPrimary.h Cn dd (Q, (X, η)) -
          SlowBorelBase.leadingSwirl Cn dd (X, η)| ≤ B * Q ^ (2 * ActualPrimary.h) ∧
      |SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (X, η)) - dd.axial 0 (X, η)| ≤
          B * Q ^ (2 * ActualPrimary.h) := by
  obtain ⟨B, hB, hb⟩ :=
    SlowBorelBase.normalized_tangential_bounds h_pos hlo
      (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
      (FinalSlowBase.scales_admissible_on ActualPrimary.certificate ActualPrimary.modulation
        ActualPrimary.upper ActualCandidateConstruction.selectedBudget
        (lo := lo) (hi := Xc) hlo.le Xc_le_boxRadius)
      0
  refine ⟨B, hB, fun Q hQ hQ1 X η hX1 hX2 hη => ?_⟩
  have hmem : (X, η) ∈ SlowBorelBase.innerBox lo Xc :=
    ⟨⟨hX1, hX2⟩, abs_le.mp hη⟩
  obtain ⟨h1, h2⟩ := hb Q hQ hQ1 _ hmem
  constructor
  · simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
      SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] using h1
  · simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
      SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] using h2

/-! ## The selected velocity on the window -/

theorem window_time_lt_one {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) :
    1 - Q * (1 - η ^ 2) < 1 := by
  linarith [mul_pos hQ (one_sub_sq_pos hη)]

/-- **Angular moment on the window.** Eventually, at every window point the
selected velocity's angular moment is `√(Q R²)·Q^(-A)` times the normalized swirl
at the chart point `(Q, (R²/2, η))`. -/
theorem window_selected_angularMoment {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
      -windowPosition Q R η 1 *
          LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 0 +
        windowPosition Q R η 0 *
          LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 1 =
      Real.sqrt (2 * (Q * R ^ 2 / 2)) * Q ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        SlowBorelBase.normalizedSwirl S ActualPrimary.h Cn dd (Q, (R ^ 2 / 2, η)) := by
  filter_upwards [window_eventually_selected_eq_base ha, self_mem_nhdsWithin]
    with Q hEq hQpos R η hR hη
  have hQ : (0 : ℝ) < Q := hQpos
  have hη1 : |η| < 1 := by unfold ηc at hη; linarith
  rw [hEq R η hR hη]
  have hm := SlowBorelBase.angularMoment_eq_normalizedSwirl
    (FinalSlowBase.scales_strictMono ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget)
    h_pos h_lt_half
    (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
    Cn (t := 1 - Q * (1 - η ^ 2)) (window_time_lt_one hQ hη1) (windowPosition Q R η)
  rw [window_cartesianChart hQ hη1, windowPosition_radialEnergy hQ.le] at hm
  exact hm

/-- **Axial component on the window.** Eventually, at every window point the
selected velocity's axial component is `Q^(-A)` times the axial slow sum at the
chart point `(Q, (R²/2, η))`. -/
theorem window_selected_axial {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
      LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 2 =
        Q ^ (-CoordinateAlgebra.A ActualPrimary.h) *
          SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (R ^ 2 / 2, η)) := by
  filter_upwards [window_eventually_selected_eq_base ha, self_mem_nhdsWithin]
    with Q hEq hQpos R η hR hη
  have hQ : (0 : ℝ) < Q := hQpos
  have hη1 : |η| < 1 := by unfold ηc at hη; linarith
  rw [hEq R η hR hη]
  have hax := SlowBorelBase.baseVelocity_axial
    (FinalSlowBase.scales_strictMono ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget)
    h_pos h_lt_half
    (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
    Cn (t := 1 - Q * (1 - η ^ 2)) (window_time_lt_one hQ hη1) (windowPosition Q R η)
  change _ = (SlowBorelBase.cartesianChart ActualPrimary.h
      (1 - Q * (1 - η ^ 2), windowPosition Q R η)).1 ^
        (-CoordinateAlgebra.A ActualPrimary.h) •
      SlowBorelBase.slowSum S ActualPrimary.h dd.axial
        (SlowBorelBase.cartesianChart ActualPrimary.h
          (1 - Q * (1 - η ^ 2), windowPosition Q R η)) at hax
  rw [window_cartesianChart hQ hη1, smul_eq_mul] at hax
  exact hax

end GEMLANS.WindowProfileBoundBridge
