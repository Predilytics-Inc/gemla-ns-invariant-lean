import GEMLANS.WindowRadialBridge

/-!
# GEMLA-NS Fixed-Time Bridge — Task 1S-f′

The window results of Tasks 1S-d, 1S-e and 1S-f are stated at a common
similarity scale `q = Q`, where the physical time `1 - Q (1 - η²)` varies with
`η`. At a fixed physical time `1 - τ`, the point with axial coordinate `η` has
scale `q = τ / (1 - η²)`, and on the window `|η| ≤ 19/20` this lies in
`[τ, (400/39) τ]`. So every result that holds for all `Q` in an interval
`(0, ε)` holds at fixed time for all `τ < (39/400) ε`.

* `fixedTime_of_eventually`: the general transfer lemma.
* `fixedTime_point_time`: the transferred point has time exactly `1 - τ`.
* `fixedTime_selected_eq_base`, `fixedTime_selected_axial`,
  `fixedTime_selected_swirl`, `fixedTime_selected_radial_bound`: the window
  results at a single physical time.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.FixedTimeBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open WindowRadialBridge

/-! ## Scale at fixed time -/

theorem one_sub_sq_ge {η : ℝ} (hη : |η| ≤ ηc) : 39 / 400 ≤ 1 - η ^ 2 := by
  have h34 : |η| ≤ 19 / 20 := hη
  have hsq : η ^ 2 ≤ 361 / 400 := by
    obtain ⟨h1, h2⟩ := abs_le.mp h34
    nlinarith
  linarith

theorem fixedScale_pos {τ η : ℝ} (hτ : 0 < τ) (hη : |η| ≤ ηc) : 0 < τ / (1 - η ^ 2) :=
  div_pos hτ (by linarith [one_sub_sq_ge hη])

theorem fixedScale_le {τ η : ℝ} (hτ : 0 < τ) (hη : |η| ≤ ηc) :
    τ / (1 - η ^ 2) ≤ 400 / 39 * τ := by
  have h := one_sub_sq_ge hη
  rw [div_le_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left h hτ.le]

/-- The fixed-time point has physical time exactly `1 - τ`. -/
theorem fixedTime_point_time {τ η : ℝ} (hη : |η| ≤ ηc) (R : ℝ) :
    (windowPoint (τ / (1 - η ^ 2)) R η).1 = 1 - τ := by
  have hne : 1 - η ^ 2 ≠ 0 := by linarith [one_sub_sq_ge hη]
  change 1 - τ / (1 - η ^ 2) * (1 - η ^ 2) = 1 - τ
  rw [div_mul_cancel₀ τ hne]

/-! ## The general transfer -/

/-- **Fixed-time transfer.** A property that holds for all sufficiently small
scales holds, for all sufficiently small `τ`, at the scale `τ / (1 - η²)` of every
window height `|η| ≤ η_c`. -/
theorem fixedTime_of_eventually {P : ℝ → Prop} (h : ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), P Q) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc → P (τ / (1 - η ^ 2)) := by
  obtain ⟨u, hu0, hsub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  refine ⟨39 / 400 * u, by positivity, fun τ η hτ hτ0 hη => ?_⟩
  have hpos := fixedScale_pos hτ hη
  have hle := fixedScale_le hτ hη
  refine hsub ?_ hpos
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

/-! ## The window results at a fixed physical time -/

theorem fixedTime_selected_eq_base {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc → ∀ R : ℝ, R ^ 2 / 2 ≤ Xc →
      LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) R η) =
        FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
          ActualPrimary.upper ActualCandidateConstruction.selectedBudget
          (windowPoint (τ / (1 - η ^ 2)) R η) := by
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually (window_eventually_selected_eq_base ha)
  exact ⟨τ₀, hτ₀, fun τ η hτ hτ0 hη R hR => hP τ η hτ hτ0 hη R η hR hη⟩

theorem fixedTime_selected_axial {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc → ∀ R : ℝ, R ^ 2 / 2 ≤ Xc →
      LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) R η) 2 =
        (τ / (1 - η ^ 2)) ^ (-CoordinateAlgebra.A ActualPrimary.h) *
          SlowBorelBase.slowSum S ActualPrimary.h dd.axial
            (τ / (1 - η ^ 2), (R ^ 2 / 2, η)) := by
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually (window_selected_axial ha)
  exact ⟨τ₀, hτ₀, fun τ η hτ hτ0 hη R hR => hP τ η hτ hτ0 hη R η hR hη⟩

theorem fixedTime_selected_swirl {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc → ∀ R : ℝ, 0 < R →
      R ^ 2 / 2 ≤ Xc →
      LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) R η) 1 =
        (τ / (1 - η ^ 2)) ^ (-CoordinateAlgebra.A ActualPrimary.h) *
          SlowBorelBase.normalizedSwirl S ActualPrimary.h Cn dd
            (τ / (1 - η ^ 2), (R ^ 2 / 2, η)) := by
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually (window_selected_swirl ha)
  exact ⟨τ₀, hτ₀, fun τ η hτ hτ0 hη R hR0 hR => hP τ η hτ hτ0 hη R η hR0 hR hη⟩

theorem fixedTime_selected_radial_bound {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) {lo : ℝ} (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc →
      ∀ R : ℝ, 0 ≤ R → lo ≤ R ^ 2 / 2 → R ^ 2 / 2 ≤ Xc →
        |(τ / (1 - η ^ 2)) ^ CoordinateAlgebra.A ActualPrimary.h *
            LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) R η) 0| ≤
          C * (τ / (1 - η ^ 2)) ^ ActualPrimary.h := by
  obtain ⟨C, hC, hev⟩ := window_selected_radial_bound ha hlo
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually hev
  exact ⟨C, hC, τ₀, hτ₀, fun τ η hτ hτ0 hη R hR0 hR1 hR2 =>
    hP τ η hτ hτ0 hη R η hR0 hR1 hR2 hη⟩

end GEMLANS.FixedTimeBridge
