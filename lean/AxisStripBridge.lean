import GEMLANS.FixedTimeBridge

/-!
# GEMLA-NS Axis Strip Bridge — Task 1S-f″

The axial velocity on the whole window, axis included.

Task 1S-e restricted its uniform base bound to `lo ≤ X` because the swirl
normalization `√(2X)` is not smooth at the axis. The axial component carries no
such factor: upstream `SlowBorelBase.normalized_correction_bound` controls
`slowSum − leading term` on any compact set, and the actual slow base is
admissible on `[0, X_c] × [-1, 1]` (`FinalSlowBase.scales_admissible_on` takes
`0 ≤ lo`). The exterior identity of Task 1S-d already holds on the full window
`R²/2 ≤ X_c`, the axis `R = 0` included.

1. `axial_base_bound_to_axis`: one constant `B` with
   `|axial slow sum − leading axial profile| ≤ B·Q^(2h)` on `[0, X_c] × [-1, 1]`.
2. `window_selected_axial_bound`: eventually, at every window point (axis
   included) `|Q^A · u_sel,z − leading axial profile(R²/2, η)| ≤ B·Q^(2h)`.
3. `fixedTime_selected_axial_bound`: the same at one physical time `1 − τ`.

So the axis strip needs no separate one-sided argument for the axial field:
the two-sided bound holds uniformly up to the axis.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisStripBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge

/-- **Axial base bound up to the axis.** One constant `B` controls the axial slow
sum against its leading profile on `[0, X_c] × [-1, 1]`, for `0 < Q ≤ 1`. -/
theorem axial_base_bound_to_axis :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 0 < Q → Q ≤ 1 → ∀ X η : ℝ, 0 ≤ X → X ≤ Xc → |η| ≤ 1 →
      |SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (X, η)) - dd.axial 0 (X, η)| ≤
          B * Q ^ (2 * ActualPrimary.h) := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  have ha := FinalSlowBase.scales_admissible_on ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget
    (lo := 0) (hi := Xc) le_rfl Xc_le_boxRadius
  have hax : SlowBorelBase.AdmissibleScales ActualPrimary.h dd.axial
      (SlowBorelBase.innerBox 0 Xc) S :=
    SlowBorelBase.admissible_component hd ha 5
  obtain ⟨B, hB, hb⟩ := SlowBorelBase.normalized_correction_bound h_pos hd.axial
    (SlowBorelBase.innerBox_isCompact 0 Xc) hax 0
  refine ⟨B, hB, fun Q hQ hQ1 X η hX1 hX2 hη => ?_⟩
  have hmem : (X, η) ∈ SlowBorelBase.innerBox 0 Xc := ⟨⟨hX1, hX2⟩, abs_le.mp hη⟩
  have h1 := hb Q hQ hQ1 _ hmem
  simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
    SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] using h1

/-- **Axial velocity on the whole window.** Eventually, at every window point,
axis included, the rescaled selected axial velocity is within `B·Q^(2h)` of the
leading axial profile at `(R²/2, η)`. -/
theorem window_selected_axial_bound {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
      |Q ^ CoordinateAlgebra.A ActualPrimary.h *
          LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 2 -
        dd.axial 0 (R ^ 2 / 2, η)| ≤ B * Q ^ (2 * ActualPrimary.h) := by
  obtain ⟨B, hB, hb⟩ := axial_base_bound_to_axis
  refine ⟨B, hB, ?_⟩
  have hsmall : ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), Q < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  filter_upwards [window_selected_axial ha, self_mem_nhdsWithin, hsmall]
    with Q hEq hQpos hQ1 R η hR hη
  have hQ : (0 : ℝ) < Q := hQpos
  have hη1 : |η| ≤ 1 := by unfold ηc at hη; linarith
  rw [hEq R η hR hη, ← mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  exact hb Q hQ hQ1.le (R ^ 2 / 2) η (by positivity) hR hη1

/-- **Axial velocity at a fixed physical time.** For all small `τ`, at every
window height `|η| ≤ η_c` and every `R²/2 ≤ X_c`, the point at scale
`Q = τ/(1 − η²)` (physical time `1 − τ`) satisfies the axial bound. -/
theorem fixedTime_selected_axial_bound {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ B : ℝ, 0 < B ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc →
      ∀ R : ℝ, R ^ 2 / 2 ≤ Xc →
        |(τ / (1 - η ^ 2)) ^ CoordinateAlgebra.A ActualPrimary.h *
            LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) R η) 2 -
          dd.axial 0 (R ^ 2 / 2, η)| ≤ B * (τ / (1 - η ^ 2)) ^ (2 * ActualPrimary.h) := by
  obtain ⟨B, hB, hev⟩ := window_selected_axial_bound ha
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually hev
  exact ⟨B, hB, τ₀, hτ₀, fun τ η hτ hτ0 hη R hR => hP τ η hτ hτ0 hη R η hR hη⟩

end GEMLANS.AxisStripBridge
