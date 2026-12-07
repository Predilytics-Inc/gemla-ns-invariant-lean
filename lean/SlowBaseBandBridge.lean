import GEMLANS.SelectedFrameBridge
import GEMLANS.WindowProfileBoundBridge

/-!
# GEMLA-NS Slow Base Band Bridge — Task 1S-g5b-3N, step 4

The slow base inside the active band. The higher slow coefficients stay
within `B·q^(2h)` of the leading axial coefficient on the whole box
`[0, activeRight] × [−1, 1]`, so they do not consume the margins of the frame
theorem.

1. `axial_base_bound_band`: upstream `SlowBorelBase.normalized_correction_bound`
   on `innerBox 0 activeRight`, which is admissible for the actual slow base
   because `activeRight ≤ boxRadius = max upper activeRight`
   (`FinalSlowBase.scales_admissible_on`).
2. `slice_cartesianChart`: the upstream similarity chart of a slice point is
   `(sliceQ, sliceChart)`.
3. `slice_base_axial`: the base velocity's axial component is
   `q^(−A) · (axial slow sum)` at every slice point
   (`SlowBorelBase.baseVelocity_axial`, no window condition).
4. `slice_base_axial_close`: at every slice point with `q ≤ 1` and
   `X ≤ activeRight`, `|q^A u_base,z − (leading axial coefficient)(X, η)| ≤ B q^(2h)`.

The frame and rectangle of `SelectedFrameBridge` lie in `X ≤ X_b < activeRight`.
-/

noncomputable section

open Set Filter
open scoped Topology
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.WindowProfileBoundBridge GEMLANS.SelectedFrameBridge

namespace GEMLANS.SlowBaseBandBridge

theorem activeRight_le_boxRadius :
    NominalConeAssembly.activeRight ActualPrimary.nominal ≤
      FinalSlowBase.boxRadius ActualPrimary.nominal ActualPrimary.upper :=
  le_max_right _ _

/-- **Slow base on the band.** One constant `B` controls the axial slow sum
against its leading profile on `[0, activeRight] × [−1, 1]`, for `0 < Q ≤ 1`. -/
theorem axial_base_bound_band :
    ∃ B : ℝ, 0 < B ∧ ∀ Q : ℝ, 0 < Q → Q ≤ 1 → ∀ X η : ℝ, 0 ≤ X →
      X ≤ NominalConeAssembly.activeRight ActualPrimary.nominal → |η| ≤ 1 →
      |SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (X, η)) - dd.axial 0 (X, η)| ≤
        B * Q ^ (2 * ActualPrimary.h) := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  have ha := FinalSlowBase.scales_admissible_on ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget
    (lo := 0) (hi := NominalConeAssembly.activeRight ActualPrimary.nominal) le_rfl
    activeRight_le_boxRadius
  have hax : SlowBorelBase.AdmissibleScales ActualPrimary.h dd.axial
      (SlowBorelBase.innerBox 0 (NominalConeAssembly.activeRight ActualPrimary.nominal)) S :=
    SlowBorelBase.admissible_component hd ha 5
  obtain ⟨B, hB, hb⟩ := SlowBorelBase.normalized_correction_bound h_pos hd.axial
    (SlowBorelBase.innerBox_isCompact _ _) hax 0
  refine ⟨B, hB, fun Q hQ hQ1 X η hX1 hX2 hη => ?_⟩
  have hmem : (X, η) ∈
      SlowBorelBase.innerBox 0 (NominalConeAssembly.activeRight ActualPrimary.nominal) :=
    ⟨⟨hX1, hX2⟩, abs_le.mp hη⟩
  have h1 := hb Q hQ hQ1 _ hmem
  simpa only [SlowBorelBase.blownJet, norm_iteratedFDeriv_zero, Function.comp_apply,
    SlowBorelBase.scaleMap_apply, mul_one, Real.norm_eq_abs] using h1

/-- The upstream similarity chart of a slice point. -/
theorem slice_cartesianChart (τ : ℝ) (x : Space) :
    SlowBorelBase.cartesianChart ActualPrimary.h (1 - τ, x) = (sliceQ τ x, sliceChart τ x) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> rfl

/-- The base velocity's axial component on the slice. -/
theorem slice_base_axial {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    SlowBorelBase.baseVelocity S ActualPrimary.h Cn dd (1 - τ, x) 2 =
      sliceQ τ x ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        SlowBorelBase.slowSum S ActualPrimary.h dd.axial (sliceQ τ x, sliceChart τ x) := by
  have hax := SlowBorelBase.baseVelocity_axial
    (FinalSlowBase.scales_strictMono ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget)
    h_pos h_lt_half
    (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
    Cn (t := 1 - τ) (by linarith) x
  change _ = (SlowBorelBase.cartesianChart ActualPrimary.h (1 - τ, x)).1 ^
      (-CoordinateAlgebra.A ActualPrimary.h) •
      SlowBorelBase.slowSum S ActualPrimary.h dd.axial
        (SlowBorelBase.cartesianChart ActualPrimary.h (1 - τ, x)) at hax
  rw [slice_cartesianChart, smul_eq_mul] at hax
  exact hax

/-- **Normalized base axial velocity on the slice.** At every slice point
with `q ≤ 1` and `X ≤ activeRight`, the normalized base axial velocity is
within `B q^(2h)` of the leading axial coefficient. -/
theorem slice_base_axial_close :
    ∃ B : ℝ, 0 < B ∧ ∀ τ : ℝ, 0 < τ → ∀ x : Space, sliceQ τ x ≤ 1 →
      (sliceChart τ x).1 ≤ NominalConeAssembly.activeRight ActualPrimary.nominal →
      |sliceQ τ x ^ CoordinateAlgebra.A ActualPrimary.h *
          SlowBorelBase.baseVelocity S ActualPrimary.h Cn dd (1 - τ, x) 2 -
        dd.axial 0 (sliceChart τ x)| ≤ B * sliceQ τ x ^ (2 * ActualPrimary.h) := by
  obtain ⟨B, hB, hb⟩ := axial_base_bound_band
  refine ⟨B, hB, fun τ hτ x hq1 hXa => ?_⟩
  have hq := slice_q_pos hτ x
  have hX0 : 0 ≤ (sliceChart τ x).1 :=
    div_nonneg (AxisymmetricFields.radialEnergy_nonneg x) hq.le
  have hη : |(sliceChart τ x).2| ≤ 1 :=
    ((sq_lt_one_iff_abs_lt_one _).mp
      (SimilarityProfile.eta_sq_lt_one h_pos h_lt_half (slice_time_lt hτ x))).le
  rw [slice_base_axial hτ x, ← mul_assoc, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero,
    one_mul]
  exact hb _ hq hq1 _ _ hX0 hXa hη

end GEMLANS.SlowBaseBandBridge
