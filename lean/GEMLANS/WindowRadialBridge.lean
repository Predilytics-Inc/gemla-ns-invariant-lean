import GEMLANS.WindowProfileBoundBridge
import NavierStokes.BaseRadialJets

/-!
# GEMLA-NS Window Radial Bridge — Task 1S-f (radial component)

Window points lie on the `x₀`-axis (`x₁ = 0`), so velocity component `0` is the
radial velocity and component `1` is the swirl. This module completes the
Cartesian picture of the selected velocity on the window away from the axis:

* `windowPoint_eq_bandPoint`: window points are upstream band points
  `bandPoint h Q (R, (η, 1 - η²))`.
* `window_selected_radial_bound`: one constant `C` with
  `|Q^A · u_sel(windowPoint) 0| ≤ C · Q^h` for all small `Q` and all window points
  with `lo ≤ R²/2`. This is upstream `BaseRadialJets.radial_envelope` on a fixed
  open slow-chart neighbourhood of the window, transferred by Task 1S-d.
* `window_selected_swirl`: `u_sel(windowPoint) 1 = Q^(-A) · normalizedSwirl`
  at `(Q, (R²/2, η))`, from the angular-moment identity of Task 1S-e.

With `window_selected_axial` (1S-e) the selected velocity at a window point is
`Q^(-A) · (O(Q^h), normalized swirl, axial slow sum)`.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.WindowRadialBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge

/-! ## Window points are band points -/

theorem windowPoint_eq_bandPoint (Q R η : ℝ) :
    windowPoint Q R η = BaseChartJets.bandPoint ActualPrimary.h Q (windowChart R η) := by
  apply Prod.ext
  · rfl
  · ext i
    fin_cases i <;>
      simp [windowPoint, windowPosition, windowChart, BaseChartJets.bandPoint, coordinateVector]

theorem window_normalizedCoordinates {η : ℝ} (hη : |η| < 1) (R : ℝ) :
    BaseChartJets.normalizedCoordinates ActualPrimary.h (windowChart R η) =
      (1, (R ^ 2 / 2, η)) := by
  rw [BaseChartJets.normalizedCoordinates_eq, windowChart_Q_eq_one hη, window_chartEta hη]
  congr 2
  change (R ^ 2 / 2) / SimilarityHomogeneity.chartQ ActualPrimary.h (windowChart R η) =
    R ^ 2 / 2
  rw [windowChart_Q_eq_one hη, div_one]

/-! ## An open slow-chart neighbourhood of the window -/

/-- Open set of slow chart points with positive time, radius above `r`, norm
below `M`, normalized scale in `(1/2, 2)` and normalized radius in `(lo', hi')`. -/
def carrier (r M lo' hi' : ℝ) : Set BaseRadialJets.Slow :=
  {p : BaseRadialJets.Slow | 0 < p.2.2} ∩
    (fun p => (p, BaseChartJets.normalizedCoordinates ActualPrimary.h p)) ⁻¹'
      {z | r < z.1.1 ∧ ‖z.1‖ < M ∧ 1 / 2 < z.2.1 ∧ z.2.1 < 2 ∧
        lo' < z.2.2.1 ∧ z.2.2.1 < hi'}

theorem carrier_isOpen (r M lo' hi' : ℝ) : IsOpen (carrier r M lo' hi') := by
  have hS : IsOpen {p : BaseRadialJets.Slow | 0 < p.2.2} :=
    isOpen_lt continuous_const continuous_snd.snd
  have hc : ContinuousOn (BaseChartJets.normalizedCoordinates ActualPrimary.h)
      {p : BaseRadialJets.Slow | 0 < p.2.2} := fun p hp =>
    (BaseChartJets.normalizedCoordinates_smoothAt h_pos h_lt_half hp).continuousAt.continuousWithinAt
  have hV : IsOpen {z : BaseRadialJets.Slow × SlowBorelBase.Chart |
      r < z.1.1 ∧ ‖z.1‖ < M ∧ 1 / 2 < z.2.1 ∧ z.2.1 < 2 ∧ lo' < z.2.2.1 ∧ z.2.2.1 < hi'} := by
    simp only [Set.ofPred_and]
    apply IsOpen.inter (isOpen_lt continuous_const continuous_fst.fst)
    apply IsOpen.inter (isOpen_lt continuous_fst.norm continuous_const)
    apply IsOpen.inter (isOpen_lt continuous_const continuous_snd.fst)
    apply IsOpen.inter (isOpen_lt continuous_snd.fst continuous_const)
    apply IsOpen.inter (isOpen_lt continuous_const continuous_snd.snd.fst)
    exact isOpen_lt continuous_snd.snd.fst continuous_const
  exact (continuousOn_id.prodMk hc).isOpen_inter_preimage hS hV

/-- Scale index: `0 < Q ≤ 1/2`. -/
abbrev Scale := {Q : ℝ // 0 < Q ∧ Q ≤ 1 / 2}

/-- The constant-carrier domain over scale indices. -/
def dom (r M lo' hi' : ℝ) : PhaseJetBounds.Domain Scale BaseRadialJets.Slow :=
  BaseChartJets.oneDomain Scale (fun _ => carrier r M lo' hi') (fun _ => carrier_isOpen r M lo' hi')

theorem dom_geometry (r M lo' hi' : ℝ) :
    BaseChartJets.GeometryBounds (dom r M lo' hi') ActualPrimary.h r M (1 / 2) 2 lo' hi' where
  time _ _ hp := hp.1
  radius _ _ hp := hp.2.1.le
  bounded _ _ hp := hp.2.2.1.le
  q_range _ _ hp := ⟨hp.2.2.2.1, hp.2.2.2.2.1⟩
  x_range _ _ hp := ⟨hp.2.2.2.2.2.1, hp.2.2.2.2.2.2⟩

/-! ## Uniform radial bound -/

/-- Window chart points with `lo ≤ R²/2 ≤ X_c`, `R ≥ 0`, `|η| ≤ η_c` lie in the
carrier for the constants used below. -/
theorem windowChart_mem {lo R η : ℝ} (hlo : 0 < lo) (hR0 : 0 ≤ R) (hR1 : lo ≤ R ^ 2 / 2)
    (hR2 : R ^ 2 / 2 ≤ Xc) (hη : |η| ≤ ηc) :
    windowChart R η ∈ carrier (Real.sqrt lo) (Real.sqrt (2 * Xc) + 2) (lo / 2)
      ((Xc + NominalConeAssembly.activeLeft ActualPrimary.nominal) / 2) := by
  have hη1 : |η| < 1 := by unfold ηc at hη; linarith
  have hT := one_sub_sq_pos hη1
  have hnc := window_normalizedCoordinates hη1 R
  refine ⟨hT, ?_⟩
  change Real.sqrt lo < R ∧ ‖windowChart R η‖ < Real.sqrt (2 * Xc) + 2 ∧
    1 / 2 < (BaseChartJets.normalizedCoordinates ActualPrimary.h (windowChart R η)).1 ∧
    (BaseChartJets.normalizedCoordinates ActualPrimary.h (windowChart R η)).1 < 2 ∧
    lo / 2 < (BaseChartJets.normalizedCoordinates ActualPrimary.h (windowChart R η)).2.1 ∧
    (BaseChartJets.normalizedCoordinates ActualPrimary.h (windowChart R η)).2.1 <
      (Xc + NominalConeAssembly.activeLeft ActualPrimary.nominal) / 2
  rw [hnc]
  dsimp only
  have hRle : R ≤ Real.sqrt (2 * Xc) := by
    rw [show R = Real.sqrt (R ^ 2) from (Real.sqrt_sq hR0).symm]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq : 0 ≤ η ^ 2 := sq_nonneg η
  have hT1 : 1 - η ^ 2 ≤ 1 := by linarith
  refine ⟨?_, ?_, by norm_num, by norm_num, by linarith, ?_⟩
  · rw [show R = Real.sqrt (R ^ 2) from (Real.sqrt_sq hR0).symm]
    exact Real.sqrt_lt_sqrt hlo.le (by linarith)
  · simp only [windowChart, Prod.norm_def, Real.norm_eq_abs]
    refine max_lt ?_ (max_lt ?_ ?_)
    · rw [abs_of_nonneg hR0]; linarith
    · have := Real.sqrt_nonneg (2 * Xc); linarith
    · rw [abs_of_pos hT]
      have := Real.sqrt_nonneg (2 * Xc); linarith
  · linarith [Xc_lt_activeLeft]

/-- **Uniform radial bound on the window.** For each `lo > 0` there is one
constant `C` such that, for all small `Q` and every window point with
`lo ≤ R²/2 ≤ X_c`, `R ≥ 0`, `|η| ≤ η_c`, the normalized radial velocity of the
selected field satisfies `|Q^A · u₀| ≤ C · Q^h`. -/
theorem window_selected_radial_bound {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) {lo : ℝ} (hlo : 0 < lo) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, 0 ≤ R → lo ≤ R ^ 2 / 2 →
      R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
        |Q ^ CoordinateAlgebra.A ActualPrimary.h *
            LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 0| ≤
          C * Q ^ ActualPrimary.h := by
  set r := Real.sqrt lo
  set M := Real.sqrt (2 * Xc) + 2
  set lo' := lo / 2
  set hi' := (Xc + NominalConeAssembly.activeLeft ActualPrimary.nominal) / 2
  have hr : 0 < r := Real.sqrt_pos.mpr hlo
  have hM : 1 ≤ M := by have := Real.sqrt_nonneg (2 * Xc); linarith
  have hlo' : 0 < lo' := by positivity
  have hhi' : hi' ≤ FinalSlowBase.boxRadius ActualPrimary.nominal ActualPrimary.upper := by
    have h1 := Xc_le_boxRadius
    have h2 : NominalConeAssembly.activeLeft ActualPrimary.nominal ≤
        FinalSlowBase.boxRadius ActualPrimary.nominal ActualPrimary.upper := by
      have := Xc_lt_activeLeft
      have hord : NominalConeAssembly.activeLeft ActualPrimary.nominal <
          NominalConeAssembly.activeRight ActualPrimary.nominal :=
        (Real.log_lt_log_iff (NominalConeAssembly.activeLeft_pos ActualPrimary.nominal)
          (FinalSlowBase.terminal_pos ActualPrimary.nominal)).mp
          (LeadingStressWeights.edges_ordered ActualPrimary.nominal)
      exact hord.le.trans (le_max_right _ _)
    show (Xc + NominalConeAssembly.activeLeft ActualPrimary.nominal) / 2 ≤ _
    linarith
  have henv := BaseRadialJets.radial_envelope h_pos h_lt_half hr hM
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 2) hlo'
    (dom_geometry r M lo' hi')
    (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
    (FinalSlowBase.scales_admissible_on ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget
      (lo := lo') (hi := hi') hlo'.le hhi')
    (fun i : Scale => i.1) (fun i => i.2.1) (fun i => by linarith [i.2.2])
    (fun i => by linarith [i.2.2])
  obtain ⟨C, hC, m, hb⟩ := henv.bound 0
  refine ⟨C, by linarith, ?_⟩
  have hhalf : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q ≤ 1 / 2 := eventually_le_nhds (by norm_num)
  filter_upwards [window_eventually_selected_eq_base ha, hhalf.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with Q hEq hQh hQpos R η hR0 hR1 hR2 hη
  have hQ : (0 : ℝ) < Q := hQpos
  have hmem := windowChart_mem hlo hR0 hR1 hR2 hη
  have hbQ := hb ⟨Q, hQ, hQh⟩ (windowChart R η) hmem 0 le_rfl
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hbQ
  change |BaseRadialJets.radial S ActualPrimary.h Cn dd Q (windowChart R η)| ≤
    C * 1 ^ m * Q ^ ActualPrimary.h at hbQ
  rw [one_pow, mul_one] at hbQ
  have hrad : BaseRadialJets.radial S ActualPrimary.h Cn dd Q (windowChart R η) =
      Q ^ CoordinateAlgebra.A ActualPrimary.h *
        LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 0 := by
    rw [hEq R η hR2 hη, windowPoint_eq_bandPoint]
    rfl
  rw [← hrad]
  exact hbQ

/-! ## The swirl component on the window -/

theorem windowPosition_one (Q R η : ℝ) : windowPosition Q R η 1 = 0 := by
  simp [windowPosition, coordinateVector]

theorem windowPosition_zero (Q R η : ℝ) : windowPosition Q R η 0 = Real.sqrt Q * R := by
  simp [windowPosition, coordinateVector]

/-- **Swirl on the window.** Eventually, at every window point with `R > 0`, the
selected velocity's swirl component is `Q^(-A)` times the normalized swirl at
`(Q, (R²/2, η))`. -/
theorem window_selected_swirl {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, 0 < R → R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
      LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 1 =
        Q ^ (-CoordinateAlgebra.A ActualPrimary.h) *
          SlowBorelBase.normalizedSwirl S ActualPrimary.h Cn dd (Q, (R ^ 2 / 2, η)) := by
  filter_upwards [window_selected_angularMoment ha, self_mem_nhdsWithin]
    with Q hm hQpos R η hR hR2 hη
  have hQ : (0 : ℝ) < Q := hQpos
  have h := hm R η hR2 hη
  rw [windowPosition_one, windowPosition_zero, neg_zero, zero_mul, zero_add] at h
  have hsq : Real.sqrt (2 * (Q * R ^ 2 / 2)) = Real.sqrt Q * R := by
    rw [show 2 * (Q * R ^ 2 / 2) = Q * R ^ 2 by ring, Real.sqrt_mul hQ.le,
      Real.sqrt_sq hR.le]
  rw [hsq] at h
  have hne : Real.sqrt Q * R ≠ 0 := (mul_pos (Real.sqrt_pos.mpr hQ) hR).ne'
  have h' : Real.sqrt Q * R * LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 1 =
      Real.sqrt Q * R * (Q ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        SlowBorelBase.normalizedSwirl S ActualPrimary.h Cn dd (Q, (R ^ 2 / 2, η))) := by
    rw [h]; ring
  exact mul_left_cancel₀ hne h'

end GEMLANS.WindowRadialBridge
