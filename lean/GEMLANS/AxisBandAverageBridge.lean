import GEMLANS.AxisBandBridge

/-!
# GEMLA-NS Axis Band Average Bridge — WP1b (band average) of the G4 closure plan

The on-axis length at each level of the band converges (`AxisBandBridge`). This
module averages it over the pre-specified band of Theorem 5.8 and compares the
average with the feature's averaged axial extent.

* **Uniform control on the band** (`band_event`): for small `τ` and every level
  `s ∈ [(4/5) c_ref, (9/10) c_ref]`, the windowed on-axis set lies in
  `(0, 19/20)`, contains the reference height `7/10`, and its rescaled length is
  the leading-chart diameter `sup |g_z(η) − g_z(η')|`.
* **Band average** (`band_axis_average`): with
  `⟨ℓ_z^axis/τ^D⟩ = wid⁻¹ ∫_{j_A}^{j_top} ℓ_z^axis(κ_j)/τ^D dj`,
  `⟨ℓ_z^axis/τ^D⟩ → wid⁻¹ ∫ Z(κ_j) dj > 0`, with no level excluded.
* **Same-band comparison** (`band_axis_feature_ratio`): the averaged on-axis
  length divided by the feature's averaged axial extent (Theorem 5.8) tends to
  `∫ Z(κ_j) / ∫ e_Z(j)`.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisBandAverageBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisLevelBridge
open AxisSandwichBridge
open AxisLimitBridge
open AxisBandBridge

theorem Esel_anti {a : ℕ → ℕ} {τ s s' : ℝ} (h : s ≤ s') : Esel a τ s' ⊆ Esel a τ s :=
  fun _ hη => ⟨hη.1, h.trans hη.2⟩

/-- **Uniform control on the band.** -/
theorem band_event {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ s : ℝ, 4 / 5 * cref ≤ s → s ≤ 9 / 10 * cref →
      Esel a τ s ⊆ Lset (7 / 10 * cref) ∧ (7 / 10 : ℝ) ∈ Esel a τ s ∧
        selLength a τ s / τ ^ expD = sSup (diffs (gz '' Esel a τ s)) := by
  obtain ⟨B, hB, τ₀, hτ₀, herr⟩ := sel_error ha
  have hc := cref_pos
  obtain ⟨τ₂, hτ₂, hsmall⟩ := eps_small hB (show (0 : ℝ) < 1 / 10 * cref by linarith)
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < min τ₀ τ₂ :=
    nhdsWithin_le_nhds (eventually_lt_nhds (lt_min hτ₀ hτ₂))
  filter_upwards [self_mem_nhdsWithin, hlt] with τ hτ hτ1 s hs1 hs2
  have hτ0 : (0 : ℝ) < τ := hτ
  have hεb : ∀ η : ℝ, |η| ≤ ηc → |Fsel a τ η - Fax η| ≤ 1 / 10 * cref := fun η hη =>
    (herr τ η hτ0 (lt_of_lt_of_le hτ1 (min_le_left _ _)) hη).trans
      (hsmall τ hτ0 (lt_of_lt_of_le hτ1 (min_le_right _ _)))
  have hs7 : 7 / 10 * cref ≤ s := by linarith
  have hup : Esel a τ s ⊆ Lset (s - 1 / 10 * cref) := sandwich_upper hεb
  have hsub : Esel a τ s ⊆ Lset (7 / 10 * cref) := hup.trans (Lset_anti (by linarith))
  have hE : Esel a τ s ⊆ Ioo 0 (19 / 20) := hsub.trans (Lset_subset le_rfl)
  have hlow : Lset (s + 1 / 10 * cref) ⊆ Esel a τ s :=
    sandwich_lower (by linarith) hεb hs7
  have hmem : (7 / 10 : ℝ) ∈ Esel a τ s := hlow (ref_in (by linarith))
  have hE1 : ∀ η ∈ Esel a τ s, |η| < 1 := fun η hη => by
    obtain ⟨h0, h1⟩ := hE hη
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow : 0 < τ ^ expD := Real.rpow_pos_of_pos hτ0 _
  refine ⟨hsub, hmem, ?_⟩
  have hL : selLength a τ s = τ ^ expD * sSup (diffs (gz '' Esel a τ s)) := by
    unfold selLength
    exact length_image hτ0 hE1
  rw [hL, mul_div_cancel_left₀ _ hpow.ne']

/-- The leading-chart diameter of a nonempty subset of `(0, 19/20)` is nonnegative. -/
theorem diam_nonneg {S : Set ℝ} (hS : S ⊆ Ioo 0 (19 / 20)) {x : ℝ} (hx : x ∈ S) :
    0 ≤ sSup (diffs (gz '' S)) := by
  have hmem : |gz x - gz x| ∈ diffs (gz '' S) := ⟨gz x, ⟨x, hx, rfl⟩, gz x, ⟨x, hx, rfl⟩, rfl⟩
  exact le_trans (abs_nonneg _) (le_csSup (diffs_bdd_of_subset hS) hmem)

theorem kap_mono {j j' : ℝ} (h : j ≤ j') :
    StageDischargeBridge.kap j ≤ StageDischargeBridge.kap j' := by
  have := SingleFeatureLimitBridge.kap_sub j j'
  have hc := SingleFeatureLimitBridge.c0_pos
  nlinarith [mul_nonneg hc.le (sub_nonneg.mpr h)]

/-- `Z(κ_j)` is antitone on the band and bounded below by `Z((9/10) c_ref) > 0`. -/
theorem levLength_band {j j' : ℝ} (hj0 : LevelAverageBridge.jBot ≤ j) (hjj : j ≤ j')
    (hj1 : j' ≤ LevelAverageBridge.jTop) :
    levLength (StageDischargeBridge.kap j') ≤ levLength (StageDischargeBridge.kap j) := by
  obtain ⟨h1, -⟩ := kap_band hj0 (hjj.trans hj1)
  obtain ⟨-, h2'⟩ := kap_band (hj0.trans hjj) hj1
  have hc := cref_pos
  unfold levLength
  exact sup_mono (Lset_anti (kap_mono hjj)) (Lset_subset (by linarith))
    ⟨_, ref_in (by linarith)⟩

theorem levLength_top_le {j : ℝ} (hj0 : LevelAverageBridge.jBot ≤ j)
    (hj1 : j ≤ LevelAverageBridge.jTop) :
    levLength (9 / 10 * cref) ≤ levLength (StageDischargeBridge.kap j) := by
  obtain ⟨h1, h2⟩ := kap_band hj0 hj1
  have hc := cref_pos
  unfold levLength
  exact sup_mono (Lset_anti h2) (Lset_subset (by linarith)) ⟨_, ref_in (by linarith)⟩

/-- **Band average of the on-axis length**, no level excluded. -/
theorem band_axis_average :
    0 < (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        levLength (StageDischargeBridge.kap j)) ∧
      Tendsto (fun τ => LevelAverageBridge.wid⁻¹ *
          ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) / τ ^ expD)
        (𝓝[>] 0)
        (𝓝 (LevelAverageBridge.wid⁻¹ * ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
          levLength (StageDischargeBridge.kap j))) := by
  have hlt := LevelAverageBridge.jBot_lt_jTop
  have hle := hlt.le
  have hc := cref_pos
  have hev := band_event (a := StageTailBridge.sched) StageTailBridge.sched_tendsto
  -- positivity of the limit
  have hint : IntervalIntegrable (fun j => levLength (StageDischargeBridge.kap j)) volume
      LevelAverageBridge.jBot LevelAverageBridge.jTop := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro j hj j' hj' hjj
    exact levLength_band hj.1 hjj hj'.2
  have hpos : 0 < ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
      levLength (StageDischargeBridge.kap j) := by
    have hZ9 : 0 < levLength (9 / 10 * cref) := levLength_pos_at (by linarith) le_rfl
    have h : ∫ _ in LevelAverageBridge.jBot..LevelAverageBridge.jTop, levLength (9 / 10 * cref) ≤
        ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
          levLength (StageDischargeBridge.kap j) :=
      intervalIntegral.integral_mono_on hle intervalIntegrable_const hint
        (fun j hj => levLength_top_le hj.1 hj.2)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at h
    have h2 : 0 < (LevelAverageBridge.jTop - LevelAverageBridge.jBot) * levLength (9 / 10 * cref) :=
      mul_pos (by linarith) hZ9
    linarith
  refine ⟨hpos, ?_⟩
  refine Tendsto.const_mul _ ?_
  refine LevelAverageBridge.band_integral_tendsto (C := levLength (7 / 10 * cref)) hle ?_ ?_
    Set.countable_empty (fun j hj _ => (selected_axis_band_limit (le_of_lt hj.1) hj.2).2)
  · filter_upwards [hev] with τ hτ
    refine AEMeasurable.aestronglyMeasurable
      (aemeasurable_restrict_of_antitoneOn measurableSet_Ioc ?_)
    intro j hj j' hj' hjj
    obtain ⟨hs1, hs2⟩ := kap_band (le_of_lt hj.1) hj.2
    obtain ⟨hs1', hs2'⟩ := kap_band (le_of_lt hj'.1) hj'.2
    obtain ⟨hsubA, -, hA⟩ := hτ _ hs1 hs2
    obtain ⟨-, hmemB, hB⟩ := hτ _ hs1' hs2'
    show selLength StageTailBridge.sched _ (StageDischargeBridge.kap j') / _ ≤
      selLength StageTailBridge.sched _ (StageDischargeBridge.kap j) / _
    rw [hA, hB]
    exact sup_mono (Esel_anti (kap_mono hjj)) (hsubA.trans (Lset_subset le_rfl)) ⟨_, hmemB⟩
  · filter_upwards [hev] with τ hτ j hj
    obtain ⟨hs1, hs2⟩ := kap_band (le_of_lt hj.1) hj.2
    obtain ⟨hsub, hmem, hL⟩ := hτ _ hs1 hs2
    have hE : Esel StageTailBridge.sched τ (StageDischargeBridge.kap j) ⊆ Ioo 0 (19 / 20) :=
      hsub.trans (Lset_subset le_rfl)
    rw [hL, abs_of_nonneg (diam_nonneg hE hmem)]
    unfold levLength
    exact sup_mono hsub (Lset_subset le_rfl) ⟨_, hmem⟩

/-- **Same-band comparison.** The averaged on-axis length divided by the
feature's averaged axial extent (Theorem 5.8) tends to `∫ Z(κ_j) / ∫ e_Z(j)`. -/
theorem band_axis_feature_ratio :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        SingleFeatureLimitBridge.eZ a j) ∧
      Tendsto (fun τ => (LevelAverageBridge.wid⁻¹ *
          ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) / τ ^ expD) /
          LevelAverageBridge.avgZ (SelectedFrameBridge.selectedAxial StageTailBridge.sched) τ)
        (𝓝[>] 0)
        (𝓝 ((∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            levLength (StageDischargeBridge.kap j)) /
          (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            SingleFeatureLimitBridge.eZ a j))) := by
  obtain ⟨-, hAx⟩ := band_axis_average
  obtain ⟨a, ha9, ha1, -, hIZ, -, hAZ, -, -⟩ := LevelAverageBridge.selected_level_average
  have hw : 0 < LevelAverageBridge.wid⁻¹ := inv_pos.mpr LevelAverageBridge.wid_pos
  refine ⟨a, ha9, ha1, hIZ, ?_⟩
  have hq := hAx.div hAZ (mul_pos hw hIZ).ne'
  have hval : LevelAverageBridge.wid⁻¹ * (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        levLength (StageDischargeBridge.kap j)) /
      (LevelAverageBridge.wid⁻¹ * ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        SingleFeatureLimitBridge.eZ a j) =
      (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        levLength (StageDischargeBridge.kap j)) /
      (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        SingleFeatureLimitBridge.eZ a j) :=
    mul_div_mul_left _ _ hw.ne'
  rw [hval] at hq
  exact hq

end GEMLANS.AxisBandAverageBridge
