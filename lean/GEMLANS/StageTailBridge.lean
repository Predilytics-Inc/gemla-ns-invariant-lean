import GEMLANS.SelectedFrameBridge
import NavierStokes.LocalResidualFlatness

/-!
# GEMLA-NS Stage Tail Bridge — Task 1S-g5b-3N, steps 1 and 2

The selected schedule and the two summation facts needed for the active-band
transfer, from existing upstream exports only.

* `sched`: the schedule of `LocalResidualFlatness.selected_schedule`, which
  satisfies `SelectedSchedule` and the cut-stage bounds `ThreeCutBounds` on
  `preterminal` (gain `gⱼ/2`, loss `commonLoss`, cutoff derivatives included).
* **Tail (step 1).** `potential_tail_bound`, `direct_tail_bound`: the tail of
  the potential and direct stage sums after `J` satisfies
  `‖Dᵐ tail‖ ≤ 2^(−J) q^(gain(J+1)/2 − loss m)`
  (`DiagonalJetBounds.potential_tail_jet_bound`). `potential_tail_small`,
  `direct_tail_small`: for every exponent `e` there is `J₀` with
  `‖Dᵐ tail_J‖ ≤ q^e` for all `J ≥ J₀`, at every point of the sublevel set
  with `0 < q ≤ 1`.
* **Prefix plateau (step 2).** `partialSum_eventually_uncut`: if
  `q < 1/(2 aₙ)` at a point, then near that point the cut partial sum up to
  `N` equals the uncut sum of stages `0, …, N`, so no cutoff derivative
  enters.
* **On the slice.** `sliceQ_le`, `slice_mem_sublevel`, `slice_prefix_uncut`,
  `slice_potential_tail_small`: for `|η| ≤ a' < 1` the scale is at most
  `τ/(1 − a'²)`, so for small `τ` both statements apply at every slice point
  whose chart height is at most `a'`.

No smallness of the prefix stages is claimed; that is step 3.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge

namespace GEMLANS.StageTailBridge

/-! ## The selected schedule and its cut-stage bounds -/

/-- The finite-stage estimates of the selected construction. -/
abbrev est := LocalResidualFlatness.selectedEstimates

/-- The schedule exported together with its cut-stage bounds. -/
def sched : ℕ → ℕ := Classical.choose LocalResidualFlatness.selected_schedule

/-- The schedule as real numbers. -/
def schedR (j : ℕ) : ℝ := (sched j : ℝ)

/-- The physical similarity scale. -/
abbrev qF : SpaceTime → ℝ := PhysicalWaveSum.physicalQ ActualPrimary.h

/-- Halved gain of the cut-stage bounds. -/
def gainCut (j : ℕ) : ℝ := est.gain j / 2

/-- Common loss of the cut-stage bounds (cutoff derivatives included). -/
def lossCut : ℕ → ℝ :=
  MixedDiagonalSchedule.commonLoss est.potentialLoss est.directLoss est.pressureLoss

theorem sched_schedule :
    MixedCandidateWitness.SelectedSchedule ActualPrimary.h ActualCandidateConstruction.selectedQbig
      ActualCandidateAssembly.selectedPotentialStages ActualCandidateAssembly.selectedDirectStages
      ActualCandidateAssembly.selectedPressureStages sched :=
  (Classical.choose_spec LocalResidualFlatness.selected_schedule).1

theorem sched_cut :
    MixedDiagonalSchedule.ThreeCutBounds sched ActualPrimary.h
      ActualCandidateAssembly.selectedPotentialStages ActualCandidateAssembly.selectedDirectStages
      ActualCandidateAssembly.selectedPressureStages gainCut lossCut PhysicalWaveSum.preterminal :=
  (Classical.choose_spec LocalResidualFlatness.selected_schedule).2.1

theorem sched_pos (j : ℕ) : 0 < sched j := sched_schedule.2.1 j

theorem sched_strictMono : StrictMono sched := sched_schedule.2.2.2.1

theorem sched_tendsto : Tendsto schedR atTop atTop := sched_schedule.2.2.2.2.1

theorem gainCut_mono : Monotone gainCut := by
  intro i j hij
  have := est.gain_mono hij
  unfold gainCut
  linarith

theorem gainCut_top : Tendsto gainCut atTop atTop :=
  est.gain_top.atTop_div_const (by norm_num : (0 : ℝ) < 2)

/-! ## The open set of the estimates -/

/-- Preterminal points below the selected upper scale. -/
abbrev U : Set SpaceTime :=
  CutStageEstimates.physicalSublevel ActualPrimary.h ActualCandidateConstruction.selectedQbig

theorem U_open : IsOpen U := CutStageEstimates.physicalSublevel_open h_pos h_lt_half _

theorem qF_smooth : ContDiffOn ℝ ∞ qF U :=
  fun _ hw => (PhysicalWaveSum.physicalQ_smoothAt h_pos h_lt_half hw.1).contDiffWithinAt

theorem potential_cut_U :
    DiagonalJetBounds.CutStageBounds schedR qF ActualCandidateAssembly.selectedPotentialStages
      gainCut lossCut U := by
  intro j hj m hm x hx
  exact sched_cut.potential j hj m hm x hx.1

theorem direct_cut_U :
    DiagonalJetBounds.CutStageBounds schedR qF ActualCandidateAssembly.selectedDirectStages
      gainCut lossCut U := by
  intro j hj m hm x hx
  exact sched_cut.direct j hj m hm x hx.1

/-! ## Step 1: the tail -/

/-- Tail of the cut potential sum after the first `J + 1` stages. -/
def tailPotential (J : ℕ) (y : SpaceTime) : Space :=
  SolenoidalDiagonal.potentialSum schedR qF ActualCandidateAssembly.selectedPotentialStages y -
    SolenoidalDiagonal.partialPotential schedR qF ActualCandidateAssembly.selectedPotentialStages
      (J + 1) y

/-- Tail of the cut direct sum after the first `J + 1` stages. -/
def tailDirect (J : ℕ) (y : SpaceTime) : Space :=
  SolenoidalDiagonal.potentialSum schedR qF ActualCandidateAssembly.selectedDirectStages y -
    SolenoidalDiagonal.partialPotential schedR qF ActualCandidateAssembly.selectedDirectStages
      (J + 1) y

theorem potential_tail_bound {w : SpaceTime} (hw : w ∈ U) (hq0 : 0 < qF w) (hq1 : qF w ≤ 1)
    (J m : ℕ) (hm : m ≤ J + 3) :
    ‖iteratedFDeriv ℝ m (tailPotential J) w‖ ≤
      (1 / 2 : ℝ) ^ J * qF w ^ (gainCut (J + 1) - lossCut m) :=
  DiagonalJetBounds.potential_tail_jet_bound sched_tendsto U_open qF_smooth
    est.potential_smooth gainCut_mono potential_cut_U hw hq0 hq1 J m hm

theorem direct_tail_bound {w : SpaceTime} (hw : w ∈ U) (hq0 : 0 < qF w) (hq1 : qF w ≤ 1)
    (J m : ℕ) (hm : m ≤ J + 3) :
    ‖iteratedFDeriv ℝ m (tailDirect J) w‖ ≤
      (1 / 2 : ℝ) ^ J * qF w ^ (gainCut (J + 1) - lossCut m) :=
  DiagonalJetBounds.potential_tail_jet_bound sched_tendsto U_open qF_smooth
    est.direct_smooth gainCut_mono direct_cut_U hw hq0 hq1 J m hm

/-- For any target exponent the tail exponent is eventually larger. -/
theorem exists_tail_index (m : ℕ) (e : ℝ) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → m ≤ J + 3 ∧ e ≤ gainCut (J + 1) - lossCut m := by
  have h1 : ∀ᶠ J in atTop, e + lossCut m ≤ gainCut (J + 1) :=
    (gainCut_top.comp (tendsto_add_atTop_nat 1)).eventually_ge_atTop _
  have h2 : ∀ᶠ J : ℕ in atTop, m ≤ J := eventually_ge_atTop m
  obtain ⟨J₀, hJ₀⟩ := eventually_atTop.mp (h1.and h2)
  refine ⟨J₀, fun J hJ => ⟨?_, ?_⟩⟩
  · have := (hJ₀ J hJ).2
    omega
  · have := (hJ₀ J hJ).1
    linarith

theorem tail_power_le {w : SpaceTime} (hq0 : 0 < qF w) (hq1 : qF w ≤ 1) {J : ℕ} {e g : ℝ}
    (he : e ≤ g) : (1 / 2 : ℝ) ^ J * qF w ^ g ≤ qF w ^ e := by
  have hpow : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hq : qF w ^ g ≤ qF w ^ e := Real.rpow_le_rpow_of_exponent_ge hq0 hq1 he
  have hnn : 0 ≤ qF w ^ g := (Real.rpow_pos_of_pos hq0 _).le
  calc (1 / 2 : ℝ) ^ J * qF w ^ g ≤ qF w ^ g := mul_le_of_le_one_left hnn hpow
    _ ≤ qF w ^ e := hq

/-- **Tail of the potential.** For every exponent `e` and order `m` there is
`J₀` such that all tails after `J ≥ J₀` have `m`-th jets at most `q^e`. -/
theorem potential_tail_small (m : ℕ) (e : ℝ) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ w ∈ U, 0 < qF w → qF w ≤ 1 →
      ‖iteratedFDeriv ℝ m (tailPotential J) w‖ ≤ qF w ^ e := by
  obtain ⟨J₀, hJ₀⟩ := exists_tail_index m e
  refine ⟨J₀, fun J hJ w hw hq0 hq1 => ?_⟩
  obtain ⟨hm, he⟩ := hJ₀ J hJ
  exact (potential_tail_bound hw hq0 hq1 J m hm).trans (tail_power_le hq0 hq1 he)

/-- **Tail of the direct part.** Same statement for the direct stages. -/
theorem direct_tail_small (m : ℕ) (e : ℝ) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ w ∈ U, 0 < qF w → qF w ≤ 1 →
      ‖iteratedFDeriv ℝ m (tailDirect J) w‖ ≤ qF w ^ e := by
  obtain ⟨J₀, hJ₀⟩ := exists_tail_index m e
  refine ⟨J₀, fun J hJ w hw hq0 hq1 => ?_⟩
  obtain ⟨hm, he⟩ := hJ₀ J hJ
  exact (direct_tail_bound hw hq0 hq1 J m hm).trans (tail_power_le hq0 hq1 he)

/-! ## Step 2: the prefix is uncut near small scales -/

/-- If `q < 1/(2 a_N)` at a preterminal point, the cut partial sum of stages
`0, …, N` equals the uncut sum near that point. -/
theorem partialSum_eventually_uncut (A : ℕ → SpaceTime → Space) {N : ℕ} {w : SpaceTime}
    (hw : w ∈ PhysicalWaveSum.preterminal)
    (hq : qF w < 1 / (2 * schedR N)) :
    (fun y => SolenoidalDiagonal.partialPotential schedR qF A (N + 1) y) =ᶠ[𝓝 w]
      fun y => ∑ j ∈ Finset.range (N + 1), A j y := by
  have hcont : ContinuousAt qF w :=
    (PhysicalWaveSum.physicalQ_smoothAt h_pos h_lt_half hw).continuousAt
  have hq0 : 0 < qF w := PhysicalWaveSum.physicalQ_pos h_pos h_lt_half hw
  have h1 : ∀ᶠ y in 𝓝 w, qF y < 1 / (2 * schedR N) := hcont (Iio_mem_nhds hq)
  have h0 : ∀ᶠ y in 𝓝 w, 0 < qF y := hcont (Ioi_mem_nhds hq0)
  have hsN : (0 : ℝ) < schedR N := by
    unfold schedR
    exact_mod_cast sched_pos N
  filter_upwards [h1, h0] with y hy1 hy0
  unfold SolenoidalDiagonal.partialPotential
  apply Finset.sum_congr rfl
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsj : schedR j ≤ schedR N := by
    unfold schedR
    exact_mod_cast sched_strictMono.monotone hjN
  have hsj0 : (0 : ℝ) ≤ schedR j := by
    unfold schedR
    exact Nat.cast_nonneg _
  have hprod : qF y * (2 * schedR N) < 1 := (lt_div_iff₀ (mul_pos two_pos hsN)).mp hy1
  have habs : |schedR j * qF y| ≤ 1 / 2 := by
    rw [abs_of_nonneg (mul_nonneg hsj0 hy0.le)]
    nlinarith [mul_le_mul_of_nonneg_right hsj hy0.le]
  unfold SolenoidalDiagonal.cutStage
  rw [SmoothCutoffs.scaledCutoff_one_of_abs_le habs, one_smul]

/-! ## On the slice `t = 1 − τ` -/

theorem qF_slice (τ : ℝ) (x : Space) : qF (1 - τ, x) = sliceQ τ x := rfl

/-- At chart height `|η| ≤ a' < 1` the scale is at most `τ/(1 − a'²)`. -/
theorem sliceQ_le {τ a' : ℝ} (hτ : 0 < τ) (ha' : a' < 1) {x : Space}
    (hη : |(sliceChart τ x).2| ≤ a') : sliceQ τ x ≤ τ / (1 - a' ^ 2) := by
  have hq := slice_q_pos hτ x
  have hmul := slice_q_mul hτ x
  have ha0 : 0 ≤ a' := (abs_nonneg _).trans hη
  have hη2 : (sliceChart τ x).2 ^ 2 ≤ a' ^ 2 := by
    have h0 := abs_nonneg (sliceChart τ x).2
    nlinarith [sq_abs (sliceChart τ x).2]
  have h1a : 0 < 1 - a' ^ 2 := by nlinarith
  rw [le_div_iff₀ h1a]
  nlinarith [mul_le_mul_of_nonneg_left hη2 hq.le, hmul]

theorem slice_preterminal (τ : ℝ) (hτ : 0 < τ) (x : Space) :
    ((1 - τ, x) : SpaceTime) ∈ PhysicalWaveSum.preterminal := by
  show 1 - τ < 1
  linarith

/-- For small `τ` the slice point lies in the estimate set with `q ≤ 1`. -/
theorem slice_mem_sublevel {τ a' : ℝ} (hτ : 0 < τ) (ha' : a' < 1) {x : Space}
    (hη : |(sliceChart τ x).2| ≤ a')
    (hsmall : τ / (1 - a' ^ 2) < min ActualCandidateConstruction.selectedQbig 1) :
    ((1 - τ, x) : SpaceTime) ∈ U ∧ 0 < qF (1 - τ, x) ∧ qF (1 - τ, x) ≤ 1 := by
  have hle := sliceQ_le hτ ha' hη
  have hlt := hle.trans_lt hsmall
  refine ⟨⟨slice_preterminal τ hτ x, ?_⟩, slice_q_pos hτ x, ?_⟩
  · show sliceQ τ x < ActualCandidateConstruction.selectedQbig
    exact hlt.trans_le (min_le_left _ _)
  · show sliceQ τ x ≤ 1
    exact (hlt.trans_le (min_le_right _ _)).le

/-- **Prefix on the slice.** If `τ/(1 − a'²) < 1/(2 a_N)`, then at every slice
point with `|η| ≤ a'` the cut partial sum of stages `0, …, N` equals the uncut
sum near that point. -/
theorem slice_prefix_uncut (A : ℕ → SpaceTime → Space) {N : ℕ} {τ a' : ℝ} (hτ : 0 < τ)
    (ha' : a' < 1) (hsmall : τ / (1 - a' ^ 2) < 1 / (2 * schedR N)) {x : Space}
    (hη : |(sliceChart τ x).2| ≤ a') :
    (fun y => SolenoidalDiagonal.partialPotential schedR qF A (N + 1) y) =ᶠ[𝓝 (1 - τ, x)]
      fun y => ∑ j ∈ Finset.range (N + 1), A j y :=
  partialSum_eventually_uncut A (slice_preterminal τ hτ x)
    ((sliceQ_le hτ ha' hη).trans_lt hsmall)

/-- **Tail on the slice.** For every exponent `e` and order `m` there is `J₀`
such that, for all `J ≥ J₀` and all small `τ`, the potential tail has `m`-th
jets at most `q^e` at every slice point with `|η| ≤ a'`. -/
theorem slice_potential_tail_small (m : ℕ) (e : ℝ) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ τ a' : ℝ, 0 < τ → a' < 1 →
      τ / (1 - a' ^ 2) < min ActualCandidateConstruction.selectedQbig 1 →
      ∀ x : Space, |(sliceChart τ x).2| ≤ a' →
        ‖iteratedFDeriv ℝ m (tailPotential J) (1 - τ, x)‖ ≤ sliceQ τ x ^ e := by
  obtain ⟨J₀, hJ₀⟩ := potential_tail_small m e
  refine ⟨J₀, fun J hJ τ a' hτ ha' hsmall x hη => ?_⟩
  obtain ⟨hU, hq0, hq1⟩ := slice_mem_sublevel hτ ha' hη hsmall
  exact hJ₀ J hJ _ hU hq0 hq1

/-- **Direct tail on the slice.** -/
theorem slice_direct_tail_small (m : ℕ) (e : ℝ) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ τ a' : ℝ, 0 < τ → a' < 1 →
      τ / (1 - a' ^ 2) < min ActualCandidateConstruction.selectedQbig 1 →
      ∀ x : Space, |(sliceChart τ x).2| ≤ a' →
        ‖iteratedFDeriv ℝ m (tailDirect J) (1 - τ, x)‖ ≤ sliceQ τ x ^ e := by
  obtain ⟨J₀, hJ₀⟩ := direct_tail_small m e
  refine ⟨J₀, fun J hJ τ a' hτ ha' hsmall x hη => ?_⟩
  obtain ⟨hU, hq0, hq1⟩ := slice_mem_sublevel hτ ha' hη hsmall
  exact hJ₀ J hJ _ hU hq0 hq1

end GEMLANS.StageTailBridge
