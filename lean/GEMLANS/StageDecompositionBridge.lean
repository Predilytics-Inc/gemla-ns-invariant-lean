import GEMLANS.StageTailBridge
import NavierStokes.LocalAngularScalar
import NavierStokes.BaseResidual
import NavierStokes.PhysicalCurlCovariance

/-!
# GEMLA-NS Stage Decomposition Bridge — Task 1S-g5b-3N (domain and exact decomposition)

The selected axial velocity, at points of the slice `t = 1 − τ` near the frame
and the plateau rectangle, written exactly as a sum over the stage families.

* **Families** (selected budget and threshold):
  `finalPot` (final slow potential), `primaryPot` (primary waves),
  `meanPot n` (mean stream stage `n`), `wavePot j` (particular + signed waves of
  cycle `j`). Stage 0 is `finalPot + (primaryPot + meanPot 0)` and stage
  `j + 1` is `wavePot j + meanPot (j + 1)` (`stage_zero_eq`, `stage_succ_eq`).
* **Direct part.** The selected direct sum is one angular field on the
  preterminal domain, so its axial component is `0` (`direct_axial_zero`).
* **Domain** (`slice_domain`). For every prefix length `J`, height bound
  `a' < 1` and radius bound `X_m`, for all small `τ` every slice point with
  `|η| ≤ a'` and `X ≤ X_m` has `t ≥ 3/4`, lies in the spatial plateau and in the
  estimate set `U`, has `0 < q ≤ 1`, and has the prefix `0 … J` uncut
  (`q < 1/(2 a_J)`).
* **Exact decomposition** (`selected_axial_decomp`). At such a point,

    u_z,sel = u_z,base + (curl primaryPot)_z + (curl meanPot 0)_z
             + Σ_{j < J} ((curl wavePot j)_z + (curl meanPot (j+1))_z)
             + (curl tail_J)_z,

  where `u_base = FinalSlowBase.velocity` (the slow base of `SlowBaseBandBridge`)
  and `tail_J` is `StageTailBridge.tailPotential J`. The schedule is
  `StageTailBridge.sched`; nothing is reselected.
* `slice_axial_decomp` packages the two for all small `τ`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge

namespace GEMLANS.StageDecompositionBridge

/-! ## The stage families -/

/-- The final slow potential (its curl is the slow-base velocity). -/
abbrev finalPot : VelocityField :=
  TailGaugePotential.finalPotential ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget

/-- The primary waves. -/
abbrev primaryPot : VelocityField :=
  InitialPhysicalData.potential ActualCandidateConstruction.selectedBudget
    ActualCandidateConstruction.selectedThreshold

/-- The mean stream stage `n`. -/
abbrev meanPot (n : ℕ) : VelocityField :=
  ActualCandidateConstruction.streamMeanStages ActualCandidateConstruction.selectedBudget
    ActualCandidateConstruction.selectedThreshold n

/-- The particular and signed waves of cycle `j`. -/
abbrev wavePot (j : ℕ) : VelocityField :=
  ActualCandidateAssembly.particularPotential ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold j +
    ActualCandidateAssembly.signedPotential ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry j

theorem stage_zero_eq :
    ActualCandidateAssembly.selectedPotentialStages 0 = finalPot + (primaryPot + meanPot 0) :=
  rfl

theorem stage_succ_eq (j : ℕ) :
    ActualCandidateAssembly.selectedPotentialStages (j + 1) = wavePot j + meanPot (j + 1) :=
  rfl

/-! ## Linear algebra of the curl and of the axial component -/

theorem curl_add {F G : VelocityField} {z : SpaceTime}
    (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) :
    SpatialCurl.spatialCurl (fun y => F y + G y) z =
      SpatialCurl.spatialCurl F z + SpatialCurl.spatialCurl G z := by
  rw [BaseResidual.spatialCurl_eq_full (hF.fun_add hG), BaseResidual.spatialCurl_eq_full hF,
    BaseResidual.spatialCurl_eq_full hG, fderiv_fun_add hF hG, map_add]

theorem curl_sum_range (F : ℕ → VelocityField) {z : SpaceTime}
    (hF : ∀ j, DifferentiableAt ℝ (F j) z) (n : ℕ) :
    DifferentiableAt ℝ (fun y => ∑ j ∈ Finset.range n, F j y) z ∧
      SpatialCurl.spatialCurl (fun y => ∑ j ∈ Finset.range n, F j y) z =
        ∑ j ∈ Finset.range n, SpatialCurl.spatialCurl (F j) z := by
  induction n with
  | zero =>
    simp only [Finset.sum_range_zero]
    exact ⟨differentiableAt_const _,
      PhysicalCurlCovariance.spatialCurl_zero_of_zero_near Filter.EventuallyEq.rfl⟩
  | succ n ih =>
    obtain ⟨hd, hc⟩ := ih
    simp only [Finset.sum_range_succ]
    refine ⟨hd.fun_add (hF n), ?_⟩
    rw [curl_add hd (hF n), hc]

theorem add_two (u v : Space) : (u + v) 2 = u 2 + v 2 := by
  have h := map_add (AxisymmetricFields.projection 2) u v
  simpa only [AxisymmetricFields.projection_apply] using h

theorem sum_two {ι : Type*} (s : Finset ι) (v : ι → Space) :
    (∑ j ∈ s, v j) 2 = ∑ j ∈ s, v j 2 := by
  have h := map_sum (AxisymmetricFields.projection 2) v s
  simpa only [AxisymmetricFields.projection_apply] using h

/-! ## The direct part has no axial component -/

theorem direct_axial_zero {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    LocalAngularGrowth.selectedDirect sched w 2 = 0 := by
  rw [LocalAngularScalar.selectedDirect_eq_angularField (a := sched) sched_tendsto hw]
  simp [DirectAngularDiagonal.angularField, coordinateVector, PiLp.add_apply, PiLp.smul_apply]

/-! ## Differentiability of the families on the estimate set -/

theorem diffAt_of_smooth {F : VelocityField} {S : Set SpaceTime} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) {w : SpaceTime} (hw : w ∈ S) : DifferentiableAt ℝ F w :=
  (hF.contDiffAt (hS.mem_nhds hw)).differentiableAt (by simp)

theorem finalPot_diff {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    DifferentiableAt ℝ finalPot w :=
  diffAt_of_smooth BaseResidual.past_isOpen
    (TailGaugePotential.finalPotential_smooth ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget)
    (Set.mem_prod.mpr ⟨hw, mem_univ _⟩)

theorem primaryPot_diff {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    DifferentiableAt ℝ primaryPot w :=
  diffAt_of_smooth PhysicalWaveSum.preterminal_open
    (InitialPhysicalData.potential_smooth _ _) hw

theorem meanPot_diff (n : ℕ) {w : SpaceTime} (hU : w ∈ U) : DifferentiableAt ℝ (meanPot n) w :=
  diffAt_of_smooth (ActualCandidateConstruction.physicalDomain_open _ _)
    (ActualCandidateConstruction.streamMeanStages_smooth
      (ActualCandidateAssembly.meanCycleInput ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold
        ActualCandidateConstruction.selectedThreshold_geometry) n) hU

theorem wavePot_diff (j : ℕ) {w : SpaceTime} (hU : w ∈ U) : DifferentiableAt ℝ (wavePot j) w := by
  have hp := diffAt_of_smooth (ActualCandidateConstruction.physicalDomain_open _ _)
    (ActualCandidateAssembly.particular_smooth ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry j).1 hU
  have hs := diffAt_of_smooth PhysicalWaveSum.preterminal_open
    (ActualCandidateAssembly.signedPotential_smooth ActualCandidateConstruction.selectedBudget
      ActualCandidateConstruction.selectedThreshold
      ActualCandidateConstruction.selectedThreshold_geometry j) hU.1
  exact hp.add hs

theorem stage_diff (j : ℕ) {w : SpaceTime} (hU : w ∈ U) :
    DifferentiableAt ℝ (ActualCandidateAssembly.selectedPotentialStages j) w := by
  cases j with
  | zero => exact (finalPot_diff hU.1).add ((primaryPot_diff hU.1).add (meanPot_diff 0 hU))
  | succ j => exact (wavePot_diff j hU).add (meanPot_diff (j + 1) hU)

/-- The tail after `J` is differentiable where the prefix `0 … J` is uncut. -/
theorem tail_diff (J : ℕ) {w : SpaceTime} (hU : w ∈ U) (hq : qF w < 1 / (2 * schedR J)) :
    DifferentiableAt ℝ (tailPotential J) w := by
  have hw : w ∈ PhysicalWaveSum.preterminal := hU.1
  have hev := partialSum_eventually_uncut ActualCandidateAssembly.selectedPotentialStages
    (N := J) hw hq
  have hsum := curl_sum_range ActualCandidateAssembly.selectedPotentialStages
    (fun j => stage_diff j hU) (J + 1)
  have dPartial : DifferentiableAt ℝ
      (fun y => SolenoidalDiagonal.partialPotential schedR qF
        ActualCandidateAssembly.selectedPotentialStages (J + 1) y) w :=
    hsum.1.congr_of_eventuallyEq hev
  have dSum : DifferentiableAt ℝ
      (fun y => SolenoidalDiagonal.potentialSum schedR qF
        ActualCandidateAssembly.selectedPotentialStages y) w :=
    diffAt_of_smooth PhysicalWaveSum.preterminal_open
      sched_schedule.2.2.2.2.2.2.1.potential hw
  exact dSum.fun_sub dPartial

/-! ## The exact decomposition of the potential curl -/

/-- Where the prefix `0 … J` is uncut, the curl of the selected potential is the
sum of the family curls plus the curl of the tail after `J`. -/
theorem potential_curl_decomp (J : ℕ) {w : SpaceTime} (hU : w ∈ U)
    (hq : qF w < 1 / (2 * schedR J)) :
    SpatialCurl.spatialCurl (LocalAngularGrowth.selectedPotential sched) w =
      SpatialCurl.spatialCurl finalPot w + SpatialCurl.spatialCurl primaryPot w +
        SpatialCurl.spatialCurl (meanPot 0) w +
        ∑ j ∈ Finset.range J,
          (SpatialCurl.spatialCurl (wavePot j) w + SpatialCurl.spatialCurl (meanPot (j + 1)) w) +
        SpatialCurl.spatialCurl (tailPotential J) w := by
  have hw : w ∈ PhysicalWaveSum.preterminal := hU.1
  -- the uncut prefix
  have hev := partialSum_eventually_uncut ActualCandidateAssembly.selectedPotentialStages
    (N := J) hw hq
  have hsum := curl_sum_range ActualCandidateAssembly.selectedPotentialStages
    (fun j => stage_diff j hU) (J + 1)
  have dPartial : DifferentiableAt ℝ
      (fun y => SolenoidalDiagonal.partialPotential schedR qF
        ActualCandidateAssembly.selectedPotentialStages (J + 1) y) w :=
    hsum.1.congr_of_eventuallyEq hev
  have dSum : DifferentiableAt ℝ
      (fun y => SolenoidalDiagonal.potentialSum schedR qF
        ActualCandidateAssembly.selectedPotentialStages y) w :=
    diffAt_of_smooth PhysicalWaveSum.preterminal_open
      sched_schedule.2.2.2.2.2.2.1.potential hw
  have dTail : DifferentiableAt ℝ (tailPotential J) w := dSum.fun_sub dPartial
  -- potential = partial + tail
  have hsplit : LocalAngularGrowth.selectedPotential sched = fun y =>
      SolenoidalDiagonal.partialPotential schedR qF
        ActualCandidateAssembly.selectedPotentialStages (J + 1) y + tailPotential J y := by
    funext y
    change SolenoidalDiagonal.potentialSum schedR qF
      ActualCandidateAssembly.selectedPotentialStages y = _
    unfold tailPotential
    abel
  -- curl of the partial sum through the uncut stages
  have hpartial : SpatialCurl.spatialCurl
      (fun y => SolenoidalDiagonal.partialPotential schedR qF
        ActualCandidateAssembly.selectedPotentialStages (J + 1) y) w =
      ∑ j ∈ Finset.range (J + 1),
        SpatialCurl.spatialCurl (ActualCandidateAssembly.selectedPotentialStages j) w :=
    (PhysicalCurlCovariance.spatialCurl_congr hev).trans hsum.2
  -- stage curls by family
  have hzero : SpatialCurl.spatialCurl (ActualCandidateAssembly.selectedPotentialStages 0) w =
      SpatialCurl.spatialCurl finalPot w +
        (SpatialCurl.spatialCurl primaryPot w + SpatialCurl.spatialCurl (meanPot 0) w) := by
    have h1 : SpatialCurl.spatialCurl (ActualCandidateAssembly.selectedPotentialStages 0) w =
        SpatialCurl.spatialCurl finalPot w +
          SpatialCurl.spatialCurl (fun y => primaryPot y + meanPot 0 y) w :=
      curl_add (finalPot_diff hw) ((primaryPot_diff hw).add (meanPot_diff 0 hU))
    rw [h1, curl_add (primaryPot_diff hw) (meanPot_diff 0 hU)]
  have hsucc : ∀ j, SpatialCurl.spatialCurl (ActualCandidateAssembly.selectedPotentialStages (j + 1)) w =
      SpatialCurl.spatialCurl (wavePot j) w + SpatialCurl.spatialCurl (meanPot (j + 1)) w :=
    fun j => curl_add (wavePot_diff j hU) (meanPot_diff (j + 1) hU)
  rw [hsplit, curl_add dPartial dTail, hpartial, Finset.sum_range_succ', hzero]
  simp only [hsucc]
  abel

/-! ## The domain on the slice -/

theorem schedR_pos (J : ℕ) : 0 < schedR J := by
  unfold schedR
  exact_mod_cast sched_pos J

/-- For all small `τ`, every slice point with `|η| ≤ a'` and `X ≤ X_m` satisfies
the localization, estimate-set and uncut-prefix conditions. -/
theorem slice_domain (J : ℕ) {a' Xm : ℝ} (ha'0 : 0 ≤ a') (ha' : a' < 1) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x : Space, |(sliceChart τ x).2| ≤ a' → (sliceChart τ x).1 ≤ Xm →
      3 / 4 ≤ 1 - τ ∧ x ∈ SpatialLocalization.plateau ∧ ((1 - τ, x) : SpaceTime) ∈ U ∧
        0 < qF (1 - τ, x) ∧ qF (1 - τ, x) ≤ 1 ∧ qF (1 - τ, x) < 1 / (2 * schedR J) := by
  have hc : 0 < 1 - a' ^ 2 := by nlinarith
  have hD := D_pos
  have hT : Tendsto (fun τ : ℝ => τ / (1 - a' ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_id.div_const (1 - a' ^ 2)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have hTD : Tendsto (fun τ : ℝ => (τ / (1 - a' ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => (τ / (1 - a' ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h)
        (𝓝[>] (0 : ℝ)) (𝓝 ((0 : ℝ) ^ CoordinateAlgebra.D ActualPrimary.h)) :=
      (Real.continuousAt_rpow_const (0 : ℝ) (CoordinateAlgebra.D ActualPrimary.h)
        (Or.inr hD.le)).tendsto.comp hT
    rwa [Real.zero_rpow hD.ne'] at h1
  have hTX : Tendsto (fun τ : ℝ => τ / (1 - a' ^ 2) * |Xm|) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h1 : Tendsto (fun τ : ℝ => τ / (1 - a' ^ 2) * |Xm|) (𝓝[>] (0 : ℝ)) (𝓝 (0 * |Xm|)) :=
      hT.mul_const |Xm|
    rwa [zero_mul] at h1
  have e0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  have e1 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < 1 / 4 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num))
  have e2 := (tendsto_order.1 hT).2 _ (lt_min ActualCandidateConstruction.selectedQbig_pos one_pos)
  have e3 := (tendsto_order.1 hT).2 _ (div_pos one_pos (mul_pos two_pos (schedR_pos J)))
  have e4 := (tendsto_order.1 hTX).2 (1 / 64) (by norm_num)
  have e5 := (tendsto_order.1 hTD).2 (1 / 8) (by norm_num)
  filter_upwards [e0, e1, e2, e3, e4, e5] with τ hτ hτ4 h2 h3 h4 h5
  intro x hη hX
  have hq := sliceQ_le hτ ha' hη
  have hq0 := slice_q_pos hτ x
  obtain ⟨hU, hq0', hq1⟩ := slice_mem_sublevel hτ ha' hη h2
  have hT0 : 0 ≤ τ / (1 - a' ^ 2) := div_nonneg hτ.le hc.le
  refine ⟨by linarith, ?_, hU, hq0', hq1, hq.trans_lt h3⟩
  -- the plateau
  have hE := slice_radialEnergy hτ x
  have hE0 : 0 ≤ AxisymmetricFields.radialEnergy x := by
    unfold AxisymmetricFields.radialEnergy
    positivity
  have hX0 : 0 ≤ (sliceChart τ x).1 := by
    by_contra hneg
    have := mul_neg_of_pos_of_neg hq0 (not_le.mp hneg)
    linarith
  have hqX : sliceQ τ x * (sliceChart τ x).1 ≤ τ / (1 - a' ^ 2) * |Xm| :=
    mul_le_mul hq (hX.trans (le_abs_self Xm)) hX0 hT0
  have hsq : SpatialLocalization.radialSquare x = 2 * AxisymmetricFields.radialEnergy x := by
    unfold SpatialLocalization.radialSquare AxisymmetricFields.radialEnergy
    ring
  have hpow0 : 0 < sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h := Real.rpow_pos_of_pos hq0 _
  have hz : |x 2| < 1 / 8 := by
    rw [slice_axial hτ x, abs_mul, abs_of_pos hpow0]
    calc |(sliceChart τ x).2| * sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h
        ≤ 1 * sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h :=
          mul_le_mul_of_nonneg_right (by linarith) hpow0.le
      _ = sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h := one_mul _
      _ ≤ (τ / (1 - a' ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h :=
          Real.rpow_le_rpow hq0.le hq hD.le
      _ < 1 / 8 := h5
  show SpatialLocalization.radialSquare x < 1 / 32 ∧ |x 2| < 1 / 8
  refine ⟨?_, hz⟩
  rw [hsq, hE]
  linarith

/-! ## The exact axial decomposition of the selected velocity -/

/-- **Exact decomposition.** At a point with `t ≥ 3/4`, in the plateau and the
estimate set, with the prefix `0 … J` uncut, the selected axial velocity is the
slow-base velocity plus the family curls plus the tail curl. -/
theorem selected_axial_decomp (J : ℕ) {w : SpaceTime} (ht : 3 / 4 ≤ w.1)
    (hx : w.2 ∈ SpatialLocalization.plateau) (hU : w ∈ U) (hq : qF w < 1 / (2 * schedR J)) :
    LocalAngularGrowth.selectedVelocity sched w 2 =
      FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
          ActualPrimary.upper ActualCandidateConstruction.selectedBudget w 2 +
        SpatialCurl.spatialCurl primaryPot w 2 + SpatialCurl.spatialCurl (meanPot 0) w 2 +
        ∑ j ∈ Finset.range J,
          (SpatialCurl.spatialCurl (wavePot j) w 2 + SpatialCurl.spatialCurl (meanPot (j + 1)) w 2) +
        SpatialCurl.spatialCurl (tailPotential J) w 2 := by
  have hvel : LocalAngularGrowth.selectedVelocity sched w =
      SpatialCurl.spatialCurl (LocalAngularGrowth.selectedPotential sched) w +
        LocalAngularGrowth.selectedDirect sched w :=
    LocalAngularGrowth.localized_eq_raw (A := LocalAngularGrowth.selectedPotential sched)
      (D := LocalAngularGrowth.selectedDirect sched) (t := w.1) (x := w.2) ht hx
  have hbase : SpatialCurl.spatialCurl finalPot w =
      FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
        ActualPrimary.upper ActualCandidateConstruction.selectedBudget w :=
    TailGaugePotential.finalPotential_sameCurl ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget hU.1
  have hdec := potential_curl_decomp J hU hq
  rw [hbase] at hdec
  rw [hvel, hdec]
  simp only [add_two, sum_two, direct_axial_zero hU.1, add_zero]

/-- **Exact decomposition on the slice.** For all small `τ`, at every slice
point with `|η| ≤ a'` and `X ≤ X_m`, the selected axial velocity equals the
slow-base velocity plus the family curls plus the tail curl. -/
theorem slice_axial_decomp (J : ℕ) {a' Xm : ℝ} (ha'0 : 0 ≤ a') (ha' : a' < 1) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x : Space, |(sliceChart τ x).2| ≤ a' → (sliceChart τ x).1 ≤ Xm →
      selectedAxial sched τ x =
        FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
            ActualPrimary.upper ActualCandidateConstruction.selectedBudget (1 - τ, x) 2 +
          SpatialCurl.spatialCurl primaryPot (1 - τ, x) 2 +
          SpatialCurl.spatialCurl (meanPot 0) (1 - τ, x) 2 +
          ∑ j ∈ Finset.range J,
            (SpatialCurl.spatialCurl (wavePot j) (1 - τ, x) 2 +
              SpatialCurl.spatialCurl (meanPot (j + 1)) (1 - τ, x) 2) +
          SpatialCurl.spatialCurl (tailPotential J) (1 - τ, x) 2 := by
  filter_upwards [slice_domain J (Xm := Xm) ha'0 ha'] with τ hτ
  intro x hη hX
  obtain ⟨ht, hx, hU, -, -, hq⟩ := hτ x hη hX
  exact selected_axial_decomp J ht hx hU hq

end GEMLANS.StageDecompositionBridge
