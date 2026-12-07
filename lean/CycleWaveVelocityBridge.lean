import GEMLANS.CycleWaveChartBridge
import GEMLANS.StageDischargeBridge

/-!
# GEMLA-NS Cycle Wave Velocity Bridge — Task 1S-g5b-3N, step 3 (cycle waves, bound part)

For every cycle `j`, the particular and signed waves of the selected
construction have small normalized axial curl, so `SliceSmall (wavePot j)`
holds and the cycle-wave hypothesis of `StageDischargeBridge` is discharged.

* **Classes** (upstream, actual cycle): particular block velocities in class
  `1/2 + σ_j` (`ActualCyclePreservation.state_particularData`), signed block
  velocities in class `1/2 + σ_j − κ` (`ActualCyclePreservation.signed_block_bounds`
  with `postParticularResult`); both band-limited (`particularBlock_band`,
  `exactBlock_band`).
* **One label** (`block_osc_bound`): on `ActualInitialization.strip`,
  `|block_l.oscillation_z| ≤ C ε_n^α slowScale_n^p`, from the finite harmonic
  sum (`harmonic_sum_bound`), the envelope bound and the flat edge weight
  (`flat_bound_init`).
* **Labels at a point** (`window_osc_sum_le`): nonzero oscillations lie in their
  label windows (`SupportedOscillations`), so at most 2250 labels contribute.
* **Edges** (`curl_axial_zero_edge_gen`): for any potential with continuous
  axial curl that vanishes off the closed band along the radial path, the
  axial curl is `0` off the open band.
* **Results**: `particular_small`, `signed_small`, `wave_small` (for every
  `δ > 0`, `q^A |(curl)_z| ≤ δ` at every preterminal point with `q ≤ Q_{N₁}`),
  `cycle_wave_slice_small : ∀ j, SliceSmall (wavePot j)`, and
  `selected_single_feature_of_mean`, the single-feature theorem with only the
  mean-stream hypothesis left.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.PrimaryChartBridge GEMLANS.CycleWaveChartBridge GEMLANS.StageDischargeBridge
  GEMLANS.StageDecompositionBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge

namespace GEMLANS.CycleWaveVelocityBridge

/-! ## The selected data -/

abbrev Bs : ℕ := ActualCandidateConstruction.selectedBudget
abbrev Ns : ℕ := ActualCandidateConstruction.selectedThreshold

theorem hNs : ActualCarrierGeometry.geometricThreshold ≤ Ns :=
  ActualCandidateConstruction.selectedThreshold_geometry

/-! ## The band coordinate -/

theorem physicalX_eq_chart {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    InitialPhysicalData.physicalX w = (SlowBorelBase.cartesianChart ActualPrimary.h w).2.1 := by
  have hq := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  rw [← ActualCurrentWaveSupport.profileRadius_sq ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw]
  unfold InitialPhysicalData.physicalX ActualCurrentWaveSupport.profileRadius
  rw [div_pow, Real.sq_sqrt hq.le]
  change PolarCharts.radius (PhysicalGraphBounds.radialProjection w) ^ 2 /
      (2 * PhysicalWaveSum.physicalQ ActualPrimary.h w) =
    PolarCharts.radius (PhysicalGraphBounds.radialProjection w) ^ 2 /
      PhysicalWaveSum.physicalQ ActualPrimary.h w / 2
  ring

theorem mem_active_of_X {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w ∈ Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
      (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    w ∈ ActualPolarCoverage.active := by
  show (SlowBorelBase.cartesianChart ActualPrimary.h w).2.1 ∈
    Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
      (NominalConeAssembly.activeRight ActualPrimary.nominal)
  rw [← physicalX_eq_chart hw]
  exact hX

theorem not_active_of_X {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w ∉ Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
      (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    w ∉ ActualPolarCoverage.active := by
  intro ha
  apply hX
  rw [physicalX_eq_chart hw]
  exact ha

theorem offAxis_of_X {w : SpaceTime}
    (hX : NominalConeAssembly.activeLeft ActualPrimary.nominal < InitialPhysicalData.physicalX w) :
    0 < ‖cplx w.2‖ := by
  rcases (norm_nonneg (cplx w.2)).lt_or_eq with h | h
  · exact h
  · exfalso
    obtain ⟨hx, hy⟩ := axis_of_cplx_eq_zero (norm_eq_zero.mp h.symm)
    have h0 : InitialPhysicalData.physicalX w = 0 := by
      unfold InitialPhysicalData.physicalX
      simp [PhysicalWaveSum.physicalPosition, PolarCharts.radius,
        PhysicalGraphBounds.radialProjection_apply, hx, hy]
    have hA := NominalConeAssembly.activeLeft_pos ActualPrimary.nominal
    linarith

/-- The slow point of the band-`n` graph lies in the strip on the open band. -/
theorem graph_mem_strip {n : ℕ} {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hqQ : qP w ≤ ChartScales.Q n) (hQq : ChartScales.Q n < 2 * qP w)
    (hX : InitialPhysicalData.physicalX w ∈ Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
      (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w ∈
      ActualInitialization.strip.domain :=
  InitialPhysicalData.graph_mem_strip_of_activeX n _ hw
    (ActualPolarCoverage.graph_slow_mem_standard ActualPrimary.outgoing.data.h_pos
      ActualPrimary.outgoing.data.h_lt_half n _ hw hqQ hQq) hX

/-! ## Edges of the band -/

theorem curl_axial_continuousAt_of_smooth {F : VelocityField} {S : Set SpaceTime} (hS : IsOpen S)
    (hF : ContDiffOn ℝ ∞ F S) {w : SpaceTime} (hw : w ∈ S) :
    ContinuousAt (fun z => SpatialCurl.spatialCurl F z 2) w := by
  have hev : (fun z => curlZ (fderiv ℝ F z)) =ᶠ[𝓝 w] fun z => SpatialCurl.spatialCurl F z 2 := by
    filter_upwards [hS.mem_nhds hw] with z hz
    exact (curl_axial_eq ((hF.contDiffAt (hS.mem_nhds hz)).differentiableAt (by simp))).symm
  have hd : ContinuousAt (fderiv ℝ F) w :=
    (hF.continuousOn_fderiv_of_isOpen hS (by simp)).continuousAt (hS.mem_nhds hw)
  exact (curlZ.continuous.continuousAt.comp hd).congr hev

theorem curl_axial_zero_of_path_gen {F : VelocityField} {w : SpaceTime}
    (hcont : ContinuousAt (fun z => SpatialCurl.spatialCurl F z 2) w)
    (G : Filter ℝ) [G.NeBot] (hG : G ≤ 𝓝 1)
    (hev : ∀ᶠ s in G, SpatialCurl.spatialCurl F (PrimaryVelocityBridge.radialPath w s) 2 = 0) :
    SpatialCurl.spatialCurl F w 2 = 0 := by
  have hγ : Tendsto (PrimaryVelocityBridge.radialPath w) G (𝓝 w) := by
    have h := ((PrimaryVelocityBridge.radialPath_continuous w).tendsto 1).mono_left hG
    rwa [PrimaryVelocityBridge.radialPath_one] at h
  have h1 := hcont.tendsto.comp hγ
  have h2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[G]
      ((fun z => SpatialCurl.spatialCurl F z 2) ∘ PrimaryVelocityBridge.radialPath w) := by
    filter_upwards [hev] with s hs
    exact hs.symm
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2)

/-- Off the open band, a potential whose axial curl is continuous at `w` and
vanishes along the radial path wherever the path is off the closed band has
axial curl `0` at `w`. -/
theorem curl_axial_zero_edge_gen {F : VelocityField} {w : SpaceTime}
    (hcont : ContinuousAt (fun z => SpatialCurl.spatialCurl F z 2) w)
    (hzero : ∀ s : ℝ, 0 < s →
      InitialPhysicalData.physicalX (PrimaryVelocityBridge.radialPath w s) ∉
        Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
          (NominalConeAssembly.activeRight ActualPrimary.nominal) →
      SpatialCurl.spatialCurl F (PrimaryVelocityBridge.radialPath w s) 2 = 0)
    (hX : InitialPhysicalData.physicalX w ∉
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    SpatialCurl.spatialCurl F w 2 = 0 := by
  have hA := NominalConeAssembly.activeLeft_pos ActualPrimary.nominal
  have hB := LeadingStressWeights.activeRight_pos ActualPrimary.nominal
  by_cases hout : InitialPhysicalData.physicalX w <
      NominalConeAssembly.activeLeft ActualPrimary.nominal ∨
      NominalConeAssembly.activeRight ActualPrimary.nominal < InitialPhysicalData.physicalX w
  · have h1 := hzero 1 one_pos (by
      rw [PrimaryVelocityBridge.radialPath_one]
      intro hm
      rcases hout with h | h
      · exact absurd hm.1 (not_le.mpr h)
      · exact absurd hm.2 (not_le.mpr h))
    rwa [PrimaryVelocityBridge.radialPath_one] at h1
  · obtain ⟨hl, hr⟩ := not_or.mp hout
    rw [not_lt] at hl hr
    by_cases hL : InitialPhysicalData.physicalX w = NominalConeAssembly.activeLeft ActualPrimary.nominal
    · apply curl_axial_zero_of_path_gen hcont (𝓝[<] (1 : ℝ)) nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
        with s hs1 hs0
      have h1 : s < 1 := hs1
      have h0 : 0 < s := hs0
      apply hzero s h0
      rw [PrimaryVelocityBridge.radialPath_X w h0, hL]
      intro hm
      have hs2 : s ^ 2 < 1 := by nlinarith
      nlinarith [hm.1, mul_pos (sub_pos.mpr hs2) hA]
    by_cases hR : InitialPhysicalData.physicalX w = NominalConeAssembly.activeRight ActualPrimary.nominal
    · apply curl_axial_zero_of_path_gen hcont (𝓝[>] (1 : ℝ)) nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin] with s hs1
      have h1 : 1 < s := hs1
      have h0 : 0 < s := by linarith
      apply hzero s h0
      rw [PrimaryVelocityBridge.radialPath_X w h0, hR]
      intro hm
      have hs2 : 1 < s ^ 2 := by nlinarith
      nlinarith [hm.2, mul_pos (sub_pos.mpr hs2) hB]
    exact (hX ⟨lt_of_le_of_ne hl (Ne.symm hL), lt_of_le_of_ne hr hR⟩).elim

/-! ## Finite harmonic sums of a uniform class -/

theorem harmonic_sum_bound {ι D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {s : WeightedClasses.StripData D} {P : ι → ℕ → D → ℝ} {α : ℝ}
    (f : ℤ → ι → ℕ → D → ℂ) (hf : ∀ k, LabelSumBounds.UniformWaveClass s P α (f k))
    (F : Finset ℤ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ l n y, y ∈ s.domain →
      ∑ k ∈ F, ‖f k l n y‖ ≤
        C * s.epsilon n ^ α * s.growth n y ^ p * (Real.sqrt (s.zeta y) * P l n y) := by
  choose C hC p hb using fun k => (hf k).bounds 0
  refine ⟨∑ k ∈ F, C k, Finset.sum_nonneg fun k _ => hC k, ∑ k ∈ F, p k, ?_⟩
  intro l n y hy
  have hw : 0 ≤ Real.sqrt (s.zeta y) * P l n y := (hf 0).weight_nonneg l n y hy
  have he : 0 ≤ s.epsilon n ^ α := Real.rpow_nonneg (s.epsilon_pos n).le _
  have hg := s.one_le_growth n y
  calc ∑ k ∈ F, ‖f k l n y‖
      ≤ ∑ k ∈ F, C k * s.epsilon n ^ α * s.growth n y ^ (∑ k ∈ F, p k) *
          (Real.sqrt (s.zeta y) * P l n y) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have h0 := hb k l n y hy 0 le_rfl
        rw [norm_iteratedFDeriv_zero] at h0
        have hpk : p k ≤ ∑ k ∈ F, p k := Finset.single_le_sum (fun i _ => Nat.zero_le (p i)) hk
        have hgp : s.growth n y ^ p k ≤ s.growth n y ^ (∑ k ∈ F, p k) := pow_le_pow_right₀ hg hpk
        calc ‖f k l n y‖
            ≤ WeightedClasses.majorant s (fun n x => Real.sqrt (s.zeta x) * P l n x) α (C k) (p k) n y :=
              h0
          _ = C k * s.epsilon n ^ α * s.growth n y ^ p k * (Real.sqrt (s.zeta y) * P l n y) := rfl
          _ ≤ _ := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hgp (mul_nonneg (hC k) he)) hw
    _ = (∑ k ∈ F, C k) * s.epsilon n ^ α * s.growth n y ^ (∑ k ∈ F, p k) *
          (Real.sqrt (s.zeta y) * P l n y) := by
        simp only [Finset.sum_mul]

theorem flat_bound_init (p : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ ActualInitialization.strip.domain,
    Real.sqrt (ActualInitialization.strip.zeta y) *
      (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p ≤ K := by
  have hcL : 0 < FinalSlowBase.edgeExponent ActualPrimary.nominal / 4 :=
    div_pos (FinalSlowBase.edgeExponent_pos ActualPrimary.nominal) (by norm_num)
  obtain ⟨K, hK, hb⟩ := GaussianTailFlat.sqrt_zeta_inverse_power_bounded hcL one_pos
    (WeightedRadialPrimitive.logLength (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
      (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)) p
  refine ⟨K, hK, fun y hy => ?_⟩
  have hy' : y ∈ ActualPrimaryBounds.strip.domain := hy
  simp only [ActualPrimaryBounds.strip, BaseContextAssembly.nativeStrip,
    BaseContextAssembly.movingStrip, LocalSignedRequest.movingStrip_domain] at hy'
  exact hb _ (WeightedRadialPrimitive.logPosition_mem
    (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal) hy'.2)

/-- **One label.** A band-limited family of harmonic blocks whose axial
coefficients are in a uniform wave class has axial oscillation at most
`C ε_n^α slowScale_n^p` on the strip. -/
theorem block_osc_bound {ι : Type} (blk : ι → CorrectionState.HarmonicBlock ActualInitialization.Point)
    {P : ι → ℕ → ActualInitialization.Point → ℝ} (hP0 : ∀ l n y, 0 ≤ P l n y)
    (hP1 : ∀ l n y, P l n y ≤ 1) {α : ℝ} {N : ℕ}
    (hband : ∀ l n, HarmonicFields.BandLimited ((blk l).velocity n 2) N)
    (hclass : ∀ k : ℤ, LabelSumBounds.UniformWaveClass ActualInitialization.strip P α
      (fun l n z => (blk l).velocity n 2 k z)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ l n y, y ∈ ActualInitialization.strip.domain → ∀ θ : ℝ,
      |(blk l).oscillation n (y, θ) 2| ≤
        C * ChartScales.epsilon ActualPrimary.h n ^ α * BaseContextAssembly.slowScale n ^ p := by
  obtain ⟨C, hC, p, hb⟩ := harmonic_sum_bound (fun k l n z => (blk l).velocity n 2 k z) hclass
    (ActualCycleResidualBounds.modes N)
  obtain ⟨K, hK, hflat⟩ := flat_bound_init p
  refine ⟨C * K, mul_nonneg hC hK, p, fun l n y hy θ => ?_⟩
  have heps : ActualInitialization.strip.epsilon n = ChartScales.epsilon ActualPrimary.h n := rfl
  have hslow : ActualInitialization.strip.slow n = BaseContextAssembly.slowScale n := rfl
  have hE0 : 0 ≤ ChartScales.epsilon ActualPrimary.h n ^ α :=
    Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _
  have hS0 : 0 ≤ BaseContextAssembly.slowScale n ^ p :=
    pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _
  have hsub : ((blk l).velocity n 2).support ⊆ ActualCycleResidualBounds.modes N :=
    fun k hk => ActualCycleResidualBounds.mem_modes (hband l n k hk)
  have h1 := abs_oscillation_le (blk l) n (y, θ) 2
  have h2 : ∑ k ∈ ((blk l).velocity n 2).support, ‖(blk l).velocity n 2 k y‖ ≤
      ∑ k ∈ ActualCycleResidualBounds.modes N, ‖(blk l).velocity n 2 k y‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
  have h3 := hb l n y hy
  rw [heps] at h3
  unfold WeightedClasses.StripData.growth at h3
  rw [hslow, mul_pow] at h3
  have hf := hflat y hy
  have he1 := hP1 l n y
  have he0 := hP0 l n y
  have hA0 : 0 ≤ C * ChartScales.epsilon ActualPrimary.h n ^ α *
      BaseContextAssembly.slowScale n ^ p := mul_nonneg (mul_nonneg hC hE0) hS0
  calc |(blk l).oscillation n (y, θ) 2|
      ≤ ∑ k ∈ ActualCycleResidualBounds.modes N, ‖(blk l).velocity n 2 k y‖ := h1.trans h2
    _ ≤ C * ChartScales.epsilon ActualPrimary.h n ^ α *
          (BaseContextAssembly.slowScale n ^ p *
            (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p) *
          (Real.sqrt (ActualInitialization.strip.zeta y) * P l n y) := h3
    _ = (C * ChartScales.epsilon ActualPrimary.h n ^ α * BaseContextAssembly.slowScale n ^ p) *
          ((Real.sqrt (ActualInitialization.strip.zeta y) *
              (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p) * P l n y) := by ring
    _ ≤ (C * ChartScales.epsilon ActualPrimary.h n ^ α * BaseContextAssembly.slowScale n ^ p) *
          (K * 1) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hf he1 he0 hK) hA0
    _ = C * K * ChartScales.epsilon ActualPrimary.h n ^ α *
          BaseContextAssembly.slowScale n ^ p := by ring

/-! ## Labels at a point -/

/-- **Labels at a point.** If the nonzero oscillations lie in their label
windows, a label sum at a point is at most `2250` times a per-label bound. -/
theorem window_osc_sum_le {ι : Type} (label : ℕ → ι → SlotColoring.Label)
    (hinj : ∀ n, Function.Injective (label n)) (hlevel : ∀ n l, 1 ≤ (label n l).1)
    {V : Set ActualInitialization.Point}
    {u : ι → CorrectionState.Oscillation ActualInitialization.Point}
    (hs : LabelSumBounds.SupportedOscillations ActualPrimary.slots label
      ActualPrimaryCovariance.physicalWindow ActualPrimaryCovariance.absoluteAuxiliary V u)
    (F : Finset ι) (n : ℕ) {x : ActualInitialization.Point} (hx : x ∈ V) (θ : ℝ) (i : Fin 3)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ l ∈ F, |u l n (x, θ) i| ≤ M) :
    |∑ l ∈ F, u l n (x, θ) i| ≤ 2250 * M := by
  classical
  have hcard : (F.filter (fun l => u l n (x, θ) i ≠ 0)).card ≤ 2250 :=
    LabelSumBounds.window_card_le _ (label n) (hinj n).injOn
      (fun l hl => ⟨hlevel n l, (hs l n x hx θ i (Finset.mem_filter.mp hl).2).1⟩)
  have hsum : ∑ l ∈ F, u l n (x, θ) i =
      ∑ l ∈ F.filter (fun l => u l n (x, θ) i ≠ 0), u l n (x, θ) i :=
    (Finset.sum_filter_of_ne (fun _ _ h => h)).symm
  rw [hsum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ M (fun l hl => hb l (Finset.mem_filter.mp hl).1)).trans ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hM

/-! ## The scale sequence -/

/-- `(1/2)^(h α)`, the per-band factor of `ε_n^α`. -/
def rateOf (α : ℝ) : ℝ := (1 / 2 : ℝ) ^ (ActualPrimary.h * α)

theorem rateOf_pos (α : ℝ) : 0 < rateOf α := Real.rpow_pos_of_pos (by norm_num) _

theorem rateOf_lt_one {α : ℝ} (hα : 0 < α) : rateOf α < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (mul_pos ActualPrimary.outgoing.data.h_pos hα)

theorem eps_pow (α : ℝ) (n : ℕ) : ChartScales.epsilon ActualPrimary.h n ^ α = rateOf α ^ n := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  unfold rateOf
  rw [ChartScales.epsilon, PhysicalMeanJetBounds.Q_eq_half_pow,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (ActualPrimary.h * α)) n,
    ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul h2, ← Real.rpow_mul h2,
    ← Real.rpow_mul h2]
  congr 1
  ring

theorem seq_small_gen {α : ℝ} (hα : 0 < α) (C₀ : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, C₀ * ChartScales.epsilon ActualPrimary.h n ^ α *
      BaseContextAssembly.slowScale n ^ p ≤ δ := by
  have habs : |rateOf α| < 1 := by
    rw [abs_of_pos (rateOf_pos α)]
    exact rateOf_lt_one hα
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * p) habs).const_mul C₀
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 δ hδ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hslow : BaseContextAssembly.slowScale n ^ p = (n : ℝ) ^ (2 * p) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn1)
    rw [BaseContextAssembly.slowScale, ChartScales.S, max_eq_right h1, ← pow_mul]
  rw [eps_pow, hslow]
  calc C₀ * rateOf α ^ n * (n : ℝ) ^ (2 * p) = C₀ * ((n : ℝ) ^ (2 * p) * rateOf α ^ n) := by ring
    _ ≤ δ := le_of_lt (hN n hnN)

/-- A band floor above `N₀` and `firstBand` whose scale is below `qbig/2`. -/
theorem exists_floor (N₀ : ℕ) : ∃ N : ℕ, N₀ ≤ N ∧ ActualCandidateConstruction.firstBand Bs Ns ≤ N ∧
    2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig Bs Ns := by
  have hq := ActualCandidateConstruction.qbig_pos Bs Ns
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hq) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨max (max N₀ (ActualCandidateConstruction.firstBand Bs Ns)) m,
    le_max_of_le_left (le_max_left _ _), le_max_of_le_left (le_max_right _ _), ?_⟩
  have hQ : ChartScales.Q (max (max N₀ (ActualCandidateConstruction.firstBand Bs Ns)) m) ≤
      ChartScales.Q m := ActualPrimaryCovariance.Q_antitone (le_max_right _ _)
  rw [PhysicalMeanJetBounds.Q_eq_half_pow m] at hQ
  linarith

/-! ## Signed window support -/

theorem signed_supported (j : ℕ) :
    LabelSumBounds.SupportedOscillations ActualPrimary.slots ActualCycleAssembly.label
      ActualPrimaryCovariance.physicalWindow ActualPrimaryCovariance.absoluteAuxiliary
      ActualInitialization.geometry.strip.domain (fun l => (sBlock Bs Ns j l).oscillation) :=
  ActualCycleAssembly.supported_of_inputSupport hNs (sBlock Bs Ns j)
    (fun l => ((ActualCandidateConstruction.parameters Bs Ns).signedGaussianBlock
      (ActualCandidateConstruction.cycle Bs Ns j).coefficients (ActualPrimary.commonContext Bs)
      (ActualCandidateConstruction.cycle Bs Ns j).state l).velocity)
    (fun _ => 0)
    (fun l => ActualCycleAssembly.inputSupport_mono
      ((ActualCyclePreservation.state_waveData Bs Ns hNs j).signedSupport l)
      (ActualCoreSupport.refinedCarrier_subset_broad l))
    (fun l => ((ActualCandidateConstruction.parameters Bs Ns).signed l).exactBlock_zero _ _)

/-! ## The particular waves are small -/

theorem particular_small (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, 2 * ChartScales.Q N₁ ≤ ActualCandidateConstruction.qbig Bs Ns ∧
      ∀ w : SpaceTime, w ∈ PhysicalWaveSum.preterminal → qP w ≤ ChartScales.Q N₁ →
        qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential Bs Ns j) w 2| ≤ δ := by
  have hα0 : 0 < 1 / 2 + ActualIterationLedger.sigma j := by
    have := ActualIterationLedger.sigma_admissible j
    linarith
  obtain ⟨C, hC, p, hosc⟩ := block_osc_bound (pBlock Bs Ns j) (P := ActualInitialization.envelope)
    ActualInitialization.envelope_nonneg ActualInitialization.envelope_le_one
    (fun l n => ((ActualCandidateConstruction.parameters Bs Ns).particularBlock_band
      (ActualCandidateConstruction.cycle Bs Ns j).coefficients (ActualPrimary.commonContext Bs)
      (ActualCandidateConstruction.cycle Bs Ns j).state l).1 n 2)
    (fun k => (ActualCyclePreservation.state_particularData Bs Ns hNs j).amplitude 2 k)
  obtain ⟨N₂, hN₂⟩ := seq_small_gen hα0 (2250 * C) p hδ
  obtain ⟨N₁, hN₁a, hN₁b, hN₁c⟩ := exists_floor N₂
  refine ⟨N₁, hN₁c, fun w hw hq => ?_⟩
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  have hQ0 := ChartScales.Q_pos N₁
  have hdom : w ∈ ActualCandidateConstruction.physicalDomain Bs Ns :=
    ⟨hw, show qP w < ActualCandidateConstruction.qbig Bs Ns by linarith⟩
  by_cases hX : InitialPhysicalData.physicalX w ∈
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)
  · have hact := mem_active_of_X hw (Ioo_subset_Icc_self hX)
    have hr := offAxis_of_X hX.1
    obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ :=
      exists_chart (B := Bs) (N0 := Ns) hN₁c hw hact hr hq
    rw [particular_axial_eq hNs j n (hN₁b.trans hn) ha i hc]
    refine (scale_le hq0 hqQ).trans ?_
    have hy := graph_mem_strip hw hqQ hQq hX
    have hp : PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
        (PhysicalCurlCovariance.polarCoordinates a i w) =
        (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w,
          (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i w)).2) :=
      Prod.ext hslow rfl
    rw [hp]
    generalize (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
      (PhysicalCurlCovariance.polarCoordinates a i w)).2 = θ
    have hM0 : 0 ≤ C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 + ActualIterationLedger.sigma j) *
        BaseContextAssembly.slowScale n ^ p :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _))
        (pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _)
    have hbound := window_osc_sum_le ActualParticularMeanGain.label
      (fun n => ActualCycleAssembly.label_injective n) (fun n l => ActualCycleAssembly.label_level n l)
      (ActualCyclePreservation.state_particularInputs Bs Ns hNs j).particular_support
      (cLabels Bs Ns j n) n hy θ 2 hM0 (fun l _ => hosc l n _ hy θ)
    calc _ ≤ 2250 * (C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 + ActualIterationLedger.sigma j) *
          BaseContextAssembly.slowScale n ^ p) := hbound
      _ = 2250 * C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 + ActualIterationLedger.sigma j) *
          BaseContextAssembly.slowScale n ^ p := by ring
      _ ≤ δ := hN₂ n (hN₁a.trans hn)
  · have hcont := curl_axial_continuousAt_of_smooth
      (ActualCandidateConstruction.physicalDomain_open Bs Ns)
      (ActualCandidateAssembly.particular_smooth Bs Ns hNs j).1 hdom
    have hzero : ∀ s : ℝ, 0 < s →
        InitialPhysicalData.physicalX (PrimaryVelocityBridge.radialPath w s) ∉
          Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
            (NominalConeAssembly.activeRight ActualPrimary.nominal) →
        SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential Bs Ns j)
          (PrimaryVelocityBridge.radialPath w s) 2 = 0 := by
      intro s _ hXs
      have hpre : PrimaryVelocityBridge.radialPath w s ∈ PhysicalWaveSum.preterminal := hw
      have hdom' : PrimaryVelocityBridge.radialPath w s ∈
          ActualCandidateConstruction.physicalDomain Bs Ns := by
        refine ⟨hpre, ?_⟩
        show PhysicalWaveSum.physicalQ ActualPrimary.h (PrimaryVelocityBridge.radialPath w s) <
          ActualCandidateConstruction.qbig Bs Ns
        rw [PrimaryVelocityBridge.radialPath_q]
        exact hdom.2
      have hz := (ActualCandidateAssembly.particular_zero_germs Bs Ns hNs j hdom'
        (not_active_of_X hpre hXs)).1
      rw [PhysicalCurlCovariance.spatialCurl_zero_of_zero_near hz]
      simp
    rw [curl_axial_zero_edge_gen hcont hzero hX]
    simpa using hδ.le

/-! ## The signed waves are small -/

theorem signed_small (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, 2 * ChartScales.Q N₁ ≤ ActualCandidateConstruction.qbig Bs Ns ∧
      ∀ w : SpaceTime, w ∈ PhysicalWaveSum.preterminal → qP w ≤ ChartScales.Q N₁ →
        qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential Bs Ns hNs j) w 2| ≤ δ := by
  have hα0 : 0 < 1 / 2 + ActualIterationLedger.sigma j - ChartScales.kappa := by
    have := ActualIterationLedger.sigma_admissible j
    have hk : ChartScales.kappa ≤ 1 / 100 := by norm_num [ChartScales.kappa]
    linarith
  obtain ⟨C, hC, p, hosc⟩ := block_osc_bound (sBlock Bs Ns j) (P := ActualInitialization.envelope)
    ActualInitialization.envelope_nonneg ActualInitialization.envelope_le_one
    (fun l n => (((ActualCandidateConstruction.parameters Bs Ns).signed l).exactBlock_band _ _).1 n 2)
    (fun k => (ActualCyclePreservation.signed_block_bounds
      (ActualCandidateAssembly.postParticularResult Bs Ns hNs j)).2.1 2 k)
  obtain ⟨N₂, hN₂⟩ := seq_small_gen hα0 (2250 * C) p hδ
  obtain ⟨N₁, hN₁a, _, hN₁c⟩ := exists_floor N₂
  refine ⟨N₁, hN₁c, fun w hw hq => ?_⟩
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  by_cases hX : InitialPhysicalData.physicalX w ∈
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)
  · have hact := mem_active_of_X hw (Ioo_subset_Icc_self hX)
    have hr := offAxis_of_X hX.1
    obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ :=
      exists_chart (B := Bs) (N0 := Ns) hN₁c hw hact hr hq
    rw [signed_axial_eq hNs j n ha i hc]
    refine (scale_le hq0 hqQ).trans ?_
    have hy := graph_mem_strip hw hqQ hQq hX
    have hp : PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
        (PhysicalCurlCovariance.polarCoordinates a i w) =
        (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w,
          (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i w)).2) :=
      Prod.ext hslow rfl
    rw [hp]
    generalize (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
      (PhysicalCurlCovariance.polarCoordinates a i w)).2 = θ
    have hM0 : 0 ≤ C * ChartScales.epsilon ActualPrimary.h n ^
        (1 / 2 + ActualIterationLedger.sigma j - ChartScales.kappa) *
        BaseContextAssembly.slowScale n ^ p :=
      mul_nonneg (mul_nonneg hC (Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _))
        (pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _)
    have hbound := window_osc_sum_le ActualCycleAssembly.label
      (fun n => ActualCycleAssembly.label_injective n) (fun n l => ActualCycleAssembly.label_level n l)
      (signed_supported j) (cLabels Bs Ns j n) n hy θ 2 hM0 (fun l _ => hosc l n _ hy θ)
    calc _ ≤ 2250 * (C * ChartScales.epsilon ActualPrimary.h n ^
          (1 / 2 + ActualIterationLedger.sigma j - ChartScales.kappa) *
          BaseContextAssembly.slowScale n ^ p) := hbound
      _ = 2250 * C * ChartScales.epsilon ActualPrimary.h n ^
          (1 / 2 + ActualIterationLedger.sigma j - ChartScales.kappa) *
          BaseContextAssembly.slowScale n ^ p := by ring
      _ ≤ δ := hN₂ n (hN₁a.trans hn)
  · have hcont := curl_axial_continuousAt_of_smooth PhysicalWaveSum.preterminal_open
      (ActualCandidateAssembly.signedPotential_smooth Bs Ns hNs j) hw
    have hzero : ∀ s : ℝ, 0 < s →
        InitialPhysicalData.physicalX (PrimaryVelocityBridge.radialPath w s) ∉
          Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
            (NominalConeAssembly.activeRight ActualPrimary.nominal) →
        SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential Bs Ns hNs j)
          (PrimaryVelocityBridge.radialPath w s) 2 = 0 := by
      intro s _ hXs
      have hpre : PrimaryVelocityBridge.radialPath w s ∈ PhysicalWaveSum.preterminal := hw
      have hz := (ActualCandidateAssembly.signed_zero_germs Bs Ns hNs j hpre
        (not_active_of_X hpre hXs)).1
      rw [PhysicalCurlCovariance.spatialCurl_zero_of_zero_near hz]
      simp
    rw [curl_axial_zero_edge_gen hcont hzero hX]
    simpa using hδ.le

/-! ## The cycle waves -/

/-- **Cycle-wave smallness.** For every `δ > 0` there is a band floor `N₁`
such that at every preterminal point with `q ≤ Q_{N₁}`,
`q^A |(curl wavePot_j)_z| ≤ δ`. -/
theorem wave_small (j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ w : SpaceTime, w ∈ PhysicalWaveSum.preterminal → qP w ≤ ChartScales.Q N₁ →
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (wavePot j) w 2| ≤ δ := by
  obtain ⟨N₁, hb1, h1⟩ := particular_small j (half_pos hδ)
  obtain ⟨N₂, _, h2⟩ := signed_small j (half_pos hδ)
  refine ⟨max N₁ N₂, fun w hw hq => ?_⟩
  have hq1 : qP w ≤ ChartScales.Q N₁ := hq.trans (ActualPrimaryCovariance.Q_antitone (le_max_left _ _))
  have hq2 : qP w ≤ ChartScales.Q N₂ := hq.trans (ActualPrimaryCovariance.Q_antitone (le_max_right _ _))
  have hQ0 := ChartScales.Q_pos N₁
  have hdom : w ∈ ActualCandidateConstruction.physicalDomain Bs Ns :=
    ⟨hw, show qP w < ActualCandidateConstruction.qbig Bs Ns by linarith⟩
  have hP := diffAt_of_smooth (ActualCandidateConstruction.physicalDomain_open Bs Ns)
    (ActualCandidateAssembly.particular_smooth Bs Ns hNs j).1 hdom
  have hS := diffAt_of_smooth PhysicalWaveSum.preterminal_open
    (ActualCandidateAssembly.signedPotential_smooth Bs Ns hNs j) hw
  have hsum : SpatialCurl.spatialCurl (wavePot j) w =
      SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential Bs Ns j) w +
        SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential Bs Ns hNs j) w :=
    curl_add hP hS
  rw [hsum, add_two]
  have hA0 : 0 ≤ qP w ^ CoordinateAlgebra.A ActualPrimary.h :=
    Real.rpow_nonneg (PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
      ActualPrimary.outgoing.data.h_lt_half hw).le _
  calc _ ≤ qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        (|SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential Bs Ns j) w 2| +
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential Bs Ns hNs j) w 2|) :=
        mul_le_mul_of_nonneg_left (abs_add2 _ _) hA0
    _ = qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential Bs Ns j) w 2| +
        qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential Bs Ns hNs j) w 2| :=
        mul_add _ _ _
    _ ≤ δ / 2 + δ / 2 := add_le_add (h1 w hw hq1) (h2 w hw hq2)
    _ = δ := add_halves δ

/-- **The cycle-wave hypothesis of `StageDischargeBridge` holds.** -/
theorem cycle_wave_slice_small (j : ℕ) : SliceSmall (wavePot j) := by
  intro a' _ ha' Xm δ hδ
  obtain ⟨N₁, hN⟩ := wave_small j hδ
  filter_upwards [slice_q_small ha' (ChartScales.Q_pos N₁)] with τ hτ
  intro x hη _
  exact hN (1 - τ, x) (slice_preterminal τ hτ.1 x) (hτ.2 x hη).le

/-- **Single feature of the selected field, with only the mean-stream
hypothesis.** -/
theorem selected_single_feature_of_mean (hmean : ∀ n, SliceSmall (meanPot n))
    {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | lev j τ ≤ selectedAxial sched τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | lev j τ ≤ selectedAxial sched τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - a ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h :=
  selected_single_feature hmean (fun k => cycle_wave_slice_small k) hj0 hj1

end GEMLANS.CycleWaveVelocityBridge
