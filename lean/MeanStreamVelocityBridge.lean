import GEMLANS.CycleWaveVelocityBridge
import GEMLANS.MeanStreamChartBridge

/-!
# GEMLA-NS Mean Stream Velocity Bridge — Task 1S-g5b-3N, step 3 (mean stream, bound part)

For every stage `k`, the mean-stream potential `streamMeanStages Bs Ns k` of
the selected construction has small normalized axial curl, so
`SliceSmall (meanPot k)` holds. With `CycleWaveVelocityBridge` this removes
the last hypothesis of `StageDischargeBridge.selected_single_feature`.

* **Value bound from a mean class** (`meanClass_value_bound`). A field in
  `MeanClass ActualInitialization.strip α` satisfies
  `|f n y| ≤ C ε_n^α slowScale_n^p` on the strip: the majorant at order 0 is
  `C ε_n^α growth^p ζ`, and the flat edge weight at `p` and at `0`
  (`flat_bound_init`) gives `ζ · (max 1 δ⁻¹)^p ≤ K₀ K`.
* **Stage classes** (`streamExp`, `stream_value_bound`). Stage 0: class 9/10
  (`initialAxial_class`). Stage `j + 1`: class `1 + σ_j − 2κ` for the temporal
  and rank parts (`temporalAxial_class`, `rankAxial_class`), added. All
  exponents are positive (`streamExp_pos`).
* **Exterior** (`stream_zero_germ`). Off the closed active band every stage has
  a zero germ (`ActualMeanExterior.exterior_zero_germs` with
  `initialStream_moving` and `stream_moving`).
* **Results**: `stream_small` (for every `δ > 0`, `q^A |(curl)_z| ≤ δ` at every
  preterminal point with `q ≤ Q_{N₁}`), `mean_slice_small : ∀ k,
  SliceSmall (meanPot k)`, and `selected_single_feature_unconditional`.

The argument on the open band uses `MeanStreamChartBridge.stream_axial_le`;
on the two band edges it uses `CycleWaveVelocityBridge.curl_axial_zero_edge_gen`
with continuity from `streamMeanStages_smooth`.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.PrimaryChartBridge GEMLANS.CycleWaveChartBridge GEMLANS.StageDischargeBridge
  GEMLANS.StageDecompositionBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.CycleWaveVelocityBridge GEMLANS.MeanStreamChartBridge

namespace GEMLANS.MeanStreamVelocityBridge

/-! ## Value bound from a mean class on the strip -/

/-- **Order-0 value bound.** A field in a mean class on
`ActualInitialization.strip` is at most `C ε_n^α slowScale_n^p` on the strip. -/
theorem meanClass_value_bound {α : ℝ} {f : ℕ → ActualInitialization.Point → ℝ}
    (hf : WeightedClasses.MeanClass ActualInitialization.strip α f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ n y, y ∈ ActualInitialization.strip.domain →
      |f n y| ≤ C * ChartScales.epsilon ActualPrimary.h n ^ α *
        BaseContextAssembly.slowScale n ^ p := by
  obtain ⟨C, hC, p, hb⟩ := hf.bounds 0
  obtain ⟨K, hK, hflat⟩ := flat_bound_init p
  obtain ⟨K₀, hK₀, hflat0⟩ := flat_bound_init 0
  refine ⟨C * (K₀ * K), mul_nonneg hC (mul_nonneg hK₀ hK), p, fun n y hy => ?_⟩
  have h0 : ‖f n y‖ ≤ C * ChartScales.epsilon ActualPrimary.h n ^ α *
      (BaseContextAssembly.slowScale n * max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p *
      ActualInitialization.strip.zeta y := by
    have h := hb n y hy 0 le_rfl
    rw [norm_iteratedFDeriv_zero] at h
    exact h
  rw [Real.norm_eq_abs, mul_pow] at h0
  have hz0 : 0 ≤ ActualInitialization.strip.zeta y := ActualInitialization.strip.zeta_nonneg y hy
  have hf1 := hflat y hy
  have hf0 := hflat0 y hy
  rw [pow_zero, mul_one] at hf0
  have hm0 : 0 ≤ (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p :=
    pow_nonneg (zero_le_one.trans (le_max_left _ _)) _
  have hzeta : ActualInitialization.strip.zeta y *
      (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p ≤ K₀ * K := by
    calc ActualInitialization.strip.zeta y * (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p
        = Real.sqrt (ActualInitialization.strip.zeta y) *
            (Real.sqrt (ActualInitialization.strip.zeta y) *
              (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p) := by
          rw [← mul_assoc, Real.mul_self_sqrt hz0]
      _ ≤ K₀ * K := mul_le_mul hf0 hf1 (mul_nonneg (Real.sqrt_nonneg _) hm0) hK₀
  have hE0 : 0 ≤ ChartScales.epsilon ActualPrimary.h n ^ α :=
    Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _
  have hS0 : 0 ≤ BaseContextAssembly.slowScale n ^ p :=
    pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _
  calc |f n y| ≤ C * ChartScales.epsilon ActualPrimary.h n ^ α *
        (BaseContextAssembly.slowScale n ^ p * (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p) *
        ActualInitialization.strip.zeta y := h0
    _ = (C * ChartScales.epsilon ActualPrimary.h n ^ α * BaseContextAssembly.slowScale n ^ p) *
          (ActualInitialization.strip.zeta y *
            (max 1 (ActualInitialization.strip.delta y)⁻¹) ^ p) := by ring
    _ ≤ (C * ChartScales.epsilon ActualPrimary.h n ^ α * BaseContextAssembly.slowScale n ^ p) *
          (K₀ * K) :=
        mul_le_mul_of_nonneg_left hzeta (mul_nonneg (mul_nonneg hC hE0) hS0)
    _ = C * (K₀ * K) * ChartScales.epsilon ActualPrimary.h n ^ α *
          BaseContextAssembly.slowScale n ^ p := by ring

/-! ## Stage classes -/

/-- Class exponent of mean-stream stage `k`. -/
def streamExp : ℕ → ℝ
  | 0 => 9 / 10
  | j + 1 => 1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa

theorem streamExp_pos (k : ℕ) : 0 < streamExp k := by
  cases k with
  | zero =>
      show (0 : ℝ) < 9 / 10
      norm_num
  | succ j =>
      show 0 < 1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa
      have := ActualIterationLedger.sigma_admissible j
      have hk : ChartScales.kappa ≤ 1 / 100 := by norm_num [ChartScales.kappa]
      linarith

/-- **Stored velocity of each stage.** On the strip,
`|streamAxial k n y| ≤ C ε_n^(streamExp k) slowScale_n^p`. -/
theorem stream_value_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ p : ℕ, ∀ n y, y ∈ ActualInitialization.strip.domain →
      |streamAxial Bs Ns k n y| ≤ C * ChartScales.epsilon ActualPrimary.h n ^ streamExp k *
        BaseContextAssembly.slowScale n ^ p := by
  cases k with
  | zero =>
      obtain ⟨C, hC, p, hb⟩ := meanClass_value_bound (initialAxial_class (B := Bs) (N0 := Ns) hNs)
      exact ⟨C, hC, p, fun n y hy => hb n y hy⟩
  | succ j =>
      obtain ⟨C₁, hC₁, p₁, h1⟩ :=
        meanClass_value_bound (temporalAxial_class (B := Bs) (N0 := Ns) hNs j)
      obtain ⟨C₂, hC₂, p₂, h2⟩ :=
        meanClass_value_bound (rankAxial_class (B := Bs) (N0 := Ns) hNs j)
      refine ⟨C₁ + C₂, add_nonneg hC₁ hC₂, p₁ + p₂, fun n y hy => ?_⟩
      have hS1 := BaseContextAssembly.one_le_slowScale n
      have hE0 : 0 ≤ ChartScales.epsilon ActualPrimary.h n ^
          (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) :=
        Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _
      have hp1 : BaseContextAssembly.slowScale n ^ p₁ ≤ BaseContextAssembly.slowScale n ^ (p₁ + p₂) :=
        pow_le_pow_right₀ hS1 (Nat.le_add_right _ _)
      have hp2 : BaseContextAssembly.slowScale n ^ p₂ ≤ BaseContextAssembly.slowScale n ^ (p₁ + p₂) :=
        pow_le_pow_right₀ hS1 (Nat.le_add_left _ _)
      show |temporalAxial Bs Ns j n y + rankAxial Bs Ns j n y| ≤
        (C₁ + C₂) * ChartScales.epsilon ActualPrimary.h n ^
          (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
          BaseContextAssembly.slowScale n ^ (p₁ + p₂)
      calc |temporalAxial Bs Ns j n y + rankAxial Bs Ns j n y|
          ≤ |temporalAxial Bs Ns j n y| + |rankAxial Bs Ns j n y| := abs_add2 _ _
        _ ≤ C₁ * ChartScales.epsilon ActualPrimary.h n ^
              (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
              BaseContextAssembly.slowScale n ^ p₁ +
            C₂ * ChartScales.epsilon ActualPrimary.h n ^
              (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
              BaseContextAssembly.slowScale n ^ p₂ := add_le_add (h1 n y hy) (h2 n y hy)
        _ ≤ C₁ * ChartScales.epsilon ActualPrimary.h n ^
              (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
              BaseContextAssembly.slowScale n ^ (p₁ + p₂) +
            C₂ * ChartScales.epsilon ActualPrimary.h n ^
              (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
              BaseContextAssembly.slowScale n ^ (p₁ + p₂) :=
          add_le_add (mul_le_mul_of_nonneg_left hp1 (mul_nonneg hC₁ hE0))
            (mul_le_mul_of_nonneg_left hp2 (mul_nonneg hC₂ hE0))
        _ = (C₁ + C₂) * ChartScales.epsilon ActualPrimary.h n ^
              (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) *
              BaseContextAssembly.slowScale n ^ (p₁ + p₂) := by ring

/-! ## Off the closed band -/

/-- **Exterior.** Off the closed active band, at a preterminal point with
`q ≤ qbig`, every mean-stream stage vanishes near the point. -/
theorem stream_zero_germ (k : ℕ) {w : SpaceTime} (ht : w ∈ PhysicalWaveSum.preterminal)
    (hq : PhysicalWaveSum.physicalQ ActualPrimary.h w ≤ ActualCandidateConstruction.qbig Bs Ns)
    (he : w ∉ ActualPolarCoverage.active) :
    ActualCandidateConstruction.streamMeanStages Bs Ns k =ᶠ[𝓝 w] fun _ => 0 := by
  cases k with
  | zero =>
      exact (ActualMeanExterior.exterior_zero_germs
        (ActualMeanPhysicalData.initialStreamFamily Bs Ns (ActualCandidateConstruction.firstBand Bs Ns))
        (ActualMeanPhysicalData.initialStream_moving Bs Ns) ht hq he).2
  | succ j =>
      exact (ActualMeanExterior.exterior_zero_germs
        ((ActualMeanPhysicalData.initialCycleData
          (ActualCandidateAssembly.meanCycleInput Bs Ns hNs)).streamFamily j)
        ((ActualMeanPhysicalData.initialCycleData
          (ActualCandidateAssembly.meanCycleInput Bs Ns hNs)).stream_moving j) ht hq he).2

/-! ## The mean stream is small -/

/-- **Mean-stream smallness.** For every stage `k` and `δ > 0` there is a band
floor `N₁` such that at every preterminal point with `q ≤ Q_{N₁}`,
`q^A |(curl streamMeanStages_k)_z| ≤ δ`. -/
theorem stream_small (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ w : SpaceTime, w ∈ PhysicalWaveSum.preterminal → qP w ≤ ChartScales.Q N₁ →
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (ActualCandidateConstruction.streamMeanStages Bs Ns k) w 2| ≤ δ := by
  obtain ⟨C, _, p, hval⟩ := stream_value_bound k
  obtain ⟨N₂, hN₂⟩ := seq_small_gen (streamExp_pos k) C p hδ
  obtain ⟨N₁, hN₁a, hN₁b, hN₁c⟩ := exists_floor N₂
  refine ⟨N₁, fun w hw hq => ?_⟩
  have hQ0 := ChartScales.Q_pos N₁
  have hdom : w ∈ ActualCandidateConstruction.physicalDomain Bs Ns :=
    ⟨hw, show qP w < ActualCandidateConstruction.qbig Bs Ns by linarith⟩
  by_cases hX : InitialPhysicalData.physicalX w ∈
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)
  · have hact := mem_active_of_X hw (Ioo_subset_Icc_self hX)
    have hr := offAxis_of_X hX.1
    obtain ⟨n, hn, hqQ, hQq, hle⟩ :=
      stream_axial_le (B := Bs) (N0 := Ns) hNs k hN₁b hN₁c hw hact hr hq
    have hy := graph_mem_strip hw hqQ hQq hX
    calc _ ≤ |streamAxial Bs Ns k n
          (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w)| :=
          hle
      _ ≤ C * ChartScales.epsilon ActualPrimary.h n ^ streamExp k *
          BaseContextAssembly.slowScale n ^ p := hval n _ hy
      _ ≤ δ := hN₂ n (hN₁a.trans hn)
  · have hcont := curl_axial_continuousAt_of_smooth
      (ActualCandidateConstruction.physicalDomain_open Bs Ns)
      (ActualCandidateConstruction.streamMeanStages_smooth
        (ActualCandidateAssembly.meanCycleInput Bs Ns hNs) k) hdom
    have hzero : ∀ s : ℝ, 0 < s →
        InitialPhysicalData.physicalX (PrimaryVelocityBridge.radialPath w s) ∉
          Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
            (NominalConeAssembly.activeRight ActualPrimary.nominal) →
        SpatialCurl.spatialCurl (ActualCandidateConstruction.streamMeanStages Bs Ns k)
          (PrimaryVelocityBridge.radialPath w s) 2 = 0 := by
      intro s _ hXs
      have hpre : PrimaryVelocityBridge.radialPath w s ∈ PhysicalWaveSum.preterminal := hw
      have hqs : PhysicalWaveSum.physicalQ ActualPrimary.h (PrimaryVelocityBridge.radialPath w s) ≤
          ActualCandidateConstruction.qbig Bs Ns := by
        rw [PrimaryVelocityBridge.radialPath_q]
        exact hdom.2.le
      have hz := stream_zero_germ k hpre hqs (not_active_of_X hpre hXs)
      rw [PhysicalCurlCovariance.spatialCurl_zero_of_zero_near hz]
      simp
    rw [curl_axial_zero_edge_gen hcont hzero hX]
    simpa using hδ.le

/-- **The mean-stream hypothesis of `StageDischargeBridge` holds.** -/
theorem mean_slice_small (k : ℕ) : SliceSmall (meanPot k) := by
  intro a' _ ha' Xm δ hδ
  obtain ⟨N₁, hN⟩ := stream_small k hδ
  filter_upwards [slice_q_small ha' (ChartScales.Q_pos N₁)] with τ hτ
  intro x hη _
  exact hN (1 - τ, x) (slice_preterminal τ hτ.1 x) (hτ.2 x hη).le

/-! ## The selected field -/

/-- **Single feature of the selected field.** For `0 < j < 1/2` and
`lev = κ τ^(−A)`, there are `δ > 0` and `a ∈ (0, 1)` such that for all small
`τ` the component of `{u_z,sel ≥ lev}` through the anchor contains the image of
the plateau rectangle and satisfies `r²/2 ≤ τ X_a/(1 − a²)` and
`|z| ≤ a (τ/(1 − a²))^D`. No hypotheses remain. -/
theorem selected_single_feature_unconditional {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2) :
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
  selected_single_feature_of_mean (fun k => mean_slice_small k) hj0 hj1

end GEMLANS.MeanStreamVelocityBridge
