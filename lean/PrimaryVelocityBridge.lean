import GEMLANS.PrimaryChartBridge
import NavierStokes.ActualPrimaryBounds
import NavierStokes.ActualPrimaryCovariance
import NavierStokes.GaussianTailFlat
import NavierStokes.LabelSumBounds

/-!
# GEMLA-NS Primary Velocity Bridge — Task 1S-g5b-3N, step 3 (primary waves, bound part)

The normalized axial velocity of the primary waves tends to `0` with the
local scale, uniformly in space:

  `primary_axial_small`: for every `δ > 0` there is a band floor `N₁` such
  that at every preterminal point with `q ≤ Q_{N₁}`,
  `q^A · |(curl of the primary potential)_z| ≤ δ`.

The proof splits by the similarity radius `X` of the point.

* **Inside the active band** (`activeLeft < X < activeRight`). The native chart
  point lies in the primary strip (`nativePt_mem_strip`, from upstream's
  `graph_cartesian_forward` and `graph_mem_strip_of_activeX`). There the exact
  amplitudes satisfy the class bound `chart_exact_amplitude_uniform` at
  derivative order `0`; the flat edge weight absorbs the growth factor
  (`flat_bound`, from `GaussianTailFlat.sqrt_zeta_inverse_power_bounded`), the
  pulse envelope is at most `1`, and at most `2250` labels are nonzero at one
  point (`exact_tsupport_subset`, `ActualPrimaryCovariance.piece_support`,
  `LabelSumBounds.window_card_le`). This gives `strip_bound`:
  `Σ_l ‖exact amplitude_l‖ ≤ C₀ ε_n^(1/2) slowScale_n^p`.
* **Outside the closed band.** The primary potential vanishes near the point
  (`InitialPhysicalData.potential_zero_exterior`), so its curl is `0`
  (`curl_zero_outside`).
* **On the two edges** `X = activeLeft`, `X = activeRight`. The curl is
  continuous, and along the radial path `s ↦ (t, (s x₀, s x₁, x₂))` the points
  with `s` just below (left edge) or above (right edge) `1` lie outside the
  closed band, where the curl vanishes (`curl_axial_zero_left`,
  `curl_axial_zero_right`).

With `ε_n^(1/2) = r^n`, `r = (1/2)^(h/2) < 1`, and `slowScale_n = n²` for
`n ≥ 1`, the bound tends to `0` (`seq_small`).
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators ContDiff
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.PrimaryChartBridge

namespace GEMLANS.PrimaryVelocityBridge

/-! ## Amplitude supports -/

/-- The exact (curl-corrected) amplitude is supported where the cut amplitude is. -/
theorem exact_tsupport_subset {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PrimaryPiece X) (n : ℕ) :
    tsupport (p.exactCoefficients.amplitude n) ⊆
      tsupport ((p.coefficients.withCutoff p.cutoff).amplitude n) := by
  have hc : tsupport ((p.coefficients.withCutoff p.cutoff).curlCorrection p.strip p.directions n) ⊆
      tsupport ((p.coefficients.withCutoff p.cutoff).amplitude n) := by
    unfold LinearWaveBounds.WaveCoefficients.curlCorrection CurlClassBounds.curlRemainder
    exact (tsupport_smul_subset_right _ _).trans ((tsupport_smul_subset_right _ _).trans
      ((CurlClassBounds.cylindricalCurl_tsupport_subset _ _ _ _ _).trans
        (CurlClassBounds.coefficient_tsupport_subset _ _ _ _ _ _)))
  have he : p.exactCoefficients.amplitude n = fun x =>
      (p.coefficients.withCutoff p.cutoff).amplitude n x +
        (p.coefficients.withCutoff p.cutoff).curlCorrection p.strip p.directions n x := rfl
  rw [he]
  exact (tsupport_add _ _).trans (union_subset subset_rfl hc)

/-! ## The flat edge weight of the primary strip -/

/-- On the primary strip, `√zeta · max(1, 1/δ)^p` is bounded. -/
theorem flat_bound (p : ℕ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ ActualPrimaryBounds.fullStrip.domain,
    Real.sqrt (ActualPrimaryBounds.fullStrip.zeta y) *
      (max 1 (ActualPrimaryBounds.fullStrip.delta y)⁻¹) ^ p ≤ K := by
  have hcL : 0 < FinalSlowBase.edgeExponent ActualPrimary.nominal / 4 :=
    div_pos (FinalSlowBase.edgeExponent_pos ActualPrimary.nominal) (by norm_num)
  obtain ⟨K, hK, hb⟩ := GaussianTailFlat.sqrt_zeta_inverse_power_bounded hcL one_pos
    (WeightedRadialPrimitive.logLength (PrimaryTargetBounds.leftRadius ActualPrimary.nominal)
      (PrimaryTargetBounds.rightRadius ActualPrimary.nominal)) p
  refine ⟨K, hK, fun y hy => ?_⟩
  have hy' : HarmonicWaveInteraction.projection y ∈ ActualPrimaryBounds.strip.domain := hy
  simp only [ActualPrimaryBounds.strip, BaseContextAssembly.nativeStrip,
    BaseContextAssembly.movingStrip, LocalSignedRequest.movingStrip_domain] at hy'
  exact hb _ (WeightedRadialPrimitive.logPosition_mem
    (PrimaryTargetBounds.leftRadius_pos ActualPrimary.nominal) hy'.2)

/-! ## The bound inside the strip -/

variable {B N0 : ℕ}

/-- On the primary strip, the sum of the exact amplitude norms over the active
labels is at most `C₀ ε_n^(1/2) slowScale_n^p`. -/
theorem strip_bound : ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∃ p : ℕ, ∀ (n : ℕ) (y : ActualPrimary.FullPoint),
    y ∈ ActualPrimaryBounds.fullStrip.domain →
    ∑ lab ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y‖ ≤
      C₀ * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
        BaseContextAssembly.slowScale n ^ p := by
  classical
  obtain ⟨C, hC, p, hb⟩ :=
    (ActualPrimaryBounds.chart_exact_amplitude_uniform (B := B) (N0 := N0)).bounds 0
  obtain ⟨K, hK, hflat⟩ := flat_bound p
  refine ⟨2250 * (C * K), mul_nonneg (by norm_num) (mul_nonneg hC hK), p, ?_⟩
  intro n y hy
  have hE0 : 0 ≤ ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) :=
    Real.rpow_nonneg (ChartScales.epsilon_pos ActualPrimary.h n).le _
  have hS0 : 0 ≤ BaseContextAssembly.slowScale n ^ p :=
    pow_nonneg (zero_le_one.trans (BaseContextAssembly.one_le_slowScale n)) _
  have hB0 : 0 ≤ C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
      BaseContextAssembly.slowScale n ^ p :=
    mul_nonneg (mul_nonneg (mul_nonneg hC hK) hE0) hS0
  -- one label
  have hlab : ∀ lab : ActualPrimary.Label B N0 × Fin 2,
      ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y‖ ≤
        C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ p := by
    intro lab
    have h0 : ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y‖ ≤
        C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          (BaseContextAssembly.slowScale n * max 1 (ActualPrimaryBounds.fullStrip.delta y)⁻¹) ^ p *
          (Real.sqrt (ActualPrimaryBounds.fullStrip.zeta y) *
            ActualPrimaryBounds.fullEnvelope (lab.2, lab.1) n y) := by
      have hb0 := hb (lab.2, lab.1) n y hy 0 le_rfl
      rw [norm_iteratedFDeriv_zero] at hb0
      exact hb0
    have hf := hflat y hy
    have he1 := ActualPrimaryBounds.fullEnvelope_le_one (lab.2, lab.1) n y
    have he0 := ActualPrimaryBounds.fullEnvelope_nonneg (lab.2, lab.1) n y
    have hA0 : 0 ≤ C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
        BaseContextAssembly.slowScale n ^ p := mul_nonneg (mul_nonneg hC hE0) hS0
    calc _ ≤ _ := h0
      _ = (C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
            BaseContextAssembly.slowScale n ^ p) *
          ((Real.sqrt (ActualPrimaryBounds.fullStrip.zeta y) *
              (max 1 (ActualPrimaryBounds.fullStrip.delta y)⁻¹) ^ p) *
            ActualPrimaryBounds.fullEnvelope (lab.2, lab.1) n y) := by
          rw [mul_pow]
          ring
      _ ≤ (C * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
            BaseContextAssembly.slowScale n ^ p) * (K * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hf he1 he0 hK) hA0
      _ = C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
            BaseContextAssembly.slowScale n ^ p := by ring
  -- at most 2250 labels are nonzero at `y`
  have hwin : ∀ lab ∈ (ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n).filter
      (fun lab => (ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y ≠ 0),
      1 ≤ (ActualPrimaryCovariance.signedLabelOf lab).1 ∧
        ActualPrimaryCovariance.physicalWindow n y.1 ∈
          LabelSumBounds.closedWindow (CoordinateAlgebra.D ActualPrimary.h)
            (ActualPrimaryCovariance.signedLabelOf lab) := by
    intro lab hl
    have hne := (Finset.mem_filter.mp hl).2
    refine ⟨lab.1.val.property.1, ?_⟩
    have hts : y ∈ tsupport
        ((ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n) :=
      subset_tsupport _ hne
    exact (ActualPrimaryCovariance.piece_support lab n y.1 hy y.2
      (exact_tsupport_subset _ n hts)).1
  have hcard := LabelSumBounds.window_card_le _ ActualPrimaryCovariance.signedLabelOf
    ActualPrimaryCovariance.signedLabelOf_injective.injOn hwin
  calc ∑ lab ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y‖
      = ∑ lab ∈ (ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n).filter
          (fun lab => (ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y ≠ 0),
        ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y‖ :=
        (Finset.sum_filter_of_ne (fun lab _ h => norm_ne_zero_iff.mp h)).symm
    _ ≤ ((ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n).filter
          (fun lab => (ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y ≠ 0)).card •
        (C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ p) :=
        Finset.sum_le_card_nsmul _ _ _ (fun lab _ => hlab lab)
    _ = (((ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n).filter
          (fun lab => (ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n y ≠ 0)).card : ℝ) *
        (C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ p) := nsmul_eq_mul _ _
    _ ≤ 2250 * (C * K * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ p) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0
    _ = 2250 * (C * K) * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
          BaseContextAssembly.slowScale n ^ p := by ring

/-- In the active band, the native chart point lies in the primary strip. -/
theorem nativePt_mem_strip (n : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hr : 0 < ‖cplx w.2‖)
    (hs : (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).2.1 ∈
      ActualPrimary.standardRegion.carrier)
    (hX : InitialPhysicalData.physicalX w ∈
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    nativePt n (w.1, cyl w.2) ∈ ActualPrimaryBounds.fullStrip.domain := by
  have hidx : ChartScales.nativeIndex ActualPrimary.h n -
      (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n) =
        CommonWindow.index ActualPrimary.h n :=
    Nat.sub_sub_self (CommonWindow.index_le_native ActualPrimary.h n)
  have hr' : 0 < cyl w.2 0 := by
    rw [cyl_zero]
    exact hr
  have hg := InitialPhysicalData.graph_cartesian_forward ActualPrimary.h n
    (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n)
    (Nat.sub_le _ _) (w.1, cyl w.2) hr'
  rw [hidx] at hg
  have hz : ((w.1, CylindricalResidual.chart (cyl w.2)) : SpaceTime) = w :=
    Prod.ext rfl (chart_cyl w.2)
  have hs' : (PhysicalMeanJetBounds.graph ActualPrimary.h n
      (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n) w).2.1 ∈
      ActualPrimary.standardRegion.carrier := by
    rw [PhysicalMeanJetBounds.graph_slow] at hs ⊢
    exact hs
  have hmem := InitialPhysicalData.graph_mem_strip_of_activeX n
    (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n) hw hs' hX
  have heq : PhysicalMeanJetBounds.graph ActualPrimary.h n
      (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n) w =
      (nativePt n (w.1, cyl w.2)).1 := by
    calc PhysicalMeanJetBounds.graph ActualPrimary.h n
          (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n) w
        = PhysicalMeanJetBounds.graph ActualPrimary.h n
          (ChartScales.nativeIndex ActualPrimary.h n - CommonWindow.index ActualPrimary.h n)
          (w.1, CylindricalResidual.chart (cyl w.2)) := by rw [hz]
      _ = _ := hg
  show (nativePt n (w.1, cyl w.2)).1 ∈ ActualPrimaryBounds.strip.domain
  rw [← heq]
  exact hmem

/-- Off the axis, `q^A |(curl)_z|` is at most the amplitude sum at the native point. -/
theorem axial_le_amp_sum (n : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hlo : qP w ≤ ChartScales.Q n) (hr : 0 < ‖cplx w.2‖)
    (hs : (PhysicalMeanJetBounds.graph ActualPrimary.h n 0 w).2.1 ∈
      ActualPrimary.standardRegion.carrier) :
    qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2| ≤
      ∑ lab ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        ‖(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).exactCoefficients.amplitude n
          (nativePt n (w.1, cyl w.2))‖ := by
  have key := primary_axial_chart (B := B) (N0 := N0) n 0 hw hr hs
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos h_pos h_lt_half hw
  have hQ := ChartScales.Q_pos n
  have hpow : qP w ^ CoordinateAlgebra.A ActualPrimary.h ≤
      ChartScales.Q n ^ CoordinateAlgebra.A ActualPrimary.h :=
    Real.rpow_le_rpow hq0.le hlo A_nonneg
  calc qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2|
      ≤ ChartScales.Q n ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2| :=
        mul_le_mul_of_nonneg_right hpow (abs_nonneg _)
    _ = |ChartScales.Q n ^ CoordinateAlgebra.A ActualPrimary.h *
        SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2| := by
        rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hQ _)]
    _ = |∑ lab ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        (ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).velocity n
          (nativePt n (w.1, cyl w.2)) 2| := by
        rw [key]
    _ ≤ ∑ lab ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        |(ActualPrimary.piece ActualPrimary.standardRegion lab.2 lab.1).velocity n
          (nativePt n (w.1, cyl w.2)) 2| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ :=
        Finset.sum_le_sum (fun lab _ => abs_velocity_le _ n _ 2)

/-! ## Outside the band and on its edges -/

theorem physicalX_continuousAt {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    ContinuousAt InitialPhysicalData.physicalX w := by
  have hq := (PhysicalWaveSum.physicalQ_smoothAt h_pos h_lt_half hw).continuousAt
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos h_pos h_lt_half hw
  have hp : Continuous (fun z : SpaceTime => PhysicalWaveSum.physicalPosition z 0) :=
    (continuous_apply 0).comp PhysicalWaveSum.physicalPosition_continuous
  have hc : ContinuousAt (fun z : SpaceTime => PhysicalWaveSum.physicalPosition z 0 ^ 2 /
      (2 * PhysicalWaveSum.physicalQ ActualPrimary.h z)) w :=
    (hp.continuousAt.pow 2).div (continuousAt_const.mul hq) (mul_pos two_pos hq0).ne'
  exact hc

/-- Outside the closed band the primary potential vanishes near the point, so
its curl is `0`. -/
theorem curl_zero_outside {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w ∉
      Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w = 0 := by
  apply PhysicalCurlCovariance.spatialCurl_zero_of_zero_near
  have hev := (physicalX_continuousAt hw).eventually_mem (isClosed_Icc.isOpen_compl.mem_nhds hX)
  filter_upwards [PhysicalWaveSum.preterminal_open.mem_nhds hw, hev] with z hz hzX
  exact InitialPhysicalData.potential_zero_exterior B N0 hz hzX

theorem pack_eta (x : Space) : AxisymmetricResidual.pack (x 0) (x 1) (x 2) = x := by
  ext i
  fin_cases i <;> simp

/-- The radial path through `w` at fixed time and height. -/
def radialPath (w : SpaceTime) (s : ℝ) : SpaceTime :=
  (w.1, AxisymmetricResidual.pack (s * w.2 0) (s * w.2 1) (w.2 2))

theorem radialPath_one (w : SpaceTime) : radialPath w 1 = w := by
  simp only [radialPath, one_mul, pack_eta, Prod.mk.eta]

theorem radialPath_continuous (w : SpaceTime) : Continuous (radialPath w) := by
  unfold radialPath AxisymmetricResidual.pack
  fun_prop

theorem radialPath_q (w : SpaceTime) (s : ℝ) :
    PhysicalWaveSum.physicalQ ActualPrimary.h (radialPath w s) =
      PhysicalWaveSum.physicalQ ActualPrimary.h w := by
  rw [PhysicalMeanJetBounds.physicalQ_eq, PhysicalMeanJetBounds.physicalQ_eq]
  simp only [radialPath, AxisymmetricResidual.pack_two]

theorem radialPath_X (w : SpaceTime) {s : ℝ} (hs : 0 < s) :
    InitialPhysicalData.physicalX (radialPath w s) = s ^ 2 * InitialPhysicalData.physicalX w := by
  have hr : PhysicalWaveSum.physicalPosition (radialPath w s) 0 =
      s * PhysicalWaveSum.physicalPosition w 0 := by
    simp only [PhysicalWaveSum.physicalPosition, Matrix.cons_val_zero, PolarCharts.radius,
      PhysicalGraphBounds.radialProjection_apply, radialPath, AxisymmetricResidual.pack_zero,
      AxisymmetricResidual.pack_one]
    rw [show (s * w.2 0) ^ 2 + (s * w.2 1) ^ 2 = s ^ 2 * (w.2 0 ^ 2 + w.2 1 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  unfold InitialPhysicalData.physicalX
  rw [hr, radialPath_q]
  ring

theorem curl_axial_continuousAt {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal) :
    ContinuousAt (fun z => SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) z 2) w := by
  have hset : (Iio (1 : ℝ)) ×ˢ (univ : Set Space) = PhysicalWaveSum.preterminal := by
    ext z
    simp [PhysicalWaveSum.preterminal]
  have hA : ContDiffOn ℝ ∞ (InitialPhysicalData.potential B N0) ((Iio (1 : ℝ)) ×ˢ (univ : Set Space)) := by
    rw [hset]
    exact InitialPhysicalData.potential_smooth B N0
  have hC : ContDiffOn ℝ ∞ (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0))
      ((Iio (1 : ℝ)) ×ˢ (univ : Set Space)) :=
    SpatialCurl.contDiffOn_spatialCurl hA (by simp)
  have hc : ContinuousAt (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)) w :=
    hC.continuousOn.continuousAt
      ((isOpen_Iio.prod isOpen_univ).mem_nhds (Set.mem_prod.mpr ⟨hw, mem_univ _⟩))
  exact (AxisymmetricFields.projection 2).continuous.continuousAt.comp hc

/-- If the radial path leaves the closed band along a filter converging to
`s = 1`, the axial curl at `w` is `0`. -/
theorem curl_axial_zero_of_path {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (F : Filter ℝ) [F.NeBot] (hF : F ≤ 𝓝 1)
    (hev : ∀ᶠ s in F, InitialPhysicalData.physicalX (radialPath w s) ∉
      Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 = 0 := by
  have hcont := curl_axial_continuousAt (B := B) (N0 := N0) hw
  have hγ : Tendsto (radialPath w) F (𝓝 w) := by
    have h := ((radialPath_continuous w).tendsto 1).mono_left hF
    rwa [radialPath_one] at h
  have h1 := hcont.tendsto.comp hγ
  have h2 : (fun _ : ℝ => (0 : ℝ)) =ᶠ[F]
      ((fun z => SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) z 2) ∘ radialPath w) := by
    filter_upwards [hev] with s hs
    have hz : radialPath w s ∈ PhysicalWaveSum.preterminal := hw
    show (0 : ℝ) = SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) (radialPath w s) 2
    rw [curl_zero_outside hz hs]
    simp
  exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' h2)

theorem curl_axial_zero_left {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w = NominalConeAssembly.activeLeft ActualPrimary.nominal) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 = 0 := by
  apply curl_axial_zero_of_path hw (𝓝[<] (1 : ℝ)) nhdsWithin_le_nhds
  have hA := NominalConeAssembly.activeLeft_pos ActualPrimary.nominal
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds one_pos)]
    with s hs1 hs0
  have h1 : s < 1 := hs1
  have h0 : 0 < s := hs0
  rw [radialPath_X w h0, hX]
  intro hm
  have hs2 : s ^ 2 < 1 := by nlinarith
  nlinarith [hm.1, mul_pos (sub_pos.mpr hs2) hA]

theorem curl_axial_zero_right {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w = NominalConeAssembly.activeRight ActualPrimary.nominal) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 = 0 := by
  apply curl_axial_zero_of_path hw (𝓝[>] (1 : ℝ)) nhdsWithin_le_nhds
  have hA := LeadingStressWeights.activeRight_pos ActualPrimary.nominal
  filter_upwards [self_mem_nhdsWithin] with s hs1
  have h1 : 1 < s := hs1
  have h0 : 0 < s := by linarith
  rw [radialPath_X w h0, hX]
  intro hm
  have hs2 : 1 < s ^ 2 := by nlinarith
  nlinarith [hm.2, mul_pos (sub_pos.mpr hs2) hA]

/-- Off the open band the axial curl of the primary potential is `0`. -/
theorem curl_axial_zero_edge {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hX : InitialPhysicalData.physicalX w ∉
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 = 0 := by
  by_cases hout : InitialPhysicalData.physicalX w <
      NominalConeAssembly.activeLeft ActualPrimary.nominal ∨
      NominalConeAssembly.activeRight ActualPrimary.nominal < InitialPhysicalData.physicalX w
  · have hI : InitialPhysicalData.physicalX w ∉
        Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
          (NominalConeAssembly.activeRight ActualPrimary.nominal) := by
      intro hm
      rcases hout with h | h
      · exact absurd hm.1 (not_le.mpr h)
      · exact absurd hm.2 (not_le.mpr h)
    rw [curl_zero_outside hw hI]
    simp
  · obtain ⟨hl, hr⟩ := not_or.mp hout
    rw [not_lt] at hl hr
    by_cases hL : InitialPhysicalData.physicalX w = NominalConeAssembly.activeLeft ActualPrimary.nominal
    · exact curl_axial_zero_left hw hL
    by_cases hR : InitialPhysicalData.physicalX w = NominalConeAssembly.activeRight ActualPrimary.nominal
    · exact curl_axial_zero_right hw hR
    exact (hX ⟨lt_of_le_of_ne hl (Ne.symm hL), lt_of_le_of_ne hr hR⟩).elim

/-! ## The scale sequence -/

/-- `(1/2)^(h/2)`, the per-band factor of `ε_n^(1/2)`. -/
def rate : ℝ := (1 / 2 : ℝ) ^ (ActualPrimary.h / 2)

theorem rate_pos : 0 < rate := Real.rpow_pos_of_pos (by norm_num) _

theorem rate_lt_one : rate < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by linarith [h_pos])

theorem eps_half (n : ℕ) : ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) = rate ^ n := by
  have h2 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  unfold rate
  rw [ChartScales.epsilon, PhysicalMeanJetBounds.Q_eq_half_pow,
    ← Real.rpow_natCast ((1 / 2 : ℝ) ^ (ActualPrimary.h / 2)) n,
    ← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul h2, ← Real.rpow_mul h2,
    ← Real.rpow_mul h2]
  congr 1
  ring

theorem seq_small (C₀ : ℝ) (p : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ n ≥ N₁, C₀ * ChartScales.epsilon ActualPrimary.h n ^ (1 / 2 : ℝ) *
      BaseContextAssembly.slowScale n ^ p ≤ δ := by
  have habs : |rate| < 1 := by
    rw [abs_of_pos rate_pos]
    exact rate_lt_one
  have ht := (tendsto_pow_const_mul_const_pow_of_abs_lt_one (2 * p) habs).const_mul C₀
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.1 ht).2 δ hδ)
  refine ⟨max N 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_of_max_le_right hn
  have hnN : N ≤ n := le_of_max_le_left hn
  have hslow : BaseContextAssembly.slowScale n ^ p = (n : ℝ) ^ (2 * p) := by
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hn1)
    rw [BaseContextAssembly.slowScale, ChartScales.S, max_eq_right h1, ← pow_mul]
  rw [eps_half, hslow]
  calc C₀ * rate ^ n * (n : ℝ) ^ (2 * p) = C₀ * ((n : ℝ) ^ (2 * p) * rate ^ n) := by ring
    _ ≤ δ := le_of_lt (hN n hnN)

/-! ## The primary waves are small -/

/-- **Primary-wave smallness.** For every `δ > 0` there is a band floor `N₁`
such that at every preterminal point with `q ≤ Q_{N₁}`,
`q^A · |(curl of the primary potential)_z| ≤ δ`. -/
theorem primary_axial_small {δ : ℝ} (hδ : 0 < δ) :
    ∃ N₁ : ℕ, ∀ w : SpaceTime, w ∈ PhysicalWaveSum.preterminal → qP w ≤ ChartScales.Q N₁ →
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
        |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2| ≤ δ := by
  obtain ⟨C₀, _hC₀, p, hstrip⟩ := strip_bound (B := B) (N0 := N0)
  obtain ⟨N₁, hN₁⟩ := seq_small C₀ p hδ
  refine ⟨N₁, fun w hw hq => ?_⟩
  obtain ⟨n, hNn, hlo, _hhi, hs⟩ := exists_band N₁ 0 hw hq
  by_cases hc : cplx w.2 = 0
  · obtain ⟨hx, hy⟩ := axis_of_cplx_eq_zero hc
    rw [curl_zero_axis n 0 hw hs hx hy]
    simpa using hδ.le
  by_cases hX : InitialPhysicalData.physicalX w ∈
      Ioo (NominalConeAssembly.activeLeft ActualPrimary.nominal)
        (NominalConeAssembly.activeRight ActualPrimary.nominal)
  · have hr : 0 < ‖cplx w.2‖ := norm_pos_iff.mpr hc
    have hy := nativePt_mem_strip n hw hr hs hX
    calc qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2|
        ≤ _ := axial_le_amp_sum n hw hlo hr hs
      _ ≤ _ := hstrip n _ hy
      _ ≤ δ := hN₁ n hNn
  · rw [curl_axial_zero_edge hw hX]
    simpa using hδ.le

end GEMLANS.PrimaryVelocityBridge
