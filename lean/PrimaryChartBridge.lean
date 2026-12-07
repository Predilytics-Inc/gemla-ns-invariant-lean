import NavierStokes.ActualCandidateAssembly
import NavierStokes.InitialPhysicalData
import NavierStokes.PhysicalMeanJetBounds

/-!
# GEMLA-NS Primary Chart Bridge — Task 1S-g5b-3N, step 3 (primary waves, chart part)

The axial velocity of the primary waves (inside stage 0 of the selected
construction) at a Cartesian point, written through upstream's exact chart
identity `InitialPhysicalData.velocity_chart_slow`.

1. `selected_stage_zero`, `initialPotential_split`: stage 0 of the selected
   potential is `zerothPotential`, whose initial part is the primary potential
   `InitialPhysicalData.potential` plus the first mean stream stage.
2. `cyl`, `chart_cyl`: cylindrical coordinates `(r, θ, z)` of a Cartesian
   point, with `CylindricalResidual.chart (cyl x) = x`.
3. `exists_band`: at every preterminal point there is a dyadic band `n` with
   `q ≤ Q_n < 2q` (above any prescribed floor) whose slow chart point lies in
   the standard slow region, the only hypothesis of the chart identity.
4. `curl_zero_axis`: on the axis the curl of the primary potential is `0`.
5. `primary_axial_chart`: off the axis,
   `Q_n^A · (curl of the primary potential)_z = Σ_l (piece_l velocity)_z`
   at the native chart point (the frame rotation fixes the axial component).
6. `abs_velocity_le`: each piece velocity component is at most the norm of
   the piece's exact amplitude (the carrier has modulus one).
7. `primary_axial_le`: combining these, at every preterminal point
   `q^A · |(curl of the primary potential)_z| ≤ Σ_l ‖exact amplitude_l‖`
   at the native chart point of a band with `q ≤ Q_n < 2q`.

The bound part (envelope, weights, label overlap, `q^(h/2)`) is separate.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization

namespace GEMLANS.PrimaryChartBridge

/-! ## Stage 0 contains the primary waves -/

/-- Stage 0 of the selected potential is upstream's `zerothPotential`. -/
theorem selected_stage_zero :
    ActualCandidateAssembly.selectedPotentialStages 0 =
      ActualCandidateAssembly.zerothPotential ActualCandidateConstruction.selectedBudget
        ActualCandidateConstruction.selectedThreshold :=
  ActualCandidateAssembly.potentialStages_zero _ _ _

/-- The initial part of stage 0: primary waves plus the first mean stream stage. -/
theorem initialPotential_split (B N0 : ℕ) :
    ActualCandidateAssembly.initialPotential B N0 =
      InitialPhysicalData.potential B N0 + ActualCandidateConstruction.streamMeanStages B N0 0 :=
  rfl

/-! ## Cylindrical coordinates of a Cartesian point -/

/-- The horizontal position `x₀ + i x₁`. -/
def cplx (x : Space) : ℂ := ⟨x 0, x 1⟩

/-- Cylindrical coordinates `(r, θ, z)` of a Cartesian point. -/
def cyl (x : Space) : Space :=
  AxisymmetricResidual.pack ‖cplx x‖ (Complex.arg (cplx x)) (x 2)

theorem cyl_zero (x : Space) : cyl x 0 = ‖cplx x‖ := by
  simp [cyl]

theorem cyl_one (x : Space) : cyl x 1 = Complex.arg (cplx x) := by
  simp [cyl]

theorem cyl_two (x : Space) : cyl x 2 = x 2 := by
  simp [cyl]

theorem chart_cyl (x : Space) : CylindricalResidual.chart (cyl x) = x := by
  have h0 : ‖cplx x‖ * Real.cos (Complex.arg (cplx x)) = x 0 :=
    Complex.norm_mul_cos_arg (cplx x)
  have h1 : ‖cplx x‖ * Real.sin (Complex.arg (cplx x)) = x 1 :=
    Complex.norm_mul_sin_arg (cplx x)
  ext i
  fin_cases i <;> simp [CylindricalResidual.chart, cyl_zero, cyl_one, cyl_two, h0, h1]

theorem axis_of_cplx_eq_zero {x : Space} (hc : cplx x = 0) : x 0 = 0 ∧ x 1 = 0 := by
  have h0 := congrArg Complex.re hc
  have h1 := congrArg Complex.im hc
  exact ⟨by simpa [cplx] using h0, by simpa [cplx] using h1⟩

/-! ## Band choice -/

/-- The physical similarity scale. -/
abbrev qP : SpaceTime → ℝ := PhysicalWaveSum.physicalQ ActualPrimary.h

theorem h_pos : 0 < ActualPrimary.h := ActualPrimary.outgoing.data.h_pos

theorem h_lt_half : ActualPrimary.h < 1 / 2 := ActualPrimary.outgoing.data.h_lt_half

theorem A_nonneg : 0 ≤ CoordinateAlgebra.A ActualPrimary.h := by
  unfold CoordinateAlgebra.A
  linarith [h_pos]

/-- A dyadic band comparable to the local scale, whose slow chart point lies in
the standard slow region. -/
theorem exists_band (N d : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hq : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      (PhysicalMeanJetBounds.graph ActualPrimary.h n d w).2.1 ∈
        ActualPrimary.standardRegion.carrier := by
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos h_pos h_lt_half hw
  obtain ⟨n, hNn, hlo, hhi⟩ := PhysicalMeanJetBounds.exists_comparable_band N hq0 hq
  refine ⟨n, hNn, hlo, hhi, ?_⟩
  have hQ := ChartScales.Q_pos n
  have ht := PhysicalMeanJetBounds.graph_time_pos ActualPrimary.h n d hw
  have he := PhysicalMeanJetBounds.graph_q_eq h_pos h_lt_half n d hw
  change 0 < (PhysicalMeanJetBounds.graph ActualPrimary.h n d w).2.1.1 ∧
    SimilarityCoordinates.coordinateQ (2 * ActualPrimary.h)
      (PhysicalMeanJetBounds.graph ActualPrimary.h n d w).2.1 ∈ Ioo (1 / 2 : ℝ) 2
  refine ⟨ht, ?_⟩
  rw [he, Set.mem_Ioo]
  constructor
  · rw [lt_div_iff₀ hQ]
    linarith
  · rw [div_lt_iff₀ hQ]
    linarith

/-! ## The chart identity for the axial component -/

variable {B N0 : ℕ}

/-- On the axis the curl of the primary potential vanishes. -/
theorem curl_zero_axis (n d : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hs : (PhysicalMeanJetBounds.graph ActualPrimary.h n d w).2.1 ∈
      ActualPrimary.standardRegion.carrier)
    (hx : w.2 0 = 0) (hy : w.2 1 = 0) :
    SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w = 0 := by
  rw [InitialPhysicalData.curl_eq_active_slow n d hw hs]
  apply Finset.sum_eq_zero
  intro l _
  exact ActualPrimaryCoherence.cartesianVelocity_axis_zero l.2 l.1 w.1 w.2 hx hy

/-- The native chart point of band `n` used by the chart identity. -/
abbrev nativePt (n : ℕ) (z : SpaceTime) :=
  PhysicalResidualTZ.swapCylinder
    ((PhysicalResidualBridge.commonGraph (ChartScales.Q n) ActualPrimary.h
      (CommonWindow.index ActualPrimary.h n)).map z)

/-- Off the axis, the axial curl of the primary potential, scaled by `Q_n^A`,
is the sum of the axial piece velocities at the native chart point. -/
theorem primary_axial_chart (n d : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hr : 0 < ‖cplx w.2‖)
    (hs : (PhysicalMeanJetBounds.graph ActualPrimary.h n d w).2.1 ∈
      ActualPrimary.standardRegion.carrier) :
    ChartScales.Q n ^ CoordinateAlgebra.A ActualPrimary.h *
        SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 =
      ∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
        (ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).velocity n
          (nativePt n (w.1, cyl w.2)) 2 := by
  have hz : ((w.1, CylindricalResidual.chart (cyl w.2)) : SpaceTime) = w :=
    Prod.ext rfl (chart_cyl w.2)
  have ht : w.1 < 1 := hw
  have hr' : 0 < cyl w.2 0 := by
    rw [cyl_zero]
    exact hr
  have hs' : (PhysicalMeanJetBounds.graph ActualPrimary.h n d
      (w.1, CylindricalResidual.chart (cyl w.2))).2.1 ∈ ActualPrimary.standardRegion.carrier := by
    rw [hz]
    exact hs
  have key : (∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
      (ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).velocity n
        (nativePt n (w.1, cyl w.2)) 2) =
      ChartScales.Q n ^ CoordinateAlgebra.A ActualPrimary.h *
        CylindricalResidual.frame (-(cyl w.2 1))
          (SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0)
            (w.1, CylindricalResidual.chart (cyl w.2))) 2 :=
    InitialPhysicalData.velocity_chart_slow n d (w.1, cyl w.2) ht hr' hs' 2
  rw [hz, CylindricalResidual.frame_apply, AxisymmetricResidual.pack_two] at key
  exact key.symm

/-! ## Piece velocities are bounded by their exact amplitudes -/

theorem abs_velocity_le {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : PrimaryPiece X) (n : ℕ) (x : X) (i : Fin 3) :
    |p.velocity n x i| ≤ ‖p.exactCoefficients.amplitude n x‖ := by
  simp only [PrimaryPiece.velocity, HarmonicCalculus.vectorMode, HarmonicCalculus.mode]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, HarmonicCalculus.norm_carrier, mul_one]
  exact norm_le_pi_norm (p.exactCoefficients.amplitude n x) i

/-! ## The combined estimate -/

/-- At every preterminal point with `q ≤ Q_N` there is a band `n ≥ N` with
`q ≤ Q_n < 2q` such that `q^A |(curl of the primary potential)_z|` is at most
the sum of the exact amplitude norms of the active pieces at the native chart
point. -/
theorem primary_axial_le (N : ℕ) {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hq : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2| ≤
        ∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
          ‖(ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).exactCoefficients.amplitude n
            (nativePt n (w.1, cyl w.2))‖ := by
  obtain ⟨n, hNn, hlo, hhi, hs⟩ := exists_band N 0 hw hq
  refine ⟨n, hNn, hlo, hhi, ?_⟩
  have hsum : 0 ≤ ∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
      ‖(ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).exactCoefficients.amplitude n
        (nativePt n (w.1, cyl w.2))‖ :=
    Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  by_cases hc : cplx w.2 = 0
  · obtain ⟨hx, hy⟩ := axis_of_cplx_eq_zero hc
    have h0 : SpatialCurl.spatialCurl (InitialPhysicalData.potential B N0) w 2 = 0 := by
      rw [curl_zero_axis n 0 hw hs hx hy]
      simp
    rw [h0, abs_zero, mul_zero]
    exact hsum
  · have hr : 0 < ‖cplx w.2‖ := norm_pos_iff.mpr hc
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
      _ = |∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
          (ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).velocity n
            (nativePt n (w.1, cyl w.2)) 2| := by
          rw [key]
      _ ≤ ∑ l ∈ ActualPrimary.activeLabels ActualPrimary.standardRegion B N0 n,
          |(ActualPrimary.piece ActualPrimary.standardRegion l.2 l.1).velocity n
            (nativePt n (w.1, cyl w.2)) 2| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ :=
          Finset.sum_le_sum (fun l _ => abs_velocity_le _ n _ 2)

end GEMLANS.PrimaryChartBridge
