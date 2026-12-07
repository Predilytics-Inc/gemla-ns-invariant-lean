import GEMLANS.CycleWaveChartBridge

/-!
# GEMLA-NS Mean Stream Chart Bridge — Task 1S-g5b-3N, step 3 (mean stream, chart part)

The mean-stream stages `streamMeanStages B N0 k` (the family of
`StageDecompositionBridge.meanPot`) reduced to the stored axial mean velocities
of the actual cycle, by the stored mean-triple route (no `streamGamma` step).

* **Stored axial velocities** (`streamAxial`). Stage 0: the axial component of
  the initialized mean `(cycle 0).state.mean`. Stage `j + 1`: the axial
  components of the temporal and rank increments of cycle `j`, added.
* **Exact axial identities** (`chartStream_two_zero`, `chartStream_two_succ`,
  `stream_axial_eq`). On `cartesianChartDomain qbig n a i` with
  `firstBand ≤ n`, from `ActualCandidateAssembly.stream_on_chart`:

      (curl streamMeanStages_k)_z (w) = Q_n^(−A) · streamAxial k n (slow point).

  The upstream `chartStreamParts` uses `meridionalComponents m n x =
  ![m.radial n x.1, 0, m.axial n x.1]`, so component 2 is the stored axial field.
* **Normalized form** (`stream_axial_le`). With the chart of
  `CycleWaveChartBridge.exists_chart` (q ≤ Q_n < 2q) and `scale_le`:

      q^A |(curl streamMeanStages_k)_z (w)| ≤ |streamAxial k n (graph h n (actualGap n) w)|.

* **Classes on the strip** (`initialAxial_class`, `temporalAxial_class`,
  `rankAxial_class`). The stored axial fields lie in the mean classes 9/10
  (`state_invariant … 0`, field `cumulative.velocity.axial`) and
  1 + σ_j − 2κ (`state_result … j`, fields `temporal.axial`, `rank.axial`) on
  `ActualInitialization.strip`. The index alignment `cycle = state` holds by
  definition (`cycle_eq_state`).

No bound on the stored velocities is derived here.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.PrimaryChartBridge GEMLANS.CycleWaveChartBridge

namespace GEMLANS.MeanStreamChartBridge

/-! ## Cycle and state -/

/-- The cycle of `ActualCandidateConstruction` and the state sequence of
`ActualCyclePreservation` iterate the same fixed parameters from the same
initial state. -/
theorem cycle_eq_state (B N0 j : ℕ) :
    ActualCandidateConstruction.cycle B N0 j = ActualCyclePreservation.state B N0 j := rfl

/-! ## Stored axial mean velocities -/

/-- Axial component of the initialized mean (stage 0). -/
noncomputable abbrev initialAxial (B N0 : ℕ) :=
  (ActualCandidateConstruction.cycle B N0 0).state.mean.axial

/-- Axial component of the temporal increment of cycle `j`. -/
noncomputable abbrev temporalAxial (B N0 j : ℕ) :=
  ((ActualCandidateConstruction.parameters B N0).temporalIncrement
    (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
    (ActualCandidateConstruction.cycle B N0 j).state).axial

/-- Axial component of the rank increment of cycle `j`. -/
noncomputable abbrev rankAxial (B N0 j : ℕ) :=
  ((ActualCandidateConstruction.parameters B N0).rankIncrement
    (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
    (ActualCandidateConstruction.cycle B N0 j).state).axial

/-- Stored axial velocity of mean-stream stage `k` at band `n` and slow point `x`. -/
noncomputable def streamAxial (B N0 : ℕ) : ℕ → ℕ → CorrectionStep.CyclePoint → ℝ
  | 0 => fun n x => initialAxial B N0 n x
  | j + 1 => fun n x => temporalAxial B N0 j n x + rankAxial B N0 j n x

theorem streamAxial_zero (B N0 n : ℕ) (x : CorrectionStep.CyclePoint) :
    streamAxial B N0 0 n x = (ActualCandidateConstruction.cycle B N0 0).state.mean.axial n x := rfl

theorem streamAxial_succ (B N0 j n : ℕ) (x : CorrectionStep.CyclePoint) :
    streamAxial B N0 (j + 1) n x = temporalAxial B N0 j n x + rankAxial B N0 j n x := rfl

theorem meridional_two (m : MeanIncrementBounds.Triple CorrectionStep.CyclePoint) (n : ℕ)
    (x : PhysicalResidualBridge.Cylinder) :
    CyclePhysicalPrefixes.meridionalComponents m n x 2 = m.axial n x.1 := rfl

/-! ## Exact axial identities on a chart -/

theorem chartStream_two_zero (B N0 : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ) (w : SpaceTime) :
    ActualCandidateConstruction.chartStreamParts B N0 a i n 0 w 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        streamAxial B N0 0 n (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
          (PhysicalCurlCovariance.polarCoordinates a i w)).1 := by
  change CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap
      (ActualCandidateConstruction.graph n)
      (CyclePhysicalPrefixes.meridionalComponents
        (ActualCandidateConstruction.cycle B N0 0).state.mean n)) w 2 = _
  rw [polarVelocityMap_two, velocityMap_two, streamAxial_zero, meridional_two]

theorem chartStream_two_succ (B N0 j : ℕ) (a : ℝ) (i : PolarCharts.Index) (n : ℕ)
    (w : SpaceTime) :
    ActualCandidateConstruction.chartStreamParts B N0 a i n (j + 1) w 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        streamAxial B N0 (j + 1) n (PhysicalResidualTZ.graphMapTZ
          (ActualCandidateConstruction.graph n) (PhysicalCurlCovariance.polarCoordinates a i w)).1 := by
  change CyclePhysicalPrefixes.polarVelocityMap a i (CyclePhysicalPrefixes.velocityMap
      (ActualCandidateConstruction.graph n)
      (CyclePhysicalPrefixes.meridionalComponents
          ((ActualCandidateConstruction.parameters B N0).temporalIncrement
            (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
            (ActualCandidateConstruction.cycle B N0 j).state) n +
        CyclePhysicalPrefixes.meridionalComponents
          ((ActualCandidateConstruction.parameters B N0).rankIncrement
            (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
            (ActualCandidateConstruction.cycle B N0 j).state) n)) w 2 = _
  rw [polarVelocityMap_two, velocityMap_two, streamAxial_succ]
  simp only [Pi.add_apply, meridional_two]

/-- **Exact axial identity.** On a chart domain with `firstBand ≤ n`, the axial
curl of every mean-stream stage is `Q_n^(−A)` times its stored axial velocity
at the slow point. -/
theorem stream_axial_eq {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (k n : ℕ) (hn : ActualCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ ActualPhysicalPrefixFields.cartesianChartDomain
      (ActualCandidateConstruction.qbig B N0) n a i) :
    SpatialCurl.spatialCurl (ActualCandidateConstruction.streamMeanStages B N0 k) w 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        streamAxial B N0 k n (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
          (PhysicalCurlCovariance.polarCoordinates a i w)).1 := by
  rw [ActualCandidateAssembly.stream_on_chart (ActualCandidateAssembly.meanCycleInput B N0 hN)
    k n hn ha i hw]
  cases k with
  | zero => exact chartStream_two_zero B N0 a i n w
  | succ j => exact chartStream_two_succ B N0 j a i n w

/-! ## Normalized form -/

/-- **Mean stream, chart part.** At a preterminal point of the closed active
band, off the axis, with `q ≤ Q_N`, `firstBand ≤ N` and `2 Q_N ≤ qbig`, there
is a band `n ≥ N` with `q ≤ Q_n < 2q` such that the normalized axial curl of
stage `k` is at most the stored axial velocity at the slow point. -/
theorem stream_axial_le {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (k : ℕ) {N : ℕ} (hN1 : ActualCandidateConstruction.firstBand B N0 ≤ N)
    (hN2 : 2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig B N0)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hact : w ∈ ActualPolarCoverage.active) (hr : 0 < ‖cplx w.2‖)
    (hsmall : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateConstruction.streamMeanStages B N0 k) w 2| ≤
        |streamAxial B N0 k n
          (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w)| := by
  obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ :=
    exists_chart (B := B) (N0 := N0) hN2 hw hact hr hsmall
  refine ⟨n, hn, hqQ, hQq, ?_⟩
  rw [stream_axial_eq hN k n (hN1.trans hn) ha i hc, hslow]
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  exact scale_le hq0 hqQ

/-! ## Classes of the stored axial velocities on the strip -/

/-- Stage 0: the axial component of the initialized mean is in class 9/10. -/
theorem initialAxial_class {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0) :
    WeightedClasses.MeanClass ActualInitialization.strip (9 / 10) (initialAxial B N0) := by
  have h := (ActualCyclePreservation.state_invariant B N0 hN 0).cumulative.velocity.axial
  rw [ActualInitialization.geometry_strip] at h
  exact h

/-- Stage `j + 1`, temporal part: class 1 + σ_j − 2κ. -/
theorem temporalAxial_class {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℕ) :
    WeightedClasses.MeanClass ActualInitialization.strip
      (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) (temporalAxial B N0 j) := by
  have h := (ActualCyclePreservation.state_result B N0 hN j).temporal.axial
  rw [ActualInitialization.geometry_strip] at h
  exact h

/-- Stage `j + 1`, rank part: class 1 + σ_j − 2κ. -/
theorem rankAxial_class {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℕ) :
    WeightedClasses.MeanClass ActualInitialization.strip
      (1 + ActualIterationLedger.sigma j - 2 * ChartScales.kappa) (rankAxial B N0 j) := by
  have h := (ActualCyclePreservation.state_result B N0 hN j).rank.axial
  rw [ActualInitialization.geometry_strip] at h
  exact h

end GEMLANS.MeanStreamChartBridge
