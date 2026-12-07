import GEMLANS.PrimaryChartBridge
import NavierStokes.ActualCandidateAssembly

/-!
# GEMLA-NS Cycle Wave Chart Bridge — Task 1S-g5b-3N, step 3 (cycle waves, chart part)

The particular and signed waves of cycle `j` (the two parts of
`StageDecompositionBridge.wavePot j`) reduced to their harmonic block
coefficients, as `PrimaryChartBridge` did for the primary waves.

* **Chart choice** (`exists_chart_cyl`, `exists_chart`). At a preterminal
  point of the closed active band, off the axis, with `q ≤ Q_N` and
  `2 Q_N ≤ qbig`, there is a band `n ≥ N` with `q ≤ Q_n < 2q` and a valid
  Cartesian chart `(a, i)` with `w ∈ cartesianChartDomain qbig n a i`. The slow
  part of the band-`n` graph point is `graph h n (actualGap n) w`.
* **Exact axial identities** (`particular_axial_eq`, `signed_axial_eq`). On the
  chart domain, from `particularPotential_on_chart` and
  `signedPotential_on_chart`:

      (curl P_j)_z (w) = Q_n^(−A) · (Σ_l block_l.oscillation)_z (graph point).

* **Harmonic bound** (`abs_fieldSum_two_le`). The axial component of a label
  sum of harmonic blocks is at most the sum of the norms of the axial
  coefficients at the slow point (`axialCoeffSum`).
* **Main statements** (`particular_axial_le`, `signed_axial_le`):

      q^A |(curl P_j)_z (w)| ≤ axialCoeffSum (labels n) (blocks) n (graph h n (actualGap n) w).

No bound on the coefficients is claimed here.
-/

noncomputable section

open Set Filter
open scoped Topology BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.PrimaryChartBridge

namespace GEMLANS.CycleWaveChartBridge

/-! ## Harmonic sums -/

/-- Sum over labels and harmonics of the norms of the axial coefficients. -/
def axialCoeffSum {ι D : Type} (s : Finset ι) (b : ι → CorrectionState.HarmonicBlock D)
    (n : ℕ) (x : D) : ℝ :=
  ∑ l ∈ s, ∑ k ∈ ((b l).velocity n 2).support, ‖(b l).velocity n 2 k x‖

theorem norm_evaluate_le {α : Type*} (c : HarmonicFields.Coefficients α) (x : α) (φ : ℝ) :
    ‖HarmonicFields.evaluate c x φ‖ ≤ ∑ k ∈ c.support, ‖c k x‖ := by
  rw [HarmonicFields.evaluate_over c c.support subset_rfl x φ]
  refine (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun k _ => ?_))
  rw [norm_mul, HarmonicFields.norm_character, mul_one]

theorem abs_oscillation_le {D : Type} (b : CorrectionState.HarmonicBlock D) (n : ℕ)
    (p : D × ℝ) (i : Fin 3) :
    |b.oscillation n p i| ≤ ∑ k ∈ (b.velocity n i).support, ‖b.velocity n i k p.1‖ := by
  show |(HarmonicFields.field (b.velocity n i) (b.frequency n) (b.phase n)
    (b.angularFrequency n) p).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans (norm_evaluate_le _ _ _)

theorem abs_fieldSum_two_le {ι D : Type} (labels : ℕ → Finset ι)
    (b : ι → CorrectionState.HarmonicBlock D) (n : ℕ) (p : D × ℝ) :
    |LabelSumBounds.fieldSum labels (fun l => (b l).oscillation) n p 2| ≤
      axialCoeffSum (labels n) b n p.1 := by
  show |∑ l ∈ labels n, (b l).oscillation n p 2| ≤ _
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun l _ => abs_oscillation_le (b l) n p 2)

/-! ## The axial component of the chart velocity maps -/

theorem polarVelocityMap_two (a : ℝ) (i : PolarCharts.Index) (f : VelocityField) (w : SpaceTime) :
    CyclePhysicalPrefixes.polarVelocityMap a i f w 2 =
      f (PhysicalCurlCovariance.polarCoordinates a i w) 2 := by
  change CylindricalResidual.frame (PhysicalCurlCovariance.polarInput a i w).2
    (f (PhysicalCurlCovariance.polarCoordinates a i w)) 2 = _
  rw [CylindricalResidual.frame_apply, AxisymmetricResidual.pack_two]

theorem velocityMap_two (n : ℕ) (v : PhysicalResidualBridge.Cylinder → Fin 3 → ℝ)
    (z : SpaceTime) :
    CyclePhysicalPrefixes.velocityMap (ActualCandidateConstruction.graph n) v z 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        v (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n) z) 2 :=
  ActualCurrentParticularAssembly.velocityMap_apply n v z 2

/-- `q^A · |Q^(−A) V| ≤ |V|` when `q ≤ Q`. -/
theorem scale_le {q Q V : ℝ} (hq : 0 < q) (hqQ : q ≤ Q) :
    q ^ CoordinateAlgebra.A ActualPrimary.h *
        |Q ^ (-CoordinateAlgebra.A ActualPrimary.h) * V| ≤ |V| := by
  have hQ : 0 < Q := hq.trans_le hqQ
  have h1 : q ^ CoordinateAlgebra.A ActualPrimary.h ≤ Q ^ CoordinateAlgebra.A ActualPrimary.h :=
    Real.rpow_le_rpow hq.le hqQ A_nonneg
  have hQA : 0 < Q ^ CoordinateAlgebra.A ActualPrimary.h := Real.rpow_pos_of_pos hQ _
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hQ _), Real.rpow_neg hQ.le, ← mul_assoc]
  have h2 : q ^ CoordinateAlgebra.A ActualPrimary.h *
      (Q ^ CoordinateAlgebra.A ActualPrimary.h)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv]
    exact (div_le_one hQA).mpr h1
  calc _ ≤ 1 * |V| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    _ = |V| := one_mul _

/-! ## The cycle blocks -/

/-- The particular blocks of cycle `j`. -/
noncomputable abbrev pBlock (B N0 j : ℕ) :=
  (ActualCandidateConstruction.parameters B N0).particularBlock
    (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
    (ActualCandidateConstruction.cycle B N0 j).state

/-- The signed blocks of cycle `j`. -/
noncomputable abbrev sBlock (B N0 j : ℕ) :=
  (ActualCandidateConstruction.parameters B N0).signedBlock
    (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
    (ActualCandidateConstruction.cycle B N0 j).state

/-- The labels of cycle `j`. -/
noncomputable abbrev cLabels (B N0 j : ℕ) :=
  (ActualCandidateConstruction.cycle B N0 j).coefficients.labels

/-! ## Exact axial identities on a chart -/

theorem particular_axial_eq {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j n : ℕ) (hn : ActualCandidateConstruction.firstBand B N0 ≤ n)
    {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ ActualPhysicalPrefixFields.cartesianChartDomain
      (ActualCandidateConstruction.qbig B N0) n a i) :
    SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential B N0 j) w 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        (ActualCandidateConstruction.parameters B N0).particularVelocity
          (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
          (ActualCandidateConstruction.cycle B N0 j).state n
          (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i w)) 2 := by
  rw [ActualCandidateAssembly.particularPotential_on_chart B N0 hN j n hn ha i hw,
    polarVelocityMap_two, velocityMap_two]

theorem signed_axial_eq {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j n : ℕ) {a : ℝ} (ha : 0 < a) (i : PolarCharts.Index) {w : SpaceTime}
    (hw : w ∈ ActualPhysicalPrefixFields.cartesianChartDomain
      (ActualCandidateConstruction.qbig B N0) n a i) :
    SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential B N0 hN j) w 2 =
      ChartScales.Q n ^ (-CoordinateAlgebra.A ActualPrimary.h) *
        (ActualCandidateConstruction.parameters B N0).signedVelocity
          (ActualCandidateConstruction.cycle B N0 j).coefficients (ActualPrimary.commonContext B)
          (ActualCandidateConstruction.cycle B N0 j).state n
          (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i w)) 2 := by
  rw [ActualCandidateAssembly.signedPotential_on_chart B N0 hN j n ha i hw,
    polarVelocityMap_two, velocityMap_two]

/-! ## Chart choice -/

/-- At an off-axis cylindrical point whose Cartesian image lies in the
active band at small scale, there is a comparable band and a valid chart. -/
theorem exists_chart_cyl {B N0 N : ℕ}
    (hN2 : 2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig B N0)
    {z : SpaceTime} (hz : z ∈ PhysicalWaveSum.preterminal) (hr : 0 < z.2 0)
    (hact : ActualPhysicalPrefixFields.forward z ∈ ActualPolarCoverage.active)
    (hsmall : qP (ActualPhysicalPrefixFields.forward z) ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP (ActualPhysicalPrefixFields.forward z) ≤ ChartScales.Q n ∧
      ChartScales.Q n < 2 * qP (ActualPhysicalPrefixFields.forward z) ∧
      ∃ a : ℝ, 0 < a ∧ ∃ i : PolarCharts.Index,
        ActualPhysicalPrefixFields.forward z ∈ ActualPhysicalPrefixFields.cartesianChartDomain
          (ActualCandidateConstruction.qbig B N0) n a i ∧
        (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i
              (ActualPhysicalPrefixFields.forward z))).1 =
          PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n)
            (ActualPhysicalPrefixFields.forward z) := by
  have hw : ActualPhysicalPrefixFields.forward z ∈ PhysicalWaveSum.preterminal := hz
  obtain ⟨n, hn, hqQ, hQq⟩ := PhysicalMeanJetBounds.exists_comparable_band N
    (PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
      ActualPrimary.outgoing.data.h_lt_half hw) hsmall
  have he := ActualMeanPotentialRealization.chartPoint_eq_graph_forward ActualPrimary.h n
    (ActualCycleResidualBounds.actualGap n) (Nat.sub_le _ _) hr
  rw [ActualCycleResidualBounds.actualGap_index] at he
  change (PhysicalResidualTZ.graphMapTZ (ActualCycleResidualBounds.actualBandGraph n) z).1 =
    PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n)
      (ActualPhysicalPrefixFields.forward z) at he
  have hmem : (PhysicalResidualTZ.graphMapTZ (ActualCycleResidualBounds.actualBandGraph n) z).1 ∈
      ActualInitialization.geometry.domain ∩ {x : ActualPolarCoverage.Point | 0 < x.1} := by
    rw [he]
    exact ⟨ActualPolarCoverage.selected_mean_domain n _ hw hqQ hQq,
      ActualPolarCoverage.selected_mean_radius_pos n _ hw hact⟩
  have hsrc : z ∈ ActualPhysicalPrefixFields.source n := ⟨hr, hmem, Set.mem_univ _⟩
  obtain ⟨a, ha, i, hc⟩ := ActualPhysicalPrefixFields.exists_validChart hN2 hn hz hsrc
  refine ⟨n, hn, hqQ, hQq, a, ha, i, hc, ?_⟩
  rw [ActualPhysicalPrefixFields.polarCoordinates_shape ha i hr hc.2.1,
    ActualPhysicalPrefixFields.graphMapTZ_replaceAngle]
  exact he

theorem forward_cyl (w : SpaceTime) : ActualPhysicalPrefixFields.forward (w.1, cyl w.2) = w := by
  simp only [ActualPhysicalPrefixFields.forward, chart_cyl, Prod.mk.eta]

/-- Chart choice at a Cartesian point. -/
theorem exists_chart {B N0 N : ℕ}
    (hN2 : 2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig B N0)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hact : w ∈ ActualPolarCoverage.active) (hr : 0 < ‖cplx w.2‖)
    (hsmall : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      ∃ a : ℝ, 0 < a ∧ ∃ i : PolarCharts.Index,
        w ∈ ActualPhysicalPrefixFields.cartesianChartDomain
          (ActualCandidateConstruction.qbig B N0) n a i ∧
        (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
            (PhysicalCurlCovariance.polarCoordinates a i w)).1 =
          PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w := by
  have hfw := forward_cyl w
  have hz : ((w.1, cyl w.2) : SpaceTime) ∈ PhysicalWaveSum.preterminal := hw
  have hr0 : 0 < ((w.1, cyl w.2) : SpaceTime).2 0 := by
    show 0 < cyl w.2 0
    rw [cyl_zero]
    exact hr
  have hact' : ActualPhysicalPrefixFields.forward (w.1, cyl w.2) ∈ ActualPolarCoverage.active := by
    rw [hfw]
    exact hact
  have hsmall' : qP (ActualPhysicalPrefixFields.forward (w.1, cyl w.2)) ≤ ChartScales.Q N := by
    rw [hfw]
    exact hsmall
  obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ :=
    exists_chart_cyl (B := B) (N0 := N0) hN2 hz hr0 hact' hsmall'
  rw [hfw] at hqQ hQq hc hslow
  exact ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩

/-! ## The main statements -/

/-- **Particular waves, chart part.** -/
theorem particular_axial_le {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℕ) {N : ℕ} (hN1 : ActualCandidateConstruction.firstBand B N0 ≤ N)
    (hN2 : 2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig B N0)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hact : w ∈ ActualPolarCoverage.active) (hr : 0 < ‖cplx w.2‖)
    (hsmall : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.particularPotential B N0 j) w 2| ≤
        axialCoeffSum (cLabels B N0 j n) (pBlock B N0 j) n
          (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w) := by
  obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ := exists_chart (B := B) (N0 := N0) hN2 hw hact hr hsmall
  refine ⟨n, hn, hqQ, hQq, ?_⟩
  rw [particular_axial_eq hN j n (hN1.trans hn) ha i hc]
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  refine (scale_le hq0 hqQ).trans ?_
  have hb := abs_fieldSum_two_le (cLabels B N0 j) (pBlock B N0 j) n
    (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
      (PhysicalCurlCovariance.polarCoordinates a i w))
  rw [hslow] at hb
  exact hb

/-- **Signed waves, chart part.** -/
theorem signed_axial_le {B N0 : ℕ} (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (j : ℕ) {N : ℕ} (hN2 : 2 * ChartScales.Q N ≤ ActualCandidateConstruction.qbig B N0)
    {w : SpaceTime} (hw : w ∈ PhysicalWaveSum.preterminal)
    (hact : w ∈ ActualPolarCoverage.active) (hr : 0 < ‖cplx w.2‖)
    (hsmall : qP w ≤ ChartScales.Q N) :
    ∃ n : ℕ, N ≤ n ∧ qP w ≤ ChartScales.Q n ∧ ChartScales.Q n < 2 * qP w ∧
      qP w ^ CoordinateAlgebra.A ActualPrimary.h *
          |SpatialCurl.spatialCurl (ActualCandidateAssembly.signedPotential B N0 hN j) w 2| ≤
        axialCoeffSum (cLabels B N0 j n) (sBlock B N0 j) n
          (PhysicalMeanJetBounds.graph ActualPrimary.h n (ActualCycleResidualBounds.actualGap n) w) := by
  obtain ⟨n, hn, hqQ, hQq, a, ha, i, hc, hslow⟩ := exists_chart (B := B) (N0 := N0) hN2 hw hact hr hsmall
  refine ⟨n, hn, hqQ, hQq, ?_⟩
  rw [signed_axial_eq hN j n ha i hc]
  have hq0 : 0 < qP w := PhysicalWaveSum.physicalQ_pos ActualPrimary.outgoing.data.h_pos
    ActualPrimary.outgoing.data.h_lt_half hw
  refine (scale_le hq0 hqQ).trans ?_
  have hb := abs_fieldSum_two_le (cLabels B N0 j) (sBlock B N0 j) n
    (PhysicalResidualTZ.graphMapTZ (ActualCandidateConstruction.graph n)
      (PhysicalCurlCovariance.polarCoordinates a i w))
  rw [hslow] at hb
  exact hb

end GEMLANS.CycleWaveChartBridge
