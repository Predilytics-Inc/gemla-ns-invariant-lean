import NavierStokes.ActualCarrierGeometry
import NavierStokes.SimilarityHomogeneity

/-!
# GEMLA-NS Physical Geometry Bridge

Phase I - Task 1H

Transfer OpenAI's selected carrier-cell geometry
into GEMLA-accessible theorem statements.

These are bounds on chart coordinates.
Physical support-width claims require further proof.
-/

noncomputable section

namespace GEMLANS.PhysicalGeometryBridge

open NavierStokes
open NavierStokes.CorrectionInitialization.ActualPrimary

/-- Carrier points satisfy uniform bounds on both
the normalized similarity scale and radial coordinate. -/
theorem carrier_chart_bounds
    {B N0 : ℕ}
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (L : Label B N0)
    {p : ActualCarrierGeometry.Slow}
    (hp : p ∈
      (PrimaryGeometryAssembly.domain nominal
        (choice B N0).prepared.N).carrier L) :
    SimilarityHomogeneity.chartQ h p ∈
        Set.Ioo (1 / 4 : ℝ) 4 ∧
    SimilarityHomogeneity.chartX h p ∈
        Set.Ioo
          (NominalConeAssembly.activeLeft nominal / 2)
          (2 * NominalConeAssembly.activeRight nominal) := by
  exact
    (ActualCarrierGeometry.cell_geometry hN L hp).2.2.2.2

/-- The selected carrier has a positive radial
chart coordinate, bounded away from zero. -/
theorem carrier_radial_lower_bound
    {B N0 : ℕ}
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (L : Label B N0)
    {p : ActualCarrierGeometry.Slow}
    (hp : p ∈
      (PrimaryGeometryAssembly.domain nominal
        (choice B N0).prepared.N).carrier L) :
    Real.sqrt (NominalConeAssembly.activeLeft nominal) / 2
      ≤ p.1 := by
  exact
    (ActualCarrierGeometry.cell_geometry hN L hp).2.1


/-- Two-sided squared radial-coordinate bounds
on an actual selected carrier cell. -/
theorem carrier_radial_squared_bounds
    {B N0 : ℕ}
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (L : Label B N0)
    {p : ActualCarrierGeometry.Slow}
    (hp : p ∈
      (PrimaryGeometryAssembly.domain nominal
        (choice B N0).prepared.N).carrier L) :
    NominalConeAssembly.activeLeft nominal *
        SimilarityHomogeneity.chartQ h p < p.1 ^ 2 ∧
    p.1 ^ 2 <
        4 * NominalConeAssembly.activeRight nominal *
          SimilarityHomogeneity.chartQ h p := by
  obtain ⟨hqbounds, hXbounds⟩ :=
    carrier_chart_bounds hN L hp
  have hq : 0 < SimilarityHomogeneity.chartQ h p :=
    lt_trans (by norm_num) hqbounds.1
  have hlow := hXbounds.1
  have hhigh := hXbounds.2
  change NominalConeAssembly.activeLeft nominal / 2 <
    (p.1 ^ 2 / 2) /
      SimilarityHomogeneity.chartQ h p at hlow
  change (p.1 ^ 2 / 2) /
    SimilarityHomogeneity.chartQ h p <
      2 * NominalConeAssembly.activeRight nominal at hhigh
  have hl := (lt_div_iff₀ hq).mp hlow
  have hu := (div_lt_iff₀ hq).mp hhigh
  constructor
  · nlinarith
  · nlinarith


/-- Two-sided radial bounds transported from a selected
carrier chart to its physical similarity scale.

The squared physical radius is Q * R^2.
The physical similarity scale is Q * chartQ.
-/
theorem carrier_physical_radial_squared_bounds
    {B N0 : ℕ}
    (hN : ActualCarrierGeometry.geometricThreshold ≤ N0)
    (L : Label B N0)
    {p : ActualCarrierGeometry.Slow}
    (hp : p ∈
      (PrimaryGeometryAssembly.domain nominal
        (choice B N0).prepared.N).carrier L)
    {Q : ℝ} (hQ : 0 < Q) :
    NominalConeAssembly.activeLeft nominal *
        SimilarityProfile.q h
          (SimilarityHomogeneity.chartToPhysical h Q p) <
        Q * p.1 ^ 2 ∧
    Q * p.1 ^ 2 <
        4 * NominalConeAssembly.activeRight nominal *
          SimilarityProfile.q h
            (SimilarityHomogeneity.chartToPhysical h Q p) := by
  have hb := carrier_radial_squared_bounds hN L hp
  have hpT : 0 < p.2.2 :=
    (ActualCarrierGeometry.cell_geometry hN L hp).2.2.2.1
  have hqphys :=
    SimilarityHomogeneity.q_chartToPhysical
      outgoing.data.h_pos outgoing.data.h_lt_half
      hQ hpT
  rw [hqphys]
  constructor
  · calc
      NominalConeAssembly.activeLeft nominal *
          (Q * SimilarityHomogeneity.chartQ h p) =
        Q * (NominalConeAssembly.activeLeft nominal *
          SimilarityHomogeneity.chartQ h p) := by ring
      _ < Q * p.1 ^ 2 :=
        mul_lt_mul_of_pos_left hb.1 hQ
  · calc
      Q * p.1 ^ 2 <
          Q * (4 * NominalConeAssembly.activeRight nominal *
            SimilarityHomogeneity.chartQ h p) :=
        mul_lt_mul_of_pos_left hb.2 hQ
      _ = 4 * NominalConeAssembly.activeRight nominal *
          (Q * SimilarityHomogeneity.chartQ h p) := by ring

end GEMLANS.PhysicalGeometryBridge