import NavierStokes.ActualCarrierGeometry
import GEMLANS.AxialCarrierCoverageBridge
import GEMLANS.PhysicalAxialWitnessBridge

/-!
# GEMLA-NS Axial Carrier Witness Bridge

Phase I - Task 1O

Combine the explicit common-time axial witnesses
with the positive-time carrier coverage theorem.

This proves geometric carrier membership, not
nonzero support of the final Navier-Stokes velocity.
-/

noncomputable section

namespace GEMLANS.AxialCarrierWitnessBridge

open NavierStokes
open NavierStokes.CorrectionInitialization.ActualPrimary

/-- Both explicit axial witnesses belong to selected
carrier cells above the requested minimum band. -/
theorem reference_pair_has_carriers
    (N : ℕ) (R : ℝ)
    (hR : 0 ≤ R)
    (hX : R ^ 2 / 2 ∈
      Set.Icc
        (NominalConeAssembly.activeLeft nominal)
        (NominalConeAssembly.activeRight nominal)) :
    (∃ Lpos : PrimaryGeometryAssembly.Index nominal N,
      AxialWitnessBridge.positivePoint R ∈
        (PrimaryGeometryAssembly.domain nominal N).carrier Lpos) ∧
    (∃ Lneg : PrimaryGeometryAssembly.Index nominal N,
      AxialWitnessBridge.negativePoint R ∈
        (PrimaryGeometryAssembly.domain nominal N).carrier Lneg) := by
  have hpair :=
    AxialWitnessBridge.pair_mem_referenceCompact
      (h := h)
      (a := NominalConeAssembly.activeLeft nominal)
      (b := NominalConeAssembly.activeRight nominal)
      hR hX
  constructor
  · exact
      AxialCarrierCoverageBridge.reference_point_has_carrier
        nominal N (AxialWitnessBridge.positivePoint R)
        hpair.1 (by norm_num [AxialWitnessBridge.positivePoint])
  · exact
      AxialCarrierCoverageBridge.reference_point_has_carrier
        nominal N (AxialWitnessBridge.negativePoint R)
        hpair.2 (by norm_num [AxialWitnessBridge.negativePoint])

/-- The two carrier witnesses have common physical time
and the exact axial-coordinate separation. -/
theorem carrier_pair_physical_separation
    (N : ℕ) (R : ℝ)
    {Q : ℝ} (hQ : 0 < Q)
    (hR : 0 ≤ R)
    (hX : R ^ 2 / 2 ∈
      Set.Icc
        (NominalConeAssembly.activeLeft nominal)
        (NominalConeAssembly.activeRight nominal)) :
    (∃ Lpos : PrimaryGeometryAssembly.Index nominal N,
      AxialWitnessBridge.positivePoint R ∈
        (PrimaryGeometryAssembly.domain nominal N).carrier Lpos) ∧
    (∃ Lneg : PrimaryGeometryAssembly.Index nominal N,
      AxialWitnessBridge.negativePoint R ∈
        (PrimaryGeometryAssembly.domain nominal N).carrier Lneg) ∧
    (SimilarityHomogeneity.chartToPhysical h Q
      (AxialWitnessBridge.positivePoint R)).1 =
    (SimilarityHomogeneity.chartToPhysical h Q
      (AxialWitnessBridge.negativePoint R)).1 ∧
    |(SimilarityHomogeneity.chartToPhysical h Q
        (AxialWitnessBridge.positivePoint R)).2.2 -
      (SimilarityHomogeneity.chartToPhysical h Q
        (AxialWitnessBridge.negativePoint R)).2.2| =
      Q ^ CoordinateAlgebra.D h := by
  obtain ⟨hp, hn⟩ :=
    reference_pair_has_carriers N R hR hX
  exact ⟨hp, hn,
    PhysicalAxialWitnessBridge.witness_common_physical_time h Q R,
    PhysicalAxialWitnessBridge.witness_physical_axial_separation h hQ R⟩

end GEMLANS.AxialCarrierWitnessBridge