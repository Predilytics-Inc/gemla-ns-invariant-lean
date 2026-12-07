import NavierStokes.PrimaryGeometryAssembly
import GEMLANS.AxialWitnessBridge

/-!
# GEMLA-NS Axial Carrier Coverage Bridge

Phase I - Task 1N

Use the squared partition identity to construct
carrier-cell labels for positive-time reference points.

No nonzero final-velocity claim is made.
-/

noncomputable section

namespace GEMLANS.AxialCarrierCoverageBridge

open NavierStokes
open Set

/-- Every point has at least one nonzero slow-grid mask. -/
theorem exists_nonzero_nativeMask
    (n : ℕ) (p : PhaseCalculus.Slow) :
    ∃ k : SlotColoring.Grid,
      PrimaryRepresentatives.nativeMask n k p ≠ 0 := by
  by_contra h
  push_neg at h
  have hs := SquaredPartition.slowMask_sum_sq n
    (PrimaryRepresentatives.position p)
  have hz : ∀ k : SlotColoring.Grid,
      SquaredPartition.slowMask n k
        (PrimaryRepresentatives.position p) = 0 := by
    intro k
    exact h k
  simp [hz] at hs

/-- Every positive-time point of the reference set
belongs to at least one selected carrier cell
above any requested minimum band. -/
theorem reference_point_has_carrier
    {F : OutgoingProfile.Profile}
    (W : NominalProfile.Witness F)
    (N : ℕ)
    (p : PhaseCalculus.Slow)
    (hp : p ∈ PrimaryGeometryAssembly.referenceSet W)
    (ht : 0 < p.2.2) :
    ∃ L : PrimaryGeometryAssembly.Index W N,
      p ∈ (PrimaryGeometryAssembly.domain W N).carrier L := by
  let n : ℕ := max N 1
  have hn : 1 ≤ n := le_max_right N 1
  have hN : N ≤ n := le_max_left N 1
  obtain ⟨k, hk⟩ := exists_nonzero_nativeMask n p
  have hmask :
      p ∈ tsupport (PrimaryRepresentatives.nativeMask n k) :=
    subset_closure hk
  let A : PositiveRepresentatives.ActiveLabel
      (PrimaryGeometryAssembly.referenceSet W) :=
    ⟨(n, k), ⟨hn, ⟨p, ⟨hp, ht⟩, hmask⟩⟩⟩
  let L : PrimaryGeometryAssembly.Index W N := ⟨A, hN⟩
  refine ⟨L, ?_⟩
  exact PrimaryGeometryAssembly.native_support_in_carrier
    W L ⟨hmask, ht⟩

end GEMLANS.AxialCarrierCoverageBridge