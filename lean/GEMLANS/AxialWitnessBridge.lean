import NavierStokes.PrimaryRepresentatives

/-!
# GEMLA-NS Axial Witness Bridge

Phase I - Task 1L

Construct two explicit normalized reference points
at one common time with nonzero axial separation.

These are reference-set witnesses, not yet witnesses
in the final velocity support.
-/

noncomputable section

namespace GEMLANS.AxialWitnessBridge

open NavierStokes

def positivePoint (R : ℝ) :
    PrimaryRepresentatives.Slow :=
  (R, ((1 / 2 : ℝ), 3 / 4))

def negativePoint (R : ℝ) :
    PrimaryRepresentatives.Slow :=
  (R, ((-1 / 2 : ℝ), 3 / 4))

theorem positivePoint_mem_activeReference
    {h a b R : ℝ}
    (hR : 0 ≤ R)
    (hX : R ^ 2 / 2 ∈ Set.Icc a b) :
    positivePoint R ∈
      PrimaryRepresentatives.activeReference h a b := by
  refine ⟨hR, by norm_num [positivePoint],
    1, by norm_num, ?_, ?_⟩
  · norm_num [positivePoint,
      SimilarityCoordinates.forwardScalar]
  · simpa [positivePoint] using hX

theorem negativePoint_mem_activeReference
    {h a b R : ℝ}
    (hR : 0 ≤ R)
    (hX : R ^ 2 / 2 ∈ Set.Icc a b) :
    negativePoint R ∈
      PrimaryRepresentatives.activeReference h a b := by
  refine ⟨hR, by norm_num [negativePoint],
    1, by norm_num, ?_, ?_⟩
  · norm_num [negativePoint,
      SimilarityCoordinates.forwardScalar]
  · simpa [negativePoint] using hX

/-- The normalized axial separation equals one. -/
theorem reference_pair_separation (R : ℝ) :
    |(positivePoint R).2.1 -
      (negativePoint R).2.1| = 1 := by
  norm_num [positivePoint, negativePoint]

/-- Both points also belong to the reference compact set. -/
theorem pair_mem_referenceCompact
    {h a b R : ℝ}
    (hR : 0 ≤ R)
    (hX : R ^ 2 / 2 ∈ Set.Icc a b) :
    positivePoint R ∈
      PrimaryRepresentatives.referenceCompact h a b ∧
    negativePoint R ∈
      PrimaryRepresentatives.referenceCompact h a b := by
  constructor
  · exact subset_closure
      (positivePoint_mem_activeReference hR hX)
  · exact subset_closure
      (negativePoint_mem_activeReference hR hX)

end GEMLANS.AxialWitnessBridge