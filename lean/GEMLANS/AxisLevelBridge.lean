import GEMLANS.AxisStripBridge

/-!
# GEMLA-NS Axis Level Bridge — Task 1S-g1

The leading on-axis superlevel set, normalized by a near-peak reference speed.

Upstream gives the leading axial profile on the axis exactly:
`dd.axial 0 (0, η) = 4η + j` (`EntranceAlignedBase.modulated_leading_axis`), with
`0 < j ≤ 1/1000` (`NaturalAxisData.SmallParameters`). At fixed physical time
`1 - τ` the on-axis point with similarity height `η` has scale `τ / (1 - η²)`, so
its leading axial speed is `τ^(-A) · F(η)` with

    F(η) = (1 - η²)^A · (4η + j).

The origin value `F(0) = j` is tiny; `F` peaks near `η ≈ 0.707`. We normalize by
the reference value `c_ref = F(7/10)` and use the level `α = 4/5`.

1. `exclusion_neg`, `exclusion_top`: `F < (4/5)·c_ref` on `[-1, 0]` and on
   `[19/20, 1]`.
2. `axisLevel_subset`: the superlevel set `{|η| ≤ 1, F(η) ≥ (4/5)·c_ref}` lies in
   `(0, 19/20)`, inside the window `|η| ≤ η_c = 19/20`; it contains `3/5` and `7/10`.
3. `axisLevel_iff`: membership is exactly the statement that the leading axial
   speed at the fixed-time axis point is at least `(4/5)·c_ref·τ^(-A)`.
4. `axialLength_scaling`, `axialLength_one_pos`: the physical axial extent of the
   set at time `1 - τ` is `Z·τ^D` with `Z > 0`.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisLevelBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge

/-! ## Constants -/

abbrev jA : ℝ := ActualPrimary.nominal.axis.j
abbrev expA : ℝ := CoordinateAlgebra.A ActualPrimary.h
abbrev expD : ℝ := CoordinateAlgebra.D ActualPrimary.h

theorem j_pos : 0 < jA := ActualPrimary.nominal.axis.small.j_pos
theorem j_le : jA ≤ 1 / 1000 := ActualPrimary.nominal.axis.small.j_le

theorem expA_ge : 1 / 2 ≤ expA := by
  show (1 : ℝ) / 2 ≤ 1 / 2 + ActualPrimary.h
  linarith [h_pos]

theorem expA_le : expA ≤ 1 := by
  show 1 / 2 + ActualPrimary.h ≤ 1
  linarith [h_lt_half]

theorem expA_pos : 0 < expA := by linarith [expA_ge]

theorem expD_pos : 0 < expD := by
  show (0 : ℝ) < 1 / 2 - ActualPrimary.h
  linarith [h_lt_half]

/-- The leading axial profile on the axis. -/
theorem leading_axis {η : ℝ} (hη : η ∈ Icc (-1 : ℝ) 1) : dd.axial 0 (0, η) = 4 * η + jA :=
  EntranceAlignedBase.modulated_leading_axis ActualPrimary.certificate ActualPrimary.modulation hη

/-! ## The fixed-time on-axis profile and the reference speed -/

/-- Fixed-time on-axis profile `F(η) = (1 - η²)^A (4η + j)`. -/
def Fax (η : ℝ) : ℝ := (1 - η ^ 2) ^ expA * (4 * η + jA)

/-- Near-peak reference value `c_ref = F(7/10)`. -/
def cref : ℝ := Fax (7 / 10)

theorem cref_eq : cref = (51 / 100 : ℝ) ^ expA * (14 / 5 + jA) := by
  have e1 : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have e2 : (4 : ℝ) * (7 / 10) = 14 / 5 := by norm_num
  unfold cref Fax
  rw [e1, e2]

theorem cref_pos : 0 < cref := by
  rw [cref_eq]
  exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (by linarith [j_pos])

theorem pow51_ge : (51 / 100 : ℝ) ≤ (51 / 100 : ℝ) ^ expA := by
  have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 51 / 100)
    (by norm_num) expA_le
  rwa [Real.rpow_one] at h

theorem cref_ge : 357 / 250 ≤ cref := by
  rw [cref_eq]
  have hx := pow51_ge
  have hj := j_pos
  nlinarith [mul_nonneg (sub_nonneg.mpr hx) (by linarith : (0 : ℝ) ≤ 14 / 5 + jA)]

/-! ## Exclusion bounds -/

theorem exclusion_neg {η : ℝ} (h1 : -1 ≤ η) (h2 : η ≤ 0) : Fax η < 4 / 5 * cref := by
  have hb : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hb1 : 1 - η ^ 2 ≤ 1 := by nlinarith
  have hp0 : 0 ≤ (1 - η ^ 2) ^ expA := Real.rpow_nonneg hb _
  have hp1 : (1 - η ^ 2) ^ expA ≤ 1 := Real.rpow_le_one hb hb1 expA_pos.le
  have hc := cref_ge
  have hj := j_le
  unfold Fax
  by_cases hs : 0 ≤ 4 * η + jA
  · have := mul_le_of_le_one_left hs hp1
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos hp0 (not_le.mp hs).le
    linarith

theorem exclusion_top {η : ℝ} (h1 : 19 / 20 ≤ η) (h2 : η ≤ 1) : Fax η < 4 / 5 * cref := by
  have hb : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hb1 : 1 - η ^ 2 ≤ 39 / 400 := by nlinarith
  have hp : (1 - η ^ 2) ^ expA ≤ (39 / 400 : ℝ) ^ expA := Real.rpow_le_rpow hb hb1 expA_pos.le
  have hsplit : (39 / 400 : ℝ) ^ expA = (39 / 204 : ℝ) ^ expA * (51 / 100 : ℝ) ^ expA := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 39 / 204) (by norm_num : (0 : ℝ) ≤ 51 / 100)]
    norm_num
  have hr : (39 / 204 : ℝ) ^ expA ≤ 11 / 25 := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 39 / 204)
      (by norm_num) expA_ge
    have hs : (39 / 204 : ℝ) ^ (1 / 2 : ℝ) ≤ 11 / 25 := by
      rw [← Real.sqrt_eq_rpow,
        show (11 / 25 : ℝ) = Real.sqrt ((11 / 25) ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  have hj := j_le
  have hj0 := j_pos
  have hlin0 : 0 < 4 * η + jA := by linarith
  have hlin : 4 * η + jA ≤ 4 + jA := by linarith
  have hF : Fax η ≤ (39 / 400 : ℝ) ^ expA * (4 + jA) := by
    unfold Fax
    exact mul_le_mul hp hlin hlin0.le (Real.rpow_nonneg (by norm_num) _)
  rw [hsplit] at hF
  rw [cref_eq]
  have hm : 0 ≤ (51 / 100 : ℝ) ^ expA * (4 + jA) := mul_nonneg hx0.le (by linarith)
  have h3 := mul_le_mul_of_nonneg_right hr hm
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 12 / 25 + 9 / 25 * jA)]

/-! ## The on-axis superlevel set -/

/-- Leading on-axis superlevel set at level `(4/5)·c_ref`. -/
def axisLevel : Set ℝ := {η | η ∈ Icc (-1 : ℝ) 1 ∧ 4 / 5 * cref ≤ Fax η}

theorem ref_mem : (7 / 10 : ℝ) ∈ axisLevel := by
  refine ⟨by norm_num, ?_⟩
  show 4 / 5 * cref ≤ cref
  linarith [cref_pos]

theorem second_mem : (3 / 5 : ℝ) ∈ axisLevel := by
  refine ⟨by norm_num, ?_⟩
  have e1 : (1 : ℝ) - (3 / 5) ^ 2 = 16 / 25 := by norm_num
  have e2 : (4 : ℝ) * (3 / 5) = 12 / 5 := by norm_num
  have hF : Fax (3 / 5) = (16 / 25 : ℝ) ^ expA * (12 / 5 + jA) := by
    unfold Fax
    rw [e1, e2]
  rw [hF, cref_eq]
  have hp : (51 / 100 : ℝ) ^ expA ≤ (16 / 25 : ℝ) ^ expA :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) expA_pos.le
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  have hj0 := j_pos
  nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ 12 / 5 + jA),
    mul_pos hx0 (by linarith : (0 : ℝ) < 4 / 25 + jA / 5)]

theorem axisLevel_subset : axisLevel ⊆ Ioo 0 (19 / 20) := by
  rintro η ⟨⟨h1, h2⟩, hF⟩
  constructor
  · by_contra hc
    exact absurd hF (not_le.mpr (exclusion_neg h1 (not_lt.mp hc)))
  · by_contra hc
    exact absurd hF (not_le.mpr (exclusion_top (not_lt.mp hc) h2))

theorem axisLevel_window {η : ℝ} (hη : η ∈ axisLevel) : |η| ≤ ηc := by
  obtain ⟨h0, h1⟩ := axisLevel_subset hη
  show |η| ≤ 19 / 20
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem abs_lt_one_of_level {η : ℝ} (hη : η ∈ axisLevel) : |η| < 1 := by
  obtain ⟨h0, h1⟩ := axisLevel_subset hη
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-! ## Fixed-time meaning of the set -/

/-- At the fixed-time axis point the leading axial speed is `τ^(-A)·F(η)`. -/
theorem fixedTime_leading_axis {τ η : ℝ} (hτ : 0 < τ) (hη : |η| < 1) :
    (τ / (1 - η ^ 2)) ^ (-expA) * dd.axial 0 (0, η) = τ ^ (-expA) * Fax η := by
  have hb : 0 < 1 - η ^ 2 := one_sub_sq_pos hη
  obtain ⟨h1, h2⟩ := abs_lt.mp hη
  rw [leading_axis ⟨h1.le, h2.le⟩, Real.div_rpow hτ.le hb.le, Real.rpow_neg hb.le,
    div_eq_mul_inv, inv_inv]
  unfold Fax
  ring

/-- **Level-set identification.** For `|η| < 1`, `η` is in the set exactly when
the leading axial speed at the axis point of time `1 - τ` and height `η` is at
least `(4/5)·c_ref·τ^(-A)`. -/
theorem axisLevel_iff {τ η : ℝ} (hτ : 0 < τ) (hη : |η| < 1) :
    η ∈ axisLevel ↔
      4 / 5 * cref * τ ^ (-expA) ≤ (τ / (1 - η ^ 2)) ^ (-expA) * dd.axial 0 (0, η) := by
  rw [fixedTime_leading_axis hτ hη]
  have ht : 0 < τ ^ (-expA) := Real.rpow_pos_of_pos hτ _
  obtain ⟨h1, h2⟩ := abs_lt.mp hη
  constructor
  · rintro ⟨_, hF⟩
    have := mul_le_mul_of_nonneg_left hF ht.le
    linarith
  · intro h
    refine ⟨⟨h1.le, h2.le⟩, le_of_mul_le_mul_left (by linarith) ht⟩

/-! ## Physical axial positions and the axial length -/

/-- Physical height of the fixed-time axis point. -/
def zpos (τ η : ℝ) : ℝ := windowPosition (τ / (1 - η ^ 2)) 0 η 2

/-- Height profile at `τ = 1`. -/
def gz (η : ℝ) : ℝ := η / (1 - η ^ 2) ^ expD

theorem zpos_eq {τ η : ℝ} (hτ : 0 < τ) (hη : |η| < 1) : zpos τ η = τ ^ expD * gz η := by
  have hb : 0 < 1 - η ^ 2 := one_sub_sq_pos hη
  unfold zpos gz
  rw [windowPosition_axial, Real.div_rpow hτ.le hb.le]
  ring

/-- Physical heights of the superlevel set at time `1 - τ`. -/
def axialSet (τ : ℝ) : Set ℝ := (fun η => zpos τ η) '' axisLevel

/-- Separations within a set of heights. -/
def diffs (S : Set ℝ) : Set ℝ := {x | ∃ a ∈ S, ∃ b ∈ S, x = |a - b|}

/-- Axial length: supremum of separations. -/
def axialLength (τ : ℝ) : ℝ := sSup (diffs (axialSet τ))

theorem axialSet_eq {τ : ℝ} (hτ : 0 < τ) : axialSet τ = (τ ^ expD) • (gz '' axisLevel) := by
  ext z
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine Set.mem_smul_set.mpr ⟨gz η, ⟨η, hη, rfl⟩, ?_⟩
    show τ ^ expD • gz η = zpos τ η
    rw [smul_eq_mul, zpos_eq hτ (abs_lt_one_of_level hη)]
  · intro hz
    obtain ⟨y, ⟨η, hη, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hz
    refine ⟨η, hη, ?_⟩
    show zpos τ η = τ ^ expD • gz η
    rw [smul_eq_mul, zpos_eq hτ (abs_lt_one_of_level hη)]

theorem diffs_smul {c : ℝ} (hc : 0 ≤ c) (S : Set ℝ) : diffs (c • S) = c • diffs S := by
  ext x
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', rfl⟩ := Set.mem_smul_set.mp ha
    obtain ⟨b', hb', rfl⟩ := Set.mem_smul_set.mp hb
    refine Set.mem_smul_set.mpr ⟨|a' - b'|, ⟨a', ha', b', hb', rfl⟩, ?_⟩
    simp only [smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  · intro hx
    obtain ⟨y, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hx
    refine ⟨c • a, Set.smul_mem_smul_set ha, c • b, Set.smul_mem_smul_set hb, ?_⟩
    simp only [smul_eq_mul]
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]

theorem axialLength_eq {τ : ℝ} (hτ : 0 < τ) :
    axialLength τ = τ ^ expD * sSup (diffs (gz '' axisLevel)) := by
  have hc : 0 ≤ τ ^ expD := (Real.rpow_pos_of_pos hτ _).le
  unfold axialLength
  rw [axialSet_eq hτ, diffs_smul hc, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

/-- **Exact scaling of the on-axis length.** -/
theorem axialLength_scaling {τ : ℝ} (hτ : 0 < τ) : axialLength τ = τ ^ expD * axialLength 1 := by
  rw [axialLength_eq hτ, axialLength_eq one_pos, Real.one_rpow, one_mul]

theorem gz_bounds {η : ℝ} (hη : η ∈ axisLevel) :
    0 < gz η ∧ gz η ≤ ((39 / 400 : ℝ) ^ expD)⁻¹ := by
  obtain ⟨h0, h1⟩ := axisLevel_subset hη
  have hb : 39 / 400 ≤ 1 - η ^ 2 := by nlinarith
  have hc : 0 < (39 / 400 : ℝ) ^ expD := Real.rpow_pos_of_pos (by norm_num) _
  have hp : (39 / 400 : ℝ) ^ expD ≤ (1 - η ^ 2) ^ expD :=
    Real.rpow_le_rpow (by norm_num) hb expD_pos.le
  have hq : 0 < (1 - η ^ 2) ^ expD := lt_of_lt_of_le hc hp
  refine ⟨div_pos h0 hq, ?_⟩
  unfold gz
  rw [div_le_iff₀ hq]
  calc η ≤ 1 := by linarith
    _ = ((39 / 400 : ℝ) ^ expD)⁻¹ * (39 / 400 : ℝ) ^ expD := (inv_mul_cancel₀ hc.ne').symm
    _ ≤ ((39 / 400 : ℝ) ^ expD)⁻¹ * (1 - η ^ 2) ^ expD :=
      mul_le_mul_of_nonneg_left hp (inv_nonneg.mpr hc.le)

theorem diffs_bdd : BddAbove (diffs (gz '' axisLevel)) := by
  refine ⟨((39 / 400 : ℝ) ^ expD)⁻¹, ?_⟩
  rintro x ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  obtain ⟨ha0, ha1⟩ := gz_bounds ha
  obtain ⟨hb0, hb1⟩ := gz_bounds hb
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem gz_lt : gz (3 / 5) < gz (7 / 10) := by
  have e1 : (1 : ℝ) - (3 / 5) ^ 2 = 16 / 25 := by norm_num
  have e2 : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have h1 : (51 / 100 : ℝ) ^ expD ≤ (16 / 25 : ℝ) ^ expD :=
    Real.rpow_le_rpow (by norm_num) (by norm_num) expD_pos.le
  have h0 : 0 < (51 / 100 : ℝ) ^ expD := Real.rpow_pos_of_pos (by norm_num) _
  have h0' : 0 < (16 / 25 : ℝ) ^ expD := Real.rpow_pos_of_pos (by norm_num) _
  unfold gz
  rw [e1, e2, div_lt_div_iff₀ h0' h0]
  linarith

/-- **The on-axis length is positive.** -/
theorem axialLength_one_pos : 0 < axialLength 1 := by
  rw [axialLength_eq one_pos, Real.one_rpow, one_mul]
  have hmem : |gz (7 / 10) - gz (3 / 5)| ∈ diffs (gz '' axisLevel) :=
    ⟨gz (7 / 10), ⟨7 / 10, ref_mem, rfl⟩, gz (3 / 5), ⟨3 / 5, second_mem, rfl⟩, rfl⟩
  have hpos : 0 < |gz (7 / 10) - gz (3 / 5)| := abs_pos.mpr (sub_ne_zero.mpr gz_lt.ne')
  exact lt_of_lt_of_le hpos (le_csSup diffs_bdd hmem)

/-- **Leading on-axis length.** The physical axial extent of the leading
superlevel set `{u_z ≥ (4/5)·c_ref·τ^(-A)}` on the axis at time `1 - τ` is
`Z·τ^D` with `Z = axialLength 1 > 0`. -/
theorem leading_axis_length :
    0 < axialLength 1 ∧ ∀ τ : ℝ, 0 < τ → axialLength τ = τ ^ expD * axialLength 1 :=
  ⟨axialLength_one_pos, fun _ hτ => axialLength_scaling hτ⟩

end GEMLANS.AxisLevelBridge
