import GEMLANS.AxisLevelBridge

/-!
# GEMLA-NS Axis Sandwich Bridge — Task 1S-g2b

Windowed positive-axis length of the selected field.

At fixed physical time `1 - τ`, write `F_sel(η) = τ^A · u_sel,z` at the on-axis
point of height `η`, and `F(η) = (1 - η²)^A (4η + j)` for the leading profile.

1. `sel_error`: `|F_sel(η) - F(η)| ≤ B·((400/39)τ)^(2h)` for all `|η| ≤ η_c`, from
   the two-sided axial bound of Task 1S-f″ (the factor `(1 - η²)^A ≤ 1`).
2. `Lset_subset`: every leading superlevel set `{F ≥ s}` with `s ≥ (7/10)·c_ref`
   lies in `(0, 19/20)`, strictly inside the window.
3. `sandwich_lower`, `sandwich_upper`:
   `{F ≥ s + ε} ⊆ E_τ(s) ⊆ {F ≥ s - ε}` for the windowed selected set
   `E_τ(s) = {|η| ≤ η_c, F_sel(η) ≥ s}`.
4. `windowed_length_bounds`: for every `0 < δ ≤ 1/10`, for all small `τ`, the
   selected set at level `(4/5)·c_ref` lies in `(0, 19/20)`, contains `7/10`, and
   its physical axial length lies between `τ^D·Z((4/5 + δ)c_ref)` and
   `τ^D·Z((4/5 - δ)c_ref)`, where `Z(s)` is the leading length at level `s`.

Lengths are suprema of separations over the whole set, so the bounds need only
set inclusions. The window restriction `|η| ≤ η_c` is part of the definition of
`E_τ(s)`; by (2) it is never active at these levels.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisSandwichBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisLevelBridge

/-! ## Leading superlevel sets at general levels -/

/-- Leading on-axis superlevel set at level `s`. -/
def Lset (s : ℝ) : Set ℝ := {η | η ∈ Icc (-1 : ℝ) 1 ∧ s ≤ Fax η}

theorem Fax_le_j {η : ℝ} (h1 : -1 ≤ η) (h2 : η ≤ 0) : Fax η ≤ jA := by
  have hb : 0 ≤ 1 - η ^ 2 := by nlinarith
  have hb1 : 1 - η ^ 2 ≤ 1 := by nlinarith
  have hp0 : 0 ≤ (1 - η ^ 2) ^ expA := Real.rpow_nonneg hb _
  have hp1 : (1 - η ^ 2) ^ expA ≤ 1 := Real.rpow_le_one hb hb1 expA_pos.le
  have hj0 := j_pos
  unfold Fax
  by_cases hs : 0 ≤ 4 * η + jA
  · have := mul_le_of_le_one_left hs hp1
    linarith
  · have := mul_nonpos_of_nonneg_of_nonpos hp0 (not_le.mp hs).le
    linarith

theorem Fax_lt_top {η : ℝ} (h1 : 19 / 20 ≤ η) (h2 : η ≤ 1) : Fax η < 7 / 10 * cref := by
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
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 1 / 5 + 13 / 50 * jA)]

/-- **Crossings strictly inside the window.** For every level `s ≥ (7/10)·c_ref`
the leading superlevel set lies in `(0, 19/20)`. -/
theorem Lset_subset {s : ℝ} (hs : 7 / 10 * cref ≤ s) : Lset s ⊆ Ioo 0 (19 / 20) := by
  rintro η ⟨⟨h1, h2⟩, hF⟩
  have hc := cref_ge
  have hj := j_le
  constructor
  · by_contra hc0
    have := Fax_le_j h1 (not_lt.mp hc0)
    linarith
  · by_contra hc1
    have := Fax_lt_top (not_lt.mp hc1) h2
    linarith

theorem Lset_anti {s s' : ℝ} (h : s ≤ s') : Lset s' ⊆ Lset s :=
  fun _ hη => ⟨hη.1, h.trans hη.2⟩

theorem ref_in {s : ℝ} (hs : s ≤ cref) : (7 / 10 : ℝ) ∈ Lset s :=
  ⟨by norm_num, show s ≤ cref from hs⟩

/-! ## The selected field at fixed time on the axis -/

/-- Rescaled selected axial velocity at the fixed-time axis point of height `η`. -/
def Fsel (a : ℕ → ℕ) (τ η : ℝ) : ℝ :=
  τ ^ expA * LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) 0 η) 2

/-- Windowed selected superlevel set at level `s`. -/
def Esel (a : ℕ → ℕ) (τ s : ℝ) : Set ℝ := {η | |η| ≤ ηc ∧ s ≤ Fsel a τ η}

/-- **Uniform error on the axis.** -/
theorem sel_error {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ B : ℝ, 0 < B ∧ ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηc →
      |Fsel a τ η - Fax η| ≤ B * (400 / 39 * τ) ^ (2 * ActualPrimary.h) := by
  obtain ⟨B, hB, τ₀, hτ₀, hP⟩ := AxisStripBridge.fixedTime_selected_axial_bound ha
  refine ⟨B, hB, τ₀, hτ₀, fun τ η hτ hτ0 hη => ?_⟩
  have hb := one_sub_sq_ge hη
  have hb0 : 0 < 1 - η ^ 2 := by linarith
  have hη19 : |η| ≤ 19 / 20 := hη
  obtain ⟨hl, hu⟩ := abs_le.mp hη19
  have hQ := fixedScale_pos hτ hη
  have hQle := fixedScale_le hτ hη
  have hX : (0 : ℝ) ^ 2 / 2 ≤ Xc := by
    rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
    unfold Xc
    linarith [activeLeft_pos]
  have hbd := hP τ η hτ hτ0 hη 0 hX
  rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num, leading_axis ⟨by linarith, by linarith⟩] at hbd
  have hpow : τ ^ expA = (τ / (1 - η ^ 2)) ^ expA * (1 - η ^ 2) ^ expA := by
    rw [← Real.mul_rpow hQ.le hb0.le, div_mul_cancel₀ τ hb0.ne']
  have hkey : Fsel a τ η - Fax η = (1 - η ^ 2) ^ expA *
      ((τ / (1 - η ^ 2)) ^ expA *
          LocalAngularGrowth.selectedVelocity a (windowPoint (τ / (1 - η ^ 2)) 0 η) 2 -
        (4 * η + jA)) := by
    unfold Fsel Fax
    rw [hpow]
    ring
  rw [hkey, abs_mul, abs_of_nonneg (Real.rpow_nonneg hb0.le _)]
  have hp1 : (1 - η ^ 2) ^ expA ≤ 1 :=
    Real.rpow_le_one hb0.le (by nlinarith [sq_nonneg η]) expA_pos.le
  have hQp : (τ / (1 - η ^ 2)) ^ (2 * ActualPrimary.h) ≤ (400 / 39 * τ) ^ (2 * ActualPrimary.h) :=
    Real.rpow_le_rpow hQ.le hQle (by linarith [h_pos])
  calc _ ≤ 1 * (B * (τ / (1 - η ^ 2)) ^ (2 * ActualPrimary.h)) :=
        mul_le_mul hp1 hbd (abs_nonneg _) zero_le_one
    _ ≤ B * (400 / 39 * τ) ^ (2 * ActualPrimary.h) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left hQp hB.le

/-- The error is eventually below any positive tolerance. -/
theorem eps_small {B e : ℝ} (hB : 0 < B) (he : 0 < e) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      B * (400 / 39 * τ) ^ (2 * ActualPrimary.h) ≤ e := by
  have hp : 0 < 2 * ActualPrimary.h := by linarith [h_pos]
  have heB : 0 < e / B := div_pos he hB
  have hr0 : 0 < (e / B) ^ (2 * ActualPrimary.h)⁻¹ := Real.rpow_pos_of_pos heB _
  refine ⟨39 / 400 * (e / B) ^ (2 * ActualPrimary.h)⁻¹, mul_pos (by norm_num) hr0,
    fun τ hτ hτ1 => ?_⟩
  have h1 : (400 / 39 * τ) ^ (2 * ActualPrimary.h) ≤
      ((e / B) ^ (2 * ActualPrimary.h)⁻¹) ^ (2 * ActualPrimary.h) :=
    Real.rpow_le_rpow (by linarith) (by linarith) hp.le
  rw [Real.rpow_inv_rpow heB.le hp.ne'] at h1
  calc B * (400 / 39 * τ) ^ (2 * ActualPrimary.h) ≤ B * (e / B) :=
        mul_le_mul_of_nonneg_left h1 hB.le
    _ = e := by field_simp

/-! ## The sandwich -/

theorem sandwich_lower {a : ℕ → ℕ} {τ ε s : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ η : ℝ, |η| ≤ ηc → |Fsel a τ η - Fax η| ≤ ε) (hs : 7 / 10 * cref ≤ s) :
    Lset (s + ε) ⊆ Esel a τ s := by
  intro η hη
  obtain ⟨h0, h1⟩ := Lset_subset (by linarith) hη
  have hw : |η| ≤ ηc := by
    show |η| ≤ 19 / 20
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  refine ⟨hw, ?_⟩
  have := (abs_le.mp (herr η hw)).1
  linarith [hη.2]

theorem sandwich_upper {a : ℕ → ℕ} {τ ε s : ℝ}
    (herr : ∀ η : ℝ, |η| ≤ ηc → |Fsel a τ η - Fax η| ≤ ε) :
    Esel a τ s ⊆ Lset (s - ε) := by
  rintro η ⟨hw, hF⟩
  have hη19 : |η| ≤ 19 / 20 := hw
  obtain ⟨hl, hu⟩ := abs_le.mp hη19
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have := (abs_le.mp (herr η hw)).2
  linarith

/-! ## Lengths -/

/-- Selected windowed axial length at level `s`, time `1 - τ`. -/
def selLength (a : ℕ → ℕ) (τ s : ℝ) : ℝ := sSup (diffs (zpos τ '' Esel a τ s))

/-- Leading axial length at level `s`, time `1` (that is, `τ = 1`). -/
def levLength (s : ℝ) : ℝ := sSup (diffs (gz '' Lset s))

theorem image_zpos {τ : ℝ} (hτ : 0 < τ) {S : Set ℝ} (hS : ∀ η ∈ S, |η| < 1) :
    zpos τ '' S = (τ ^ expD) • (gz '' S) := by
  ext z
  constructor
  · rintro ⟨η, hη, rfl⟩
    refine Set.mem_smul_set.mpr ⟨gz η, ⟨η, hη, rfl⟩, ?_⟩
    rw [smul_eq_mul, zpos_eq hτ (hS η hη)]
  · intro hz
    obtain ⟨y, ⟨η, hη, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hz
    refine ⟨η, hη, ?_⟩
    rw [smul_eq_mul, zpos_eq hτ (hS η hη)]

theorem length_image {τ : ℝ} (hτ : 0 < τ) {S : Set ℝ} (hS : ∀ η ∈ S, |η| < 1) :
    sSup (diffs (zpos τ '' S)) = τ ^ expD * sSup (diffs (gz '' S)) := by
  have hc : 0 ≤ τ ^ expD := (Real.rpow_pos_of_pos hτ _).le
  rw [image_zpos hτ hS, diffs_smul hc, Real.sSup_smul_of_nonneg hc, smul_eq_mul]

theorem diffs_mono {S T : Set ℝ} (h : S ⊆ T) : diffs S ⊆ diffs T := by
  rintro x ⟨p, hp, q, hq, rfl⟩
  exact ⟨p, h hp, q, h hq, rfl⟩

theorem diffs_nonempty {S : Set ℝ} (h : S.Nonempty) : (diffs S).Nonempty := by
  obtain ⟨p, hp⟩ := h
  exact ⟨|p - p|, p, hp, p, hp, rfl⟩

theorem gz_bound {η : ℝ} (hη : η ∈ Ioo (0 : ℝ) (19 / 20)) :
    0 < gz η ∧ gz η ≤ ((39 / 400 : ℝ) ^ expD)⁻¹ := by
  obtain ⟨h0, h1⟩ := hη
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

theorem diffs_bdd_of_subset {S : Set ℝ} (hS : S ⊆ Ioo 0 (19 / 20)) :
    BddAbove (diffs (gz '' S)) := by
  refine ⟨((39 / 400 : ℝ) ^ expD)⁻¹, ?_⟩
  rintro x ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
  obtain ⟨hp0, hp1⟩ := gz_bound (hS hp)
  obtain ⟨hq0, hq1⟩ := gz_bound (hS hq)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

theorem sup_mono {S T : Set ℝ} (hST : S ⊆ T) (hT : T ⊆ Ioo 0 (19 / 20)) (hS : S.Nonempty) :
    sSup (diffs (gz '' S)) ≤ sSup (diffs (gz '' T)) :=
  csSup_le_csSup (diffs_bdd_of_subset hT) (diffs_nonempty (hS.image _))
    (diffs_mono (Set.image_mono hST))

/-! ## The windowed length theorem -/

/-- **Windowed positive-axis length of the selected field.** For every
`0 < δ ≤ 1/10`, for all sufficiently small `τ`, the windowed selected superlevel
set at level `(4/5)·c_ref` lies strictly inside the window (in `(0, 19/20)`),
contains `7/10`, and its physical axial length at time `1 - τ` satisfies
`τ^D·Z((4/5 + δ)c_ref) ≤ ℓ ≤ τ^D·Z((4/5 - δ)c_ref)`. -/
theorem windowed_length_bounds {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      Esel a τ (4 / 5 * cref) ⊆ Ioo 0 (19 / 20) ∧
      (7 / 10 : ℝ) ∈ Esel a τ (4 / 5 * cref) ∧
      τ ^ expD * levLength ((4 / 5 + δ) * cref) ≤ selLength a τ (4 / 5 * cref) ∧
      selLength a τ (4 / 5 * cref) ≤ τ ^ expD * levLength ((4 / 5 - δ) * cref) := by
  obtain ⟨B, hB, τ₀, hτ₀, herr⟩ := sel_error ha
  have hc := cref_pos
  obtain ⟨τ₂, hτ₂, hsmall⟩ := eps_small hB (mul_pos hδ hc)
  refine ⟨min τ₀ τ₂, lt_min hτ₀ hτ₂, fun τ hτ hτ1 => ?_⟩
  have hεb : ∀ η : ℝ, |η| ≤ ηc → |Fsel a τ η - Fax η| ≤ δ * cref := fun η hη =>
    (herr τ η hτ (lt_of_lt_of_le hτ1 (min_le_left _ _)) hη).trans
      (hsmall τ hτ (lt_of_lt_of_le hτ1 (min_le_right _ _)))
  have hs : 7 / 10 * cref ≤ 4 / 5 * cref := by linarith
  have hplus : (4 / 5 + δ) * cref = 4 / 5 * cref + δ * cref := by ring
  have hminus : (4 / 5 - δ) * cref = 4 / 5 * cref - δ * cref := by ring
  have hlow : Lset ((4 / 5 + δ) * cref) ⊆ Esel a τ (4 / 5 * cref) := by
    rw [hplus]
    exact sandwich_lower (mul_pos hδ hc).le hεb hs
  have hup : Esel a τ (4 / 5 * cref) ⊆ Lset ((4 / 5 - δ) * cref) := by
    rw [hminus]
    exact sandwich_upper hεb
  have hLm : Lset ((4 / 5 - δ) * cref) ⊆ Ioo 0 (19 / 20) :=
    Lset_subset (by nlinarith)
  have hE : Esel a τ (4 / 5 * cref) ⊆ Ioo 0 (19 / 20) := hup.trans hLm
  have hLp : Lset ((4 / 5 + δ) * cref) ⊆ Ioo 0 (19 / 20) :=
    Lset_subset (by nlinarith)
  have hmem : (7 / 10 : ℝ) ∈ Lset ((4 / 5 + δ) * cref) := ref_in (by nlinarith)
  have hE1 : ∀ η ∈ Esel a τ (4 / 5 * cref), |η| < 1 := fun η hη => by
    obtain ⟨h0, h1⟩ := hE hη
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc' : 0 ≤ τ ^ expD := (Real.rpow_pos_of_pos hτ _).le
  refine ⟨hE, hlow hmem, ?_, ?_⟩
  · unfold selLength levLength
    rw [length_image hτ hE1]
    exact mul_le_mul_of_nonneg_left (sup_mono hlow hE ⟨_, hmem⟩) hc'
  · unfold selLength levLength
    rw [length_image hτ hE1]
    exact mul_le_mul_of_nonneg_left (sup_mono hup hLm ⟨_, hlow hmem⟩) hc'

end GEMLANS.AxisSandwichBridge
