import GEMLANS.LevelAverageBridge

/-!
# GEMLA-NS Axis Band Bridge — WP1b (pointwise part) of the G4 closure plan

`AxisLimitBridge` proves the on-axis length limit `ℓ_z/τ^D → Z_ℓ` at the single
level `s₀ = (4/5) c_ref`. This module proves it at every level
`s ∈ [(4/5) c_ref, (9/10) c_ref]`, the band of Theorem 5.8, and compares the
on-axis length with the feature's axial extent at the same level.

* **Two fixed members** (`mem_threeQuarters`, `mem_thirteenTwentieths`): `3/4` and
  `13/20` lie in `{F ≥ s}` for every `s ≤ (9/10) c_ref`. They replace the points
  `4/5` and `3/5` of `AxisLimitBridge`, and keep the extreme points of the set on
  the two monotone branches of `F` for the whole band.
* **Continuity of the leading length** (`Z_continuity_at`) and **finite-`τ`
  bounds** (`length_bounds_at`) at every level of the band; the proofs are
  those of `AxisLimitBridge.Z_continuity` and
  `AxisSandwichBridge.windowed_length_bounds` with the level as a parameter.
* **Limit** (`axis_length_limit_at`): `0 < Z(s)` and `ℓ_z(s)/τ^D → Z(s)`.
* **Band levels** (`kap_band`, `selected_axis_band_limit`): the feature's level
  parameter `j ∈ [j_A, j_top]` has threshold `κ_j τ^(−A)` with
  `(4/5) c_ref ≤ κ_j ≤ (9/10) c_ref`; the on-axis set at the same threshold has
  `ℓ_z/τ^D → Z(κ_j)`.
* **Same-level comparison** (`same_level_axial_ratio`): for every band level
  outside the countable set of Theorem 5.7, `ℓ_z^axis/ℓ_z^𝒮 → Z(κ_j)/L_z`.

The band average of the on-axis length is a separate step.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisBandBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisLevelBridge
open AxisSandwichBridge
open AxisLimitBridge

theorem div_ratio {a b t : ℝ} (ht : t ≠ 0) : a / t / (b / t) = a / b := by
  rw [div_div_eq_mul_div, div_mul_cancel₀ a ht]

/-! ## Two members of every level set of the band -/

theorem mem_threeQuarters {s : ℝ} (hs : s ≤ 9 / 10 * cref) : (3 / 4 : ℝ) ∈ Lset s := by
  refine ⟨by norm_num, ?_⟩
  have e1 : (1 : ℝ) - (3 / 4) ^ 2 = 7 / 16 := by norm_num
  have e2 : (4 : ℝ) * (3 / 4) = 3 := by norm_num
  have hF : Fax (3 / 4) = (7 / 16 : ℝ) ^ expA * (3 + jA) := by
    unfold Fax
    rw [e1, e2]
  have hsplit : (7 / 16 : ℝ) ^ expA = (175 / 204 : ℝ) ^ expA * (51 / 100 : ℝ) ^ expA := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 175 / 204) (by norm_num : (0 : ℝ) ≤ 51 / 100)]
    norm_num
  have hr : (175 / 204 : ℝ) ≤ (175 / 204 : ℝ) ^ expA := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 175 / 204)
      (by norm_num) expA_le
    rwa [Real.rpow_one] at h
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  have hj := j_le
  have hj0 := j_pos
  rw [cref_eq] at hs
  show s ≤ Fax (3 / 4)
  rw [hF, hsplit]
  have h3 := mul_le_mul_of_nonneg_right hr
    (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ 3 + jA))
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 91 / 1700 - 43 / 1020 * jA)]

theorem mem_thirteenTwentieths {s : ℝ} (hs : s ≤ 9 / 10 * cref) : (13 / 20 : ℝ) ∈ Lset s := by
  refine ⟨by norm_num, ?_⟩
  have e1 : (1 : ℝ) - (13 / 20) ^ 2 = 231 / 400 := by norm_num
  have e2 : (4 : ℝ) * (13 / 20) = 13 / 5 := by norm_num
  have hF : Fax (13 / 20) = (231 / 400 : ℝ) ^ expA * (13 / 5 + jA) := by
    unfold Fax
    rw [e1, e2]
  have hsplit : (231 / 400 : ℝ) ^ expA = (231 / 204 : ℝ) ^ expA * (51 / 100 : ℝ) ^ expA := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 231 / 204) (by norm_num : (0 : ℝ) ≤ 51 / 100)]
    norm_num
  have hr : (1 : ℝ) ≤ (231 / 204 : ℝ) ^ expA :=
    Real.one_le_rpow (by norm_num) expA_pos.le
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  have hj := j_le
  have hj0 := j_pos
  rw [cref_eq] at hs
  show s ≤ Fax (13 / 20)
  rw [hF, hsplit]
  have h3 := mul_le_mul_of_nonneg_right hr
    (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ 13 / 5 + jA))
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 2 / 25 + 1 / 10 * jA)]

theorem levLength_pos_at {s : ℝ} (hs1 : 4 / 5 * cref ≤ s) (hs2 : s ≤ 9 / 10 * cref) :
    0 < levLength s := by
  have hc := cref_pos
  have h1 : (3 / 4 : ℝ) ∈ Lset s := mem_threeQuarters hs2
  have h2 : (13 / 20 : ℝ) ∈ Lset s := mem_thirteenTwentieths hs2
  have hmem : |gz (3 / 4) - gz (13 / 20)| ∈ diffs (gz '' Lset s) :=
    ⟨gz (3 / 4), ⟨3 / 4, h1, rfl⟩, gz (13 / 20), ⟨13 / 20, h2, rfl⟩, rfl⟩
  have hlt' := SingleFeatureLimitBridge.gzFn_lt (η₁ := (13 / 20 : ℝ)) (η₂ := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  have hlt : gz (13 / 20) < gz (3 / 4) := hlt'
  have hpos : 0 < |gz (3 / 4) - gz (13 / 20)| := abs_pos.mpr (sub_ne_zero.mpr hlt.ne')
  exact lt_of_lt_of_le hpos
    (le_csSup (diffs_bdd_of_subset (Lset_subset (by linarith))) hmem)

/-! ## Continuity of the leading length at every level of the band -/

theorem Z_continuity_at {s : ℝ} (hs1 : 4 / 5 * cref ≤ s) (hs2 : s ≤ 9 / 10 * cref)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 * cref ∧
      levLength (s - δ) ≤ levLength s + ε ∧
      levLength s - ε ≤ levLength (s + δ) := by
  have hc := cref_pos
  have hcg := cref_ge
  have hj := j_le
  have hj0 := j_pos
  have hs7 : 7 / 10 * cref ≤ s := by linarith
  have h65 : (13 / 20 : ℝ) ∈ Lset s := mem_thirteenTwentieths hs2
  have h75 : (3 / 4 : ℝ) ∈ Lset s := mem_threeQuarters hs2
  have hne : (Lset s).Nonempty := ⟨_, h75⟩
  obtain ⟨p, hpG⟩ := (Lset_compact s).exists_isGreatest hne
  obtain ⟨m, hmL⟩ := (Lset_compact s).exists_isLeast hne
  have hp := hpG.1
  have hm := hmL.1
  have hp8 : 3 / 4 ≤ p := hpG.2 h75
  have hm6 : m ≤ 13 / 20 := hmL.2 h65
  obtain ⟨hp0, hp1⟩ := Lset_subset hs7 hp
  obtain ⟨hm0, hm1⟩ := Lset_subset hs7 hm
  have hpF : s ≤ Fax p := hp.2
  have hmF : s ≤ Fax m := hm.2
  -- the leading length at `s` is `gz p - gz m`
  have hZ0 : levLength s = gz p - gz m := by
    have hmp : m ≤ p := hmL.2 hp
    have hgmp : gz m ≤ gz p := gz_le hm0.le hmp (by linarith)
    unfold levLength
    apply le_antisymm
    · apply csSup_le (diffs_nonempty (hne.image _))
      rintro x ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      have hu1 : m ≤ u := hmL.2 hu
      have hu2 : u ≤ p := hpG.2 hu
      have hw1 : m ≤ w := hmL.2 hw
      have hw2 : w ≤ p := hpG.2 hw
      have a1 := gz_le hm0.le hu1 (by linarith)
      have a2 := gz_le (by linarith) hu2 (by linarith)
      have a3 := gz_le hm0.le hw1 (by linarith)
      have a4 := gz_le (by linarith) hw2 (by linarith)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · have hb := diffs_bdd_of_subset (Lset_subset hs7)
      have hmem : |gz p - gz m| ∈ diffs (gz '' Lset s) :=
        ⟨gz p, ⟨p, hp, rfl⟩, gz m, ⟨m, hm, rfl⟩, rfl⟩
      have h := le_csSup hb hmem
      rwa [abs_of_nonneg (sub_nonneg.mpr hgmp)] at h
  -- continuity of `gz` at the extreme points
  have hbp : 0 < 1 - p ^ 2 := by nlinarith
  have hbm : 0 < 1 - m ^ 2 := by nlinarith
  obtain ⟨ρp, hρp, hcp⟩ :=
    Metric.continuousAt_iff.mp (gz_continuousAt hbp) (ε / 2) (by linarith)
  obtain ⟨ρm, hρm, hcm⟩ :=
    Metric.continuousAt_iff.mp (gz_continuousAt hbm) (ε / 2) (by linarith)
  obtain ⟨e, he0, he1, he2, he3, he4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ρp / 2 ∧ e ≤ ρm / 2 ∧
      e ≤ 1 / 40 ∧ e ≤ m / 2 :=
    ⟨min (min (ρp / 2) (ρm / 2)) (min (1 / 40) (m / 2)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have gp_up : gz (p + e) < gz p + ε / 2 := by
    have h := hcp (show dist (p + e) p < ρp by
      rw [Real.dist_eq, show p + e - p = e by ring, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have gp_dn : gz p - ε / 2 < gz (p - e) := by
    have h := hcp (show dist (p - e) p < ρp by
      rw [Real.dist_eq, show p - e - p = -e by ring, abs_neg, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have gm_up : gz (m + e) < gz m + ε / 2 := by
    have h := hcm (show dist (m + e) m < ρm by
      rw [Real.dist_eq, show m + e - m = e by ring, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have gm_dn : gz m - ε / 2 < gz (m - e) := by
    have h := hcm (show dist (m - e) m < ρm by
      rw [Real.dist_eq, show m - e - m = -e by ring, abs_neg, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  -- strict values at the four test points
  have hFp' : Fax p < Fax (p - e) :=
    Fax_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hFm' : Fax m < Fax (m + e) :=
    Fax_strictMonoOn ⟨hm0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hFa : Fax (m - e) < s := by
    by_contra h
    have hmem : m - e ∈ Lset s := ⟨⟨by linarith, by linarith⟩, not_lt.mp h⟩
    have := hmL.2 hmem
    linarith
  have hFb : Fax (p + e) < s := by
    by_contra h
    have hmem : p + e ∈ Lset s := ⟨⟨by linarith, by linarith⟩, not_lt.mp h⟩
    have := hpG.2 hmem
    linarith
  obtain ⟨δ, hδ0, hδa, hδb, hδp, hδm, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ ≤ s - Fax (m - e) ∧ δ ≤ s - Fax (p + e) ∧
      δ ≤ Fax (p - e) - s ∧ δ ≤ Fax (m + e) - s ∧
      δ ≤ 1 / 10 * cref :=
    ⟨min (min (min (s - Fax (m - e)) (s - Fax (p + e)))
        (min (Fax (p - e) - s) (Fax (m + e) - s))) (1 / 10 * cref),
      lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
        (by linarith),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      min_le_right _ _⟩
  refine ⟨δ, hδ0, hδc, ?_, ?_⟩
  · -- upper: the set at level `s - δ` lies in `[m - e, p + e]`
    have hsub : Lset (s - δ) ⊆ Icc (m - e) (p + e) := by
      rintro η ⟨⟨h1, h2⟩, hF⟩
      constructor
      · by_contra hlt
        have hlt' : η < m - e := not_le.mp hlt
        by_cases h0 : η ≤ 0
        · have := Fax_le_j h1 h0
          linarith
        · have hlt2 : Fax η < Fax (m - e) :=
            Fax_strictMonoOn ⟨(not_le.mp h0).le, by linarith⟩ ⟨by linarith, by linarith⟩ hlt'
          linarith
      · by_contra hlt
        have hlt' : p + e < η := not_le.mp hlt
        have hlt2 : Fax η < Fax (p + e) :=
          Fax_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ hlt'
        linarith
    have hne' : (Lset (s - δ)).Nonempty :=
      ⟨_, Lset_anti (by linarith) h75⟩
    rw [hZ0]
    unfold levLength
    apply csSup_le (diffs_nonempty (hne'.image _))
    rintro x ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨hu1, hu2⟩ := hsub hu
    obtain ⟨hw1, hw2⟩ := hsub hw
    have a1 := gz_le (by linarith) hu1 (by linarith)
    have a2 := gz_le (by linarith) hu2 (by linarith)
    have a3 := gz_le (by linarith) hw1 (by linarith)
    have a4 := gz_le (by linarith) hw2 (by linarith)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · -- lower: `p - e` and `m + e` lie in the set at level `s + δ`
    have hmem1 : p - e ∈ Lset (s + δ) := ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hmem2 : m + e ∈ Lset (s + δ) := ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hb := diffs_bdd_of_subset (Lset_subset (by linarith : 7 / 10 * cref ≤ s + δ))
    have hmem : |gz (p - e) - gz (m + e)| ∈ diffs (gz '' Lset (s + δ)) :=
      ⟨gz (p - e), ⟨p - e, hmem1, rfl⟩, gz (m + e), ⟨m + e, hmem2, rfl⟩, rfl⟩
    have h := le_csSup hb hmem
    rw [hZ0]
    unfold levLength
    linarith [le_abs_self (gz (p - e) - gz (m + e))]

/-! ## Finite-time bounds and the limit at every level of the band -/

theorem length_bounds_at {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {s : ℝ} (hs1 : 4 / 5 * cref ≤ s) (hs2 : s ≤ 9 / 10 * cref)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1 / 10) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₁ →
      τ ^ expD * levLength (s + δ * cref) ≤ selLength a τ s ∧
      selLength a τ s ≤ τ ^ expD * levLength (s - δ * cref) := by
  obtain ⟨B, hB, τ₀, hτ₀, herr⟩ := sel_error ha
  have hc := cref_pos
  obtain ⟨τ₂, hτ₂, hsmall⟩ := eps_small hB (mul_pos hδ hc)
  refine ⟨min τ₀ τ₂, lt_min hτ₀ hτ₂, fun τ hτ hτ1 => ?_⟩
  have hεb : ∀ η : ℝ, |η| ≤ ηc → |Fsel a τ η - Fax η| ≤ δ * cref := fun η hη =>
    (herr τ η hτ (lt_of_lt_of_le hτ1 (min_le_left _ _)) hη).trans
      (hsmall τ hτ (lt_of_lt_of_le hτ1 (min_le_right _ _)))
  have hδc : δ * cref ≤ 1 / 10 * cref := mul_le_mul_of_nonneg_right hδ1 hc.le
  have hs : 7 / 10 * cref ≤ s := by linarith
  have hlow : Lset (s + δ * cref) ⊆ Esel a τ s := sandwich_lower (mul_pos hδ hc).le hεb hs
  have hup : Esel a τ s ⊆ Lset (s - δ * cref) := sandwich_upper hεb
  have hLm : Lset (s - δ * cref) ⊆ Ioo 0 (19 / 20) := Lset_subset (by linarith)
  have hE : Esel a τ s ⊆ Ioo 0 (19 / 20) := hup.trans hLm
  have hmem : (7 / 10 : ℝ) ∈ Lset (s + δ * cref) := ref_in (by linarith)
  have hE1 : ∀ η ∈ Esel a τ s, |η| < 1 := fun η hη => by
    obtain ⟨h0, h1⟩ := hE hη
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hc' : 0 ≤ τ ^ expD := (Real.rpow_pos_of_pos hτ _).le
  refine ⟨?_, ?_⟩
  · unfold selLength levLength
    rw [length_image hτ hE1]
    exact mul_le_mul_of_nonneg_left (sup_mono hlow hE ⟨_, hmem⟩) hc'
  · unfold selLength levLength
    rw [length_image hτ hE1]
    exact mul_le_mul_of_nonneg_left (sup_mono hup hLm ⟨_, hlow hmem⟩) hc'

/-- **On-axis length at every level of the band.** For
`s ∈ [(4/5) c_ref, (9/10) c_ref]`, `Z(s) > 0` and the windowed on-axis length at
level `s`, divided by `τ^D`, tends to `Z(s)`. -/
theorem axis_length_limit_at {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {s : ℝ} (hs1 : 4 / 5 * cref ≤ s) (hs2 : s ≤ 9 / 10 * cref) :
    0 < levLength s ∧
      Tendsto (fun τ => selLength a τ s / τ ^ expD) (𝓝[>] 0) (𝓝 (levLength s)) := by
  refine ⟨levLength_pos_at hs1 hs2, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δz, hδz0, hδzc, hup, hlow⟩ := Z_continuity_at hs1 hs2 (half_pos hε)
  have hc := cref_pos
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δz / cref := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact div_pos hδz0 hc
  have hd1 : d ≤ 1 / 10 := by rw [hd, div_le_iff₀ hc]; linarith
  obtain ⟨τ₁, hτ₁, hb⟩ := length_bounds_at ha hs1 hs2 hd0 hd1
  refine ⟨τ₁, hτ₁, ?_⟩
  intro τ hτ hdist
  have hτ0 : 0 < τ := hτ
  have hτ1 : τ < τ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0] at hdist
    exact hdist
  obtain ⟨hlo, hhi⟩ := hb τ hτ0 hτ1
  have e1 : d * cref = δz := by rw [hd, div_mul_cancel₀ δz hc.ne']
  rw [e1] at hlo hhi
  have hpow : 0 < τ ^ expD := Real.rpow_pos_of_pos hτ0 _
  have h1 : levLength (s + δz) ≤ selLength a τ s / τ ^ expD := by
    rw [le_div_iff₀ hpow]
    linarith
  have h2 : selLength a τ s / τ ^ expD ≤ levLength (s - δz) := by
    rw [div_le_iff₀ hpow]
    linarith
  rw [Real.dist_eq]
  show |selLength a τ s / τ ^ expD - levLength s| < ε
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-! ## The band levels of the feature -/

/-- The thresholds `κ_j` of the band lie between `(4/5) c_ref` and `(9/10) c_ref`. -/
theorem kap_band {j : ℝ} (hj0 : jA ≤ j) (hj1 : j ≤ 7 / 20 + 9 / 8 * jA) :
    4 / 5 * cref ≤ StageDischargeBridge.kap j ∧ StageDischargeBridge.kap j ≤ 9 / 10 * cref := by
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  rw [cref_eq]
  show 4 / 5 * ((51 / 100 : ℝ) ^ expA * (14 / 5 + jA)) ≤
      4 / 5 * ((51 / 100 : ℝ) ^ expA * (14 / 5 + j)) ∧
    4 / 5 * ((51 / 100 : ℝ) ^ expA * (14 / 5 + j)) ≤
      9 / 10 * ((51 / 100 : ℝ) ^ expA * (14 / 5 + jA))
  constructor <;>
    nlinarith [mul_le_mul_of_nonneg_left hj0 hx0.le, mul_le_mul_of_nonneg_left hj1 hx0.le]

/-- **On-axis length at the feature's band levels.** For every level parameter
`j ∈ [j_A, j_top]`, the on-axis set at the feature's threshold `κ_j τ^(−A)` has
`ℓ_z/τ^D → Z(κ_j) > 0`. -/
theorem selected_axis_band_limit {j : ℝ} (hj0 : LevelAverageBridge.jBot ≤ j)
    (hj1 : j ≤ LevelAverageBridge.jTop) :
    0 < levLength (StageDischargeBridge.kap j) ∧
      Tendsto (fun τ => selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) /
        τ ^ expD) (𝓝[>] 0) (𝓝 (levLength (StageDischargeBridge.kap j))) := by
  obtain ⟨h1, h2⟩ := kap_band hj0 hj1
  exact axis_length_limit_at StageTailBridge.sched_tendsto h1 h2

/-- **Same-level comparison.** For every band level outside the countable set of
Theorem 5.7, the on-axis length and the feature's axial extent at the same
threshold satisfy `ℓ_z^axis/ℓ_z^𝒮 → Z(κ_j)/L_z`. -/
theorem same_level_axial_ratio :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, LevelAverageBridge.jBot ≤ j →
      j ≤ LevelAverageBridge.jTop → j ∉ E →
      ∃ Lz : ℝ, 0 < Lz ∧
        Tendsto (fun τ => SingleFeatureLimitBridge.axExt
            (SelectedFrameBridge.selectedAxial StageTailBridge.sched) j τ /
            τ ^ SingleFeatureLimitBridge.Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) /
            SingleFeatureLimitBridge.axExt
              (SelectedFrameBridge.selectedAxial StageTailBridge.sched) j τ) (𝓝[>] 0)
          (𝓝 (levLength (StageDischargeBridge.kap j) / Lz)) := by
  obtain ⟨E, hE, hlim⟩ := SingleFeatureLimitBridge.selected_single_feature_limit
  refine ⟨E, hE, fun j hj0 hj1 hjE => ?_⟩
  have hjpos : 0 < j := lt_of_lt_of_le LevelAverageBridge.jBot_pos hj0
  have hjhalf : j < 1 / 2 := lt_of_le_of_lt hj1 LevelAverageBridge.jTop_lt_half
  obtain ⟨Lr, Lz, -, hLz, -, hax, -⟩ := hlim j hjpos hjhalf hjE
  obtain ⟨-, haxis⟩ := selected_axis_band_limit hj0 hj1
  have haxis' : Tendsto (fun τ => selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) /
      τ ^ SingleFeatureLimitBridge.Dexp) (𝓝[>] 0)
      (𝓝 (levLength (StageDischargeBridge.kap j))) := haxis
  refine ⟨Lz, hLz, hax, ?_⟩
  have hq : Tendsto (fun τ => selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) /
      τ ^ SingleFeatureLimitBridge.Dexp / (SingleFeatureLimitBridge.axExt
        (SelectedFrameBridge.selectedAxial StageTailBridge.sched) j τ /
          τ ^ SingleFeatureLimitBridge.Dexp)) (𝓝[>] 0)
      (𝓝 (levLength (StageDischargeBridge.kap j) / Lz)) := haxis'.div hax hLz.ne'
  refine hq.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact div_ratio (Real.rpow_pos_of_pos hτ _).ne'

end GEMLANS.AxisBandBridge
