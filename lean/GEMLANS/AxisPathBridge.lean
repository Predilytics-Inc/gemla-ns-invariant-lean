import GEMLANS.AxisBandAverageBridge
import GEMLANS.LeiRenAxisBridge

/-!
# GEMLA-NS Axis Path Bridge — WP1c of the G4 closure plan

A conditional statement relating the single feature of Theorem 5.7 to the
on-axis superlevel set of Theorem 5.3.

* **Hypothesis** (`HPath j`): along the chart segment `{(X, 7/10) : 0 ≤ X ≤ R_m}`,
  which joins the axis to the anchor `(R_m, 7/10)`, the actual leading coefficient
  is at least the level `κ_j (1 − (7/10)²)^(−A)`. It is a property of the leading
  profile alone and is monotone in the level (`HPath_anti`).
* **The on-axis set is an interval** (`Lset_between`): by log-concavity of
  `F(η) = (1 − η²)^A (4η + j_A)`, reusing `LeiRenAxisBridge.logProfile_concaveOn`
  with `δ = 2A − 1`. At the levels of the band it lies below `η = 9/10`
  (`Lset_lt_nine`), hence inside every admissible chart box.
* **Chart statement** (`axis_sub_limComp`, `levLength_le_eZ`): under `HPath j`, the
  on-axis interval at level `κ_j` lies in the limit component through the anchor,
  so `Z(κ_j) ≤ e_Z(j)`.
* **Physical statements**:
  - `axis_in_feature_of_close`: for small `τ`, the on-axis points of the level set
    at `κ_{j+δ}`, among them the point at chart height `7/10`, lie in the
    physical component through the anchor at level `j`.
  - `axis_le_feature_of_close`, `selected_feature_axis_comparison`: at every level
    of the band where the feature's rescaled axial extent converges (all levels
    outside a countable set), its limit `L_z` satisfies `L_z ≥ Z_ℓ`, with `Z_ℓ` the
    limit of the on-axis length at the same level.
  - `band_axis_le_feature`: the band-averaged ratio `⟨Z_ℓ⟩ / ⟨L_z⟩` of Theorem 5.8's
    band is at most `1`, with no level excluded.

The hypothesis is used at a level `j' > j`, that is, with a margin in the level.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge GEMLANS.StageDischargeBridge GEMLANS.CycleWaveVelocityBridge
  GEMLANS.MeanStreamVelocityBridge GEMLANS.RawFeatureBridge GEMLANS.SingleFeatureLimitBridge

namespace GEMLANS.AxisPathBridge

/-! ## The on-axis profile is log-concave -/

theorem Fax_eq (η : ℝ) :
    AxisLevelBridge.Fax η =
      LeiRenAxisBridge.axisProfile (2 * AxisLevelBridge.expA - 1) AxisLevelBridge.jA η := by
  unfold AxisLevelBridge.Fax LeiRenAxisBridge.axisProfile
  rw [show (1 + (2 * AxisLevelBridge.expA - 1)) / 2 = AxisLevelBridge.expA by ring]

/-- Superlevel sets of the on-axis profile at levels `≥ (7/10) c_ref` are intervals. -/
theorem Lset_between {s x y m : ℝ} (hs : 7 / 10 * AxisLevelBridge.cref ≤ s)
    (hx : x ∈ AxisSandwichBridge.Lset s) (hy : y ∈ AxisSandwichBridge.Lset s)
    (hxm : x ≤ m) (hmy : m ≤ y) : m ∈ AxisSandwichBridge.Lset s := by
  have hc := AxisLevelBridge.cref_pos
  have hs0 : 0 < s := by linarith
  have hA := AxisLevelBridge.expA_pos
  have hj0 := AxisLevelBridge.j_pos
  have hj1 := AxisLevelBridge.j_le
  have hxI := AxisSandwichBridge.Lset_subset hs hx
  have hyI := AxisSandwichBridge.Lset_subset hs hy
  have hδ : (-1 : ℝ) ≤ 2 * AxisLevelBridge.expA - 1 := by linarith
  have hV := ((LeiRenAxisBridge.logProfile_concaveOn (j₀ := AxisLevelBridge.jA) hδ
    (by linarith)).convex_ge (Real.log s)).ordConnected
  have hmem : ∀ z, z ∈ AxisSandwichBridge.Lset s → z ∈ Ioo (0 : ℝ) (19 / 20) →
      z ∈ {w | w ∈ Ioo (-AxisLevelBridge.jA / 4) 1 ∧
        Real.log s ≤
          LeiRenAxisBridge.logProfile (2 * AxisLevelBridge.expA - 1) AxisLevelBridge.jA w} := by
    intro z hz hzI
    refine ⟨⟨by linarith [hzI.1], by linarith [hzI.2]⟩, ?_⟩
    rw [← LeiRenAxisBridge.log_axisProfile (δ := 2 * AxisLevelBridge.expA - 1)
      (j₀ := AxisLevelBridge.jA) (Z := z) (by linarith [hzI.2]) (by linarith [hzI.1])
      (by linarith [hzI.1]), ← Fax_eq]
    exact Real.log_le_log hs0 hz.2
  have hmV := hV.out (hmem x hx hxI) (hmem y hy hyI) ⟨hxm, hmy⟩
  have hm0 : 0 < m := by linarith [hxI.1]
  have hm1 : m < 19 / 20 := by linarith [hyI.2]
  have hFpos : 0 < AxisLevelBridge.Fax m := by
    rw [Fax_eq]
    exact LeiRenAxisBridge.axisProfile_pos (by nlinarith) (by linarith)
  refine ⟨⟨by linarith, by linarith⟩, ?_⟩
  have h2 := hmV.2
  rw [← LeiRenAxisBridge.log_axisProfile (δ := 2 * AxisLevelBridge.expA - 1)
    (j₀ := AxisLevelBridge.jA) (Z := m) (by linarith) (by linarith) (by linarith),
    ← Fax_eq] at h2
  exact (Real.log_le_log_iff hs0 hFpos).mp h2

/-! ## The levels of the band -/

theorem kap_range {j : ℝ} (hj0 : 0 ≤ j) (hj1 : j < 1 / 2) :
    7 / 10 * AxisLevelBridge.cref ≤ StageDischargeBridge.kap j ∧
      StageDischargeBridge.kap j ≤ AxisLevelBridge.cref := by
  have hP : 0 < (51 / 100 : ℝ) ^ AxisLevelBridge.expA := Real.rpow_pos_of_pos (by norm_num) _
  have hjA := AxisLevelBridge.j_le
  have hjA0 := AxisLevelBridge.j_pos
  rw [AxisLevelBridge.cref_eq]
  show 7 / 10 * ((51 / 100 : ℝ) ^ AxisLevelBridge.expA * (14 / 5 + AxisLevelBridge.jA)) ≤
      4 / 5 * ((51 / 100 : ℝ) ^ AxisLevelBridge.expA * (14 / 5 + j)) ∧
    4 / 5 * ((51 / 100 : ℝ) ^ AxisLevelBridge.expA * (14 / 5 + j)) ≤
      (51 / 100 : ℝ) ^ AxisLevelBridge.expA * (14 / 5 + AxisLevelBridge.jA)
  constructor
  · nlinarith [mul_pos hP (show (0 : ℝ) < 7 / 25 + 4 / 5 * j - 7 / 10 * AxisLevelBridge.jA by
      linarith)]
  · nlinarith [mul_pos hP (show (0 : ℝ) < 14 / 25 + AxisLevelBridge.jA - 4 / 5 * j by linarith)]

/-- At height `9/10` the on-axis profile is below every level of `[0, 1/2)`. -/
theorem Fax_nine_lt {j : ℝ} (hj : 0 ≤ j) :
    AxisLevelBridge.Fax (9 / 10) < StageDischargeBridge.kap j := by
  have hA := AxisLevelBridge.expA_ge
  have hjA := AxisLevelBridge.j_le
  have hjA0 := AxisLevelBridge.j_pos
  have hP : 0 < (51 / 100 : ℝ) ^ AxisLevelBridge.expA := Real.rpow_pos_of_pos (by norm_num) _
  have hq0 : 0 ≤ (19 / 51 : ℝ) ^ AxisLevelBridge.expA := Real.rpow_nonneg (by norm_num) _
  have hsplit : (19 / 100 : ℝ) ^ AxisLevelBridge.expA =
      (51 / 100 : ℝ) ^ AxisLevelBridge.expA * (19 / 51 : ℝ) ^ AxisLevelBridge.expA := by
    rw [← Real.mul_rpow (x := 51 / 100) (y := 19 / 51) (by norm_num) (by norm_num)]
    norm_num
  have hq1 : (19 / 51 : ℝ) ^ AxisLevelBridge.expA ≤ (19 / 51 : ℝ) ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hA
  have hsq : ((611 / 1000 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = 611 / 1000 := by
    rw [← Real.rpow_mul (x := 611 / 1000) (by norm_num)]
    norm_num
  have hq2 : (19 / 51 : ℝ) ^ (1 / 2 : ℝ) < 611 / 1000 := by
    rw [← hsq]
    exact Real.rpow_lt_rpow (by norm_num) (by rw [Real.rpow_two]; norm_num) (by norm_num)
  have hq : (19 / 51 : ℝ) ^ AxisLevelBridge.expA < 611 / 1000 := lt_of_le_of_lt hq1 hq2
  have hF : AxisLevelBridge.Fax (9 / 10) =
      (19 / 100 : ℝ) ^ AxisLevelBridge.expA * (18 / 5 + AxisLevelBridge.jA) := by
    unfold AxisLevelBridge.Fax
    norm_num
  rw [hF, hsplit]
  show _ < 4 / 5 * ((51 / 100 : ℝ) ^ AxisLevelBridge.expA * (14 / 5 + j))
  have hk : (19 / 51 : ℝ) ^ AxisLevelBridge.expA * (18 / 5 + AxisLevelBridge.jA) <
      4 / 5 * (14 / 5 + j) := by
    have := mul_lt_mul_of_pos_right hq (show (0 : ℝ) < 18 / 5 + AxisLevelBridge.jA by linarith)
    linarith
  have h3 := mul_lt_mul_of_pos_left hk hP
  linarith

/-- The on-axis level set at `κ_j`, `0 ≤ j < 1/2`, lies below `η = 9/10`. -/
theorem Lset_lt_nine {j η : ℝ} (hj0 : 0 ≤ j) (hj1 : j < 1 / 2)
    (hη : η ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) : η < 9 / 10 := by
  obtain ⟨hk1, hk2⟩ := kap_range hj0 hj1
  by_contra h
  have h9 : (9 / 10 : ℝ) ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap j) :=
    Lset_between hk1 (AxisSandwichBridge.ref_in hk2) hη (by norm_num) (not_lt.mp h)
  exact absurd h9.2 (not_le.mpr (Fax_nine_lt hj0))

/-! ## The axis-path hypothesis and the chart statement -/

/-- **Hypothesis H_path at level `j`.** Along the chart segment from the axis to the
anchor at height `η = 7/10`, the actual leading coefficient is at least the level. -/
def HPath (j : ℝ) : Prop :=
  ∀ X ∈ Icc (0 : ℝ) Rm,
    NominalBoxBridge.level (StageDischargeBridge.kap j) Aexp (7 / 10) ≤ Ulead (X, 7 / 10)

theorem HPath_anti {j j' : ℝ} (hjj : j ≤ j') (h : HPath j') : HPath j := by
  intro X hX
  refine le_trans ?_ (h X hX)
  unfold NominalBoxBridge.level
  exact div_le_div_r (AxisBandAverageBridge.kap_mono hjj) (Real.rpow_nonneg (by norm_num) _)

theorem axis_mem_limSet {b j η : ℝ} (hb9 : 9 / 10 ≤ b) (hj0 : 0 ≤ j) (hj1 : j < 1 / 2)
    (hη : η ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) :
    ((0 : ℝ), η) ∈ limSet b j := by
  obtain ⟨hk1, -⟩ := kap_range hj0 hj1
  have hI := AxisSandwichBridge.Lset_subset hk1 hη
  have h9 := Lset_lt_nine hj0 hj1 hη
  have hs : 0 < 1 - η ^ 2 := by nlinarith [hI.1, hI.2]
  refine ⟨⟨le_rfl, Rm_pos.le.trans Rm_le_aR, ?_⟩, ?_⟩
  · show |η| ≤ b
    rw [abs_of_pos hI.1]
    linarith
  · show NominalBoxBridge.level (StageDischargeBridge.kap j) Aexp η ≤
      WindowProfileBoundBridge.dd.axial 0 ((0 : ℝ), η)
    rw [AxisLevelBridge.leading_axis ⟨by linarith [hI.1], by linarith [hI.2]⟩]
    unfold NominalBoxBridge.level
    rw [div_le_iff₀ (Real.rpow_pos_of_pos hs _)]
    have h2 := hη.2
    unfold AxisLevelBridge.Fax at h2
    show StageDischargeBridge.kap j ≤
      (4 * η + AxisLevelBridge.jA) * (1 - η ^ 2) ^ AxisLevelBridge.expA
    exact h2.trans_eq (mul_comm _ _)

theorem seg_mem_limSet {b j X : ℝ} (hb9 : 9 / 10 ≤ b) (hp : HPath j)
    (hX : X ∈ Icc (0 : ℝ) Rm) : (X, (7 / 10 : ℝ)) ∈ limSet b j :=
  ⟨⟨hX.1, hX.2.trans Rm_le_aR, by
    show |(7 / 10 : ℝ)| ≤ b
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]
    linarith⟩, hp X hX⟩

/-- **Chart statement.** Under `HPath j`, the on-axis interval at level `κ_j` lies in the
limit component through the anchor. -/
theorem axis_sub_limComp {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hj0 : 0 ≤ j) (hj1 : j < 1 / 2)
    (hp : HPath j) {η : ℝ} (hη : η ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) :
    ((0 : ℝ), η) ∈ limComp b j := by
  obtain ⟨hk1, hk2⟩ := kap_range hj0 hj1
  have href := AxisSandwichBridge.ref_in hk2
  have hOC : (AxisSandwichBridge.Lset (StageDischargeBridge.kap j)).OrdConnected :=
    ⟨fun x hx y hy m hm => Lset_between hk1 hx hy hm.1 hm.2⟩
  have hc₁ : IsPreconnected ((fun η : ℝ => ((0 : ℝ), η)) ''
      AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) :=
    hOC.isPreconnected.image _ (by fun_prop)
  have hc₂ : IsPreconnected ((fun X : ℝ => (X, (7 / 10 : ℝ))) '' Icc (0 : ℝ) Rm) :=
    isPreconnected_Icc.image _ (by fun_prop)
  have hm₁ : ((0 : ℝ), (7 / 10 : ℝ)) ∈ (fun η : ℝ => ((0 : ℝ), η)) ''
      AxisSandwichBridge.Lset (StageDischargeBridge.kap j) := ⟨7 / 10, href, rfl⟩
  have hm₂ : ((0 : ℝ), (7 / 10 : ℝ)) ∈ (fun X : ℝ => (X, (7 / 10 : ℝ))) '' Icc (0 : ℝ) Rm :=
    ⟨0, ⟨le_rfl, Rm_pos.le⟩, rfl⟩
  have hU := IsPreconnected.union _ hm₁ hm₂ hc₁ hc₂
  have hanc : anchorC ∈ ((fun η : ℝ => ((0 : ℝ), η)) ''
      AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) ∪
      (fun X : ℝ => (X, (7 / 10 : ℝ))) '' Icc (0 : ℝ) Rm :=
    Or.inr ⟨Rm, ⟨Rm_pos.le, le_rfl⟩, rfl⟩
  have hsub : ((fun η : ℝ => ((0 : ℝ), η)) ''
      AxisSandwichBridge.Lset (StageDischargeBridge.kap j)) ∪
      (fun X : ℝ => (X, (7 / 10 : ℝ))) '' Icc (0 : ℝ) Rm ⊆ limSet b j := by
    rintro p (⟨η', hη', rfl⟩ | ⟨X, hX, rfl⟩)
    · exact axis_mem_limSet hb9 hj0 hj1 hη'
    · exact seg_mem_limSet hb9 hp hX
  exact hU.subset_connectedComponentIn hanc hsub (Or.inl ⟨η, hη, rfl⟩)

/-- **Chart comparison.** Under `HPath j`, `Z(κ_j) ≤ e_Z(j)`. -/
theorem levLength_le_eZ {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hb1 : b < 1) (hj0 : 0 ≤ j)
    (hj1 : j < 1 / 2) (hp : HPath j) :
    AxisSandwichBridge.levLength (StageDischargeBridge.kap j) ≤ eZ b j := by
  obtain ⟨-, hk2⟩ := kap_range hj0 hj1
  have hA := bddAbove_gz hb1 (limComp_sub_region b j)
  have hB := bddBelow_gz hb1 (limComp_sub_region b j)
  have hmem : ∀ η ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap j),
      AxisLevelBridge.gz η ∈ (fun p : ℝ × ℝ => gzFn p.2) '' limComp b j :=
    fun η hη => ⟨((0 : ℝ), η), axis_sub_limComp hb9 hj0 hj1 hp hη, rfl⟩
  unfold AxisSandwichBridge.levLength eZ
  refine csSup_le (AxisSandwichBridge.diffs_nonempty
    ((Set.nonempty_of_mem (AxisSandwichBridge.ref_in hk2)).image _)) ?_
  rintro _ ⟨_, ⟨η₁, h₁, rfl⟩, _, ⟨η₂, h₂, rfl⟩, rfl⟩
  have a1 := le_csSup hA (hmem η₁ h₁)
  have a2 := le_csSup hA (hmem η₂ h₂)
  have b1 := csInf_le hB (hmem η₁ h₁)
  have b2 := csInf_le hB (hmem η₂ h₂)
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-! ## Physical statements -/

theorem region_event (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {j : ℝ} (hj0 : 0 < j)
    (hj1 : j < 1 / 2) :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a := by
  obtain ⟨_, _, a, ha, ha9, hev⟩ := single_feature_box_of_close G hG hj0 hj1
  refine ⟨a, ha9, ha.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hb
  intro x hx
  obtain ⟨hXa, hηa⟩ := hb.2 x hx
  exact ⟨sliceChart_fst_nonneg hτ x, (hXa.trans_le Xa_le_aR).le, hηa.le⟩

/-- **The axis lies in the feature.** Under `HPath (j + δ)`, for small `τ` every on-axis
point of the level set at `κ_{j+δ}`, among them the point at chart height `7/10`, lies in
the physical component through the anchor at level `j`. -/
theorem axis_in_feature_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {j δ : ℝ}
    (hj0 : 0 < j) (hδ : 0 < δ) (hjδ : j + δ < 1 / 2) (hp : HPath (j + δ)) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ η ∈ AxisSandwichBridge.Lset (StageDischargeBridge.kap (j + δ)),
      fwd τ ((0 : ℝ), η) ∈ Kc G j τ := by
  obtain ⟨a, ha9, ha1, hreg⟩ := region_event G hG hj0 (by linarith)
  filter_upwards [sandwich G hG ha9 ha1 hδ hjδ hreg] with τ hs
  intro η hη
  exact hs.1 _ (axis_sub_limComp ha9 (by linarith) hjδ hp hη)

/-- **`L_z ≥ Z_ℓ` at a level of the band.** If `HPath` holds at some level above `j` and
the feature's rescaled axial extent converges to `L_z`, then `Z(κ_j) ≤ L_z`. -/
theorem axis_le_feature_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {j j' Lz : ℝ}
    (hj0 : LevelAverageBridge.jBot ≤ j) (hj1 : j ≤ LevelAverageBridge.jTop) (hjj : j < j')
    (hp : HPath j') (hL : Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz)) :
    AxisSandwichBridge.levLength (StageDischargeBridge.kap j) ≤ Lz := by
  have hj0' : 0 < j := LevelAverageBridge.jBot_pos.trans_le hj0
  have hjh : j < 1 / 2 := hj1.trans_lt LevelAverageBridge.jTop_lt_half
  obtain ⟨a, ha9, ha1, hreg⟩ := region_event G hG hj0' hjh
  have key : ∀ δ, 0 < δ → δ ≤ j' - j → j + δ < 1 / 2 →
      AxisSandwichBridge.levLength (StageDischargeBridge.kap (j + δ)) ≤ Lz := by
    intro δ hδ hδj hjδ
    have hZ := levLength_le_eZ ha9 ha1 (by linarith) hjδ (HPath_anti (by linarith) hp)
    exact ge_of_tendsto hL
      ((extent_bounds G hG ha9 ha1 hδ hjδ hreg).mono fun τ h => hZ.trans h.2.1)
  obtain ⟨hs1, hs2⟩ := AxisBandBridge.kap_band hj0 hj1
  have hc := AxisLevelBridge.cref_pos
  have hc0 := c0_pos
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δs, hδs, hδs1, -, hcont⟩ := AxisBandBridge.Z_continuity_at hs1 hs2 hε
  obtain ⟨δ, hδ0, hδ1, hδ2, hδ3⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ δs / c0 ∧ δ ≤ j' - j ∧
      δ ≤ (1 / 2 - j) / 2 :=
    ⟨min (δs / c0) (min (j' - j) ((1 / 2 - j) / 2)),
      lt_min (div_pos hδs hc0) (lt_min (by linarith) (by linarith)),
      min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hjδ : j + δ < 1 / 2 := by linarith
  have hk : StageDischargeBridge.kap (j + δ) ≤ StageDischargeBridge.kap j + δs := by
    have e : StageDischargeBridge.kap (j + δ) - StageDischargeBridge.kap j = c0 * δ := by
      rw [kap_sub]
      ring
    have hcd : c0 * (δs / c0) = δs := by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ δs hc0.ne'
    have : c0 * δ ≤ δs := (mul_le_mul_of_nonneg_left hδ1 hc0.le).trans_eq hcd
    linarith
  obtain ⟨hk1, -⟩ := kap_range (show (0 : ℝ) ≤ j + δ by linarith) hjδ
  have hmono : AxisSandwichBridge.levLength (StageDischargeBridge.kap j + δs) ≤
      AxisSandwichBridge.levLength (StageDischargeBridge.kap (j + δ)) := by
    unfold AxisSandwichBridge.levLength
    exact AxisSandwichBridge.sup_mono (AxisSandwichBridge.Lset_anti hk)
      (AxisSandwichBridge.Lset_subset hk1) ⟨_, AxisSandwichBridge.ref_in (by linarith)⟩
  have := key δ hδ0 hδ2 hjδ
  linarith

/-- The selected field: the on-axis length limit and `Z_ℓ ≤ L_z` at a level of the band. -/
theorem selected_axis_le_feature {j j' Lz : ℝ} (hj0 : LevelAverageBridge.jBot ≤ j)
    (hj1 : j ≤ LevelAverageBridge.jTop) (hjj : j < j') (hp : HPath j')
    (hL : Tendsto (fun τ => axExt (selectedAxial sched) j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz)) :
    Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (StageDischargeBridge.kap j) /
        τ ^ AxisLevelBridge.expD) (𝓝[>] 0)
        (𝓝 (AxisSandwichBridge.levLength (StageDischargeBridge.kap j))) ∧
      AxisSandwichBridge.levLength (StageDischargeBridge.kap j) ≤ Lz :=
  ⟨(AxisBandBridge.selected_axis_band_limit hj0 hj1).2,
    axis_le_feature_of_close _ selected_close_band hj0 hj1 hjj hp hL⟩

/-- **Headline, pointwise.** Under `HPath` at the top of the band, at every level of the
band outside a countable set, the feature's axial extent and the on-axis length both
converge, and `Z_ℓ ≤ L_z`. -/
theorem selected_feature_axis_comparison (hp : HPath LevelAverageBridge.jTop) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, LevelAverageBridge.jBot ≤ j →
      j < LevelAverageBridge.jTop → j ∉ E →
      ∃ Lz : ℝ, 0 < Lz ∧
        Tendsto (fun τ => axExt (selectedAxial sched) j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (StageDischargeBridge.kap j) /
          τ ^ AxisLevelBridge.expD) (𝓝[>] 0)
          (𝓝 (AxisSandwichBridge.levLength (StageDischargeBridge.kap j))) ∧
        AxisSandwichBridge.levLength (StageDischargeBridge.kap j) ≤ Lz := by
  obtain ⟨E, hE, hlim⟩ := selected_single_feature_limit
  refine ⟨E, hE, fun j hj0 hj1 hjE => ?_⟩
  obtain ⟨_, Lz, _, hLz, _, hL, _⟩ := hlim j (LevelAverageBridge.jBot_pos.trans_le hj0)
    (hj1.trans LevelAverageBridge.jTop_lt_half) hjE
  obtain ⟨hax, hle⟩ := selected_axis_le_feature hj0 hj1.le hj1 hp hL
  exact ⟨Lz, hLz, hL, hax, hle⟩

/-! ## Band average -/

theorem band_integral_le (hp : HPath LevelAverageBridge.jTop) {a : ℝ} (ha9 : 9 / 10 ≤ a)
    (ha1 : a < 1) :
    (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        AxisSandwichBridge.levLength (StageDischargeBridge.kap j)) ≤
      ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop, eZ a j := by
  have hle := LevelAverageBridge.jBot_lt_jTop.le
  have hint1 : IntervalIntegrable
      (fun j => AxisSandwichBridge.levLength (StageDischargeBridge.kap j)) volume
      LevelAverageBridge.jBot LevelAverageBridge.jTop := by
    apply AntitoneOn.intervalIntegrable
    rw [Set.uIcc_of_le hle]
    intro j hj j' hj' hjj
    exact AxisBandAverageBridge.levLength_band hj.1 hjj hj'.2
  have hint2 : IntervalIntegrable (fun j => eZ a j) volume
      LevelAverageBridge.jBot LevelAverageBridge.jTop :=
    ((eZ_anti ha1).antitoneOn _).intervalIntegrable
  refine intervalIntegral.integral_mono_on hle hint1 hint2 fun j hj => ?_
  have hj0 : 0 ≤ j := LevelAverageBridge.jBot_pos.le.trans hj.1
  exact levLength_le_eZ ha9 ha1 hj0 (hj.2.trans_lt LevelAverageBridge.jTop_lt_half)
    (HPath_anti hj.2 hp)

/-- **Headline, band average.** Under `HPath` at the top of the band, the ratio of the
band-averaged on-axis length to the feature's band-averaged axial extent converges to a
limit that is at most `1`, with no level excluded. -/
theorem band_axis_le_feature (hp : HPath LevelAverageBridge.jTop) :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
        SingleFeatureLimitBridge.eZ a j) ∧
      Tendsto (fun τ => (LevelAverageBridge.wid⁻¹ *
          ∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            AxisSandwichBridge.selLength StageTailBridge.sched τ (StageDischargeBridge.kap j) /
              τ ^ AxisLevelBridge.expD) /
          LevelAverageBridge.avgZ (SelectedFrameBridge.selectedAxial StageTailBridge.sched) τ)
        (𝓝[>] 0)
        (𝓝 ((∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            AxisSandwichBridge.levLength (StageDischargeBridge.kap j)) /
          (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
            SingleFeatureLimitBridge.eZ a j))) ∧
      (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
          AxisSandwichBridge.levLength (StageDischargeBridge.kap j)) /
        (∫ j in LevelAverageBridge.jBot..LevelAverageBridge.jTop,
          SingleFeatureLimitBridge.eZ a j) ≤ 1 := by
  obtain ⟨a, ha9, ha1, hpos, hT⟩ := AxisBandAverageBridge.band_axis_feature_ratio
  exact ⟨a, ha9, ha1, hpos, hT, (div_le_one hpos).mpr (band_integral_le hp ha9 ha1)⟩

end GEMLANS.AxisPathBridge
