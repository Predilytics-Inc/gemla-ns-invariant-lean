import GEMLANS.RawFeatureBridge
import Mathlib.Topology.Order.LeftRightLim

/-!
# GEMLA-NS Single Feature Limit Bridge — obligation G4, route (b)

For the single superlevel feature of `RawFeatureBridge`, the transport ratio
`K_𝒮 = U_ref ℓ_r² / ℓ_z` converges for every level parameter outside a
countable set.

* **Box form of Layer C** (`single_feature_box_of_close`): the component lies in
  the chart box `[0, X_a) × (−a, a)` with `a ≥ 9/10`. The proof is the verified
  Layer C with `component_in_box` as its last step.
* **Limit objects** (`limComp`, `eR`, `eZ`): the component through
  `(R_m, 7/10)` of the chart superlevel set of the actual leading coefficient
  at level parameter `j`, in the region `0 ≤ X ≤ activeRight`, `|η| ≤ b`, and
  its extents `sup X/(1 − η²)` and `sup g_z − inf g_z`, `g_z(η) = η/(1 − η²)^D`.
* **Slice identities** (`radialEnergy_chart`, `axial_chart`): `r²/2 = τ X/(1 − η²)`
  and `z = τ^D g_z(η)`.
* **Sandwich** (`sandwich`, `extent_bounds`): for small `τ`,
  `eR(j + δ) ≤ radExt/τ ≤ eR(j − δ)` and `eZ(j + δ) ≤ axExt/τ^D ≤ eZ(j − δ)`.
  The lower inclusion maps the limit component at `j + δ` into the physical
  component at angle zero; the upper one maps the physical component into the
  limit component at `j − δ` by the slice chart.
* **Countable exceptions** (`eR_anti`, `eZ_anti`, `anti_countable`): the extents
  are antitone in `j`, hence continuous outside a countable set.
* **Results**: `single_feature_limit_of_close`, `selected_single_feature_limit`,
  `raw_single_feature_limit`.

Whether the construction's own parameter `j_A` (the level `(4/5) U_ref`) is a
continuity point is not decided here.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge GEMLANS.StageDischargeBridge GEMLANS.CycleWaveVelocityBridge
  GEMLANS.MeanStreamVelocityBridge GEMLANS.RawFeatureBridge

namespace GEMLANS.SingleFeatureLimitBridge

/-! ## Layer C with the chart box -/

/-- Layer C for a field close on the band, with the component in the chart box. -/
theorem single_feature_box_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G)
    {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2):
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, 9 / 10 ≤ a ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | lev j τ ≤ G τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | lev j τ ≤ G τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        sliceChart τ x ∈ boxSet (NominalBoxBridge.Xa ActualPrimary.nominal) a := by
  have hA0 := Aexp_pos
  have hA1 := Aexp_le_one
  have hκ1 : 1 / 10 < kap j := ActualBoxBridge.kappa_ref_gt hA0 hA1 hj0
  have hκ : 0 < kap j := by linarith
  -- rectangle margin
  obtain ⟨μ, hμ0, href⟩ : ∃ μ : ℝ, 0 < μ ∧
      NominalBoxBridge.level (kap j) Aexp (7 / 10) + (1 / 10 + μ) < 4 * (7 / 10) :=
    ⟨(23 / 50 - 4 / 5 * j) / 2, by linarith, by
      unfold kap
      rw [NominalBoxBridge.level_ref]
      linarith⟩
  obtain ⟨δ, hδ, hδ1, hnear⟩ := level_c_below_near_ref href
  -- cap
  obtain ⟨M, hM⟩ := NominalBoxBridge.profile_bound ActualPrimary.nominal
    (NominalBoxBridge.Xa ActualPrimary.nominal)
  obtain ⟨a₀, ha₀, hcap⟩ := NominalBoxBridge.cap_exists hκ hA0 (M + 1 / 10 + 1)
  have ha₀1 : a₀ < 1 := (Set.mem_Ioo.mp ha₀).2
  obtain ⟨a, ha₀a, ha9, ha1⟩ : ∃ a : ℝ, a₀ < a ∧ 9 / 10 ≤ a ∧ a < 1 :=
    ⟨max ((a₀ + 1) / 2) (9 / 10), lt_max_of_lt_left (by linarith), le_max_right _ _,
      max_lt (by linarith) (by norm_num)⟩
  obtain ⟨a', haa', ha'1⟩ : ∃ a' : ℝ, a < a' ∧ a' < 1 := ⟨(a + 1) / 2, by linarith, by linarith⟩
  have ha'0 : 0 ≤ a' := by linarith
  -- tolerance
  have hm0 : 0 < min μ (min (kap j - 1 / 10) 1) := lt_min hμ0 (lt_min (by linarith) one_pos)
  have hm1 := min_le_left μ (min (kap j - 1 / 10) 1)
  have hm2 := (min_le_right μ (min (kap j - 1 / 10) 1)).trans (min_le_left _ _)
  have hm3 := (min_le_right μ (min (kap j - 1 / 10) 1)).trans (min_le_right _ _)
  obtain ⟨ε, hε0, hεμ, hεκ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < μ ∧ ε < kap j - 1 / 10 ∧ ε < 1 :=
    ⟨min μ (min (kap j - 1 / 10) 1) / 2, by linarith, by linarith, by linarith, by linarith⟩
  -- geometry of the box
  have hR := ActualPrimary.nominal.controls.radius_pos
  have hXaXb := NominalBoxBridge.Xa_lt_Xb ActualPrimary.nominal
  have hXbR := Xb_lt_activeRight
  have hX₂ : ActualPrimary.nominal.controls.radius * Real.exp 1 <
      NominalBoxBridge.Xa ActualPrimary.nominal := plateau_lt_Xa ActualPrimary.nominal
  have hX₁ : 0 ≤ ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction :=
    mul_nonneg hR.le NominalProfile.matchFraction_pos.le
  have hp₀ : ((ActualPrimary.nominal.controls.radius, 7 / 10) : ℝ × ℝ) ∈
      Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
        (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction <
        ActualPrimary.nominal.controls.radius
      have h := mul_lt_mul_of_pos_left NominalProfile.matchFraction_lt_one hR
      rwa [mul_one] at h
    · show ActualPrimary.nominal.controls.radius ≤
        ActualPrimary.nominal.controls.radius * Real.exp 1
      have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr zero_le_one) hR.le
      rwa [mul_one] at h
    · show (7 / 10 : ℝ) - δ ≤ 7 / 10
      linarith
    · show (7 / 10 : ℝ) ≤ 7 / 10 + δ
      linarith
  refine ⟨δ, hδ, a, Set.mem_Ioo.mpr ⟨by linarith, ha1⟩, ha9, ?_⟩
  have e0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  filter_upwards [e0, hG a' ha'0 ha'1 ε hε0] with τ hτ hcl
  -- the rectangle
  have hrect : ∀ p ∈ Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
      (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ),
      lev j τ ≤ G τ (fwd τ p) := by
    rintro ⟨X, η⟩ ⟨⟨hXl, hXr⟩, hη⟩
    have hXl' : ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction < X := hXl
    have hXr' : X ≤ ActualPrimary.nominal.controls.radius * Real.exp 1 := hXr
    have hη' : 7 / 10 - δ ≤ η ∧ η ≤ 7 / 10 + δ := hη
    have hX0 : 0 ≤ X := hX₁.trans hXl'.le
    have hη1 : |η| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hη'.1, hη'.2]
    have hηa' : |η| ≤ a' := by
      rw [abs_le]
      constructor <;> linarith [hη'.1, hη'.2]
    have hXact : X ≤ NominalConeAssembly.activeRight ActualPrimary.nominal := by linarith
    have hch : sliceChart τ (fwd τ (X, η)) = (X, η) := sliceChart_fwd hτ hX0 hη1
    have hc := hcl (fwd τ (X, η)) (by rw [hch]; exact hηa') (by rw [hch]; exact hXact)
    rw [hch] at hc
    have hlev : NominalBoxBridge.level (kap j) Aexp η =
        sliceQ τ (fwd τ (X, η)) ^ Aexp * lev j τ := by
      have := level_eq_lev j hτ (fwd τ (X, η))
      rw [hch] at this
      exact this
    have hdd := ActualBoxBridge.dd_close (X, η) hX0 hη1.le
    have hU := NominalCrossingBridge.nominal_plateau ActualPrimary.nominal.controls (η := η) hXl' hXr'
    rw [hU] at hdd
    have hn := hnear η hη
    have hqa := Real.rpow_pos_of_pos (slice_q_pos hτ (fwd τ (X, η))) Aexp
    have h1 := neg_abs_le (sliceQ τ (fwd τ (X, η)) ^ Aexp * G τ (fwd τ (X, η)) -
      WindowProfileBoundBridge.dd.axial 0 (X, η))
    have h2 := neg_abs_le (WindowProfileBoundBridge.dd.axial 0 (X, η) - 4 * η)
    have h3 : sliceQ τ (fwd τ (X, η)) ^ Aexp * lev j τ <
        sliceQ τ (fwd τ (X, η)) ^ Aexp * G τ (fwd τ (X, η)) := by
      linarith
    exact (lt_of_mul_lt_mul_left h3 hqa.le).le
  -- the frame
  have hframe : ∀ x : Space, sliceChart τ x ∈ frameSet (NominalBoxBridge.Xa ActualPrimary.nominal)
      (NominalBoxBridge.Xb ActualPrimary.nominal) a a' → G τ x < lev j τ := by
    intro x hx
    obtain ⟨hXb, hηa', hnb⟩ := hx
    have hq0 := slice_q_pos hτ x
    have hqa := Real.rpow_pos_of_pos hq0 Aexp
    have hX0 := sliceChart_fst_nonneg hτ x
    have hη1 : |(sliceChart τ x).2| < 1 := hηa'.trans_lt ha'1
    have hc := hcl x hηa' (hXb.trans hXbR.le)
    have hlev := level_eq_lev j hτ x
    have hdd := ActualBoxBridge.dd_close (sliceChart τ x) hX0 hη1.le
    have h1 := le_abs_self (sliceQ τ x ^ Aexp * G τ x -
      WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x))
    have hlt : sliceQ τ x ^ Aexp * G τ x < sliceQ τ x ^ Aexp * lev j τ := by
      by_cases hXa : NominalBoxBridge.Xa ActualPrimary.nominal ≤ (sliceChart τ x).1
      · -- the zero shell
        have hU : ActualPrimary.nominal.controls.U (sliceChart τ x) = 0 :=
          NominalBoxBridge.U_zero_on_shell (X := (sliceChart τ x).1) (η := (sliceChart τ x).2)
            ActualPrimary.nominal hXa hXb
        rw [hU] at hdd
        have h2 := le_abs_self (WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x) - 0)
        have hk := ActualBoxBridge.kappa_le_level hκ.le hA0.le hη1
        linarith
      · -- the caps
        have hXlt : (sliceChart τ x).1 < NominalBoxBridge.Xa ActualPrimary.nominal :=
          not_le.mp hXa
        have hηa : a ≤ |(sliceChart τ x).2| := by
          by_contra hlt
          exact hnb (⟨hXlt, not_le.mp hlt⟩ :
            (sliceChart τ x).1 < NominalBoxBridge.Xa ActualPrimary.nominal ∧
              |(sliceChart τ x).2| < a)
        have hbox : sliceChart τ x ∈
            Icc (0 : ℝ) (NominalBoxBridge.Xa ActualPrimary.nominal) ×ˢ Icc (-1 : ℝ) 1 := by
          have := abs_lt.mp hη1
          exact ⟨⟨hX0, hXlt.le⟩, ⟨this.1.le, this.2.le⟩⟩
        have hb := hM _ hbox
        have h2 := le_abs_self (WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x) -
          ActualPrimary.nominal.controls.U (sliceChart τ x))
        have h3 := le_abs_self (ActualPrimary.nominal.controls.U (sliceChart τ x))
        have hcp := hcap _ (ha₀a.trans_le hηa) hη1
        linarith
    exact lt_of_mul_lt_mul_left hlt hqa.le
  exact component_in_box hτ hXaXb haa' (G τ) hX₁ hX₂ (by linarith) (by linarith) ha1
    hrect hframe hp₀


/-! ## Constants and chart objects -/

abbrev Rm : ℝ := ActualPrimary.nominal.controls.radius
abbrev aR : ℝ := NominalConeAssembly.activeRight ActualPrimary.nominal
abbrev Dexp : ℝ := CoordinateAlgebra.D ActualPrimary.h

/-- The anchor `(R_m, 7/10)` in the chart. -/
abbrev anchorC : ℝ × ℝ := (Rm, 7 / 10)

/-- The actual leading axial coefficient. -/
abbrev Ulead : ℝ × ℝ → ℝ := WindowProfileBoundBridge.dd.axial 0

/-- The chart region `0 ≤ X ≤ activeRight`, `|η| ≤ b`. -/
def chartRegion (b : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ aR ∧ |p.2| ≤ b}

/-- Chart superlevel set of the leading coefficient at level parameter `j`. -/
def limSet (b j : ℝ) : Set (ℝ × ℝ) :=
  {p | p ∈ chartRegion b ∧ NominalBoxBridge.level (kap j) Aexp p.2 ≤ Ulead p}

/-- Its component through the anchor: a `τ`-independent limit object. -/
def limComp (b j : ℝ) : Set (ℝ × ℝ) := connectedComponentIn (limSet b j) anchorC

/-- `X/(1 − η²)`: `r²/2 = τ · radFn` on the slice. -/
def radFn (p : ℝ × ℝ) : ℝ := p.1 / (1 - p.2 ^ 2)

/-- `η/(1 − η²)^D`: `z = τ^D · gzFn η` on the slice. -/
def gzFn (η : ℝ) : ℝ := η / (1 - η ^ 2) ^ Dexp

/-- Radial extent of the limit component. -/
def eR (b j : ℝ) : ℝ := sSup (radFn '' limComp b j)

/-- Axial extent of the limit component. -/
def eZ (b j : ℝ) : ℝ :=
  sSup ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b j) -
    sInf ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b j)

/-- The physical component of `{G τ ≥ lev j τ}` through the anchor. -/
def Kc (G : ℝ → Space → ℝ) (j τ : ℝ) : Set Space :=
  connectedComponentIn {x : Space | lev j τ ≤ G τ x} (fwd τ anchorC)

/-- `sup r²/2` over the component, so `ℓ_r² = 2 · radExt`. -/
def radExt (G : ℝ → Space → ℝ) (j τ : ℝ) : ℝ :=
  sSup (AxisymmetricFields.radialEnergy '' Kc G j τ)

/-- Axial diameter `ℓ_z` of the component. -/
def axExt (G : ℝ → Space → ℝ) (j τ : ℝ) : ℝ :=
  sSup ((fun x : Space => x 2) '' Kc G j τ) - sInf ((fun x : Space => x 2) '' Kc G j τ)

/-- The single-feature ratio `U_ref ℓ_r² / ℓ_z` with `U_ref = c_ref τ^(−A)`. -/
def KS (G : ℝ → Space → ℝ) (j τ : ℝ) : ℝ :=
  AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA * (2 * radExt G j τ) / axExt G j τ

/-! ## Elementary facts -/

theorem Rm_pos : 0 < Rm := ActualPrimary.nominal.controls.radius_pos

theorem Rm_le_exp : Rm ≤ Rm * Real.exp 1 := by
  have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr zero_le_one) Rm_pos.le
  rwa [mul_one] at h

theorem Xa_le_aR : NominalBoxBridge.Xa ActualPrimary.nominal ≤ aR := by
  have h3 := NominalBoxBridge.Xa_lt_Xb ActualPrimary.nominal
  have h4 := Xb_lt_activeRight
  show NominalBoxBridge.Xa ActualPrimary.nominal ≤ NominalConeAssembly.activeRight ActualPrimary.nominal
  linarith

theorem Rm_le_aR : Rm ≤ aR := by
  have h1 : ActualPrimary.nominal.controls.radius ≤
      ActualPrimary.nominal.controls.radius * Real.exp 1 := Rm_le_exp
  have h2 := plateau_lt_Xa ActualPrimary.nominal
  have h3 : NominalBoxBridge.Xa ActualPrimary.nominal ≤
      NominalConeAssembly.activeRight ActualPrimary.nominal := Xa_le_aR
  show ActualPrimary.nominal.controls.radius ≤ NominalConeAssembly.activeRight ActualPrimary.nominal
  linarith

theorem div_le_div_r {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c) : a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right hab (inv_nonneg.mpr hc)

theorem div_lt_div_r {a b c : ℝ} (hab : a < b) (hc : 0 < c) : a / c < b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_lt_mul_of_pos_right hab (inv_pos.mpr hc)

theorem sq_le_sq_of_abs {η b : ℝ} (hη : |η| ≤ b) : η ^ 2 ≤ b ^ 2 := by
  have h0 := abs_nonneg η
  have h := mul_le_mul hη hη h0 (h0.trans hη)
  have e : |η| * |η| = η ^ 2 := by rw [← sq, sq_abs]
  nlinarith [e, h]

theorem oneSub_pos {b η : ℝ} (hb1 : b < 1) (hη : |η| ≤ b) : 0 < 1 - η ^ 2 := by
  have h0 := abs_nonneg η
  have h := sq_le_sq_of_abs hη
  have hb0 : 0 ≤ b := h0.trans hη
  nlinarith

theorem oneSub_ge {b η : ℝ} (hη : |η| ≤ b) : 1 - b ^ 2 ≤ 1 - η ^ 2 := by
  have h := sq_le_sq_of_abs hη
  linarith

theorem radFn_nonneg {b : ℝ} (hb1 : b < 1) {p : ℝ × ℝ} (hp : p ∈ chartRegion b) : 0 ≤ radFn p :=
  div_nonneg hp.1 (oneSub_pos hb1 hp.2.2).le

theorem radFn_le {b : ℝ} (hb1 : b < 1) {p : ℝ × ℝ} (hp : p ∈ chartRegion b) :
    radFn p ≤ aR / (1 - b ^ 2) := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hp.2.2
  have hb : 0 < 1 - b ^ 2 := oneSub_pos hb1 (abs_of_nonneg hb0).le
  unfold radFn
  calc p.1 / (1 - p.2 ^ 2) ≤ p.1 / (1 - b ^ 2) :=
        div_le_div_of_nonneg_left hp.1 hb (oneSub_ge hp.2.2)
    _ ≤ aR / (1 - b ^ 2) := div_le_div_r hp.2.1 hb.le

theorem gzFn_abs_le {b η : ℝ} (hb1 : b < 1) (hη : |η| ≤ b) :
    |gzFn η| ≤ b / (1 - b ^ 2) ^ Dexp := by
  have hb0 : 0 ≤ b := (abs_nonneg _).trans hη
  have hb : 0 < 1 - b ^ 2 := oneSub_pos hb1 (abs_of_nonneg hb0).le
  have hd := oneSub_pos hb1 hη
  have hD := WindowTransferBridge.D_pos
  have hpow : (1 - b ^ 2) ^ Dexp ≤ (1 - η ^ 2) ^ Dexp :=
    Real.rpow_le_rpow hb.le (oneSub_ge hη) hD.le
  have hbD : 0 < (1 - b ^ 2) ^ Dexp := Real.rpow_pos_of_pos hb _
  have hηD : 0 < (1 - η ^ 2) ^ Dexp := Real.rpow_pos_of_pos hd _
  unfold gzFn
  rw [abs_div, abs_of_pos hηD]
  calc |η| / (1 - η ^ 2) ^ Dexp ≤ |η| / (1 - b ^ 2) ^ Dexp :=
        div_le_div_of_nonneg_left (abs_nonneg η) hbD hpow
    _ ≤ b / (1 - b ^ 2) ^ Dexp := div_le_div_r hη hbD.le

theorem gzFn_lt {η₁ η₂ : ℝ} (h0 : 0 ≤ η₁) (h12 : η₁ < η₂) (h2 : η₂ < 1) :
    gzFn η₁ < gzFn η₂ := by
  have hD := WindowTransferBridge.D_pos
  have hd2 : 0 < 1 - η₂ ^ 2 := by nlinarith
  have hle : 1 - η₂ ^ 2 ≤ 1 - η₁ ^ 2 := by nlinarith
  have hpow : (1 - η₂ ^ 2) ^ Dexp ≤ (1 - η₁ ^ 2) ^ Dexp := Real.rpow_le_rpow hd2.le hle hD.le
  have hp2 : 0 < (1 - η₂ ^ 2) ^ Dexp := Real.rpow_pos_of_pos hd2 _
  unfold gzFn
  calc η₁ / (1 - η₁ ^ 2) ^ Dexp ≤ η₁ / (1 - η₂ ^ 2) ^ Dexp := div_le_div_of_nonneg_left h0 hp2 hpow
    _ < η₂ / (1 - η₂ ^ 2) ^ Dexp := div_lt_div_r h12 hp2

/-! ## Level parameter -/

/-- `kap j' − kap j = c0 (j' − j)`. -/
def c0 : ℝ := 4 / 5 * (51 / 100 : ℝ) ^ Aexp

theorem c0_pos : 0 < c0 := by
  unfold c0
  positivity

theorem kap_sub (j j' : ℝ) : kap j' - kap j = c0 * (j' - j) := by
  unfold kap c0
  ring

theorem level_sub (κ κ' A η : ℝ) :
    NominalBoxBridge.level κ' A η - NominalBoxBridge.level κ A η =
      NominalBoxBridge.level (κ' - κ) A η := by
  unfold NominalBoxBridge.level
  ring

/-- Raising the level parameter from `j` to `j'` raises the chart threshold
by at least `c0 (j' − j)`. -/
theorem level_gap {j j' η : ℝ} (hjj : j ≤ j') (hη : |η| < 1) :
    NominalBoxBridge.level (kap j) Aexp η + c0 * (j' - j) ≤
      NominalBoxBridge.level (kap j') Aexp η := by
  have hk := kap_sub j j'
  have hκ : 0 ≤ kap j' - kap j := by
    rw [hk]
    exact mul_nonneg c0_pos.le (by linarith)
  have h := ActualBoxBridge.kappa_le_level hκ Aexp_pos.le hη
  have e := level_sub (kap j) (kap j') Aexp η
  linarith

theorem lev_mono {j j' τ : ℝ} (hjj : j ≤ j') (hτ : 0 < τ) : lev j τ ≤ lev j' τ := by
  have hk := kap_sub j j'
  have hkk : kap j ≤ kap j' := by
    have := mul_nonneg c0_pos.le (sub_nonneg.mpr hjj)
    linarith
  unfold lev
  exact div_le_div_r hkk (Real.rpow_pos_of_pos hτ _).le

theorem Kc_mono (G : ℝ → Space → ℝ) {j₁ j τ : ℝ} (hj : j₁ ≤ j) (hτ : 0 < τ) :
    Kc G j τ ⊆ Kc G j₁ τ :=
  connectedComponentIn_mono _ (fun _ hx => (lev_mono hj hτ).trans hx)

/-! ## Slice identities -/

theorem oneSub_slice {τ : ℝ} (hτ : 0 < τ) (x : Space) : 0 < 1 - (sliceChart τ x).2 ^ 2 := by
  have hq := slice_q_pos hτ x
  have hm := slice_q_mul hτ x
  by_contra h
  have h' : 1 - (sliceChart τ x).2 ^ 2 ≤ 0 := not_lt.mp h
  nlinarith

theorem radialEnergy_chart {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    AxisymmetricFields.radialEnergy x = τ * radFn (sliceChart τ x) := by
  have hm := slice_q_mul hτ x
  have hd := oneSub_slice hτ x
  rw [slice_radialEnergy hτ x]
  unfold radFn
  have e : τ * ((sliceChart τ x).1 / (1 - (sliceChart τ x).2 ^ 2)) =
      sliceQ τ x * (1 - (sliceChart τ x).2 ^ 2) *
        ((sliceChart τ x).1 / (1 - (sliceChart τ x).2 ^ 2)) := by
    rw [hm]
  rw [e, mul_assoc, mul_div_assoc', mul_div_cancel_left₀ _ hd.ne']

theorem axial_chart {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    x 2 = τ ^ Dexp * gzFn (sliceChart τ x).2 := by
  have hm := slice_q_mul hτ x
  have hd := oneSub_slice hτ x
  have hq : sliceQ τ x = τ / (1 - (sliceChart τ x).2 ^ 2) := eq_div_of_mul_eq hd.ne' hm
  rw [slice_axial hτ x, hq, Real.div_rpow hτ.le hd.le]
  unfold gzFn
  ring

theorem radialEnergy_fwd {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} (hX : 0 ≤ p.1) (hη : |p.2| < 1) :
    AxisymmetricFields.radialEnergy (fwd τ p) = τ * radFn p := by
  rw [radialEnergy_chart hτ (fwd τ p), sliceChart_fwd hτ hX hη]

theorem axial_fwd {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} (hX : 0 ≤ p.1) (hη : |p.2| < 1) :
    fwd τ p 2 = τ ^ Dexp * gzFn p.2 := by
  rw [axial_chart hτ (fwd τ p), sliceChart_fwd hτ hX hη]

/-! ## The limit components -/

theorem anchor_level_margin {j : ℝ} (hj : j < 1 / 2) :
    NominalBoxBridge.level (kap j) Aexp (7 / 10) + 1 / 10 < 4 * (7 / 10) := by
  unfold kap
  rw [NominalBoxBridge.level_ref]
  linarith

theorem seg_mem {δ η : ℝ} (h1 : 7 / 10 - δ ≤ η) (h2 : η ≤ 7 / 10 + δ) :
    ((Rm, η) : ℝ × ℝ) ∈ ({Rm} ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) : Set (ℝ × ℝ)) :=
  ⟨rfl, h1, h2⟩

/-- A vertical segment through the anchor lies in the limit component. -/
theorem segment_sub {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hj : j < 1 / 2) :
    ∃ δ > 0, δ ≤ 1 / 10 ∧
      ({Rm} ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) : Set (ℝ × ℝ)) ⊆ limComp b j := by
  obtain ⟨δ, hδ, hδ1, hnear⟩ := level_c_below_near_ref (anchor_level_margin hj)
  refine ⟨δ, hδ, hδ1, ?_⟩
  have hR := Rm_pos
  have hseg : ({Rm} ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) : Set (ℝ × ℝ)) ⊆ limSet b j := by
    rintro ⟨X, η⟩ ⟨hX, hη⟩
    obtain rfl : X = Rm := hX
    have hη' : 7 / 10 - δ ≤ η ∧ η ≤ 7 / 10 + δ := hη
    have hη1 : |η| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [hη'.1, hη'.2]
    have hηb : |η| ≤ b := by
      rw [abs_le]
      constructor <;> linarith [hη'.1, hη'.2]
    refine ⟨⟨hR.le, Rm_le_aR, hηb⟩, ?_⟩
    have hdd := ActualBoxBridge.dd_close (Rm, η) hR.le hη1
    have hXl : ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction < Rm := by
      have h := mul_lt_mul_of_pos_left NominalProfile.matchFraction_lt_one hR
      rwa [mul_one] at h
    have hU := NominalCrossingBridge.nominal_plateau ActualPrimary.nominal.controls (η := η) hXl
      Rm_le_exp
    rw [hU] at hdd
    have hn := hnear η hη'
    have h2 := neg_abs_le (WindowProfileBoundBridge.dd.axial 0 (Rm, η) - 4 * η)
    show NominalBoxBridge.level (kap j) Aexp η ≤ WindowProfileBoundBridge.dd.axial 0 (Rm, η)
    linarith
  have hconn : IsPreconnected ({Rm} ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) : Set (ℝ × ℝ)) :=
    isPreconnected_singleton.prod isPreconnected_Icc
  have hmem : anchorC ∈ ({Rm} ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) : Set (ℝ × ℝ)) :=
    seg_mem (η := 7 / 10) (by linarith) (by linarith)
  exact hconn.subset_connectedComponentIn hmem hseg

theorem anchor_mem {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hj : j < 1 / 2) : anchorC ∈ limComp b j := by
  obtain ⟨δ, hδ, _, hseg⟩ := segment_sub hb9 hj
  exact hseg (seg_mem (η := 7 / 10) (by linarith) (by linarith))

theorem limComp_sub_region (b j : ℝ) : limComp b j ⊆ chartRegion b :=
  fun _ hp => (connectedComponentIn_subset _ _ hp).1

theorem bddAbove_radFn {b : ℝ} (hb1 : b < 1) {s : Set (ℝ × ℝ)} (hs : s ⊆ chartRegion b) :
    BddAbove (radFn '' s) := by
  refine ⟨aR / (1 - b ^ 2), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact radFn_le hb1 (hs hp)

theorem bddAbove_gz {b : ℝ} (hb1 : b < 1) {s : Set (ℝ × ℝ)} (hs : s ⊆ chartRegion b) :
    BddAbove ((fun p : ℝ × ℝ => gzFn p.2) '' s) := by
  refine ⟨b / (1 - b ^ 2) ^ Dexp, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact (le_abs_self _).trans (gzFn_abs_le hb1 (hs hp).2.2)

theorem bddBelow_gz {b : ℝ} (hb1 : b < 1) {s : Set (ℝ × ℝ)} (hs : s ⊆ chartRegion b) :
    BddBelow ((fun p : ℝ × ℝ => gzFn p.2) '' s) := by
  refine ⟨-(b / (1 - b ^ 2) ^ Dexp), ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  exact neg_le.mp ((neg_le_abs _).trans (gzFn_abs_le hb1 (hs hp).2.2))

theorem eR_pos {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hb1 : b < 1) (hj : j < 1 / 2) : 0 < eR b j := by
  have hmem := anchor_mem hb9 hj
  have h : radFn anchorC ≤ eR b j :=
    le_csSup (bddAbove_radFn hb1 (limComp_sub_region b j)) ⟨anchorC, hmem, rfl⟩
  have hpos : 0 < radFn anchorC := by
    show 0 < Rm / (1 - (7 / 10 : ℝ) ^ 2)
    exact div_pos Rm_pos (by norm_num)
  linarith

theorem eZ_pos {b j : ℝ} (hb9 : 9 / 10 ≤ b) (hb1 : b < 1) (hj : j < 1 / 2) : 0 < eZ b j := by
  obtain ⟨δ, hδ, hδ1, hseg⟩ := segment_sub hb9 hj
  have hsub := limComp_sub_region b j
  have h1 : ((Rm, 7 / 10 + δ) : ℝ × ℝ) ∈ limComp b j :=
    hseg (seg_mem (by linarith) le_rfl)
  have h0 : anchorC ∈ limComp b j := hseg (seg_mem (η := 7 / 10) (by linarith) (by linarith))
  have hs : gzFn (7 / 10 + δ) ≤ sSup ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b j) :=
    le_csSup (bddAbove_gz hb1 hsub) ⟨(Rm, 7 / 10 + δ), h1, rfl⟩
  have hi : sInf ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b j) ≤ gzFn (7 / 10) :=
    csInf_le (bddBelow_gz hb1 hsub) ⟨anchorC, h0, rfl⟩
  have hlt : gzFn (7 / 10) < gzFn (7 / 10 + δ) :=
    gzFn_lt (by norm_num) (by linarith) (by linarith)
  unfold eZ
  linarith

/-! ## Monotonicity in the level -/

theorem limSet_anti {b : ℝ} (hb1 : b < 1) {j j' : ℝ} (hjj : j ≤ j') :
    limSet b j' ⊆ limSet b j := by
  rintro p ⟨hp, hlev⟩
  have hη : |p.2| < 1 := hp.2.2.trans_lt hb1
  refine ⟨hp, ?_⟩
  have hg := level_gap (η := p.2) hjj hη
  have hc := mul_nonneg c0_pos.le (sub_nonneg.mpr hjj)
  have hlev' : NominalBoxBridge.level (kap j') Aexp p.2 ≤ WindowProfileBoundBridge.dd.axial 0 p :=
    hlev
  show NominalBoxBridge.level (kap j) Aexp p.2 ≤ WindowProfileBoundBridge.dd.axial 0 p
  linarith

theorem limComp_anti {b : ℝ} (hb1 : b < 1) {j j' : ℝ} (hjj : j ≤ j') :
    limComp b j' ⊆ limComp b j :=
  connectedComponentIn_mono _ (limSet_anti hb1 hjj)

theorem sSup_image_nonneg {s : Set (ℝ × ℝ)} {f : ℝ × ℝ → ℝ} (hb : BddAbove (f '' s))
    (hf : ∀ p ∈ s, 0 ≤ f p) : 0 ≤ sSup (f '' s) := by
  rcases s.eq_empty_or_nonempty with h | ⟨p, hp⟩
  · rw [h, Set.image_empty, Real.sSup_empty]
  · exact (hf p hp).trans (le_csSup hb ⟨p, hp, rfl⟩)

theorem eR_anti {b : ℝ} (hb1 : b < 1) : Antitone (eR b) := by
  intro j j' hjj
  unfold eR
  have hsub := limComp_sub_region b j
  rcases (limComp b j').eq_empty_or_nonempty with h | hne
  · rw [h, Set.image_empty, Real.sSup_empty]
    exact sSup_image_nonneg (bddAbove_radFn hb1 hsub) (fun p hp => radFn_nonneg hb1 (hsub hp))
  · exact csSup_le_csSup (bddAbove_radFn hb1 hsub) (hne.image _)
      (fun _ ⟨p, hp, hpe⟩ => ⟨p, limComp_anti hb1 hjj hp, hpe⟩)

theorem eZ_nonneg_of {s : Set (ℝ × ℝ)} {b : ℝ} (hb1 : b < 1) (hs : s ⊆ chartRegion b) :
    0 ≤ sSup ((fun p : ℝ × ℝ => gzFn p.2) '' s) - sInf ((fun p : ℝ × ℝ => gzFn p.2) '' s) := by
  rcases s.eq_empty_or_nonempty with h | hne
  · rw [h, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
  · have := csInf_le_csSup (hne.image _) (bddBelow_gz hb1 hs) (bddAbove_gz hb1 hs)
    linarith

theorem eZ_anti {b : ℝ} (hb1 : b < 1) : Antitone (eZ b) := by
  intro j j' hjj
  unfold eZ
  have hsub := limComp_sub_region b j
  rcases (limComp b j').eq_empty_or_nonempty with h | hne
  · rw [h, Set.image_empty, Real.sSup_empty, Real.sInf_empty, sub_self]
    exact eZ_nonneg_of hb1 hsub
  · have hss : (fun p : ℝ × ℝ => gzFn p.2) '' limComp b j' ⊆
        (fun p : ℝ × ℝ => gzFn p.2) '' limComp b j :=
      fun _ ⟨p, hp, hpe⟩ => ⟨p, limComp_anti hb1 hjj hp, hpe⟩
    have h1 := csSup_le_csSup (bddAbove_gz hb1 hsub) (hne.image _) hss
    have h2 := csInf_le_csInf (bddBelow_gz hb1 hsub) (hne.image _) hss
    linarith

/-- An antitone function `ℝ → ℝ` is continuous outside a countable set. -/
theorem anti_countable {f : ℝ → ℝ} (hf : Antitone f) : {x | ¬ ContinuousAt f x}.Countable := by
  have hg : Monotone (fun x => -f x) := fun a b hab => neg_le_neg (hf hab)
  refine hg.countable_not_continuousAt.mono ?_
  intro x hx hc
  apply hx
  have h : ContinuousAt (fun y => -(-f y)) x := hc.neg
  have e : (fun y => -(-f y)) = f := funext fun y => neg_neg (f y)
  rw [e] at h
  exact h

/-! ## The sandwich -/

/-- **Sandwich.** For small `τ`, the limit component at `j + δ` maps into the
physical component at `j` (angle zero), and the chart image of the physical
component lies in the limit component at `j − δ`. -/
theorem sandwich (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {b : ℝ} (hb9 : 9 / 10 ≤ b) (hb1 : b < 1)
    {j δ : ℝ} (hδ : 0 < δ) (hjδ : j + δ < 1 / 2)
    (hreg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion b) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ p ∈ limComp b (j + δ), fwd τ p ∈ Kc G j τ) ∧
      (∀ x ∈ Kc G j τ, sliceChart τ x ∈ limComp b (j - δ)) := by
  have hb0 : 0 ≤ b := by linarith
  have hε : 0 < c0 * δ := mul_pos c0_pos hδ
  filter_upwards [self_mem_nhdsWithin, hG b hb0 hb1 (c0 * δ) hε, hreg] with τ hτ hcl hrg
  have hτ' : 0 < τ := hτ
  have hanc : anchorC ∈ limComp b (j + δ) := anchor_mem hb9 hjδ
  have hC := limComp_sub_region b (j + δ)
  have hη : ∀ p ∈ limComp b (j + δ), |p.2| < 1 := fun p hp => (hC hp).2.2.trans_lt hb1
  -- lower inclusion
  have hlow : ∀ p ∈ limComp b (j + δ), fwd τ p ∈ Kc G j τ := by
    have hpre : IsPreconnected (fwd τ '' limComp b (j + δ)) :=
      isPreconnected_connectedComponentIn.image _ (fwd_continuousOn τ hη)
    have hsub : fwd τ '' limComp b (j + δ) ⊆ {x : Space | lev j τ ≤ G τ x} := by
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨hpR, hlev⟩ := connectedComponentIn_subset _ _ hp
      have hlev' : NominalBoxBridge.level (kap (j + δ)) Aexp p.2 ≤
          WindowProfileBoundBridge.dd.axial 0 p := hlev
      have hch : sliceChart τ (fwd τ p) = p := sliceChart_fwd hτ' hpR.1 (hη p hp)
      have hc := hcl (fwd τ p) (by rw [hch]; exact hpR.2.2) (by rw [hch]; exact hpR.2.1)
      rw [hch] at hc
      have hl := level_eq_lev j hτ' (fwd τ p)
      rw [hch] at hl
      have hg := level_gap (j := j) (j' := j + δ) (η := p.2) (by linarith) (hη p hp)
      have e : j + δ - j = δ := by ring
      rw [e] at hg
      have hqa := Real.rpow_pos_of_pos (slice_q_pos hτ' (fwd τ p)) Aexp
      have h1 := neg_abs_le (sliceQ τ (fwd τ p) ^ Aexp * G τ (fwd τ p) -
        WindowProfileBoundBridge.dd.axial 0 p)
      have h3 : sliceQ τ (fwd τ p) ^ Aexp * lev j τ ≤ sliceQ τ (fwd τ p) ^ Aexp * G τ (fwd τ p) := by
        linarith
      exact le_of_mul_le_mul_left h3 hqa
    have hall := hpre.subset_connectedComponentIn ⟨anchorC, hanc, rfl⟩ hsub
    exact fun p hp => hall ⟨p, hp, rfl⟩
  refine ⟨hlow, ?_⟩
  -- upper inclusion
  intro x hx
  have hK : fwd τ anchorC ∈ {x : Space | lev j τ ≤ G τ x} :=
    connectedComponentIn_nonempty_iff.mp ⟨x, hx⟩
  have hpre : IsPreconnected (sliceChart τ '' Kc G j τ) :=
    isPreconnected_connectedComponentIn.image _ (continuous_sliceChart hτ').continuousOn
  have hsub : sliceChart τ '' Kc G j τ ⊆ limSet b (j - δ) := by
    rintro _ ⟨y, hy, rfl⟩
    have hyR := hrg y hy
    have hyS' : y ∈ {x : Space | lev j τ ≤ G τ x} := connectedComponentIn_subset _ _ hy
    have hyS : lev j τ ≤ G τ y := hyS'
    refine ⟨hyR, ?_⟩
    have hc := hcl y hyR.2.2 hyR.2.1
    have hl := level_eq_lev j hτ' y
    have hg := level_gap (j := j - δ) (j' := j) (η := (sliceChart τ y).2) (by linarith)
      (hyR.2.2.trans_lt hb1)
    have e : j - (j - δ) = δ := by ring
    rw [e] at hg
    have hqa := Real.rpow_pos_of_pos (slice_q_pos hτ' y) Aexp
    have h1 := le_abs_self (sliceQ τ y ^ Aexp * G τ y -
      WindowProfileBoundBridge.dd.axial 0 (sliceChart τ y))
    have h3 := mul_le_mul_of_nonneg_left hyS hqa.le
    show NominalBoxBridge.level (kap (j - δ)) Aexp (sliceChart τ y).2 ≤
      WindowProfileBoundBridge.dd.axial 0 (sliceChart τ y)
    linarith
  have hmem : anchorC ∈ sliceChart τ '' Kc G j τ :=
    ⟨fwd τ anchorC, mem_connectedComponentIn hK,
      sliceChart_fwd (p := anchorC) hτ' Rm_pos.le
        (show |(7 / 10 : ℝ)| < 1 from abs_lt.mpr ⟨by norm_num, by norm_num⟩)⟩
  exact hpre.subset_connectedComponentIn hmem hsub ⟨x, hx, rfl⟩

/-! ## Bounds on the physical extents -/

theorem extent_bounds (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {b : ℝ} (hb9 : 9 / 10 ≤ b)
    (hb1 : b < 1) {j δ : ℝ} (hδ : 0 < δ) (hjδ : j + δ < 1 / 2)
    (hreg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion b) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (eR b (j + δ) ≤ radExt G j τ / τ ∧ radExt G j τ / τ ≤ eR b (j - δ)) ∧
      (eZ b (j + δ) ≤ axExt G j τ / τ ^ Dexp ∧ axExt G j τ / τ ^ Dexp ≤ eZ b (j - δ)) := by
  filter_upwards [self_mem_nhdsWithin, sandwich G hG hb9 hb1 hδ hjδ hreg] with τ hτ hs
  have hτ' : 0 < τ := hτ
  obtain ⟨hlow, hup⟩ := hs
  have hanc := anchor_mem hb9 hjδ
  have hC := limComp_sub_region b (j + δ)
  have hC' := limComp_sub_region b (j - δ)
  have hX : ∀ p ∈ limComp b (j + δ), 0 ≤ p.1 := fun p hp => (hC hp).1
  have hη : ∀ p ∈ limComp b (j + δ), |p.2| < 1 := fun p hp => (hC hp).2.2.trans_lt hb1
  have hne : (limComp b (j + δ)).Nonempty := ⟨anchorC, hanc⟩
  have hKne : (Kc G j τ).Nonempty := ⟨_, hlow anchorC hanc⟩
  have hτD : 0 < τ ^ Dexp := Real.rpow_pos_of_pos hτ' _
  -- radial
  have hRbdd : BddAbove (AxisymmetricFields.radialEnergy '' Kc G j τ) := by
    refine ⟨τ * (aR / (1 - b ^ 2)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [radialEnergy_chart hτ' x]
    exact mul_le_mul_of_nonneg_left (radFn_le hb1 (hC' (hup x hx))) hτ'.le
  have hr1 : eR b (j + δ) ≤ radExt G j τ / τ := by
    unfold eR
    apply csSup_le (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    rw [le_div_iff₀ hτ']
    have h : AxisymmetricFields.radialEnergy (fwd τ p) ≤ radExt G j τ :=
      le_csSup hRbdd ⟨fwd τ p, hlow p hp, rfl⟩
    rw [radialEnergy_fwd hτ' (hX p hp) (hη p hp)] at h
    linarith
  have hr2 : radExt G j τ / τ ≤ eR b (j - δ) := by
    rw [div_le_iff₀ hτ']
    unfold radExt
    apply csSup_le (hKne.image _)
    rintro _ ⟨x, hx, rfl⟩
    rw [radialEnergy_chart hτ' x]
    have h : radFn (sliceChart τ x) ≤ eR b (j - δ) :=
      le_csSup (bddAbove_radFn hb1 hC') ⟨_, hup x hx, rfl⟩
    have h2 := mul_le_mul_of_nonneg_left h hτ'.le
    linarith
  -- axial
  have hAa : BddAbove ((fun x : Space => x 2) '' Kc G j τ) := by
    refine ⟨τ ^ Dexp * (b / (1 - b ^ 2) ^ Dexp), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    show x 2 ≤ _
    rw [axial_chart hτ' x]
    exact mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (gzFn_abs_le hb1 (hC' (hup x hx)).2.2)) hτD.le
  have hAb : BddBelow ((fun x : Space => x 2) '' Kc G j τ) := by
    refine ⟨-(τ ^ Dexp * (b / (1 - b ^ 2) ^ Dexp)), ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    show _ ≤ x 2
    rw [axial_chart hτ' x]
    have hB := gzFn_abs_le hb1 (hC' (hup x hx)).2.2
    have h1 : -(b / (1 - b ^ 2) ^ Dexp) ≤ gzFn (sliceChart τ x).2 :=
      neg_le.mp ((neg_le_abs _).trans hB)
    have h2 := mul_le_mul_of_nonneg_left h1 hτD.le
    linarith
  have hs1 : sSup ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b (j + δ)) * τ ^ Dexp ≤
      sSup ((fun x : Space => x 2) '' Kc G j τ) := by
    rw [← le_div_iff₀ hτD]
    apply csSup_le (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    rw [le_div_iff₀ hτD]
    have h : fwd τ p 2 ≤ sSup ((fun x : Space => x 2) '' Kc G j τ) :=
      le_csSup hAa ⟨fwd τ p, hlow p hp, rfl⟩
    rw [axial_fwd hτ' (hX p hp) (hη p hp)] at h
    show gzFn p.2 * τ ^ Dexp ≤ _
    linarith
  have hi1 : sInf ((fun x : Space => x 2) '' Kc G j τ) ≤
      sInf ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b (j + δ)) * τ ^ Dexp := by
    rw [← div_le_iff₀ hτD]
    apply le_csInf (hne.image _)
    rintro _ ⟨p, hp, rfl⟩
    rw [div_le_iff₀ hτD]
    have h : sInf ((fun x : Space => x 2) '' Kc G j τ) ≤ fwd τ p 2 :=
      csInf_le hAb ⟨fwd τ p, hlow p hp, rfl⟩
    rw [axial_fwd hτ' (hX p hp) (hη p hp)] at h
    show _ ≤ gzFn p.2 * τ ^ Dexp
    linarith
  have hs2 : sSup ((fun x : Space => x 2) '' Kc G j τ) ≤
      τ ^ Dexp * sSup ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b (j - δ)) := by
    apply csSup_le (hKne.image _)
    rintro _ ⟨x, hx, rfl⟩
    show x 2 ≤ _
    rw [axial_chart hτ' x]
    exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_gz hb1 hC') ⟨_, hup x hx, rfl⟩) hτD.le
  have hi2 : τ ^ Dexp * sInf ((fun p : ℝ × ℝ => gzFn p.2) '' limComp b (j - δ)) ≤
      sInf ((fun x : Space => x 2) '' Kc G j τ) := by
    apply le_csInf (hKne.image _)
    rintro _ ⟨x, hx, rfl⟩
    show _ ≤ x 2
    rw [axial_chart hτ' x]
    exact mul_le_mul_of_nonneg_left (csInf_le (bddBelow_gz hb1 hC') ⟨_, hup x hx, rfl⟩) hτD.le
  have hz1 : eZ b (j + δ) ≤ axExt G j τ / τ ^ Dexp := by
    rw [le_div_iff₀ hτD]
    unfold eZ axExt
    linarith
  have hz2 : axExt G j τ / τ ^ Dexp ≤ eZ b (j - δ) := by
    rw [div_le_iff₀ hτD]
    unfold eZ axExt
    linarith
  exact ⟨⟨hr1, hr2⟩, ⟨hz1, hz2⟩⟩

/-! ## Limits at continuity points -/

theorem tendsto_of_sandwich {f e : ℝ → ℝ} {j δ₀ : ℝ} (hδ₀ : 0 < δ₀) (he : ContinuousAt e j)
    (h : ∀ δ, 0 < δ → δ < δ₀ → ∀ᶠ τ in 𝓝[>] (0 : ℝ), e (j + δ) ≤ f τ ∧ f τ ≤ e (j - δ)) :
    Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (e j)) := by
  rw [tendsto_order]
  constructor
  · intro c hc
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (he (Ioi_mem_nhds hc))
    have hδ0 : 0 < min (ε / 2) (δ₀ / 2) := lt_min (half_pos hε) (half_pos hδ₀)
    have hδε : min (ε / 2) (δ₀ / 2) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδδ : min (ε / 2) (δ₀ / 2) < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
    have hin : j + min (ε / 2) (δ₀ / 2) ∈ Metric.ball j ε := by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hδ0]
      exact hδε
    have hc' : c < e (j + min (ε / 2) (δ₀ / 2)) := hball hin
    filter_upwards [h _ hδ0 hδδ] with τ hτ
    exact hc'.trans_le hτ.1
  · intro c hc
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (he (Iio_mem_nhds hc))
    have hδ0 : 0 < min (ε / 2) (δ₀ / 2) := lt_min (half_pos hε) (half_pos hδ₀)
    have hδε : min (ε / 2) (δ₀ / 2) < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hδδ : min (ε / 2) (δ₀ / 2) < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
    have hin : j - min (ε / 2) (δ₀ / 2) ∈ Metric.ball j ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hδ0]
      exact hδε
    have hc' : e (j - min (ε / 2) (δ₀ / 2)) < c := hball hin
    filter_upwards [h _ hδ0 hδδ] with τ hτ
    exact hτ.2.trans_lt hc'

/-- `c/t_A · 2R / Z = 2c (R/τ) / (Z/t_D)` when `t_A t_D = τ`. -/
theorem ratio_identity {c R Z τ tA tD : ℝ} (hA : 0 < tA) (hD : 0 < tD) (hZ : 0 < Z)
    (hAD : tA * tD = τ) :
    c / tA * (2 * R) / Z = 2 * c * (R / τ) / (Z / tD) := by
  subst hAD
  have h1 : tA ≠ 0 := hA.ne'
  have h2 : tD ≠ 0 := hD.ne'
  have h3 : Z ≠ 0 := hZ.ne'
  field_simp

theorem KS_eq (G : ℝ → Space → ℝ) {j τ : ℝ} (hτ : 0 < τ) (hZ : 0 < axExt G j τ) :
    KS G j τ = 2 * AxisLevelBridge.cref * (radExt G j τ / τ) / (axExt G j τ / τ ^ Dexp) := by
  have hA := Real.rpow_pos_of_pos hτ AxisLevelBridge.expA
  have hD := Real.rpow_pos_of_pos hτ Dexp
  have hsum : AxisLevelBridge.expA + Dexp = 1 := by
    show (1 / 2 + ActualPrimary.h) + (1 / 2 - ActualPrimary.h) = 1
    ring
  have hAD : τ ^ AxisLevelBridge.expA * τ ^ Dexp = τ := by
    rw [← Real.rpow_add hτ, hsum, Real.rpow_one]
  unfold KS
  exact ratio_identity hA hD hZ hAD

/-- **Limit above a level floor.** For every floor `j₁ ∈ (0, 1/2)` there is a
countable set `E` such that for every level parameter `j ∈ [j₁, 1/2) \ E` the
rescaled extents and the single-feature ratio converge. -/
theorem limit_above (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {j₁ : ℝ} (hj₁0 : 0 < j₁)
    (hj₁1 : j₁ < 1 / 2) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, j₁ ≤ j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 Lr) ∧
        Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => KS G j τ) (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * Lr / Lz)) := by
  obtain ⟨_, _, a, ha, ha9, hev⟩ := single_feature_box_of_close G hG hj₁0 hj₁1
  have ha1 : a < 1 := ha.2
  refine ⟨{j | ¬ ContinuousAt (eR a) j} ∪ {j | ¬ ContinuousAt (eZ a) j},
    (anti_countable (eR_anti ha1)).union (anti_countable (eZ_anti ha1)), ?_⟩
  intro j hj₁j hj hjE
  have hcR : ContinuousAt (eR a) j := by
    by_contra h
    exact hjE (Or.inl h)
  have hcZ : ContinuousAt (eZ a) j := by
    by_contra h
    exact hjE (Or.inr h)
  have hreg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a := by
    filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hb
    intro x hx
    have hx₁ : x ∈ Kc G j₁ τ := Kc_mono G hj₁j hτ hx
    obtain ⟨hXa, hηa⟩ := hb.2 x hx₁
    exact ⟨sliceChart_fst_nonneg hτ x, (hXa.trans_le Xa_le_aR).le, hηa.le⟩
  have hδ₀ : 0 < 1 / 2 - j := by linarith
  have hbd : ∀ δ, 0 < δ → δ < 1 / 2 - j → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (eR a (j + δ) ≤ radExt G j τ / τ ∧ radExt G j τ / τ ≤ eR a (j - δ)) ∧
      (eZ a (j + δ) ≤ axExt G j τ / τ ^ Dexp ∧ axExt G j τ / τ ^ Dexp ≤ eZ a (j - δ)) :=
    fun δ hδ hδj => extent_bounds G hG ha9 ha1 hδ (by linarith) hreg
  have hTR : Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 (eR a j)) :=
    tendsto_of_sandwich hδ₀ hcR (fun δ hδ hδj => (hbd δ hδ hδj).mono (fun _ h => h.1))
  have hTZ : Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 (eZ a j)) :=
    tendsto_of_sandwich hδ₀ hcZ (fun δ hδ hδj => (hbd δ hδ hδj).mono (fun _ h => h.2))
  have hR0 := eR_pos ha9 ha1 hj
  have hZ0 := eZ_pos ha9 ha1 hj
  refine ⟨eR a j, eZ a j, hR0, hZ0, hTR, hTZ, ?_⟩
  have hlim : Tendsto
      (fun τ => 2 * AxisLevelBridge.cref * (radExt G j τ / τ) / (axExt G j τ / τ ^ Dexp))
      (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * eR a j / eZ a j)) :=
    (hTR.const_mul _).div hTZ hZ0.ne'
  have hδh : 0 < (1 / 2 - j) / 2 := by linarith
  have hz := eZ_pos ha9 ha1 (show j + (1 / 2 - j) / 2 < 1 / 2 by linarith)
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < axExt G j τ := by
    filter_upwards [self_mem_nhdsWithin, hbd _ hδh (by linarith)] with τ hτ h
    have hτD := Real.rpow_pos_of_pos (show (0 : ℝ) < τ from hτ) Dexp
    have h1 : 0 < axExt G j τ / τ ^ Dexp := lt_of_lt_of_le hz h.2.1
    rw [lt_div_iff₀ hτD, zero_mul] at h1
    exact h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with τ hτ hZ
  exact (KS_eq G hτ hZ).symm

/-- **Convergence for all levels outside a countable set.** For any slice field
close to the leading coefficient on the band, there is a countable set `E`
such that for every level parameter `j ∈ (0, 1/2) \ E` (threshold
`κ_j τ^(−A)`, `κ_j = (4/5)(0.51)^A(14/5 + j)`), the rescaled extents of the
component through the anchor converge to positive limits and the
single-feature ratio `U_ref ℓ_r² / ℓ_z` converges to `2 c_ref L_r / L_z`. -/
theorem single_feature_limit_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, 0 < j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 Lr) ∧
        Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => KS G j τ) (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * Lr / Lz)) := by
  have hfl : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 3) ∧ 1 / ((n : ℝ) + 3) < 1 / 2 := by
    intro n
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    exact one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  choose E hEc hE using fun n : ℕ => limit_above G hG (hfl n).1 (hfl n).2
  refine ⟨⋃ n, E n, Set.countable_iUnion hEc, ?_⟩
  intro j hj0 hj1 hjE
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hj0
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hle : 1 / ((n : ℝ) + 3) ≤ j := by
    have h1 : 1 / ((n : ℝ) + 3) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  exact hE n j hle hj1 (fun h => hjE (Set.mem_iUnion.mpr ⟨n, h⟩))

/-! ## The selected and raw fields -/

/-- **The selected field.** -/
theorem selected_single_feature_limit :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, 0 < j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => radExt (selectedAxial sched) j τ / τ) (𝓝[>] 0) (𝓝 Lr) ∧
        Tendsto (fun τ => axExt (selectedAxial sched) j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => KS (selectedAxial sched) j τ) (𝓝[>] 0)
          (𝓝 (2 * AxisLevelBridge.cref * Lr / Lz)) :=
  single_feature_limit_of_close (selectedAxial sched) selected_close_band

/-- **The raw field.** -/
theorem raw_single_feature_limit :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, 0 < j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => radExt rawAxial j τ / τ) (𝓝[>] 0) (𝓝 Lr) ∧
        Tendsto (fun τ => axExt rawAxial j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => KS rawAxial j τ) (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * Lr / Lz)) :=
  single_feature_limit_of_close rawAxial raw_close_band

end GEMLANS.SingleFeatureLimitBridge
