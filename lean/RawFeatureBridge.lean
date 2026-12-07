import GEMLANS.MeanStreamVelocityBridge
import GEMLANS.CorrectionsBridge
import NavierStokes.LocalScheduleWitness
import NavierStokes.LocalPaperTheorem

/-!
# GEMLA-NS Raw Feature Bridge — corollaries of the selected-field single feature

The single-feature theorem of `MeanStreamVelocityBridge` is stated for the
localized selected field `LocalAngularGrowth.selectedVelocity sched`. This file
records three corollaries.

* **Any field close on the band** (`CloseOnBand`, `single_feature_of_close`).
  Layer C of `StageDischargeBridge` uses the selected field only through the
  closeness estimate `selected_close`. Stated for an arbitrary slice field `G`
  with that estimate, it gives the same component conclusion. The proof is the
  verified Layer C with `selectedAxial sched` replaced by `G`.
* **The raw field** (`rawAxial`, `raw_eq_selected`, `raw_close_band`,
  `raw_single_feature_unconditional`). On the spatial plateau and for
  `t ≥ 3/4` the localized and raw fields agree (`localized_eq_raw`); every slice
  point used by the closeness estimate lies there for small `τ`
  (`slice_domain`). So the raw field `selectedRawVelocity sched` satisfies the
  closeness estimate and the single-feature conclusion.
* **One field, both theorems, the reference level** (`lev_ref`,
  `selected_field_results`, `raw_field_results`). With `j` the construction's
  parameter, the level `κ τ^(−A)` equals `(4/5) U_ref(τ) = (4/5) c_ref τ^(−A)`.
  For the schedule `sched`, `selectedVelocity sched` satisfies
  `CandidateProperties 1` (`LocalScheduleWitness.selected_compact_candidate`),
  its mixed transport ratio converges to `c_ref R² / Z_ℓ`
  (`CorrectionsBridge.mixed_ratio_limit_one`, valid for every schedule with
  `a_j → ∞`), and its superlevel component at level `(4/5) U_ref` through the
  plateau anchor has the two-sided bounds. The raw field satisfies the local
  properties of the upstream paper theorem (`LocalPaper.properties_of_schedule`)
  and the same single-feature statement.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge GEMLANS.StageDischargeBridge GEMLANS.CycleWaveVelocityBridge
  GEMLANS.MeanStreamVelocityBridge

namespace GEMLANS.RawFeatureBridge

/-! ## Any slice field close to the leading coefficient on the band -/

/-- `G τ x` is eventually within any `ε` of the leading coefficient, after
normalization by `q^A`, at every slice point with `|η| ≤ a'` and
`X ≤ activeRight`. -/
def CloseOnBand (G : ℝ → Space → ℝ) : Prop :=
  ∀ a' : ℝ, 0 ≤ a' → a' < 1 → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x : Space, |(sliceChart τ x).2| ≤ a' →
      (sliceChart τ x).1 ≤ NominalConeAssembly.activeRight ActualPrimary.nominal →
      |sliceQ τ x ^ Aexp * G τ x - WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x)| ≤ ε

/-- **Single feature from closeness.** Layer C of `StageDischargeBridge` for
any slice field with `CloseOnBand`. -/
theorem single_feature_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G)
    {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2):
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | lev j τ ≤ G τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | lev j τ ≤ G τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - a ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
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
  refine ⟨δ, hδ, a, Set.mem_Ioo.mpr ⟨by linarith, ha1⟩, ?_⟩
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
  exact component_physical_bounds hτ hXaXb haa' (G τ) hX₁ hX₂ (by linarith) (by linarith) ha1
    hrect hframe hp₀


/-! ## The localized and the raw selected fields -/

theorem selected_close_band : CloseOnBand (selectedAxial sched) :=
  fun _ ha'0 ha' _ hε => selected_close mean_slice_small cycle_wave_slice_small ha'0 ha' hε

/-- Axial component of the raw selected velocity on the slice `t = 1 − τ`. -/
def rawAxial (τ : ℝ) (x : Space) : ℝ :=
  LocalAngularGrowth.selectedRawVelocity sched (1 - τ, x) 2

/-- On the plateau and for `t ≥ 3/4` the raw and localized fields agree. -/
theorem raw_eq_selected {τ : ℝ} {x : Space} (ht : 3 / 4 ≤ 1 - τ)
    (hx : x ∈ SpatialLocalization.plateau) :
    rawAxial τ x = selectedAxial sched τ x := by
  show LocalAngularGrowth.selectedRawVelocity sched (1 - τ, x) 2 =
    LocalAngularGrowth.selectedVelocity sched (1 - τ, x) 2
  rw [LocalAngularGrowth.selectedVelocity, LocalAngularGrowth.selectedRawVelocity,
    LocalAngularGrowth.localized_eq_raw ht hx]

theorem raw_close_band : CloseOnBand rawAxial := by
  intro a' ha'0 ha' ε hε
  filter_upwards [selected_close_band a' ha'0 ha' ε hε,
    slice_domain 0 (Xm := NominalConeAssembly.activeRight ActualPrimary.nominal) ha'0 ha']
    with τ hcl hdom
  intro x hη hX
  have hd := hdom x hη hX
  rw [raw_eq_selected hd.1 hd.2.1]
  exact hcl x hη hX

/-- **Single feature of the raw selected field.** -/
theorem raw_single_feature_unconditional {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | lev j τ ≤ rawAxial τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | lev j τ ≤ rawAxial τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - a ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h :=
  single_feature_of_close rawAxial raw_close_band hj0 hj1

/-! ## The reference level and one field for both theorems -/

/-- With the construction's `j`, the level is `(4/5) U_ref(τ)`. -/
theorem lev_ref (τ : ℝ) :
    lev AxisLevelBridge.jA τ = 4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA := by
  rw [AxisLevelBridge.cref_eq]
  rfl

theorem jA_lt_half : AxisLevelBridge.jA < 1 / 2 := by
  linarith [AxisLevelBridge.j_le]

/-- **The selected field.** One scale sequence `a` with `a_j → ∞` such that
`selectedVelocity a` satisfies `CandidateProperties 1`, its mixed transport
ratio converges to `c_ref R² / Z_ℓ`, and for all small `τ` the component of
`{u_z ≥ (4/5) U_ref(τ)}` through the plateau anchor contains the image of the
plateau rectangle and satisfies `r²/2 ≤ τ X_a/(1 − b²)` and
`|z| ≤ b (τ/(1 − b²))^D`. -/
theorem selected_field_results :
    ∃ a : ℕ → ℕ, Tendsto (fun j => (a j : ℝ)) atTop atTop ∧
      (∃ p f K, NavierStokesR3.ProblemStatement.CandidateProperties 1
        (LocalAngularGrowth.selectedVelocity a) p f K) ∧
      Tendsto (fun τ => CorrectionsBridge.KmixOne a τ) (𝓝[>] 0)
        (𝓝 (AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl)) ∧
      ∃ δ > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | 4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA ≤
            LocalAngularGrowth.selectedVelocity a (1 - τ, x) 2}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | 4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA ≤
            LocalAngularGrowth.selectedVelocity a (1 - τ, x) 2}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - b ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ b * (τ / (1 - b ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
  obtain ⟨δ, hδ, b, hb, hev⟩ :=
    selected_single_feature_unconditional AxisLevelBridge.j_pos jA_lt_half
  obtain ⟨f, hc⟩ := LocalScheduleWitness.selected_compact_candidate sched_schedule
  refine ⟨sched, sched_tendsto, ⟨_, f, _, hc⟩,
    (CorrectionsBridge.mixed_ratio_limit_one (a := sched) sched_tendsto).2.2.2.2.2,
    δ, hδ, b, hb, ?_⟩
  filter_upwards [hev] with τ hτ
  rw [lev_ref] at hτ
  exact hτ

/-- The raw field satisfies the local properties of the upstream paper theorem. -/
theorem raw_local_properties :
    ∃ (h₀ qstar Xa Xext heat : ℝ) (A D : VelocityField) (p : PressureField),
      LocalPaper.Properties h₀ qstar Xa Xext heat A D
        (LocalAngularGrowth.selectedRawVelocity sched) p :=
  ⟨_, _, _, _, _, _, _, _, LocalPaper.properties_of_schedule sched_schedule
    (Classical.choose_spec LocalResidualFlatness.selected_schedule).2.2⟩

/-- **The raw field.** The local paper properties and the single feature at
level `(4/5) U_ref(τ)`. -/
theorem raw_field_results :
    (∃ (h₀ qstar Xa Xext heat : ℝ) (A D : VelocityField) (p : PressureField),
      LocalPaper.Properties h₀ qstar Xa Xext heat A D
        (LocalAngularGrowth.selectedRawVelocity sched) p) ∧
    ∃ δ > 0, ∃ b ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | 4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA ≤
            LocalAngularGrowth.selectedRawVelocity sched (1 - τ, x) 2}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | 4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA ≤
            LocalAngularGrowth.selectedRawVelocity sched (1 - τ, x) 2}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - b ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ b * (τ / (1 - b ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
  refine ⟨raw_local_properties, ?_⟩
  obtain ⟨δ, hδ, b, hb, hev⟩ := raw_single_feature_unconditional AxisLevelBridge.j_pos jA_lt_half
  refine ⟨δ, hδ, b, hb, ?_⟩
  filter_upwards [hev] with τ hτ
  rw [lev_ref] at hτ
  exact hτ

end GEMLANS.RawFeatureBridge
