import GEMLANS.AxisPathBridge
import GEMLANS.ActualBoxBridge

/-!
# GEMLA-NS Axis Path Reduction — WP2, steps 1 and 2 of the G4 closure plan

No upstream change. Reduces the axis-path condition `AxisPathBridge.HPath` of WP1c to two
named bounds on the nominal profile of the selected witness, and records the scale
certificate in closed form.

* **Generic reduction** (any nominal witness `W`, at height `η = 7/10`, physical radius
  `X = R x` with `R` the matching radius):
  - `U_seed`: for `X ≤ R e^{-8}` the nominal profile is the seed profile;
  - `U_blend_lower`: for `e^{-8} ≤ x ≤ e^{-7}` it is a convex combination of the seed
    profile and `4η`;
  - `U_patch_form`: for `e^{-7} ≤ x ≤ e^{-5}` it is `4η` plus the reset patch
    `P·shape(η)·u(c(η))(x)`, which vanishes outside `(e^{-6}, e^{-5})`;
  - `NominalCrossingBridge.nominal_plateau`: `4η` on `(R e^{-5}, R e]`;
  - `nominal_path`, `path_of_close`: a lower bound `L` for the seed profile on
    `[0, R e^{-7}]` and for `4η` plus the patch on `(e^{-6}, e^{-5})` gives `L` for the
    nominal profile on `[0, R]`, and `L − 1/10` for every profile within `1/10` of it.
* **Selected witness**:
  - `natural_entrance_lower`, `seed_entrance_lower`: on `0 ≤ X ≤ 4/Λ` the seed profile at
    height `7/10` is at least `14/5 + j_A − 1/1000`, from the natural entrance profile
    and the retained scale certificate;
  - `RampBound`, `PatchBound`: the two named bounds (Q1 on the ramp
    `4/Λ < X ≤ R e^{-7}`, Q3 on the reset patch);
  - `HPath_of_bounds`, `HPath_jTop_of_bounds`: for every level `j ≤ j_top`,
    `HPath j` follows from `RampBound` and `PatchBound` at the threshold
    `4/5(14/5 + j) + 1/10`; at the top of the band the threshold is `131/50 + 9/10 j_A`;
  - `selected_feature_axis_comparison_of_bounds`, `band_axis_le_feature_of_bounds`: the
    WP1c conclusions from the two named bounds.
* **Scale certificate in closed form** (WP2 step 2): `jetBound_five_zero = 4/3`,
  `jetBound_five_one = 16/9`, hence `stabilityScale ε K = 1 + (14000/9) K`
  (`stabilityScale_eq`), and for the selected witness `1 + (14000/9) K ≤ Λ`
  (`selected_scale_ge`). In particular `Λ ≥ 281/50` whenever `K ≥ 2079/700000`
  (`selected_scale_ge_of`).
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge GEMLANS.StageDischargeBridge GEMLANS.CycleWaveVelocityBridge
  GEMLANS.MeanStreamVelocityBridge GEMLANS.RawFeatureBridge GEMLANS.SingleFeatureLimitBridge

namespace GEMLANS.AxisPathReduction

/-! ## 1. The nominal profile along a height line (any nominal witness) -/

section Generic

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

theorem U_eq_restored {X η : ℝ} (hX : X / W.controls.radius ≤ Real.exp (-6)) :
    W.controls.U (X, η) =
      NominalProfile.restoredU W.controls.radius W.controls.seedU (X, η) := by
  have he := NominalProfile.joined_before_patch F W.axis.normalization W.controls.shapeTime
    W.controls.initialShape W.controls.seedF W.controls.seedU
    (p := (X / W.controls.radius, η)) hX
  change NominalProfile.joinedU F W.axis.normalization W.controls.shapeTime
    W.controls.initialShape W.controls.seedF W.controls.seedU (X / W.controls.radius, η) = _
  rw [he.1]
  change NominalProfile.restoredU W.controls.radius W.controls.seedU
    (W.controls.radius * (X / W.controls.radius), η) = _
  rw [mul_div_cancel₀ _ W.controls.radius_pos.ne']

/-- Before `R e^{-8}` the nominal profile is the seed profile. -/
theorem U_seed {X η : ℝ} (hX : X ≤ W.controls.radius * Real.exp (-8)) :
    W.controls.U (X, η) = W.controls.seedU (X, η) := by
  have hR := W.controls.radius_pos
  have h86 : Real.exp (-8) ≤ Real.exp (-6) := Real.exp_le_exp.mpr (by norm_num)
  have h6 : X / W.controls.radius ≤ Real.exp (-6) := by
    rw [div_le_iff₀ hR]
    have := mul_le_mul_of_nonneg_left h86 hR.le
    linarith [mul_comm (Real.exp (-6)) W.controls.radius]
  rw [U_eq_restored W h6, NominalProfile.restoredU_before hR hX]

/-- On the restoration interval the nominal profile is a convex combination of the seed
profile and `4η`, so it inherits any common lower bound. -/
theorem U_blend_lower {x η L : ℝ} (hx8 : Real.exp (-8) ≤ x) (hx7 : x ≤ Real.exp (-7))
    (hs : L ≤ W.controls.seedU (W.controls.radius * x, η)) (hi : L ≤ 4 * η) :
    L ≤ W.controls.U (W.controls.radius * x, η) := by
  have hR := W.controls.radius_pos
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx8
  have h6 : W.controls.radius * x / W.controls.radius ≤ Real.exp (-6) := by
    rw [mul_div_cancel_left₀ _ hR.ne']
    exact hx7.trans (Real.exp_le_exp.mpr (by norm_num))
  rw [U_eq_restored W h6, NominalProfile.restoredU_scaled hR hx0]
  have hσ0 := OutgoingSchedule.sigma_nonneg (Real.log x + 8)
  have hσ1 := OutgoingSchedule.sigma_le_one (Real.log x + 8)
  have h1 := mul_nonneg (sub_nonneg.mpr hσ1) (sub_nonneg.mpr hs)
  have h2 := mul_nonneg hσ0 (sub_nonneg.mpr hi)
  unfold NominalProfile.idealU
  linarith

/-- From `R e^{-7}` to the match radius `R e^{-5}` the nominal profile is `4η` plus the
reset patch. -/
theorem U_patch_form {x η : ℝ} (hx7 : Real.exp (-7) ≤ x) (hx5 : x ≤ Real.exp (-5)) :
    W.controls.U (W.controls.radius * x, η) = 4 * η + NominalProfile.idealAmplitude F η *
      FiveProfileMoments.u NominalProfile.resetPatch
        (NominalProfile.resetCoefficients F W.controls.debt η) x := by
  have hR := W.controls.radius_pos
  change NominalProfile.joinedU F W.axis.normalization W.controls.shapeTime
    W.controls.initialShape W.controls.seedF W.controls.seedU
    (W.controls.radius * x / W.controls.radius, η) = _
  rw [mul_div_cancel_left₀ _ hR.ne']
  have hm : ((x, η) : ℝ × ℝ).1 ≤ NominalProfile.matchFraction := hx5
  change NominalProfile.splice NominalProfile.matchFraction
      (NominalProfile.preparedU F W.axis.normalization W.controls.seedU) F.U (x, η) +
    NominalProfile.idealAmplitude F η * FiveProfileMoments.u NominalProfile.resetPatch
      (NominalProfile.resetCoefficients F W.controls.debt η) x = _
  rw [NominalProfile.splice_inner _ _ hm,
    NominalProfile.preparedU_ideal F W.axis.normalization_pos hx7]
  rfl

/-- **Generic reduction.** A lower bound `L ≤ 4·(7/10)` for the seed profile on
`[0, R e^{-7}]` and for `4·(7/10)` plus the reset patch on `(e^{-6}, e^{-5})` gives `L` for
the nominal profile on the whole segment `[0, R]` at height `7/10`. -/
theorem nominal_path {L : ℝ} (hL : L ≤ 4 * (7 / 10))
    (hseed : ∀ X ∈ Icc (0 : ℝ) (W.controls.radius * Real.exp (-7)),
      L ≤ W.controls.seedU (X, 7 / 10))
    (hpatch : ∀ x ∈ Ioo (Real.exp (-6)) (Real.exp (-5)),
      L ≤ 4 * (7 / 10) + NominalProfile.idealAmplitude F (7 / 10) *
        FiveProfileMoments.u NominalProfile.resetPatch
          (NominalProfile.resetCoefficients F W.controls.debt (7 / 10)) x) :
    ∀ X ∈ Icc (0 : ℝ) W.controls.radius, L ≤ W.controls.U (X, 7 / 10) := by
  intro X hX
  have hR := W.controls.radius_pos
  obtain ⟨x, rfl⟩ : ∃ x : ℝ, X = W.controls.radius * x :=
    ⟨X / W.controls.radius, (mul_div_cancel₀ X hR.ne').symm⟩
  have hx0 : 0 ≤ x := by
    by_contra h
    have h' : x < 0 := not_le.mp h
    nlinarith [hX.1]
  have hx1 : x ≤ 1 := by nlinarith [hX.2]
  have h87 : Real.exp (-8) ≤ Real.exp (-7) := Real.exp_le_exp.mpr (by norm_num)
  rcases le_or_gt x (Real.exp (-8)) with h8 | h8
  · have hXle : W.controls.radius * x ≤ W.controls.radius * Real.exp (-8) :=
      mul_le_mul_of_nonneg_left h8 hR.le
    rw [U_seed W hXle]
    exact hseed _ ⟨hX.1, hXle.trans (mul_le_mul_of_nonneg_left h87 hR.le)⟩
  rcases le_or_gt x (Real.exp (-7)) with h7 | h7
  · exact U_blend_lower W h8.le h7
      (hseed _ ⟨hX.1, mul_le_mul_of_nonneg_left h7 hR.le⟩) hL
  rcases le_or_gt x (Real.exp (-5)) with h5 | h5
  · rw [U_patch_form W h7.le h5]
    by_cases hin : x ∈ Ioo (Real.exp (-6)) (Real.exp (-5))
    · exact hpatch x hin
    · rw [FiveProfileMoments.u_zero_outside NominalProfile.resetPatch _ hin, mul_zero, add_zero]
      exact hL
  · have hm : W.controls.radius * NominalProfile.matchFraction < W.controls.radius * x :=
      mul_lt_mul_of_pos_left h5 hR
    have he : W.controls.radius * x ≤ W.controls.radius * Real.exp 1 :=
      mul_le_mul_of_nonneg_left (hx1.trans (Real.one_le_exp (by norm_num))) hR.le
    rw [NominalCrossingBridge.nominal_plateau W.controls hm he]
    exact hL

/-- A profile within `1/10` of the nominal profile is at least `L` wherever the nominal
profile is at least `L + 1/10`. -/
theorem path_of_close {V : ℝ × ℝ → ℝ} (hV : ActualBoxBridge.Close W V) {L : ℝ}
    (hU : ∀ X ∈ Icc (0 : ℝ) W.controls.radius, L + 1 / 10 ≤ W.controls.U (X, 7 / 10)) :
    ∀ X ∈ Icc (0 : ℝ) W.controls.radius, L ≤ V (X, 7 / 10) := by
  intro X hX
  have h1 := hV (X, 7 / 10) hX.1 (by norm_num)
  have h2 := hU X hX
  have h3 := neg_abs_le (V (X, 7 / 10) - W.controls.U (X, 7 / 10))
  linarith

end Generic

/-! ## 2. The entrance bound for the selected witness -/

/-- **Natural entrance value at height `7/10`.** On `0 ≤ X ≤ 4/Λ` the natural entrance
axial profile is at least `14/5 + j_A − 1/1000`: it is `4η + j_A` plus `1/Λ` times a
coefficient-space profile within `J₀K/(2Λ)` of the reference profile `−Y Z/(2L) ≥ 0`, and
the scale certificate gives `J₀K/(2Λ²) ≤ 1/1000`. -/
theorem natural_entrance_lower {X : ℝ} (hX0 : 0 ≤ X)
    (hX4 : X ≤ 4 / RadialSlopeBridge.stage.scale) :
    14 / 5 + AxisLevelBridge.jA - 1 / 1000 ≤ RadialSlopeBridge.Unat (X, 7 / 10) := by
  have hΛ : 0 < RadialSlopeBridge.stage.scale := RadialSlopeBridge.stage.scale_pos
  have hε := RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon_pos
  have hJ0 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 0
  have hJ1 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have hK := NaturalEntrance.profileErrorConstant_nonneg
    RadialSlopeBridge.stage.preparation.inputs
  have hs := ActualPrimary.certificate.scale_stable
  unfold AxisReference.stabilityScale at hs
  have hY0 : 0 ≤ RadialSlopeBridge.stage.scale * X := mul_nonneg hΛ.le hX0
  have hY4 : RadialSlopeBridge.stage.scale * X ≤ 4 := by
    have := (le_div_iff₀ hΛ).mp hX4
    linarith [mul_comm X RadialSlopeBridge.stage.scale]
  -- the coefficient-space profile against the reference profile
  have hp5 : |((RadialSlopeBridge.stage.scale * X, (7 / 10 : ℝ)) : ℝ × ℝ).1| ≤ 5 := by
    show |RadialSlopeBridge.stage.scale * X| ≤ 5
    rw [abs_of_nonneg hY0]
    linarith
  have herr := AxisEvaluation.mixedSeries_sub_bound NaturalAxisCoefficients.window hε
    (by norm_num : (1 : ℝ) ≤ 5) (by norm_num : (5 : ℝ) < 20)
    RadialSlopeBridge.stage.natural.profile.coefficients.2
    (NaturalEntrance.referencePair RadialSlopeBridge.stage.preparation.inputs.coefficients).2 0 0
    (p := (RadialSlopeBridge.stage.scale * X, (7 / 10 : ℝ))) hp5
  rw [AxisEvaluation.mixedSeries_zero, AxisEvaluation.mixedSeries_zero, Real.norm_eq_abs] at herr
  have hnorm : ‖RadialSlopeBridge.stage.natural.profile.coefficients.2 -
      (NaturalEntrance.referencePair RadialSlopeBridge.stage.preparation.inputs.coefficients).2‖ ≤
      NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs /
        (2 * RadialSlopeBridge.stage.scale) :=
    (norm_snd_le (RadialSlopeBridge.stage.natural.profile.coefficients -
      NaturalEntrance.referencePair RadialSlopeBridge.stage.preparation.inputs.coefficients)).trans
      RadialSlopeBridge.stage.natural.profile.norm_error
  have hval : AxisEvaluation.profile NaturalAxisCoefficients.window
      RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
      (NaturalEntrance.referencePair RadialSlopeBridge.stage.preparation.inputs.coefficients).2
      (RadialSlopeBridge.stage.scale * X, 7 / 10) =
      -(RadialSlopeBridge.stage.scale * X * RadialSlopeBridge.Zref /
        (2 * RadialSlopeBridge.Lref)) :=
    NaturalEntrance.reference_u_value RadialSlopeBridge.stage.preparation.inputs.coefficients
      (RadialSlopeBridge.stage.scale * X) (η := 7 / 10) (by
        show (7 / 10 : ℝ) ∈ Set.Icc NaturalAxisCoefficients.window.left
          NaturalAxisCoefficients.window.right
        exact ⟨by norm_num [NaturalAxisCoefficients.window],
          by norm_num [NaturalAxisCoefficients.window]⟩)
  have hR : 0 ≤ -(RadialSlopeBridge.stage.scale * X * RadialSlopeBridge.Zref /
      (2 * RadialSlopeBridge.Lref)) := by
    have hZ := RadialSlopeBridge.Zref_le
    have hL := RadialSlopeBridge.Lref_pos
    have hnum : RadialSlopeBridge.stage.scale * X * RadialSlopeBridge.Zref ≤ 0 := by nlinarith
    rw [neg_nonneg]
    exact div_nonpos_of_nonpos_of_nonneg hnum (by linarith)
  have hdiff : |AxisEvaluation.profile NaturalAxisCoefficients.window
        RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
        RadialSlopeBridge.stage.natural.profile.coefficients.2
        (RadialSlopeBridge.stage.scale * X, 7 / 10) -
      -(RadialSlopeBridge.stage.scale * X * RadialSlopeBridge.Zref /
        (2 * RadialSlopeBridge.Lref))| ≤
      AxisEvaluation.jetBound RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
        5 0 0 *
      (NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs /
        (2 * RadialSlopeBridge.stage.scale)) := by
    rw [← hval]
    exact herr.trans (mul_le_mul_of_nonneg_left hnorm hJ0)
  have hlow := (abs_le.mp hdiff).1
  -- the error term is at most `Λ/1000`
  have hB : AxisEvaluation.jetBound RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
        5 0 0 *
      (NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs /
        (2 * RadialSlopeBridge.stage.scale)) ≤ RadialSlopeBridge.stage.scale / 1000 := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < 2 * RadialSlopeBridge.stage.scale)]
    nlinarith [mul_nonneg hJ0 hK, mul_nonneg hJ1 hK,
      sq_nonneg (RadialSlopeBridge.stage.scale - 1 / 2)]
  have hP : -(AxisEvaluation.jetBound
        RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon 5 0 0 *
      (NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs /
        (2 * RadialSlopeBridge.stage.scale))) ≤
      AxisEvaluation.profile NaturalAxisCoefficients.window
        RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
        RadialSlopeBridge.stage.natural.profile.coefficients.2
        (RadialSlopeBridge.stage.scale * X, 7 / 10) := by
    linarith
  have hinv : 0 ≤ 1 / RadialSlopeBridge.stage.scale := one_div_nonneg.mpr hΛ.le
  have h1 := mul_le_mul_of_nonneg_left hP hinv
  have h2 : 1 / RadialSlopeBridge.stage.scale *
      (AxisEvaluation.jetBound RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
        5 0 0 *
      (NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs /
        (2 * RadialSlopeBridge.stage.scale))) ≤ 1 / 1000 := by
    rw [one_div_mul_eq_div, div_le_iff₀ hΛ]
    linarith
  -- the natural profile in affine form
  show 14 / 5 + AxisLevelBridge.jA - 1 / 1000 ≤
    RadialSlopeBridge.stage.natural.profile.family.U (X, 7 / 10)
  rw [RadialSlopeBridge.stage.natural.profile.U_eq]
  show 14 / 5 + AxisLevelBridge.jA - 1 / 1000 ≤ NaturalAxisData.U AxisLevelBridge.jA (7 / 10) +
    1 / RadialSlopeBridge.stage.scale * AxisEvaluation.profile NaturalAxisCoefficients.window
      RadialSlopeBridge.stage.preparation.inputs.coefficients.epsilon
      RadialSlopeBridge.stage.natural.profile.coefficients.2
      (RadialSlopeBridge.stage.scale * X, 7 / 10)
  unfold NaturalAxisData.U
  linarith

/-- The seed profile of the selected witness on the entrance region. -/
theorem seed_entrance_lower {X : ℝ} (hX0 : 0 ≤ X)
    (hX4 : X ≤ 4 / RadialSlopeBridge.stage.scale) :
    14 / 5 + AxisLevelBridge.jA - 1 / 1000 ≤
      ActualPrimary.nominal.controls.seedU (X, 7 / 10) := by
  rw [(ActualPrimary.nominal.controls.seed_initial (p := (X, 7 / 10)) hX4).2]
  exact natural_entrance_lower hX0 hX4

/-! ## 3. The two named bounds and the reduction of `HPath` -/

/-- Threshold for the nominal profile at height `7/10` and level parameter `j`: the chart
level `4/5 (14/5 + j)` plus the allowance `1/10` between the actual leading coefficient
and the nominal profile. -/
def pathThreshold (j : ℝ) : ℝ := 4 / 5 * (14 / 5 + j) + 1 / 10

/-- **Q1, named.** The seed profile of the selected witness at height `7/10` is at least
`L` on the ramp `4/Λ < X ≤ R e^{-7}`. -/
def RampBound (L : ℝ) : Prop :=
  ∀ X ∈ Ioc (4 / RadialSlopeBridge.stage.scale) (Rm * Real.exp (-7)),
    L ≤ ActualPrimary.nominal.controls.seedU (X, 7 / 10)

/-- **Q3, named.** At height `7/10`, `4·(7/10)` plus the reset patch of the selected
witness is at least `L` on `(e^{-6}, e^{-5})`. -/
def PatchBound (L : ℝ) : Prop :=
  ∀ x ∈ Ioo (Real.exp (-6)) (Real.exp (-5)),
    L ≤ 4 * (7 / 10) + NominalProfile.idealAmplitude ActualPrimary.outgoing (7 / 10) *
      FiveProfileMoments.u NominalProfile.resetPatch
        (NominalProfile.resetCoefficients ActualPrimary.outgoing
          ActualPrimary.nominal.controls.debt (7 / 10)) x

/-- **Reduction of `HPath`.** For every level `j ≤ j_top`, the axis-path condition holds
whenever the ramp and patch bounds hold at the threshold `4/5 (14/5 + j) + 1/10`. -/
theorem HPath_of_bounds {j : ℝ} (hj : j ≤ LevelAverageBridge.jTop)
    (hramp : RampBound (pathThreshold j)) (hpatch : PatchBound (pathThreshold j)) :
    AxisPathBridge.HPath j := by
  have hjA := AxisLevelBridge.j_le
  have hjA0 := AxisLevelBridge.j_pos
  have hjT : j ≤ 7 / 20 + 9 / 8 * AxisLevelBridge.jA := hj
  have hent : pathThreshold j ≤ 14 / 5 + AxisLevelBridge.jA - 1 / 1000 := by
    unfold pathThreshold
    linarith
  have hL : pathThreshold j ≤ 4 * (7 / 10) := by
    unfold pathThreshold
    linarith
  have hseed : ∀ X ∈ Icc (0 : ℝ) (ActualPrimary.nominal.controls.radius * Real.exp (-7)),
      pathThreshold j ≤ ActualPrimary.nominal.controls.seedU (X, 7 / 10) := by
    intro X hX
    rcases le_or_gt X (4 / RadialSlopeBridge.stage.scale) with h4 | h4
    · exact hent.trans (seed_entrance_lower hX.1 h4)
    · exact hramp X ⟨h4, hX.2⟩
  have hU := nominal_path ActualPrimary.nominal hL hseed hpatch
  have hV := path_of_close ActualPrimary.nominal ActualBoxBridge.dd_close
    (L := pathThreshold j - 1 / 10) (fun X hX => by have := hU X hX; linarith)
  intro X hX
  rw [show NominalBoxBridge.level (StageDischargeBridge.kap j) Aexp (7 / 10) =
      4 / 5 * (14 / 5 + j) from NominalBoxBridge.level_ref Aexp j]
  have h := hV X hX
  unfold pathThreshold at h
  show 4 / 5 * (14 / 5 + j) ≤ WindowProfileBoundBridge.dd.axial 0 (X, 7 / 10)
  linarith

theorem pathThreshold_jTop :
    pathThreshold LevelAverageBridge.jTop = 131 / 50 + 9 / 10 * AxisLevelBridge.jA := by
  unfold pathThreshold LevelAverageBridge.jTop
  ring

/-- **Top of the band.** `HPath j_top` follows from the ramp and patch bounds at
`131/50 + 9/10 j_A`, that is, the seed profile at least `2.62 + 0.9 j_A` on the ramp and
the reset patch at least `−(0.18 − 0.9 j_A)` on `(e^{-6}, e^{-5})`. -/
theorem HPath_jTop_of_bounds (hramp : RampBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA))
    (hpatch : PatchBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA)) :
    AxisPathBridge.HPath LevelAverageBridge.jTop := by
  apply HPath_of_bounds le_rfl
  · rw [pathThreshold_jTop]
    exact hramp
  · rw [pathThreshold_jTop]
    exact hpatch

/-- **WP1c from the two named bounds, pointwise.** -/
theorem selected_feature_axis_comparison_of_bounds
    (hramp : RampBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA))
    (hpatch : PatchBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA)) :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, LevelAverageBridge.jBot ≤ j →
      j < LevelAverageBridge.jTop → j ∉ E →
      ∃ Lz : ℝ, 0 < Lz ∧
        Tendsto (fun τ => axExt (selectedAxial sched) j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (StageDischargeBridge.kap j) /
          τ ^ AxisLevelBridge.expD) (𝓝[>] 0)
          (𝓝 (AxisSandwichBridge.levLength (StageDischargeBridge.kap j))) ∧
        AxisSandwichBridge.levLength (StageDischargeBridge.kap j) ≤ Lz :=
  AxisPathBridge.selected_feature_axis_comparison (HPath_jTop_of_bounds hramp hpatch)

/-- **WP1c from the two named bounds, band average.** -/
theorem band_axis_le_feature_of_bounds
    (hramp : RampBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA))
    (hpatch : PatchBound (131 / 50 + 9 / 10 * AxisLevelBridge.jA)) :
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
          SingleFeatureLimitBridge.eZ a j) ≤ 1 :=
  AxisPathBridge.band_axis_le_feature (HPath_jTop_of_bounds hramp hpatch)

/-! ## 4. The scale certificate in closed form (WP2 step 2) -/

theorem majorant_m0 (ε R : ℝ) (k n : ℕ) :
    AxisEvaluation.majorant ε 1 R k 0 n = ((n : ℝ) + 1) ^ k * (R / 20) ^ n := by
  unfold AxisEvaluation.majorant
  simp

/-- `J₀ = ∑ (1/4)^n = 4/3`. -/
theorem jetBound_five_zero (ε : ℝ) : AxisEvaluation.jetBound ε 5 0 0 = 4 / 3 := by
  have h : ∀ n : ℕ, AxisEvaluation.majorant ε 1 5 0 0 n = (1 / 4 : ℝ) ^ n := by
    intro n
    rw [majorant_m0]
    norm_num
  unfold AxisEvaluation.jetBound
  rw [tsum_congr h, tsum_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)]
  norm_num

/-- `J₁ = ∑ (n+1)(1/4)^n = 16/9`. -/
theorem jetBound_five_one (ε : ℝ) : AxisEvaluation.jetBound ε 5 1 0 = 16 / 9 := by
  have h : ∀ n : ℕ, AxisEvaluation.majorant ε 1 5 1 0 n =
      (n : ℝ) * (1 / 4 : ℝ) ^ n + (1 / 4 : ℝ) ^ n := by
    intro n
    rw [majorant_m0, show (5 : ℝ) / 20 = 1 / 4 by norm_num]
    ring
  have hr : ‖(1 / 4 : ℝ)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
    norm_num
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * (1 / 4 : ℝ) ^ n) :=
    (hasSum_coe_mul_geometric_of_norm_lt_one hr).summable
  have hs2 : Summable (fun n : ℕ => (1 / 4 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  unfold AxisEvaluation.jetBound
  rw [tsum_congr h, hs1.tsum_add hs2, tsum_coe_mul_geometric_of_norm_lt_one hr,
    tsum_geometric_of_lt_one (r := 1 / 4) (by norm_num) (by norm_num)]
  norm_num

/-- **Closed form of the stability scale.** `1 + 500 (J₀ + J₁) K = 1 + (14000/9) K`. -/
theorem stabilityScale_eq (ε K : ℝ) :
    AxisReference.stabilityScale ε K = 1 + 14000 / 9 * K := by
  unfold AxisReference.stabilityScale
  rw [jetBound_five_zero, jetBound_five_one]
  ring

/-- For the selected witness, `1 + (14000/9) K ≤ Λ`. -/
theorem selected_scale_ge :
    1 + 14000 / 9 *
        NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs ≤
      RadialSlopeBridge.stage.scale := by
  have hs := ActualPrimary.certificate.scale_stable
  rw [stabilityScale_eq] at hs
  exact hs

/-- `Λ ≥ 281/50 = 5.62` as soon as the error constant is at least `2079/700000`. -/
theorem selected_scale_ge_of
    (hK : 2079 / 700000 ≤
      NaturalProfile.profileErrorConstant RadialSlopeBridge.stage.preparation.inputs) :
    281 / 50 ≤ RadialSlopeBridge.stage.scale := by
  have := selected_scale_ge
  linarith

end GEMLANS.AxisPathReduction
