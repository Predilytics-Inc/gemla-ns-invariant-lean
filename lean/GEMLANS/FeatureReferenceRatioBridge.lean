import GEMLANS.LevelAverageBridge

/-!
# GEMLA-NS Feature Reference Ratio Bridge — WP1a of the G4 closure plan

The single-feature limits of `SingleFeatureLimitBridge` (Theorem 5.7) and
`LevelAverageBridge` (Theorem 5.8) and the mixed-ratio limits of
`CorrectionsBridge` (Theorem 5.3) hold for one field, the selected velocity with
the schedule `sched`. This module compares the two kinds of observable.

* **Mixed limits for `sched`** (`mixed_limits_sched`): `ℓ_r/τ^(1/2) → R`,
  `ℓ_z/τ^D → Z_ℓ` and `K_mix → c_ref R²/Z_ℓ`, specialised from
  `CorrectionsBridge.mixed_ratio_limit_one`.
* **Levels outside a countable set** (`feature_reference_limits`): for every
  level parameter `j ∈ (0, 1/2) \ E`,
  `(ℓ_r^𝒮/ℓ_r)² → 2 L_r/R²`, `ℓ_z/ℓ_z^𝒮 → Z_ℓ/L_z` and
  `K_𝒮/K_mix → (2 L_r/R²)(Z_ℓ/L_z)`; the rescaled forms are
  `feature_reference_limits_rescaled`.
* **Band average** (`band_reference_limits`): with the band averages of
  Theorem 5.8, `2⟨ℓ_r²/(2τ)⟩/(ℓ_r/τ^(1/2))² → 2⟨e_R⟩/R²`,
  `(ℓ_z/τ^D)/⟨ℓ_z^𝒮/τ^D⟩ → Z_ℓ/⟨e_Z⟩` and
  `U_ref⟨ℓ_r²⟩/⟨ℓ_z⟩ ÷ K_mix → (2⟨e_R⟩/R²)(Z_ℓ/⟨e_Z⟩)`, with no level excluded.

Here `ℓ_r^𝒮² = 2 radExt` and `ℓ_z^𝒮 = axExt` are the extents of the plateau-
anchored component, `ℓ_r = ellField sched` the radial curvature length and
`ℓ_z = selLength sched (4/5 c_ref)` the windowed on-axis length. No hypothesis
beyond those of the cited theorems is used. The same-band on-axis length (WP1b)
and the axis-path condition (WP1c) are separate modules.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace GEMLANS.FeatureReferenceRatioBridge

open GEMLANS.StageTailBridge GEMLANS.SelectedFrameBridge
  GEMLANS.SingleFeatureLimitBridge GEMLANS.LevelAverageBridge

/-! ## Elementary identities -/

theorem div_ratio {a b t : ℝ} (ht : t ≠ 0) : a / t / (b / t) = a / b := by
  rw [div_div_eq_mul_div, div_mul_cancel₀ a ht]

theorem rpow_half_sq {τ : ℝ} (hτ : 0 < τ) : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]
  norm_num

/-- `2 (R/τ) / (e/τ^(1/2))² = 2 R / e²` for `τ > 0`. -/
theorem radial_ratio_eq {R e τ : ℝ} (hτ : 0 < τ) :
    2 * (R / τ) / (e / τ ^ (1 / 2 : ℝ)) ^ 2 = 2 * R / e ^ 2 := by
  rw [div_pow, rpow_half_sq hτ, ← mul_div_assoc, div_ratio hτ.ne']

/-- `(Z/τ^D) / (A/τ^D) = Z/A` for `τ > 0`. -/
theorem axial_ratio_eq {Z A τ : ℝ} (hτ : 0 < τ) :
    Z / τ ^ Dexp / (A / τ ^ Dexp) = Z / A :=
  div_ratio (Real.rpow_pos_of_pos hτ Dexp).ne'

/-- The limit value of `K_𝒮/K_mix`. -/
theorem value_eq {c R Z Lr Lz : ℝ} (hc : c ≠ 0) (hR : R ≠ 0) (hZ : Z ≠ 0) (hLz : Lz ≠ 0) :
    2 * c * Lr / Lz / (c * R ^ 2 / Z) = 2 * Lr / R ^ 2 * (Z / Lz) := by
  have hR2 : R ^ 2 ≠ 0 := pow_ne_zero 2 hR
  field_simp
  try ring

/-! ## The mixed-ratio limits for the schedule `sched` -/

theorem mixed_limits_sched :
    0 < CurvatureLeadBridge.Rcurv ∧ 0 < CorrectionsBridge.Zl ∧
      Tendsto (fun τ => CorrectionsBridge.ellField sched τ / τ ^ (1 / 2 : ℝ)) (𝓝[>] 0)
        (𝓝 CurvatureLeadBridge.Rcurv) ∧
      Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (4 / 5 * AxisLevelBridge.cref) /
          τ ^ Dexp) (𝓝[>] 0) (𝓝 CorrectionsBridge.Zl) ∧
      Tendsto (fun τ => CorrectionsBridge.KmixOne sched τ) (𝓝[>] 0)
        (𝓝 (AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl)) := by
  obtain ⟨hR, hZ, -, hr, hz, hK⟩ :=
    CorrectionsBridge.mixed_ratio_limit_one (a := sched) sched_tendsto
  exact ⟨hR, hZ, hr, hz, hK⟩

/-! ## Levels outside a countable set -/

/-- **Rescaled form.** For every level parameter outside a countable set, the
three comparison quotients converge, written with the rescaled lengths. -/
theorem feature_reference_limits_rescaled :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, 0 < j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => radExt (selectedAxial sched) j τ / τ) (𝓝[>] 0) (𝓝 Lr) ∧
        Tendsto (fun τ => axExt (selectedAxial sched) j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 Lz) ∧
        Tendsto (fun τ => 2 * (radExt (selectedAxial sched) j τ / τ) /
            (CorrectionsBridge.ellField sched τ / τ ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0)
          (𝓝 (2 * Lr / CurvatureLeadBridge.Rcurv ^ 2)) ∧
        Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (4 / 5 * AxisLevelBridge.cref) /
            τ ^ Dexp / (axExt (selectedAxial sched) j τ / τ ^ Dexp)) (𝓝[>] 0)
          (𝓝 (CorrectionsBridge.Zl / Lz)) ∧
        Tendsto (fun τ => KS (selectedAxial sched) j τ / CorrectionsBridge.KmixOne sched τ)
          (𝓝[>] 0) (𝓝 (2 * Lr / CurvatureLeadBridge.Rcurv ^ 2 * (CorrectionsBridge.Zl / Lz))) := by
  obtain ⟨hR, hZ, hr, hz, hK⟩ := mixed_limits_sched
  obtain ⟨E, hE, hlim⟩ := selected_single_feature_limit
  refine ⟨E, hE, fun j hj0 hj1 hjE => ?_⟩
  obtain ⟨Lr, Lz, hLr, hLz, hrad, hax, hKS⟩ := hlim j hj0 hj1 hjE
  have hc := AxisLevelBridge.cref_pos
  refine ⟨Lr, Lz, hLr, hLz, hrad, hax, ?_, ?_, ?_⟩
  · exact (hrad.const_mul 2).div (hr.pow 2) (pow_ne_zero 2 hR.ne')
  · exact hz.div hax hLz.ne'
  · have hden : AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl ≠ 0 :=
      (div_pos (mul_pos hc (pow_pos hR 2)) hZ).ne'
    have hlim2 : Tendsto
        (fun τ => KS (selectedAxial sched) j τ / CorrectionsBridge.KmixOne sched τ) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * Lr / Lz /
          (AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl))) :=
      hKS.div hK hden
    rwa [value_eq hc.ne' hR.ne' hZ.ne' hLz.ne'] at hlim2

/-- **Levels outside a countable set, physical lengths.** For every level
parameter `j ∈ (0, 1/2) \ E`: `(ℓ_r^𝒮/ℓ_r)² → 2 L_r/R²`, `ℓ_z/ℓ_z^𝒮 → Z_ℓ/L_z`
and `K_𝒮/K_mix → (2 L_r/R²)(Z_ℓ/L_z)`. -/
theorem feature_reference_limits :
    ∃ E : Set ℝ, E.Countable ∧ ∀ j, 0 < j → j < 1 / 2 → j ∉ E →
      ∃ Lr Lz : ℝ, 0 < Lr ∧ 0 < Lz ∧
        Tendsto (fun τ => 2 * radExt (selectedAxial sched) j τ /
            CorrectionsBridge.ellField sched τ ^ 2) (𝓝[>] 0)
          (𝓝 (2 * Lr / CurvatureLeadBridge.Rcurv ^ 2)) ∧
        Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (4 / 5 * AxisLevelBridge.cref) /
            axExt (selectedAxial sched) j τ) (𝓝[>] 0) (𝓝 (CorrectionsBridge.Zl / Lz)) ∧
        Tendsto (fun τ => KS (selectedAxial sched) j τ / CorrectionsBridge.KmixOne sched τ)
          (𝓝[>] 0) (𝓝 (2 * Lr / CurvatureLeadBridge.Rcurv ^ 2 * (CorrectionsBridge.Zl / Lz))) := by
  obtain ⟨E, hE, hlim⟩ := feature_reference_limits_rescaled
  refine ⟨E, hE, fun j hj0 hj1 hjE => ?_⟩
  obtain ⟨Lr, Lz, hLr, hLz, -, -, hrr, hzz, hKK⟩ := hlim j hj0 hj1 hjE
  refine ⟨Lr, Lz, hLr, hLz, ?_, ?_, hKK⟩
  · refine hrr.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact radial_ratio_eq hτ
  · refine hzz.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with τ hτ
    exact axial_ratio_eq hτ

/-! ## Band average, no level excluded -/

/-- **Band average.** With the cap height `a` of Theorem 5.8 and the band
averages `⟨e_R⟩ = wid⁻¹ ∫ e_R`, `⟨e_Z⟩ = wid⁻¹ ∫ e_Z` over the pre-specified
band of levels (`(4/5) U_ref` to `(9/10) U_ref`):
`2⟨ℓ_r²/(2τ)⟩/(ℓ_r/τ^(1/2))² → 2⟨e_R⟩/R²`,
`(ℓ_z/τ^D)/⟨ℓ_z^𝒮/τ^D⟩ → Z_ℓ/⟨e_Z⟩`, and the averaged ratio
`U_ref⟨ℓ_r²⟩/⟨ℓ_z⟩` divided by `K_mix` tends to
`(2⟨e_R⟩/R²)(Z_ℓ/⟨e_Z⟩)`. -/
theorem band_reference_limits :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < wid⁻¹ * (∫ j in jBot..jTop, eR a j) ∧ 0 < wid⁻¹ * (∫ j in jBot..jTop, eZ a j) ∧
      Tendsto (fun τ => 2 * avgR (selectedAxial sched) τ /
          (CorrectionsBridge.ellField sched τ / τ ^ (1 / 2 : ℝ)) ^ 2) (𝓝[>] 0)
        (𝓝 (2 * (wid⁻¹ * ∫ j in jBot..jTop, eR a j) / CurvatureLeadBridge.Rcurv ^ 2)) ∧
      Tendsto (fun τ => AxisSandwichBridge.selLength sched τ (4 / 5 * AxisLevelBridge.cref) /
          τ ^ Dexp / avgZ (selectedAxial sched) τ) (𝓝[>] 0)
        (𝓝 (CorrectionsBridge.Zl / (wid⁻¹ * ∫ j in jBot..jTop, eZ a j))) ∧
      Tendsto (fun τ => KSavg (selectedAxial sched) τ / CorrectionsBridge.KmixOne sched τ)
        (𝓝[>] 0)
        (𝓝 (2 * (wid⁻¹ * ∫ j in jBot..jTop, eR a j) / CurvatureLeadBridge.Rcurv ^ 2 *
          (CorrectionsBridge.Zl / (wid⁻¹ * ∫ j in jBot..jTop, eZ a j)))) := by
  obtain ⟨hR, hZ, hr, hz, hK⟩ := mixed_limits_sched
  obtain ⟨a, ha9, ha1, hIR, hIZ, hAR, hAZ, hKa, -⟩ := selected_level_average
  have hc := AxisLevelBridge.cref_pos
  have hw : 0 < wid⁻¹ := inv_pos.mpr wid_pos
  have hwR : 0 < wid⁻¹ * (∫ j in jBot..jTop, eR a j) := mul_pos hw hIR
  have hwZ : 0 < wid⁻¹ * (∫ j in jBot..jTop, eZ a j) := mul_pos hw hIZ
  refine ⟨a, ha9, ha1, hwR, hwZ, ?_, ?_, ?_⟩
  · exact (hAR.const_mul 2).div (hr.pow 2) (pow_ne_zero 2 hR.ne')
  · exact hz.div hAZ hwZ.ne'
  · have hden : AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl ≠ 0 :=
      (div_pos (mul_pos hc (pow_pos hR 2)) hZ).ne'
    have hlim2 : Tendsto
        (fun τ => KSavg (selectedAxial sched) τ / CorrectionsBridge.KmixOne sched τ) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j) /
          (AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl))) :=
      hKa.div hK hden
    have hval : 2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j) /
          (AxisLevelBridge.cref * CurvatureLeadBridge.Rcurv ^ 2 / CorrectionsBridge.Zl) =
        2 * (wid⁻¹ * ∫ j in jBot..jTop, eR a j) / CurvatureLeadBridge.Rcurv ^ 2 *
          (CorrectionsBridge.Zl / (wid⁻¹ * ∫ j in jBot..jTop, eZ a j)) := by
      have hw0 : wid⁻¹ ≠ 0 := hw.ne'
      have hwid : wid ≠ 0 := wid_pos.ne'
      have hIZ0 : (∫ j in jBot..jTop, eZ a j) ≠ 0 := hIZ.ne'
      have hc0 : AxisLevelBridge.cref ≠ 0 := hc.ne'
      have hR0 : CurvatureLeadBridge.Rcurv ^ 2 ≠ 0 := pow_ne_zero 2 hR.ne'
      have hZ0 : CorrectionsBridge.Zl ≠ 0 := hZ.ne'
      field_simp
      try ring
    rwa [hval] at hlim2

end GEMLANS.FeatureReferenceRatioBridge
