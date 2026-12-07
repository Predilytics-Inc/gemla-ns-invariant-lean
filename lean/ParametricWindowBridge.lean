import GEMLANS.CorrectionsBridge

/-!
# GEMLA-NS Parametric Window Bridge — Task 1S-g5a-0

On-axis control of the selected field on every fixed multiple of the axial
similarity scale.

At time `1 - τ` the on-axis point of height `η` has physical height
`z = τ^D · g_z(η)` with `g_z(η) = η/(1 - η²)^D` (`AxisLevelBridge.zpos_eq`), so
`|z| ≤ C τ^D` is the condition `|g_z(η)| ≤ C`.

1. `open_selected_eq_base`, `open_selected_axial`: the window identification
   of Tasks 1S-d and 1S-e holds, eventually in the scale `Q`, for every
   `|η| < 1` (the original proofs use only `|η| < 1`).
2. `axis_error_eventually`: for every `ε > 0`, eventually in `Q`, uniformly in
   `|η| < 1`: `|Q^A u_z,sel(windowPoint Q 0 η) − (4η + j)| ≤ ε`.
3. `fixedTime_param`: for every `0 ≤ η_C < 1`, an eventual property in `Q`
   holds at fixed time for all `|η| ≤ η_C` (threshold depends on `η_C`).
4. `height_to_eta`: for every `C > 0` there is `η_C < 1` with
   `|g_z(η)| ≤ C → |η| ≤ η_C`.
5. `parametric_axis_control`: for every `C > 0` and `ε > 0`, for all small
   `τ`, `|τ^A u_z,sel − F(η)| ≤ ε` at every on-axis point with `|z| ≤ C τ^D`.
6. `onaxis_superlevel_localized`: for every `C > 0`, for all small `τ`, every
   on-axis point with `|z| ≤ C τ^D` at which `u_z ≥ (4/5) c_ref τ^(-A)` has
   `0 < η < 19/20`: within `|z| ≤ C τ^D` the on-axis superlevel set is the
   windowed one.

Thresholds depend on `C`; no uniformity in `C` is claimed. Points with
`|z(τ)|/τ^D → ∞` are not covered.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.ParametricWindowBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisStripBridge
open AxisLevelBridge
open AxisSandwichBridge

/-! ## 1. Window identification for every `|η| < 1` -/

theorem open_selected_eq_base {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| < 1 →
      LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) =
        FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
          ActualPrimary.upper ActualCandidateConstruction.selectedBudget
          (windowPoint Q R η) := by
  set Nr := ActualCandidateConstruction.residualBand
    ActualCandidateConstruction.selectedBudget ActualCandidateConstruction.selectedThreshold
  have hscale : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q < ChartScales.Q Nr :=
    Iio_mem_nhds (ChartScales.Q_pos Nr)
  have htime : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q < 1 / 4 := Iio_mem_nhds (by norm_num)
  have hcut : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), |(a 0 : ℝ) * Q| < 1 / 2 := by
    have hc : ContinuousAt (fun Q : ℝ => |(a 0 : ℝ) * Q|) (0 : ℝ) :=
      (continuousAt_const.mul continuousAt_id).abs
    have hlim : Tendsto (fun Q : ℝ => |(a 0 : ℝ) * Q|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  have hrad : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q * (2 * Xc) < 1 / 32 := by
    have hc : ContinuousAt (fun Q : ℝ => Q * (2 * Xc)) (0 : ℝ) :=
      continuousAt_id.mul continuousAt_const
    have hlim : Tendsto (fun Q : ℝ => Q * (2 * Xc)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  have hax : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q ^ CoordinateAlgebra.D ActualPrimary.h < 1 / 8 := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (CoordinateAlgebra.D ActualPrimary.h)
      (Or.inr D_pos.le)).tendsto
    have hlim : Tendsto (fun Q : ℝ => Q ^ CoordinateAlgebra.D ActualPrimary.h)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow D_pos.ne'] using hc
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hscale.filter_mono nhdsWithin_le_nhds, htime.filter_mono nhdsWithin_le_nhds,
    hcut.filter_mono nhdsWithin_le_nhds, hrad.filter_mono nhdsWithin_le_nhds,
    hax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with Q hQs hQ4 hQc hQr hQa hQpos R η hR hη1
  have hQ : (0 : ℝ) < Q := hQpos
  have hX : R ^ 2 / 2 < NominalConeAssembly.activeLeft ActualPrimary.nominal :=
    lt_of_le_of_lt hR Xc_lt_activeLeft
  have hRsq : Q * R ^ 2 < 1 / 32 := by
    have : Q * R ^ 2 ≤ Q * (2 * Xc) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ.le
    linarith
  have hz : Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| < 1 / 8 := by
    have hpow : 0 ≤ Q ^ CoordinateAlgebra.D ActualPrimary.h := Real.rpow_nonneg hQ.le _
    have : Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| ≤
        Q ^ CoordinateAlgebra.D ActualPrimary.h * 1 :=
      mul_le_mul_of_nonneg_left hη1.le hpow
    linarith
  exact AxialTwoPointNonvanishingBridge.selectedVelocity_eq_base_at_exterior ha
    (window_exterior hQ hQs hη1 hX) (window_cutoff (R := R) hQ hη1 hQc)
    (window_time (R := R) (η := η) hQ.le hQ4.le) (window_mem_plateau hQ.le hRsq hz)

theorem open_selected_axial {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| < 1 →
      LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) 2 =
        Q ^ (-CoordinateAlgebra.A ActualPrimary.h) *
          SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (R ^ 2 / 2, η)) := by
  filter_upwards [open_selected_eq_base ha, self_mem_nhdsWithin]
    with Q hEq hQpos R η hR hη1
  have hQ : (0 : ℝ) < Q := hQpos
  rw [hEq R η hR hη1]
  have hax := SlowBorelBase.baseVelocity_axial
    (FinalSlowBase.scales_strictMono ActualPrimary.certificate ActualPrimary.modulation
      ActualPrimary.upper ActualCandidateConstruction.selectedBudget)
    h_pos h_lt_half
    (FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation)
    Cn (t := 1 - Q * (1 - η ^ 2)) (window_time_lt_one hQ hη1) (windowPosition Q R η)
  change _ = (SlowBorelBase.cartesianChart ActualPrimary.h
      (1 - Q * (1 - η ^ 2), windowPosition Q R η)).1 ^
        (-CoordinateAlgebra.A ActualPrimary.h) •
      SlowBorelBase.slowSum S ActualPrimary.h dd.axial
        (SlowBorelBase.cartesianChart ActualPrimary.h
          (1 - Q * (1 - η ^ 2), windowPosition Q R η)) at hax
  rw [window_cartesianChart hQ hη1, smul_eq_mul] at hax
  exact hax

/-! ## 2. Uniform on-axis error in the scale variable -/

theorem axis_error_eventually {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ η : ℝ, |η| < 1 →
      |Q ^ CoordinateAlgebra.A ActualPrimary.h *
          LocalAngularGrowth.selectedVelocity a (windowPoint Q 0 η) 2 - (4 * η + jA)| ≤ ε := by
  obtain ⟨B, hB, hb⟩ := axial_base_bound_to_axis
  have hp : 0 < 2 * ActualPrimary.h := by linarith [h_pos]
  have hsmall : ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), Q < 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1))
  have hrate : ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), B * Q ^ (2 * ActualPrimary.h) < ε := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (2 * ActualPrimary.h)
      (Or.inr hp.le)).tendsto
    have hlim : Tendsto (fun Q : ℝ => B * Q ^ (2 * ActualPrimary.h)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h0 : Tendsto (fun Q : ℝ => Q ^ (2 * ActualPrimary.h)) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa [Real.zero_rpow hp.ne'] using hc
      simpa using h0.const_mul B
    exact nhdsWithin_le_nhds (hlim.eventually (eventually_lt_nhds hε))
  have hX : (0 : ℝ) ^ 2 / 2 ≤ Xc := by
    rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num]
    unfold Xc
    linarith [activeLeft_pos]
  filter_upwards [open_selected_axial ha, self_mem_nhdsWithin, hsmall, hrate]
    with Q hEq hQpos hQ1 hQe η hη
  have hQ : (0 : ℝ) < Q := hQpos
  obtain ⟨hl, hu⟩ := abs_lt.mp hη
  rw [hEq 0 η hX hη, ← mul_assoc, ← Real.rpow_add hQ, add_neg_cancel, Real.rpow_zero, one_mul]
  have hb' := hb Q hQ hQ1.le (0 ^ 2 / 2) η (by norm_num) hX hη.le
  rw [show (0 : ℝ) ^ 2 / 2 = 0 by norm_num] at hb' ⊢
  rw [leading_axis ⟨hl.le, hu.le⟩] at hb'
  linarith

/-! ## 3. Fixed time for any `η_C < 1` -/

theorem fixedTime_param {P : ℝ → Prop} (h : ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), P Q)
    {ηC : ℝ} (h0 : 0 ≤ ηC) (h1 : ηC < 1) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₀ → |η| ≤ ηC → P (τ / (1 - η ^ 2)) := by
  obtain ⟨u, hu0, hsub⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  have hκ : 0 < 1 - ηC ^ 2 := by nlinarith
  refine ⟨u * (1 - ηC ^ 2), mul_pos hu0 hκ, fun τ η hτ hτ0 hη => ?_⟩
  have hη2 : η ^ 2 ≤ ηC ^ 2 := by
    nlinarith [mul_le_mul hη hη (abs_nonneg η) h0, sq_abs η]
  have hb : 0 < 1 - η ^ 2 := by linarith
  have hpos : 0 < τ / (1 - η ^ 2) := div_pos hτ hb
  have hle : τ / (1 - η ^ 2) ≤ τ / (1 - ηC ^ 2) := by
    rw [div_le_div_iff₀ hb hκ]
    exact mul_le_mul_of_nonneg_left (by linarith) hτ.le
  have hlt : τ / (1 - ηC ^ 2) < u := by
    rw [div_lt_iff₀ hκ]
    exact hτ0
  refine hsub ?_ hpos
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  linarith

/-! ## 4. From physical height to similarity height -/

theorem height_to_eta {C : ℝ} (hC : 0 < C) :
    ∃ ηC : ℝ, 0 ≤ ηC ∧ ηC < 1 ∧ ∀ η : ℝ, |η| < 1 → |gz η| ≤ C → |η| ≤ ηC := by
  have hc4 : 0 < 1 / (4 * C) := by positivity
  set δ : ℝ := min (1 / 2) ((1 / (4 * C)) ^ expD⁻¹) with hδdef
  have hδpos : 0 < δ := lt_min (by norm_num) (Real.rpow_pos_of_pos hc4 _)
  have hδh : δ ≤ 1 / 2 := min_le_left _ _
  have hδD : δ ^ expD ≤ 1 / (4 * C) := by
    have h1 : δ ^ expD ≤ ((1 / (4 * C)) ^ expD⁻¹) ^ expD :=
      Real.rpow_le_rpow hδpos.le (min_le_right _ _) expD_pos.le
    rwa [Real.rpow_inv_rpow hc4.le expD_pos.ne'] at h1
  refine ⟨Real.sqrt (1 - δ), Real.sqrt_nonneg _, ?_, ?_⟩
  · rw [Real.sqrt_lt' one_pos, one_pow]
    linarith
  · intro η hη hg
    by_contra hcon
    have hlt : Real.sqrt (1 - δ) < |η| := not_le.mp hcon
    have habs : 0 < |η| := lt_of_le_of_lt (Real.sqrt_nonneg _) hlt
    have hsq : 1 - δ < η ^ 2 := by
      have := (Real.sqrt_lt' habs).mp hlt
      rwa [sq_abs] at this
    have hb0 : 0 < 1 - η ^ 2 := one_sub_sq_pos hη
    have hpow : (1 - η ^ 2) ^ expD ≤ 1 / (4 * C) :=
      (Real.rpow_le_rpow hb0.le (by linarith) expD_pos.le).trans hδD
    have hp0 : 0 < (1 - η ^ 2) ^ expD := Real.rpow_pos_of_pos hb0 _
    have hη2 : 1 / 2 ≤ |η| := by
      by_contra h
      have h' := not_le.mp h
      have : η ^ 2 < 1 / 4 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg η]
      linarith
    have hgz : |gz η| = |η| / (1 - η ^ 2) ^ expD := by
      unfold gz
      rw [abs_div, abs_of_pos hp0]
    have hkey : 2 * C ≤ |gz η| := by
      rw [hgz, le_div_iff₀ hp0]
      have h4 : 2 * C * (1 / (4 * C)) = 1 / 2 := by
        field_simp
        try ring
      calc 2 * C * (1 - η ^ 2) ^ expD ≤ 2 * C * (1 / (4 * C)) :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = 1 / 2 := h4
        _ ≤ |η| := hη2
    linarith

/-! ## 5. Parametric on-axis control -/

/-- **On-axis control on every fixed multiple of the similarity scale.** For
every `C > 0` and `ε > 0`, for all small `τ`, the rescaled selected axial
velocity is within `ε` of the leading profile `F(η)` at every on-axis point
with `|z| ≤ C τ^D` (that is, `|g_z(η)| ≤ C`). -/
theorem parametric_axis_control {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    {C : ℝ} (hC : 0 < C) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₁ → |η| < 1 → |gz η| ≤ C →
      |Fsel a τ η - Fax η| ≤ ε := by
  obtain ⟨ηC, h0, h1, hηC⟩ := height_to_eta hC
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_param (axis_error_eventually ha hε) h0 h1
  refine ⟨τ₀, hτ₀, fun τ η hτ hτ0 hη hg => ?_⟩
  have hηle := hηC η hη hg
  have hbd := hP τ η hτ hτ0 hηle η hη
  have hb0 : 0 < 1 - η ^ 2 := one_sub_sq_pos hη
  have hQ : 0 < τ / (1 - η ^ 2) := div_pos hτ hb0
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
  calc _ ≤ 1 * ε := mul_le_mul hp1 hbd (abs_nonneg _) zero_le_one
    _ = ε := one_mul ε

/-- **The on-axis superlevel set within every fixed multiple of the
similarity scale is the windowed one.** For every `C > 0`, for all small `τ`,
an on-axis point with `|z| ≤ C τ^D` at which `u_z ≥ (4/5) c_ref τ^(-A)` has
similarity height in `(0, 19/20)`. -/
theorem onaxis_superlevel_localized {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) {C : ℝ} (hC : 0 < C) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ η : ℝ, 0 < τ → τ < τ₁ → |η| < 1 → |gz η| ≤ C →
      4 / 5 * cref ≤ Fsel a τ η → η ∈ Ioo 0 (19 / 20) := by
  have hc := cref_ge
  have hj := j_le
  obtain ⟨τ₁, hτ₁, hctl⟩ := parametric_axis_control ha hC (show 0 < cref / 20 by linarith)
  refine ⟨τ₁, hτ₁, fun τ η hτ hτ1 hη hg hF => ?_⟩
  have he := (abs_le.mp (hctl τ η hτ hτ1 hη hg)).2
  obtain ⟨hl, hu⟩ := abs_lt.mp hη
  constructor
  · by_contra h0
    have := Fax_le_j hl.le (not_lt.mp h0)
    linarith
  · by_contra h1
    have := Fax_lt_top (not_lt.mp h1) hu.le
    linarith

end GEMLANS.ParametricWindowBridge
