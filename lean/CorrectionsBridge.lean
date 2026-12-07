import GEMLANS.ScaleCertificateBridge

/-!
# GEMLA-NS Corrections Bridge — P5 correction pass

Adds theorems only; no earlier statement changes. Addresses the P5 review.

1. `slopeError_lt`, `s0_ge`: the scale certificate gives `J₁K/Λ < 1/500`, hence
   `s₀ = ∂_X U(0, 7/10) ≥ 1499/1000`.
2. `selected_second_derivative`: for all small `τ`, the selected axial velocity
   along the radial ray at the reference axis point is twice differentiable at
   `r = 0`, and its classical second derivative `∂²_r u_z,sel` equals `κ_sel(τ)`.
   Proof: on a neighbourhood of `r = 0` the selected field equals
   `q^(-A)·S_q(r²/(2q))` with `S_q` smooth, its first derivative is
   `(q^(-A)/q)·S_q'(r²/(2q))·r`, and `g(r)·r` with `g` continuous has derivative
   `g(0)` at `0`.
3. `kappaSel_eventually_pos`: `κ_sel(τ) > 0` for all small `τ`.
4. `kappaField`, `ellField`, `KmixOne`: the curvature, curvature length and
   transport ratio defined directly from the selected field, at viscosity one
   (the field of `CandidateProperties 1`). `mixed_ratio_limit_one`:
   `KmixOne(τ) → c_ref R² / Z_ℓ` with `R, Z_ℓ > 0`.
5. `mixed_ratio_limit_actual_witness`: for the scale sequence of upstream's
   `ActualCandidateAssembly.selected_witness`, whose velocity satisfies
   `CandidateProperties 1`, the same limit holds. No hypotheses.

The viscosity family `u_ν(t, x) = √ν · u₁(t, x/√ν)` leaves the ratio unchanged
by `TransportInvariant.K_viscosity_family` (Task 1R-A).
-/

noncomputable section

open Filter Set
open scoped Topology ContDiff
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CorrectionsBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open AxisLevelBridge
open AxisSandwichBridge
open AxisLimitBridge
open RadialSlopeBridge
open CurvatureLeadBridge
open SelectedCurvatureBridge
open MixedRatioBridge
open ScaleCertificateBridge

/-! ## 1. Explicit slope bounds -/

theorem slopeError_lt : slopeError < 1 / 500 := by
  have hs := ActualPrimary.certificate.scale_stable
  have hε := stage.preparation.inputs.coefficients.epsilon_pos
  have hJ0 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 0 0
  have hJ1 := AxisEvaluation.jetBound_nonneg hε (by norm_num : (1 : ℝ) ≤ 5) 1 0
  have hK := NaturalEntrance.profileErrorConstant_nonneg stage.preparation.inputs
  have hΛ := stage.scale_pos
  unfold AxisReference.stabilityScale at hs
  show AxisEvaluation.jetBound stage.preparation.inputs.coefficients.epsilon 5 1 0 *
      NaturalProfile.profileErrorConstant stage.preparation.inputs / stage.scale < 1 / 500
  rw [div_lt_iff₀ hΛ]
  nlinarith [mul_nonneg hJ0 hK, mul_nonneg hJ1 hK]

theorem s0_ge : 1499 / 1000 ≤ s0 := by
  have h := natural_slope_lower
  have he := slopeError_lt
  show 1499 / 1000 ≤ NaturalAxisBridge.partialY Unat (0, 7 / 10)
  linarith

theorem s0_pos : 0 < s0 := by linarith [s0_ge]

/-! ## 2. The classical second derivative of the selected field -/

theorem Gs_contDiff {Q : ℝ} (hQ : 0 < Q) : ContDiff ℝ ∞ (Gs Q) := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  rw [contDiff_iff_contDiffAt]
  intro X
  have hsm := SlowBorelBase.slowSum_smoothAt axial_admissible.strictMono hd.axial ActualPrimary.h
    (y := (Q, (X, (7 / 10 : ℝ)))) hQ
  have hpath : ContDiffAt ℝ ∞
      (fun Y : ℝ => ((Q, (Y, (7 / 10 : ℝ))) : SlowBorelBase.Chart)) X := by fun_prop
  exact hsm.comp X hpath

theorem phi_hasDerivAt {q r : ℝ} (hq : 0 < q) :
    HasDerivAt (fun r : ℝ => q ^ (-expA) * Gs q (r ^ 2 / (2 * q)))
      (q ^ (-expA) * (deriv (Gs q) (r ^ 2 / (2 * q)) * (r / q))) r := by
  have hqne : q ≠ 0 := hq.ne'
  have h1 : HasDerivAt (fun r : ℝ => r ^ 2 / (2 * q)) (r / q) r :=
    ((hasDerivAt_pow 2 r).div_const (2 * q)).congr_deriv (by
      rw [div_eq_div_iff (mul_pos two_pos hq).ne' hqne]
      norm_num
      try ring)
  have h2 : HasDerivAt (Gs q) (deriv (Gs q) (r ^ 2 / (2 * q))) (r ^ 2 / (2 * q)) :=
    ((Gs_contDiff hq).differentiable (by simp) _).hasDerivAt
  exact (h2.comp r h1).const_mul _

theorem mul_id_hasDerivAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    HasDerivAt (fun r => g r * r) (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  apply (hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr' : r ≠ 0 := hr
  rw [slope_def_field]
  simp [hr']

theorem dphi_hasDerivAt {q : ℝ} (hq : 0 < q) :
    HasDerivAt (deriv (fun r : ℝ => q ^ (-expA) * Gs q (r ^ 2 / (2 * q))))
      (q ^ (-expA) * dsel q / q) 0 := by
  have hfun : deriv (fun r : ℝ => q ^ (-expA) * Gs q (r ^ 2 / (2 * q))) =
      fun r => (q ^ (-expA) / q) * (deriv (Gs q) (r ^ 2 / (2 * q)) * r) := by
    funext r
    rw [(phi_hasDerivAt (r := r) hq).deriv]
    ring
  have hg : ContinuousAt (fun r : ℝ => deriv (Gs q) (r ^ 2 / (2 * q))) 0 :=
    ((Gs_contDiff hq).continuous_deriv (by simp)).continuousAt.comp (by fun_prop)
  rw [hfun]
  have h := (mul_id_hasDerivAt hg).const_mul (q ^ (-expA) / q)
  have hz : (0 : ℝ) ^ 2 / (2 * q) = 0 := by rw [zero_pow two_ne_zero, zero_div]
  simp only [hz] at h
  refine h.congr_deriv ?_
  unfold dsel
  ring

/-- **The selected field's radial curvature is a classical second derivative.**
For all small `τ`, `∂_r u_z,sel` is differentiable at the reference axis point and
`∂²_r u_z,sel = κ_sel(τ)` there. -/
theorem selected_second_derivative {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      HasDerivAt (deriv (selAxis a τ)) (kappaSel τ) 0 ∧
        deriv (deriv (selAxis a τ)) 0 = kappaSel τ := by
  obtain ⟨τ₀, hτ₀, heq⟩ := selected_ray_eq ha
  refine ⟨τ₀, hτ₀, fun τ hτ hτ0 => ?_⟩
  have hq : 0 < qref τ := div_pos hτ (by norm_num)
  have hXc : 0 < Xc := by unfold Xc; linarith [activeLeft_pos]
  have hT : Tendsto (fun r : ℝ => r ^ 2 / (2 * qref τ)) (𝓝 0) (𝓝 0) :=
    ((continuous_pow 2).div_const (2 * qref τ)).tendsto' 0 0 (by simp)
  have hev : selAxis a τ =ᶠ[𝓝 0]
      fun r => qref τ ^ (-expA) * Gs (qref τ) (r ^ 2 / (2 * qref τ)) := by
    filter_upwards [hT.eventually (eventually_lt_nhds hXc)] with r hr
    exact heq τ hτ hτ0 r hr.le
  have hd := hev.deriv
  have h := (dphi_hasDerivAt hq).congr_of_eventuallyEq hd
  exact ⟨h, h.deriv⟩

theorem kappaSel_eventually_pos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < kappaSel τ := by
  filter_upwards [dsel_tendsto.eventually (eventually_gt_nhds s0_pos), self_mem_nhdsWithin]
    with τ hd hτ
  have hτ0 : (0 : ℝ) < τ := hτ
  have hq : 0 < qref τ := div_pos hτ0 (by norm_num)
  unfold kappaSel
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hq _) hd) hq

/-! ## 3. Observables defined from the selected field, viscosity one -/

/-- Radial curvature of the selected field at the reference axis point:
`∂²_r u_z,sel(1 - τ, 0, z_ref(τ))`. -/
def kappaField (a : ℕ → ℕ) (τ : ℝ) : ℝ := deriv (deriv (selAxis a τ)) 0

/-- Radial curvature length of the selected field. -/
def ellField (a : ℕ → ℕ) (τ : ℝ) : ℝ := Real.sqrt (cref * τ ^ (-expA) / kappaField a τ)

/-- Axial length constant `Z_ℓ` (distinct from the axis function `Z(η)`). -/
abbrev Zl : ℝ := levLength (4 / 5 * cref)

/-- Mixed transport ratio of the selected (viscosity-one) field. -/
def KmixOne (a : ℕ → ℕ) (τ : ℝ) : ℝ :=
  cref * τ ^ (-expA) * ellField a τ ^ 2 / selLength a τ (4 / 5 * cref)

/-- **Mixed transport-ratio limit at viscosity one**, with every observable
defined from the selected field. -/
theorem mixed_ratio_limit_one {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    0 < Rcurv ∧ 0 < Zl ∧
      (∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < kappaField a τ) ∧
      Tendsto (fun τ => ellField a τ / τ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 Rcurv) ∧
      Tendsto (fun τ => selLength a τ (4 / 5 * cref) / τ ^ expD) (𝓝[>] 0) (𝓝 Zl) ∧
      Tendsto (fun τ => KmixOne a τ) (𝓝[>] 0) (𝓝 (cref * Rcurv ^ 2 / Zl)) := by
  obtain ⟨τ₀, hτ₀, hsec⟩ := selected_second_derivative ha
  obtain ⟨hR, -, hr⟩ := selected_curvature_length ha scaleHypothesis_holds
  obtain ⟨hZ, hz⟩ := windowed_selected_axis_length_limit ha
  have hlt : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ < τ₀ :=
    nhdsWithin_le_nhds (eventually_lt_nhds hτ₀)
  have hevK : ∀ᶠ τ in 𝓝[>] (0 : ℝ), kappaField a τ = kappaSel τ := by
    filter_upwards [hlt, self_mem_nhdsWithin] with τ h1 h2
    exact (hsec τ h2 h1).2
  have hevL : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ellField a τ = ellSel τ := by
    filter_upwards [hevK] with τ h
    unfold ellField ellSel
    rw [h]
  refine ⟨hR, hZ, ?_, ?_, hz, ?_⟩
  · filter_upwards [hevK, kappaSel_eventually_pos] with τ h1 h2
    rw [h1]
    exact h2
  · refine hr.congr' ?_
    filter_upwards [hevL] with τ h
    rw [h]
  · have hK := (mixed_ratio_limit_unconditional ha one_pos).2
    rw [one_mul] at hK
    refine hK.congr' ?_
    filter_upwards [hevL] with τ h
    unfold Kmix KmixOne
    rw [h, one_mul]

/-- **Mixed transport-ratio limit for the actual selected candidate.** For the
scale sequence of upstream's selected witness, whose velocity field satisfies
`CandidateProperties 1`, the mixed ratio built from that field converges to
`c_ref R² / Z_ℓ`, with `R, Z_ℓ > 0`. No hypotheses. -/
theorem mixed_ratio_limit_actual_witness :
    ∃ a : ℕ → ℕ, Tendsto (fun j => (a j : ℝ)) atTop atTop ∧
      (∃ u p f K, NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
        u = LocalAngularGrowth.selectedVelocity a) ∧
      0 < Rcurv ∧ 0 < Zl ∧
      Tendsto (fun τ => KmixOne a τ) (𝓝[>] 0) (𝓝 (cref * Rcurv ^ 2 / Zl)) := by
  obtain ⟨a, hs, ea, eb, ep, forcing, hc, hf, _⟩ := ActualCandidateAssembly.selected_witness
  have ha : Tendsto (fun j => (a j : ℝ)) atTop atTop := hs.2.2.2.2.1
  obtain ⟨hR, hZ, -, -, -, hK⟩ := mixed_ratio_limit_one ha
  exact ⟨a, ha, ⟨_, _, _, _, NavierStokesR3.ActualCandidate.of_localized_fields hc hf, rfl⟩,
    hR, hZ, hK⟩

end GEMLANS.CorrectionsBridge
