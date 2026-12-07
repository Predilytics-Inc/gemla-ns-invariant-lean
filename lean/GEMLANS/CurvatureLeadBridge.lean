import GEMLANS.NaturalIdentificationBridge

/-!
# GEMLA-NS Curvature Lead Bridge — Task 1S-g3c

The radial curvature length of the leading profile at the reference axis point.

At physical time `1 - τ` and similarity height `η_ref = 7/10`, the leading axial
velocity along the radial ray is

    u_lead(τ, r) = q^(-A) · G(r² / (2q)),   q = τ / (1 - η_ref²),

where `G(X) = dd.axial 0 (X, 7/10)` is the leading axial coefficient (this is
the fixed-time window chart: radius `r = √q · R`, `X = R²/2`).

The axis curvature is taken as the limit of the second difference quotient,

    κ(τ) = lim_{r → 0} 2 (u(r) - u(0)) / r²,

which equals `∂²_r u` at the axis for smooth fields and needs only a right
derivative of `G` at `0`.

1. `Unat_slice_hasDerivAt`: the natural entrance profile is differentiable in `X`
   at `(0, 7/10)`, with derivative `s₀ = ∂_X U_nat(0, 7/10)`.
2. `G_hasDerivWithinAt`: `G` has right derivative `s₀` at `0` (Task 1S-g3b).
3. `leadAxis_curvature`: `κ_lead(τ) = q^(-A) · s₀ / q`.
4. `ellLead_eq`: the curvature length `ℓ = √(c_ref τ^(-A) / κ_lead(τ))` equals
   `R · τ^(1/2)` with `R = √((14/5 + j) / ((51/100) s₀))`, for `s₀ > 0`.
5. `leading_curvature_length`: under the named scale hypothesis H_Λ (Task 1S-g3a),
   `R > 0` and items 3–4 hold for every `τ > 0`.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.CurvatureLeadBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open AxisLevelBridge
open RadialSlopeBridge
open NaturalIdentificationBridge

/-! ## The radial slope as a derivative -/

/-- `s₀ = ∂_X U_nat(0, 7/10)`. -/
abbrev s0 : ℝ := NaturalAxisBridge.partialY Unat (0, 7 / 10)

theorem Unat_slice_differentiable : DifferentiableAt ℝ (fun X => Unat (X, 7 / 10)) 0 := by
  have hq := NaturalEntrance.entrance_mem_strip ref_mem_entrance
  have hd := AxisEvaluation.mixedSeries_hasDerivAt_Y NaturalAxisCoefficients.window
    stage.preparation.inputs.coefficients.epsilon_pos stage.natural.profile.coefficients.2 0 0
    hq.1 hq.2
  rw [AxisEvaluation.mixedSeries_zero] at hd
  have hlin : DifferentiableAt ℝ (fun X : ℝ => stage.scale * X) 0 :=
    differentiableAt_id.const_mul _
  have hd' : DifferentiableAt ℝ (fun y => AxisEvaluation.profile NaturalAxisCoefficients.window _
      stage.natural.profile.coefficients.2 (y, 7 / 10)) (stage.scale * 0) := hd.differentiableAt
  have hcomp := hd'.comp (0 : ℝ) hlin
  simp only [Function.comp_def] at hcomp
  show DifferentiableAt ℝ (fun X => stage.natural.profile.family.U (X, 7 / 10)) 0
  rw [stage.natural.profile.U_eq]
  simp only [NaturalEntrance.axialField, NaturalProfile.affineProfile, NaturalProfile.pullback,
    NaturalProfile.rescalePoint]
  exact (hcomp.const_mul _).const_add _

theorem Unat_slice_hasDerivAt : HasDerivAt (fun X => Unat (X, 7 / 10)) s0 0 :=
  Unat_slice_differentiable.hasDerivAt

/-! ## The leading coefficient along the reference ray -/

/-- Leading axial coefficient at height `7/10`. -/
def G (X : ℝ) : ℝ := dd.axial 0 (X, 7 / 10)

theorem G_hasDerivWithinAt : HasDerivWithinAt G s0 (Icc 0 (4 / stage.scale)) 0 := by
  have hL : (0 : ℝ) ≤ 4 / stage.scale := (div_pos (by norm_num) stage.scale_pos).le
  exact Unat_slice_hasDerivAt.hasDerivWithinAt.congr eqOn_reference_segment
    (eqOn_reference_segment ⟨le_rfl, hL⟩)

/-- Fixed-time scale at height `7/10`. -/
def qref (τ : ℝ) : ℝ := τ / (1 - (7 / 10) ^ 2)

/-- Leading axial velocity at time `1 - τ`, radius `r`, height `7/10`. -/
def leadAxis (τ r : ℝ) : ℝ := (qref τ) ^ (-expA) * G (r ^ 2 / (2 * qref τ))

/-- Leading axis curvature. -/
def kappaLead (τ : ℝ) : ℝ := (qref τ) ^ (-expA) * s0 / qref τ

/-- **Axis curvature of the leading profile.** -/
theorem leadAxis_curvature {τ : ℝ} (hτ : 0 < τ) :
    Tendsto (fun r => 2 * (leadAxis τ r - leadAxis τ 0) / r ^ 2) (𝓝[≠] 0)
      (𝓝 (kappaLead τ)) := by
  have hq : 0 < qref τ := div_pos hτ (by norm_num)
  have h2q : (0 : ℝ) < 2 * qref τ := by linarith
  have hL : (0 : ℝ) < 4 / stage.scale := div_pos (by norm_num) stage.scale_pos
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp G_hasDerivWithinAt
  have hT : Tendsto (fun r : ℝ => r ^ 2 / (2 * qref τ)) (𝓝[≠] 0) (𝓝 0) :=
    (((continuous_pow 2).div_const (2 * qref τ)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hx : Tendsto (fun r : ℝ => r ^ 2 / (2 * qref τ)) (𝓝[≠] 0)
      (𝓝[Icc 0 (4 / stage.scale) \ {0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT, ?_⟩
    filter_upwards [hT.eventually (eventually_lt_nhds hL), self_mem_nhdsWithin] with r hr hr0
    have hr' : r ≠ 0 := hr0
    refine ⟨⟨div_nonneg (sq_nonneg r) h2q.le, hr.le⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    exact div_ne_zero (pow_ne_zero 2 hr') h2q.ne'
  have hlim := ((hslope.comp hx).const_mul ((qref τ) ^ (-expA))).div_const (qref τ)
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr : r ≠ 0 := hr0
  have hqne : qref τ ≠ 0 := hq.ne'
  have hz : (0 : ℝ) ^ 2 / (2 * qref τ) = 0 := by rw [zero_pow two_ne_zero, zero_div]
  simp only [Function.comp_def, slope_def_field, leadAxis]
  rw [hz]
  field_simp
  ring

/-! ## The curvature length -/

/-- Leading curvature length: `√(c_ref τ^(-A) / κ_lead(τ))`. -/
def ellLead (τ : ℝ) : ℝ := Real.sqrt (cref * τ ^ (-expA) / kappaLead τ)

/-- Its constant: `R = √((14/5 + j) / ((51/100) s₀))`. -/
def Rcurv : ℝ := Real.sqrt ((14 / 5 + jA) / (51 / 100 * s0))

theorem ellLead_eq {τ : ℝ} (hτ : 0 < τ) (hs : 0 < s0) :
    ellLead τ = Rcurv * τ ^ (1 / 2 : ℝ) := by
  have hb : (0 : ℝ) < 51 / 100 := by norm_num
  have hd : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have hqd : qref τ = τ / (51 / 100) := by
    unfold qref
    rw [hd]
  have hτA : 0 < τ ^ (-expA) := Real.rpow_pos_of_pos hτ _
  have hbA : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos hb _
  have hqA : (qref τ) ^ (-expA) = τ ^ (-expA) * (51 / 100 : ℝ) ^ expA := by
    rw [hqd, Real.div_rpow hτ.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul]
  have hj0 := j_pos
  have hτne := hτ.ne'
  have hτAne := hτA.ne'
  have hbAne := hbA.ne'
  have hsne := hs.ne'
  have hratio : cref * τ ^ (-expA) / kappaLead τ = (14 / 5 + jA) / (51 / 100 * s0) * τ := by
    unfold kappaLead
    rw [hqA, cref_eq, hqd]
    field_simp
  unfold ellLead Rcurv
  rw [hratio, Real.sqrt_mul (div_nonneg (by linarith) (mul_pos hb hs).le) τ,
    Real.sqrt_eq_rpow τ]

/-- **Leading curvature length (under H_Λ).** The radial curvature length of the
leading profile at the reference axis point is exactly `R · τ^(1/2)`, `R > 0`. -/
theorem leading_curvature_length (hΛ : ScaleHypothesis) :
    0 < Rcurv ∧ ∀ τ : ℝ, 0 < τ →
      Tendsto (fun r => 2 * (leadAxis τ r - leadAxis τ 0) / r ^ 2) (𝓝[≠] 0)
        (𝓝 (kappaLead τ)) ∧ ellLead τ = Rcurv * τ ^ (1 / 2 : ℝ) := by
  have hs : 0 < s0 := natural_slope_pos hΛ
  have hj0 := j_pos
  refine ⟨Real.sqrt_pos.mpr (div_pos (by linarith) (mul_pos (by norm_num) hs)), ?_⟩
  intro τ hτ
  exact ⟨leadAxis_curvature hτ, ellLead_eq hτ hs⟩

end GEMLANS.CurvatureLeadBridge
