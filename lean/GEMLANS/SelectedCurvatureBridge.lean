import GEMLANS.CurvatureLeadBridge

/-!
# GEMLA-NS Selected Curvature Bridge — Task 1S-g3e

The radial curvature length of the selected field at the reference axis point.

At time `1 - τ` and height `η_ref = 7/10`, the radial ray `r ↦ r e₀ + z_ref e₂`
consists of window points at the single scale `q = τ/0.51` (`windowPoint q R η_ref`
with `R = r/√q`). For small `τ` the window identity of Task 1S-e therefore holds
along the whole ray segment `r²/(2q) ≤ X_c`:

    u_sel(τ, r) = q^(-A) · S_q(r²/(2q)),   S_q(X) = slowSum(q, (X, 7/10)).

1. `ray_curvature`: for any `G` with right derivative `d` at `0`,
   `lim_{r→0} 2(q^(-A)G(r²/2q) - q^(-A)G(0))/r² = q^(-A) d / q`.
2. `selected_ray_curvature`: the selected field's axis curvature is
   `κ_sel(τ) = q^(-A) · S_q'(0) / q` for all small `τ`.
3. `slice_deriv_le`, `dsel_bound`: the order-one jet bound of upstream's
   `normalized_correction_bound` (whose `scaleMap` rescales only the `q`
   coordinate) gives `|S_q'(0) - s₀| ≤ C q^(2h)`.
4. `selected_curvature_length`: under H_Λ, the selected curvature length
   `ℓ_sel(τ) = √(c_ref τ^(-A) / κ_sel(τ))` satisfies `ℓ_sel(τ)/τ^(1/2) → R > 0`,
   the leading constant of Task 1S-g3c.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.SelectedCurvatureBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisLevelBridge
open RadialSlopeBridge
open NaturalIdentificationBridge
open CurvatureLeadBridge

/-! ## A curvature limit for any right-differentiable profile -/

theorem ray_curvature {Gf : ℝ → ℝ} {d c q : ℝ} (hq : 0 < q) (hc : 0 < c)
    (hG : HasDerivWithinAt Gf d (Icc 0 c) 0) :
    Tendsto (fun r => 2 * (q ^ (-expA) * Gf (r ^ 2 / (2 * q)) -
        q ^ (-expA) * Gf (0 ^ 2 / (2 * q))) / r ^ 2) (𝓝[≠] 0) (𝓝 (q ^ (-expA) * d / q)) := by
  have h2q : (0 : ℝ) < 2 * q := by linarith
  have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hG
  have hT : Tendsto (fun r : ℝ => r ^ 2 / (2 * q)) (𝓝[≠] 0) (𝓝 0) :=
    (((continuous_pow 2).div_const (2 * q)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have hx : Tendsto (fun r : ℝ => r ^ 2 / (2 * q)) (𝓝[≠] 0) (𝓝[Icc 0 c \ {0}] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨hT, ?_⟩
    filter_upwards [hT.eventually (eventually_lt_nhds hc), self_mem_nhdsWithin] with r hr hr0
    have hr' : r ≠ 0 := hr0
    refine ⟨⟨div_nonneg (sq_nonneg r) h2q.le, hr.le⟩, ?_⟩
    rw [Set.mem_singleton_iff]
    exact div_ne_zero (pow_ne_zero 2 hr') h2q.ne'
  have hlim := ((hslope.comp hx).const_mul (q ^ (-expA))).div_const q
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr0
  have hr : r ≠ 0 := hr0
  have hqne : q ≠ 0 := hq.ne'
  have hz : (0 : ℝ) ^ 2 / (2 * q) = 0 := by rw [zero_pow two_ne_zero, zero_div]
  simp only [Function.comp_def, slope_def_field]
  rw [hz]
  field_simp
  ring

/-! ## The slow sum along the reference ray -/

theorem axial_admissible :
    SlowBorelBase.AdmissibleScales ActualPrimary.h dd.axial (SlowBorelBase.innerBox 0 Xc) S := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  have ha := FinalSlowBase.scales_admissible_on ActualPrimary.certificate ActualPrimary.modulation
    ActualPrimary.upper ActualCandidateConstruction.selectedBudget
    (lo := 0) (hi := Xc) le_rfl Xc_le_boxRadius
  exact SlowBorelBase.admissible_component hd ha 5

/-- The slow sum along the ray at scale `Q`. -/
def Gs (Q X : ℝ) : ℝ := SlowBorelBase.slowSum S ActualPrimary.h dd.axial (Q, (X, 7 / 10))

/-- Its radial slope at the axis. -/
def dsel (Q : ℝ) : ℝ := deriv (Gs Q) 0

theorem Gs_hasDerivAt {Q : ℝ} (hQ : 0 < Q) : HasDerivAt (Gs Q) (dsel Q) 0 := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  have hsm := SlowBorelBase.slowSum_smoothAt axial_admissible.strictMono hd.axial ActualPrimary.h
    (y := (Q, ((0 : ℝ), (7 / 10 : ℝ)))) hQ
  have hpath : DifferentiableAt ℝ
      (fun X : ℝ => ((Q, (X, (7 / 10 : ℝ))) : SlowBorelBase.Chart)) 0 := by fun_prop
  exact ((hsm.differentiableAt (by simp)).comp (0 : ℝ) hpath).hasDerivAt

theorem dd_slice_hasDerivAt : HasDerivAt (fun X => dd.axial 0 (X, 7 / 10)) s0 0 := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  have hpath : DifferentiableAt ℝ (fun X : ℝ => ((X, (7 / 10 : ℝ)) : SlowBorelBase.Inner)) 0 := by
    fun_prop
  have hdiff : DifferentiableAt ℝ (fun X => dd.axial 0 (X, 7 / 10)) 0 :=
    ((hd.axial 0).differentiable (by simp) _).comp (0 : ℝ) hpath
  have h1 := hdiff.hasDerivAt
  have hL : (0 : ℝ) < 4 / stage.scale := div_pos (by norm_num) stage.scale_pos
  have huniq : UniqueDiffWithinAt ℝ (Icc 0 (4 / stage.scale)) 0 :=
    uniqueDiffOn_Icc hL 0 ⟨le_rfl, hL.le⟩
  have heq := huniq.eq_deriv _ h1.hasDerivWithinAt G_hasDerivWithinAt
  rw [heq] at h1
  exact h1

/-! ## The order-one jet bound -/

theorem slice_deriv_le {F : SlowBorelBase.Chart → ℝ} {q : ℝ}
    (hF : DifferentiableAt ℝ F (q, ((0 : ℝ), (7 / 10 : ℝ)))) :
    |deriv (fun X : ℝ => F (q, (X, 7 / 10))) 0| ≤
      ‖SlowBorelBase.blownJet 1 F (q, ((0 : ℝ), (7 / 10 : ℝ)))‖ := by
  let g := F ∘ SlowBorelBase.scaleMap q
  have hg : DifferentiableAt ℝ g (1, ((0 : ℝ), (7 / 10 : ℝ))) :=
    DifferentiableAt.comp (1, ((0 : ℝ), (7 / 10 : ℝ))) (by simpa using hF)
      (SlowBorelBase.scaleMap q).differentiableAt
  have hc0 : HasDerivAt (fun X : ℝ => (((1 : ℝ), ((0 : ℝ), (7 / 10 : ℝ))) : SlowBorelBase.Chart) +
      X • (((0 : ℝ), ((1 : ℝ), (0 : ℝ))) : SlowBorelBase.Chart))
      ((1 : ℝ) • (((0 : ℝ), ((1 : ℝ), (0 : ℝ))) : SlowBorelBase.Chart)) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).smul_const _).const_add _
  have e1 : (fun X : ℝ => (((1 : ℝ), ((0 : ℝ), (7 / 10 : ℝ))) : SlowBorelBase.Chart) +
      X • (((0 : ℝ), ((1 : ℝ), (0 : ℝ))) : SlowBorelBase.Chart)) =
      fun X : ℝ => (((1 : ℝ), (X, (7 / 10 : ℝ))) : SlowBorelBase.Chart) := by
    funext X
    simp
  have hc : HasDerivAt (fun X : ℝ => (((1 : ℝ), (X, (7 / 10 : ℝ))) : SlowBorelBase.Chart))
      ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) 0 := by
    rw [e1, one_smul] at hc0
    exact hc0
  have hcomp := hg.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hfun : (g ∘ fun X : ℝ => (((1 : ℝ), (X, (7 / 10 : ℝ))) : SlowBorelBase.Chart)) =
      fun X => F (q, (X, 7 / 10)) := by
    funext X
    simp [g, Function.comp, SlowBorelBase.scaleMap_apply]
  rw [hfun] at hcomp
  rw [hcomp.deriv]
  have hv : ‖(((0 : ℝ), ((1 : ℝ), (0 : ℝ))) : SlowBorelBase.Chart)‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨by simp, norm_prod_le_iff.mpr ⟨by simp, by simp⟩⟩
  unfold SlowBorelBase.blownJet
  rw [show (1 : ℕ) = 0 + 1 from rfl, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero]
  calc |fderiv ℝ g (1, ((0 : ℝ), (7 / 10 : ℝ))) ((0 : ℝ), ((1 : ℝ), (0 : ℝ)))|
        ≤ ‖fderiv ℝ g (1, ((0 : ℝ), (7 / 10 : ℝ)))‖ *
            ‖(((0 : ℝ), ((1 : ℝ), (0 : ℝ))) : SlowBorelBase.Chart)‖ := by
          rw [← Real.norm_eq_abs]
          exact ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖fderiv ℝ g (1, ((0 : ℝ), (7 / 10 : ℝ)))‖ := mul_le_of_le_one_right (norm_nonneg _) hv

/-- **Selected radial slope converges to the leading slope.** -/
theorem dsel_bound : ∃ C : ℝ, 0 < C ∧ ∀ Q : ℝ, 0 < Q → Q ≤ 1 →
    |dsel Q - s0| ≤ C * Q ^ (2 * ActualPrimary.h) := by
  have hd := FinalSlowBase.coefficients_smooth ActualPrimary.certificate ActualPrimary.modulation
  obtain ⟨C, hC, hb⟩ := SlowBorelBase.normalized_correction_bound h_pos hd.axial
    (SlowBorelBase.innerBox_isCompact 0 Xc) axial_admissible 1
  refine ⟨C, hC, fun Q hQ hQ1 => ?_⟩
  have hXc : 0 ≤ Xc := by unfold Xc; linarith [activeLeft_pos]
  have hmem : ((0 : ℝ), (7 / 10 : ℝ)) ∈ SlowBorelBase.innerBox 0 Xc :=
    ⟨⟨le_rfl, hXc⟩, by norm_num, by norm_num⟩
  have hjet := hb Q hQ hQ1 _ hmem
  have hFd : DifferentiableAt ℝ (fun y : SlowBorelBase.Chart =>
      SlowBorelBase.slowSum S ActualPrimary.h dd.axial y - dd.axial 0 y.2)
      (Q, ((0 : ℝ), (7 / 10 : ℝ))) := by
    have h1 := (SlowBorelBase.slowSum_smoothAt axial_admissible.strictMono hd.axial ActualPrimary.h
      (y := (Q, ((0 : ℝ), (7 / 10 : ℝ)))) hQ).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun y : SlowBorelBase.Chart => dd.axial 0 y.2)
        (Q, ((0 : ℝ), (7 / 10 : ℝ))) :=
      ((hd.axial 0).differentiable (by simp) _).comp _ differentiableAt_snd
    exact h1.sub h2
  have hs := slice_deriv_le hFd
  have hderiv : deriv (fun X : ℝ => SlowBorelBase.slowSum S ActualPrimary.h dd.axial
      (Q, (X, 7 / 10)) - dd.axial 0 (Q, (X, (7 / 10 : ℝ))).2) 0 = dsel Q - s0 :=
    ((Gs_hasDerivAt hQ).sub dd_slice_hasDerivAt).deriv
  rw [hderiv] at hs
  exact hs.trans hjet

/-! ## The selected field along the reference ray -/

/-- Selected axial velocity at time `1 - τ`, radius `r`, height `7/10`. -/
def selAxis (a : ℕ → ℕ) (τ r : ℝ) : ℝ :=
  LocalAngularGrowth.selectedVelocity a (windowPoint (qref τ) (r / Real.sqrt (qref τ)) (7 / 10)) 2

/-- Selected axis curvature. -/
def kappaSel (τ : ℝ) : ℝ := (qref τ) ^ (-expA) * dsel (qref τ) / qref τ

/-- Selected curvature length. -/
def ellSel (τ : ℝ) : ℝ := Real.sqrt (cref * τ ^ (-expA) / kappaSel τ)

theorem selected_ray_eq {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ → ∀ r : ℝ, r ^ 2 / (2 * qref τ) ≤ Xc →
      selAxis a τ r = (qref τ) ^ (-expA) * Gs (qref τ) (r ^ 2 / (2 * qref τ)) := by
  obtain ⟨τ₀, hτ₀, hP⟩ := fixedTime_of_eventually (window_selected_axial ha)
  refine ⟨τ₀, hτ₀, fun τ hτ hτ0 r hr => ?_⟩
  have hη : |(7 / 10 : ℝ)| ≤ ηc := by
    show |(7 / 10 : ℝ)| ≤ 19 / 20
    rw [abs_of_pos (by norm_num)]
    norm_num
  have hq : 0 < qref τ := div_pos hτ (by norm_num)
  have hR : (r / Real.sqrt (qref τ)) ^ 2 / 2 = r ^ 2 / (2 * qref τ) := by
    rw [div_pow, Real.sq_sqrt hq.le]
    ring
  have h := hP τ (7 / 10) hτ hτ0 hη (r / Real.sqrt (qref τ)) (7 / 10) (by rw [hR]; exact hr) hη
  unfold selAxis Gs
  rw [← hR]
  exact h

/-- **Axis curvature of the selected field.** -/
theorem selected_ray_curvature {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
      Tendsto (fun r => 2 * (selAxis a τ r - selAxis a τ 0) / r ^ 2) (𝓝[≠] 0)
        (𝓝 (kappaSel τ)) := by
  obtain ⟨τ₀, hτ₀, heq⟩ := selected_ray_eq ha
  refine ⟨τ₀, hτ₀, fun τ hτ hτ0 => ?_⟩
  have hq : 0 < qref τ := div_pos hτ (by norm_num)
  have hXc : 0 < Xc := by unfold Xc; linarith [activeLeft_pos]
  have hlim := ray_curvature hq one_pos (Gs_hasDerivAt hq).hasDerivWithinAt
  have hT : Tendsto (fun r : ℝ => r ^ 2 / (2 * qref τ)) (𝓝[≠] 0) (𝓝 0) :=
    (((continuous_pow 2).div_const (2 * qref τ)).tendsto' 0 0 (by simp)).mono_left
      nhdsWithin_le_nhds
  have h0 : (0 : ℝ) ^ 2 / (2 * qref τ) ≤ Xc := by
    rw [zero_pow two_ne_zero, zero_div]
    exact hXc.le
  refine hlim.congr' ?_
  filter_upwards [hT.eventually (eventually_lt_nhds hXc)] with r hr
  rw [heq τ hτ hτ0 r hr.le, heq τ hτ hτ0 0 h0]

/-! ## The selected curvature length -/

theorem ellSel_formula {τ : ℝ} (hτ : 0 < τ) (hd : 0 < dsel (qref τ)) :
    ellSel τ = Real.sqrt ((14 / 5 + jA) / (51 / 100 * dsel (qref τ))) * τ ^ (1 / 2 : ℝ) := by
  have hb : (0 : ℝ) < 51 / 100 := by norm_num
  have hdd : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have hqd : qref τ = τ / (51 / 100) := by
    unfold qref
    rw [hdd]
  have hτA : 0 < τ ^ (-expA) := Real.rpow_pos_of_pos hτ _
  have hbA : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos hb _
  have hqA : (qref τ) ^ (-expA) = τ ^ (-expA) * (51 / 100 : ℝ) ^ expA := by
    rw [hqd, Real.div_rpow hτ.le hb.le, Real.rpow_neg hb.le, div_inv_eq_mul]
  have hj0 := j_pos
  have hτne := hτ.ne'
  have hτAne := hτA.ne'
  have hbAne := hbA.ne'
  have hdne := hd.ne'
  have hratio : cref * τ ^ (-expA) / kappaSel τ =
      (14 / 5 + jA) / (51 / 100 * dsel (qref τ)) * τ := by
    unfold kappaSel
    rw [hqA, cref_eq]
    rw [hqd]
    field_simp
  unfold ellSel
  rw [hratio, Real.sqrt_mul (div_nonneg (by linarith) (mul_pos hb hd).le) τ,
    Real.sqrt_eq_rpow τ]

theorem dsel_tendsto : Tendsto (fun τ => dsel (qref τ)) (𝓝[>] 0) (𝓝 s0) := by
  obtain ⟨C, hC, hb⟩ := dsel_bound
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨τ₁, hτ₁, hsmall⟩ := AxisSandwichBridge.eps_small hC (half_pos hε)
  refine ⟨min τ₁ (51 / 100), lt_min hτ₁ (by norm_num), ?_⟩
  intro τ hτ hdist
  have hτ0 : 0 < τ := hτ
  have hτlt : τ < min τ₁ (51 / 100) := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0] at hdist
    exact hdist
  have hτ1 : τ < τ₁ := lt_of_lt_of_le hτlt (min_le_left _ _)
  have h51 : τ < 51 / 100 := lt_of_lt_of_le hτlt (min_le_right _ _)
  have hq : 0 < qref τ := div_pos hτ0 (by norm_num)
  have hdd : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have hq1 : qref τ ≤ 1 := by
    unfold qref
    rw [hdd, div_le_one (by norm_num)]
    exact h51.le
  have hqle : qref τ ≤ 400 / 39 * τ := by
    unfold qref
    rw [hdd, div_le_iff₀ (by norm_num)]
    nlinarith
  have hpow : (qref τ) ^ (2 * ActualPrimary.h) ≤ (400 / 39 * τ) ^ (2 * ActualPrimary.h) :=
    Real.rpow_le_rpow hq.le hqle (by linarith [h_pos])
  have h1 := hb (qref τ) hq hq1
  have h2 := mul_le_mul_of_nonneg_left hpow hC.le
  have h3 := hsmall τ hτ0 hτ1
  rw [Real.dist_eq]
  show |dsel (qref τ) - s0| < ε
  linarith

/-- **Selected curvature length (under H_Λ).** For all small `τ` the selected
field's axis curvature at the reference point is `κ_sel(τ)`, and the curvature
length `ℓ_sel(τ) = √(c_ref τ^(-A)/κ_sel(τ))` satisfies `ℓ_sel(τ)/τ^(1/2) → R > 0`. -/
theorem selected_curvature_length {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) (hΛ : ScaleHypothesis) :
    0 < Rcurv ∧
      (∃ τ₀ : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ < τ₀ →
        Tendsto (fun r => 2 * (selAxis a τ r - selAxis a τ 0) / r ^ 2) (𝓝[≠] 0)
          (𝓝 (kappaSel τ))) ∧
      Tendsto (fun τ => ellSel τ / τ ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 Rcurv) := by
  have hs : 0 < s0 := natural_slope_pos hΛ
  have hj0 := j_pos
  refine ⟨(leading_curvature_length hΛ).1, selected_ray_curvature ha, ?_⟩
  have hφ : ContinuousAt (fun d : ℝ => Real.sqrt ((14 / 5 + jA) / (51 / 100 * d))) s0 :=
    (continuousAt_const.div (continuousAt_const.mul continuousAt_id)
      (mul_pos (by norm_num) hs).ne').sqrt
  have hlim := hφ.tendsto.comp dsel_tendsto
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < dsel (qref τ) :=
    dsel_tendsto.eventually (eventually_gt_nhds hs)
  refine hlim.congr' ?_
  filter_upwards [hpos, self_mem_nhdsWithin] with τ hd hτ
  have hτ0 : 0 < τ := hτ
  show Real.sqrt ((14 / 5 + jA) / (51 / 100 * dsel (qref τ))) = ellSel τ / τ ^ (1 / 2 : ℝ)
  rw [ellSel_formula hτ0 hd, mul_div_assoc, div_self (Real.rpow_pos_of_pos hτ0 _).ne', mul_one]

end GEMLANS.SelectedCurvatureBridge
