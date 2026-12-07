import GEMLANS.AxisLimitBridge

/-!
# GEMLA-NS Radial Slope Bridge — Task 1S-g3a

The radial slope of the leading axial profile at the reference axis point
`(X, η) = (0, 7/10)`, for the radial curvature length.

Upstream's reference entrance profile is exactly linear in the radial variable,
with slope `-Z(η)/(2L(η))` (`NaturalEntrance.reference_u_value`). The actual
entrance profile lies within `K/(2Λ)` of it, and `NaturalEntrance.ns_error` gives

    |-2·∂_X U(X, η) - Z(η)/L(η)| ≤ J₁·K/Λ,

with `J₁ = jetBound ε 5 1 0`, `K = profileErrorConstant`, `Λ` the axis-stage scale.

1. `P0_nonpos`, `P0_deriv_nonneg`: the actual axis pressure datum satisfies
   `P ≤ 0` and `P' ≥ 0` on `η ≥ 0` (upstream `pressure_nonpos`, `deriv_pressure`).
2. `Zref_le`: `Z(7/10) ≤ -3` for the actual data, for every admissible `h, j`.
3. `natural_slope_bound`: the upstream error bound at the reference axis point.
4. `ScaleHypothesis` (named hypothesis H_Λ): `J₁·K/Λ < 3`. Upstream's entrance
   construction imposes `Λ ≥ 1 + 2·J₁·K/δ` internally, but this bound is not
   exported by `AxisPreparation`; it is therefore carried as a named hypothesis.
5. `natural_slope_lower`: `∂_X U(0, 7/10) ≥ (3 - J₁K/Λ)/2` (no hypothesis), and
   `natural_slope_pos`: under H_Λ the radial slope is positive.
-/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.RadialSlopeBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open AxisLevelBridge

/-! ## The actual axis pressure datum -/

theorem P0_eq : ActualPrimary.outgoing.axisDatum =
    PressureDatum.pressure (SchedulePressure.clockWeight ActualPrimary.outgoing.data)
      (SchedulePressure.shapeExponent ActualPrimary.outgoing.data) :=
  ActualPrimary.outgoing.axisDatum_eq.trans (SchedulePressure.axisPressure_eq _)

theorem P0_nonpos (η : ℝ) : ActualPrimary.outgoing.axisDatum η ≤ 0 := by
  rw [P0_eq]
  exact PressureDatum.pressure_nonpos (SchedulePressure.admissible _) η

theorem P0_deriv_nonneg {η : ℝ} (hη : 0 ≤ η) :
    0 ≤ deriv ActualPrimary.outgoing.axisDatum η := by
  have hadm := SchedulePressure.admissible ActualPrimary.outgoing.data
  rw [P0_eq, PressureDatum.deriv_pressure hadm]
  apply mul_nonneg (div_nonneg (by linarith) (by positivity))
  exact integral_nonneg fun y =>
    mul_nonneg (mul_nonneg (hadm.nonneg y) (hadm.exponent_nonneg y))
      (PressureDatum.kernel_pos _ _).le

/-! ## The reference value `Z(7/10)` -/

/-- `Z(7/10)` for the actual data. -/
abbrev Zref : ℝ :=
  NaturalAxisData.Z ActualPrimary.h jA ActualPrimary.outgoing.axisDatum (7 / 10)

/-- `L(7/10)` for the actual data. -/
abbrev Lref : ℝ := NaturalAxisData.L ActualPrimary.h (7 / 10)

theorem h_le : ActualPrimary.h ≤ 1 / 1000 := ActualPrimary.nominal.axis.small.h_le

theorem Lref_pos : 0 < Lref := by
  show 0 < 1 - 2 * ActualPrimary.h * (7 / 10) ^ 2
  nlinarith [h_le, h_pos]

theorem Lref_le_one : Lref ≤ 1 := by
  show 1 - 2 * ActualPrimary.h * (7 / 10) ^ 2 ≤ 1
  nlinarith [h_pos]

/-- **`Z(7/10) ≤ -3`** for the actual data, whatever the pressure datum's size:
both pressure terms are nonpositive at `η = 7/10`, and the explicit part is at
most `-3.0116` on the admissible range of `h, j`. -/
theorem Zref_le : Zref ≤ -3 := by
  have hP := P0_nonpos (7 / 10)
  have hP' := P0_deriv_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10)
  have hh0 := h_pos
  have hh1 := h_le
  have hj0 := j_pos
  have hj1 := j_le
  set P := ActualPrimary.outgoing.axisDatum (7 / 10) with hPdef
  set P' := deriv ActualPrimary.outgoing.axisDatum (7 / 10) with hP'def
  set h := ActualPrimary.h with hdef
  set j := jA with hjdef
  have e1 : j * j ≤ 1 / 1000000 := by nlinarith
  have e2 : h * j ≤ 1 / 1000000 := by nlinarith
  have e3 : h * (j * j) ≤ 1 / 1000000000 := by
    have := mul_le_mul hh1 e1 (by nlinarith) (by norm_num)
    linarith
  have e4 : 0 ≤ (1 / 2 + h) * (-P) := mul_nonneg (by linarith) (by linarith)
  show NaturalAxisData.Z h j ActualPrimary.outgoing.axisDatum (7 / 10) ≤ -3
  unfold NaturalAxisData.Z NaturalAxisData.H NaturalAxisData.d NaturalAxisData.U
    NaturalAxisData.A NaturalAxisData.D
  rw [← hPdef, ← hP'def]
  nlinarith

/-! ## The slope at the reference axis point -/

/-- The actual axis stage. -/
abbrev stage := ActualPrimary.nominal.axis

/-- The actual natural entrance axial profile `U(X, η)`. -/
abbrev Unat : ℝ × ℝ → ℝ := stage.natural.profile.family.U

/-- Upstream error constant `J₁·K/Λ` for the radial slope. -/
abbrev slopeError : ℝ :=
  AxisEvaluation.jetBound stage.preparation.inputs.coefficients.epsilon 5 1 0 *
    NaturalProfile.profileErrorConstant stage.preparation.inputs / stage.scale

/-- **Named scale hypothesis H_Λ.** The construction scale exceeds the slope
error constant by the factor needed at the reference point. -/
def ScaleHypothesis : Prop := slopeError < 3

theorem ref_mem_entrance :
    NaturalProfile.rescalePoint stage.scale ((0 : ℝ), (7 / 10 : ℝ)) ∈
      NaturalEntrance.entranceSet := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp [NaturalProfile.rescalePoint] <;> norm_num

/-- **Upstream slope bound at the reference axis point.** -/
theorem natural_slope_bound :
    |NaturalEntrance.ns Unat (0, 7 / 10) - Zref / Lref| ≤ slopeError := by
  show |NaturalEntrance.ns stage.natural.profile.family.U (0, 7 / 10) - Zref / Lref| ≤ slopeError
  rw [stage.natural.profile.U_eq]
  exact NaturalEntrance.ns_error stage.preparation.inputs.coefficients stage.scale_pos
    (NaturalEntrance.profileErrorConstant_nonneg _) stage.natural.profile.coefficients
    stage.natural.profile.norm_error ref_mem_entrance Lref_pos.ne'

/-- **Positive radial slope under H_Λ.** -/
theorem natural_slope_pos (hΛ : ScaleHypothesis) :
    0 < NaturalAxisBridge.partialY Unat (0, 7 / 10) := by
  have hb := natural_slope_bound
  have hZ := Zref_le
  have hL := Lref_pos
  have hL1 := Lref_le_one
  have hZL : Zref / Lref ≤ -3 := by
    rw [div_le_iff₀ hL]
    nlinarith
  have hns : NaturalEntrance.ns Unat (0, 7 / 10) =
      -2 * NaturalAxisBridge.partialY Unat (0, 7 / 10) := rfl
  have hH : slopeError < 3 := hΛ
  rw [hns] at hb
  have := (abs_le.mp hb).2
  linarith

/-- **Quantitative form.** The slope is at least `(3 - J₁K/Λ)/2`; this holds
without H_Λ and is positive exactly when H_Λ holds. -/
theorem natural_slope_lower :
    (3 - slopeError) / 2 ≤ NaturalAxisBridge.partialY Unat (0, 7 / 10) := by
  have hb := natural_slope_bound
  have hZ := Zref_le
  have hL := Lref_pos
  have hL1 := Lref_le_one
  have hZL : Zref / Lref ≤ -3 := by
    rw [div_le_iff₀ hL]
    nlinarith
  have hns : NaturalEntrance.ns Unat (0, 7 / 10) =
      -2 * NaturalAxisBridge.partialY Unat (0, 7 / 10) := rfl
  rw [hns] at hb
  have := (abs_le.mp hb).2
  linarith

end GEMLANS.RadialSlopeBridge
