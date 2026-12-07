import GEMLANS.SelectedCurvatureBridge

/-!
# GEMLA-NS Mixed Ratio Bridge — Task 1S-g4

The window-restricted mixed curvature–superlevel transport ratio of the
selected field.

    K_mix(τ) = U_ref(τ) · ℓ_r(τ)² / (ν · ℓ_z(τ)),

with
* `U_ref(τ) = c_ref τ^(-A)`, the near-peak on-axis reference speed (Task 1S-g1);
* `ℓ_r(τ) = ℓ_sel(τ)`, the selected field's radial curvature length at the
  reference axis point (Task 1S-g3e), `ℓ_r/τ^(1/2) → R`;
* `ℓ_z(τ)`, the axial length of the windowed selected superlevel set at level
  `(4/5) c_ref` (Task 1S-g2c), `ℓ_z/τ^D → Z`.

Since `A + D = 1`, the powers of `τ` cancel exactly:
`K_mix(τ) = c_ref (ℓ_r/τ^(1/2))² / (ν ℓ_z/τ^D)`, hence

    K_mix(τ) → c_ref R² / (ν Z) > 0.

The radial length is a curvature length and the axial length a superlevel
length, both at the reference height `η_ref = 7/10`; the axial set is restricted
to the window `|η| ≤ η_c`. The result uses the named scale hypothesis H_Λ.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.MixedRatioBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open AxisLevelBridge
open AxisSandwichBridge
open AxisLimitBridge
open RadialSlopeBridge
open CurvatureLeadBridge
open SelectedCurvatureBridge

/-- The mixed curvature–superlevel transport ratio of the selected field. -/
def Kmix (a : ℕ → ℕ) (ν τ : ℝ) : ℝ :=
  cref * τ ^ (-expA) * ellSel τ ^ 2 / (ν * selLength a τ (4 / 5 * cref))

theorem exponent_sum : -expA + 1 = expD := by
  show -(1 / 2 + ActualPrimary.h) + 1 = 1 / 2 - ActualPrimary.h
  ring

/-- **Exact cancellation of the powers of `τ`.** -/
theorem Kmix_eq {a : ℕ → ℕ} {ν τ : ℝ} (hτ : 0 < τ) :
    Kmix a ν τ = cref * (ellSel τ / τ ^ (1 / 2 : ℝ)) ^ 2 /
      (ν * (selLength a τ (4 / 5 * cref) / τ ^ expD)) := by
  have hhalf : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hτ.le]
  have hD : τ ^ expD = τ ^ (-expA) * τ := by
    rw [← exponent_sum, Real.rpow_add hτ, Real.rpow_one]
  have hτD : 0 < τ ^ expD := Real.rpow_pos_of_pos hτ _
  have hτne := hτ.ne'
  have hτDne := hτD.ne'
  unfold Kmix
  rw [div_pow, hhalf, hD]
  by_cases hν : ν = 0
  · simp [hν]
  by_cases hL : selLength a τ (4 / 5 * cref) = 0
  · simp [hL]
  have hτA : τ ^ (-expA) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  field_simp
  try ring

/-- **Mixed ratio limit (under H_Λ).** For every `ν > 0`,
`K_mix(τ) → c_ref R² / (ν Z)` as `τ → 0⁺`, and the limit is positive. -/
theorem mixed_ratio_limit {a : ℕ → ℕ} (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop)
    (hΛ : ScaleHypothesis) {ν : ℝ} (hν : 0 < ν) :
    0 < cref * Rcurv ^ 2 / (ν * levLength (4 / 5 * cref)) ∧
      Tendsto (fun τ => Kmix a ν τ) (𝓝[>] 0)
        (𝓝 (cref * Rcurv ^ 2 / (ν * levLength (4 / 5 * cref)))) := by
  obtain ⟨hZ, hz⟩ := windowed_selected_axis_length_limit ha
  obtain ⟨hR, -, hr⟩ := selected_curvature_length ha hΛ
  have hc := cref_pos
  refine ⟨div_pos (mul_pos hc (pow_pos hR 2)) (mul_pos hν hZ), ?_⟩
  have hlim : Tendsto (fun τ => cref * (ellSel τ / τ ^ (1 / 2 : ℝ)) ^ 2 /
      (ν * (selLength a τ (4 / 5 * cref) / τ ^ expD))) (𝓝[>] 0)
      (𝓝 (cref * Rcurv ^ 2 / (ν * levLength (4 / 5 * cref)))) :=
    (tendsto_const_nhds.mul (hr.pow 2)).div (tendsto_const_nhds.mul hz) (mul_pos hν hZ).ne'
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with τ hτ
  exact (Kmix_eq hτ).symm

end GEMLANS.MixedRatioBridge
