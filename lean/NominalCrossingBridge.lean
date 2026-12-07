import NavierStokes.NominalProfile

/-!
# GEMLA-NS Nominal Crossing Bridge — Task 1S-g5b-2L

The nominal axial profile of the upstream construction, at physical similarity
radius `X` and height parameter `η`, is `Controls.U (X, η)`. Write `R_m` for
`Controls.radius` (the matching radius, independent of `τ`) and `m` for the
outgoing drop parameter.

1. `nominal_eq_axial`, `nominal_eq_drop`: identification. For
   `X > R_m e^(−5)`, the nominal profile is the outgoing profile
   (`Controls.physical_after_match`), and for `log(X/R_m) ≤ pulseStart` it is
   `dropCoefficient m (log(X/R_m)) · η` (`OutgoingSchedule.axial_before_pulse`).
2. `nominal_plateau`: for `R_m e^(−5) < X ≤ R_m e`, `U = 4η` for every `η`.
3. `nominal_zero_shell`: for `exp m ≤ log(X/R_m) ≤ pulseStart`, `U = 0` for
   every `η`.
4. `drop_target_in_unit`, `drop_crossing_exists`: for `0 < j < 7/10` the
   target `σ* = 1/5 − (2/7) j` lies in `(0, 1)`, and some `s ∈ (0, 1)` has
   `σ(s) = σ*` (intermediate value theorem; uniqueness is not claimed).
5. `nominal_crossing`: with `X*(s) = R_m exp(exp(m s))`,
   `U(X*, 7/10) = (4/5)(14/5 + j)` and `R_m e < X* < R_m exp(e^m)`.
6. `nominal_above_before`, `nominal_below_after`: at `η = 7/10` the profile is
   at least the crossing value on `R_m e^(−5) < X ≤ X*` and at most it on
   `X* ≤ X` with `log(X/R_m) ≤ pulseStart`.
7. `radial_scaling`: `√(2 (τ/0.51) X) = √(2X/0.51) · √τ`, so the radius of
   the crossing at height `η = 7/10` is `√(2X*/0.51) · τ^(1/2)`.

All statements concern the nominal profile. The actual (modulated) and
selected fields are not addressed here; the crossing radius is not claimed to
be the radial extent of a superlevel component.
-/

noncomputable section

open Set
open NavierStokes

namespace GEMLANS.NominalCrossingBridge

/-! ## The crossing level of the smooth step -/

/-- The value of `σ` at which `2.8 (1 − σ)` equals `(4/5)(2.8 + j)`. -/
def sigmaStar (j : ℝ) : ℝ := 1 / 5 - 2 / 7 * j

theorem drop_target_in_unit {j : ℝ} (hj0 : 0 < j) (hj1 : j < 7 / 10) :
    0 < sigmaStar j ∧ sigmaStar j < 1 := by
  unfold sigmaStar
  constructor <;> linarith

theorem drop_crossing_exists {j : ℝ} (hj0 : 0 < j) (hj1 : j < 7 / 10) :
    ∃ s ∈ Ioo (0 : ℝ) 1, OutgoingSchedule.sigma s = sigmaStar j := by
  obtain ⟨h0, h1⟩ := drop_target_in_unit hj0 hj1
  have hcont : ContinuousOn OutgoingSchedule.sigma (Icc (0 : ℝ) 1) :=
    OutgoingSchedule.sigma_contDiff.continuous.continuousOn
  have hmem : sigmaStar j ∈ Icc (OutgoingSchedule.sigma 0) (OutgoingSchedule.sigma 1) := by
    rw [OutgoingSchedule.sigma_zero le_rfl, OutgoingSchedule.sigma_one le_rfl]
    exact ⟨h0.le, h1.le⟩
  obtain ⟨s, hs, hss⟩ := intermediate_value_Icc zero_le_one hcont hmem
  refine ⟨s, ⟨?_, ?_⟩, hss⟩
  · rcases hs.1.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, OutgoingSchedule.sigma_zero le_rfl] at hss
      linarith
  · rcases hs.2.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [h, OutgoingSchedule.sigma_one le_rfl] at hss
      linarith

theorem crossing_level {j s : ℝ} (hs : OutgoingSchedule.sigma s = sigmaStar j) :
    14 / 5 * (1 - OutgoingSchedule.sigma s) = 4 / 5 * (14 / 5 + j) := by
  rw [hs]
  unfold sigmaStar
  ring

/-! ## Outgoing schedule constants -/

theorem exp_m_lt_pulseStart (F : OutgoingProfile.Profile) :
    Real.exp F.data.core.m < F.data.core.pulseStart := by
  have hw := F.data.core.wait_gt
  dsimp only [OutgoingSchedule.Parameters.pulseStart, OutgoingSchedule.Parameters.holdStart,
    OutgoingSchedule.Parameters.dropLength]
  linarith

theorem one_le_pulseStart (F : OutgoingProfile.Profile) : 1 ≤ F.data.core.pulseStart := by
  have h1 := exp_m_lt_pulseStart F
  have h2 := Real.add_one_le_exp F.data.core.m
  linarith [F.data.core.m_pos]

/-! ## The nominal profile in the outgoing region -/

section Nominal

variable {F : OutgoingProfile.Profile} {A : NominalProfile.AxisStage F}
  (c : NominalProfile.Controls A)

theorem match_lt (y : ℝ) :
    c.radius * NominalProfile.matchFraction < c.radius * Real.exp (Real.exp y) :=
  mul_lt_mul_of_pos_left
    (NominalProfile.matchFraction_lt_one.trans (Real.one_lt_exp_iff.mpr (Real.exp_pos y)))
    c.radius_pos

theorem nominal_eq_axial {X η : ℝ} (hX : c.radius * NominalProfile.matchFraction < X) :
    c.U (X, η) = OutgoingSchedule.axial F.data.core F.amp (Real.log (X / c.radius), η) := by
  rw [(c.physical_after_match (p := (X, η)) hX).1]
  rfl

theorem nominal_eq_drop {X η : ℝ} (hX : c.radius * NominalProfile.matchFraction < X)
    (hy : Real.log (X / c.radius) ≤ F.data.core.pulseStart) :
    c.U (X, η) =
      OutgoingSchedule.dropCoefficient F.data.core.m (Real.log (X / c.radius)) * η := by
  rw [nominal_eq_axial c hX, OutgoingSchedule.axial_before_pulse F.data.core F.amp η hy]

theorem nominal_plateau {X η : ℝ} (hX : c.radius * NominalProfile.matchFraction < X)
    (hX' : X ≤ c.radius * Real.exp 1) : c.U (X, η) = 4 * η := by
  have hR := c.radius_pos
  have hXpos : 0 < X :=
    lt_of_le_of_lt (mul_nonneg hR.le NominalProfile.matchFraction_pos.le) hX
  have hy : Real.log (X / c.radius) ≤ 1 := by
    rw [Real.log_le_iff_le_exp (div_pos hXpos hR), div_le_iff₀ hR]
    linarith [mul_comm c.radius (Real.exp 1)]
  rw [nominal_eq_drop c hX (hy.trans (one_le_pulseStart F)),
    OutgoingSchedule.dropCoefficient_early _ hy]

theorem nominal_zero_shell {X η : ℝ}
    (hX : c.radius * Real.exp (Real.exp F.data.core.m) ≤ X)
    (hX' : Real.log (X / c.radius) ≤ F.data.core.pulseStart) : c.U (X, η) = 0 := by
  have hR := c.radius_pos
  have hmatch : c.radius * NominalProfile.matchFraction < X :=
    (match_lt c F.data.core.m).trans_le hX
  have hXpos : 0 < X :=
    lt_of_le_of_lt (mul_nonneg hR.le NominalProfile.matchFraction_pos.le) hmatch
  have hy : Real.exp F.data.core.m ≤ Real.log (X / c.radius) := by
    rw [Real.le_log_iff_exp_le (div_pos hXpos hR), le_div_iff₀ hR]
    linarith [mul_comm c.radius (Real.exp (Real.exp F.data.core.m))]
  rw [nominal_eq_drop c hmatch hX', OutgoingSchedule.dropCoefficient_late F.data.core.m_pos hy,
    zero_mul]

/-! ## The crossing radius -/

/-- The physical similarity radius whose drop clock is `exp (m s)`. -/
def Xcross (s : ℝ) : ℝ := c.radius * Real.exp (Real.exp (F.data.core.m * s))

theorem Xcross_log (s : ℝ) :
    Real.log (Xcross c s / c.radius) = Real.exp (F.data.core.m * s) := by
  unfold Xcross
  rw [mul_div_cancel_left₀ _ c.radius_pos.ne', Real.log_exp]

theorem Xcross_clock_le {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    Real.exp (F.data.core.m * s) ≤ F.data.core.pulseStart :=
  (Real.exp_le_exp.mpr (mul_le_of_le_one_right F.data.core.m_pos.le hs.2.le)).trans
    (exp_m_lt_pulseStart F).le

theorem nominal_crossing_value {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    c.U (Xcross c s, 7 / 10) = 14 / 5 * (1 - OutgoingSchedule.sigma s) := by
  have hm := F.data.core.m_pos
  have hy : Real.log (Xcross c s / c.radius) ≤ F.data.core.pulseStart := by
    rw [Xcross_log c s]
    exact Xcross_clock_le hs
  rw [nominal_eq_drop c (X := Xcross c s) (match_lt c (F.data.core.m * s)) hy, Xcross_log c s,
    OutgoingSchedule.dropCoefficient_eq hm (Real.exp_pos _), Real.log_exp,
    mul_div_cancel_left₀ _ hm.ne']
  ring

theorem nominal_crossing {j : ℝ} (hj0 : 0 < j) (hj1 : j < 7 / 10) :
    ∃ s ∈ Ioo (0 : ℝ) 1, OutgoingSchedule.sigma s = sigmaStar j ∧
      c.U (Xcross c s, 7 / 10) = 4 / 5 * (14 / 5 + j) ∧
      c.radius * Real.exp 1 < Xcross c s ∧
      Xcross c s < c.radius * Real.exp (Real.exp F.data.core.m) := by
  obtain ⟨s, hs, hσ⟩ := drop_crossing_exists hj0 hj1
  refine ⟨s, hs, hσ, ?_, ?_, ?_⟩
  · rw [nominal_crossing_value c hs, crossing_level hσ]
  · unfold Xcross
    apply mul_lt_mul_of_pos_left ?_ c.radius_pos
    apply Real.exp_lt_exp.mpr
    exact Real.one_lt_exp_iff.mpr (mul_pos F.data.core.m_pos hs.1)
  · unfold Xcross
    apply mul_lt_mul_of_pos_left ?_ c.radius_pos
    apply Real.exp_lt_exp.mpr
    apply Real.exp_lt_exp.mpr
    exact mul_lt_of_lt_one_right F.data.core.m_pos hs.2

/-! ## The bracket at the reference height -/

theorem nominal_above_before {s X : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hX : c.radius * NominalProfile.matchFraction < X) (hX' : X ≤ Xcross c s) :
    14 / 5 * (1 - OutgoingSchedule.sigma s) ≤ c.U (X, 7 / 10) := by
  have hR := c.radius_pos
  have hm := F.data.core.m_pos
  have hXpos : 0 < X :=
    lt_of_le_of_lt (mul_nonneg hR.le NominalProfile.matchFraction_pos.le) hX
  have hq : 0 < X / c.radius := div_pos hXpos hR
  have hlog : Real.log (X / c.radius) ≤ Real.exp (F.data.core.m * s) := by
    rw [← Xcross_log c s]
    exact Real.log_le_log hq ((div_le_div_iff_of_pos_right hR).mpr hX')
  have hσs := OutgoingSchedule.sigma_nonneg s
  rw [nominal_eq_drop c hX (hlog.trans (Xcross_clock_le hs))]
  by_cases hy1 : Real.log (X / c.radius) ≤ 1
  · rw [OutgoingSchedule.dropCoefficient_early _ hy1]
    nlinarith
  · have hy0 : 0 < Real.log (X / c.radius) := by linarith
    rw [OutgoingSchedule.dropCoefficient_eq hm hy0]
    have harg : Real.log (Real.log (X / c.radius)) / F.data.core.m ≤ s := by
      rw [div_le_iff₀ hm]
      have h := Real.log_le_log hy0 hlog
      rw [Real.log_exp] at h
      linarith [mul_comm s F.data.core.m]
    have hmono := OutgoingSchedule.sigma_monotone harg
    nlinarith

theorem nominal_below_after {s X : ℝ}
    (hX : Xcross c s ≤ X) (hX' : Real.log (X / c.radius) ≤ F.data.core.pulseStart) :
    c.U (X, 7 / 10) ≤ 14 / 5 * (1 - OutgoingSchedule.sigma s) := by
  have hR := c.radius_pos
  have hm := F.data.core.m_pos
  have hmatch : c.radius * NominalProfile.matchFraction < X :=
    (match_lt c (F.data.core.m * s)).trans_le hX
  have hXc : 0 < Xcross c s / c.radius := by
    rw [show Xcross c s / c.radius = Real.exp (Real.exp (F.data.core.m * s)) by
      unfold Xcross; exact mul_div_cancel_left₀ _ hR.ne']
    exact Real.exp_pos _
  have hlog : Real.exp (F.data.core.m * s) ≤ Real.log (X / c.radius) := by
    rw [← Xcross_log c s]
    exact Real.log_le_log hXc ((div_le_div_iff_of_pos_right hR).mpr hX)
  have hy0 : 0 < Real.log (X / c.radius) := (Real.exp_pos _).trans_le hlog
  rw [nominal_eq_drop c hmatch hX', OutgoingSchedule.dropCoefficient_eq hm hy0]
  have harg : s ≤ Real.log (Real.log (X / c.radius)) / F.data.core.m := by
    rw [le_div_iff₀ hm]
    have h := Real.log_le_log (Real.exp_pos _) hlog
    rw [Real.log_exp] at h
    linarith [mul_comm s F.data.core.m]
  have hmono := OutgoingSchedule.sigma_monotone harg
  nlinarith

end Nominal

/-! ## Physical radius of a profile point at the reference height -/

/-- At `η = 7/10`, `q = τ/0.51` and `r = √(2 q X)`, so a fixed similarity radius
`X` corresponds to the physical radius `√(2X/0.51) · τ^(1/2)`. -/
theorem radial_scaling {X : ℝ} (hX : 0 ≤ X) (τ : ℝ) :
    Real.sqrt (2 * (τ / (51 / 100)) * X) =
      Real.sqrt (2 * X / (51 / 100)) * Real.sqrt τ := by
  have h0 : (0 : ℝ) ≤ 2 * X / (51 / 100) := div_nonneg (by linarith) (by norm_num)
  rw [← Real.sqrt_mul h0]
  congr 1
  ring

theorem radial_prefactor_pos {X : ℝ} (hX : 0 < X) : 0 < Real.sqrt (2 * X / (51 / 100)) :=
  Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))

end GEMLANS.NominalCrossingBridge
