import GEMLANS.NominalCrossingBridge

/-!
# GEMLA-NS Nominal Box Bridge — Task 1S-g5b-2B

A single superlevel component of the nominal profile, with two-sided bounds on
its extent, in the profile chart `(X, η)`.

At time `1 − τ` the leading axial velocity at chart point `(X, η)` is
`q^(−A) U(X, η)` with `q = τ/(1 − η²)`, so the physical threshold
`κ τ^(−A)` reads `U(X, η) ≥ level κ A η = κ/(1 − η²)^A`. The chart superlevel
set of a profile `U` is

    superlevel U κ A = {p | 0 ≤ p.1 ∧ |p.2| < 1 ∧ level κ A p.2 ≤ U p}.

With `R_m = Controls.radius`, `X_a = R_m exp(exp m)`, `X_b = R_m exp(pulseStart)`
and `W` the nominal witness:

1. `superlevel_avoids_shell`: no point of the superlevel set has
   `X_a ≤ X ≤ X_b` (zero shell, every `η`).
2. `component_inside_shell`: a preconnected subset of the superlevel set that
   meets `X < X_a` lies in `X < X_a`.
3. `height_cap`: there is `a < 1` with `|η| ≤ a` at every superlevel point with
   `X ≤ X_a`. Only a finite bound on `|U|` over a compact box is used
   (`ProfileHistories.Profiles.U_smooth`).
4. `plateau_rectangle`: for `R_m e^(−5) < X ≤ R_m e` and `η` in a closed
   interval around `7/10`, the point is in the superlevel set.
5. `single_feature_box`: for the reference level `κ = (4/5)(0.51)^A (14/5 + j)`,
   the connected component of the superlevel set through `(R_m, 7/10)`
   contains the rectangle `(R_m e^(−5), R_m e] × [7/10 − δ, 7/10 + δ]` and is
   contained in `[0, X_a) × [−a, a]`.
6. `physical_radius_sq_le`: on that box, `2 (τ/(1 − η²)) X ≤ 2 (τ/(1 − a²)) X_a`.

Statements concern the nominal profile in chart coordinates. The actual
(modulated) and selected fields are not addressed.
-/

noncomputable section

open Set Filter Topology
open NavierStokes
open GEMLANS.NominalCrossingBridge

namespace GEMLANS.NominalBoxBridge

/-! ## Level and superlevel set on the chart -/

def level (κ A η : ℝ) : ℝ := κ / (1 - η ^ 2) ^ A

def superlevel (U : ℝ × ℝ → ℝ) (κ A : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ |p.2| < 1 ∧ level κ A p.2 ≤ U p}

theorem one_sub_sq_pos {η : ℝ} (hη : |η| < 1) : 0 < 1 - η ^ 2 := by
  have := (sq_lt_one_iff_abs_lt_one η).mpr hη
  linarith

theorem level_pos {κ A η : ℝ} (hκ : 0 < κ) (hη : |η| < 1) : 0 < level κ A η :=
  div_pos hκ (Real.rpow_pos_of_pos (one_sub_sq_pos hη) A)

/-- The reference level at `η = 7/10`. -/
theorem level_ref (A j : ℝ) :
    level (4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j))) A (7 / 10) = 4 / 5 * (14 / 5 + j) := by
  have h : (1 : ℝ) - (7 / 10) ^ 2 = 51 / 100 := by norm_num
  have hp : (0 : ℝ) < (51 / 100 : ℝ) ^ A := Real.rpow_pos_of_pos (by norm_num) A
  unfold level
  rw [h, show (4 / 5 : ℝ) * ((51 / 100 : ℝ) ^ A * (14 / 5 + j)) =
      (51 / 100 : ℝ) ^ A * (4 / 5 * (14 / 5 + j)) by ring, mul_div_cancel_left₀ _ hp.ne']

/-- Near `η = 7/10` the reference level stays strictly below `4η`. -/
theorem level_below_near_ref {κ A : ℝ} (href : level κ A (7 / 10) < 4 * (7 / 10)) :
    ∃ δ > 0, δ ≤ 1 / 10 ∧ ∀ η ∈ Icc (7 / 10 - δ) (7 / 10 + δ), level κ A η < 4 * η := by
  have hbase : ContinuousAt (fun η : ℝ => 1 - η ^ 2) (7 / 10) := by fun_prop
  have hb0 : (1 : ℝ) - (7 / 10) ^ 2 ≠ 0 := by norm_num
  have hpow : ContinuousAt (fun η : ℝ => (1 - η ^ 2) ^ A) (7 / 10) :=
    hbase.rpow_const (Or.inl hb0)
  have hp0 : ((1 : ℝ) - (7 / 10) ^ 2) ^ A ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) A).ne'
  have hlev : ContinuousAt (fun η => level κ A η) (7 / 10) :=
    continuousAt_const.div hpow hp0
  have hlin : ContinuousAt (fun η : ℝ => 4 * η) (7 / 10) := by fun_prop
  have hev := hlev.eventually_lt hlin href
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (ε / 2) (1 / 10), lt_min (half_pos hε) (by norm_num), min_le_right _ _, ?_⟩
  intro η hη
  apply hball
  rw [Real.dist_eq, abs_lt]
  have h1 := min_le_left (ε / 2) (1 / 10)
  constructor <;> linarith [hη.1, hη.2]

/-! ## Height caps from a bound on the profile -/

/-- If `|U| ≤ M` on the relevant range, then the level exceeds `M` for `|η|`
close enough to `1`. -/
theorem cap_exists {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) (M : ℝ) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ η : ℝ, a < |η| → |η| < 1 → M < level κ A η := by
  set K : ℝ := κ / (|M| + 1) with hK
  have hM1 : 0 < |M| + 1 := by positivity
  have hKpos : 0 < K := div_pos hκ hM1
  set ε : ℝ := K ^ (1 / A) with hε
  have hεpos : 0 < ε := Real.rpow_pos_of_pos hKpos _
  have hεA : ε ^ A = K := by
    rw [hε, ← Real.rpow_mul hKpos.le, one_div_mul_cancel hA.ne', Real.rpow_one]
  set μ : ℝ := min ε (1 / 2) with hμ
  have hμpos : 0 < μ := lt_min hεpos (by norm_num)
  have hμle : μ ≤ 1 / 2 := min_le_right _ _
  have hμε : μ ≤ ε := min_le_left _ _
  set a : ℝ := Real.sqrt (1 - μ) with ha
  have ha2 : a ^ 2 = 1 - μ := Real.sq_sqrt (by linarith)
  have ha0 : 0 < a := Real.sqrt_pos.mpr (by linarith)
  have ha1 : a < 1 := by
    rw [ha, Real.sqrt_lt' one_pos]
    linarith
  refine ⟨a, ⟨ha0, ha1⟩, ?_⟩
  intro η haη hη1
  have ht : 0 < 1 - η ^ 2 := one_sub_sq_pos hη1
  have hsq : a ^ 2 < η ^ 2 := by
    have h0 := abs_nonneg η
    nlinarith [sq_abs η]
  have htε : 1 - η ^ 2 < ε := by linarith
  have htA : (1 - η ^ 2) ^ A < K := by
    rw [← hεA]
    exact Real.rpow_lt_rpow ht.le htε hA
  have htApos : 0 < (1 - η ^ 2) ^ A := Real.rpow_pos_of_pos ht A
  unfold level
  rw [lt_div_iff₀ htApos]
  have hKM : (|M| + 1) * K = κ := by
    rw [hK, mul_div_assoc']
    exact mul_div_cancel_left₀ κ hM1.ne'
  calc
    M * (1 - η ^ 2) ^ A ≤ |M| * (1 - η ^ 2) ^ A :=
      mul_le_mul_of_nonneg_right (le_abs_self M) htApos.le
    _ < (|M| + 1) * (1 - η ^ 2) ^ A := by linarith
    _ < (|M| + 1) * K := mul_lt_mul_of_pos_left htA hM1
    _ = κ := hKM

/-! ## The nominal witness -/

section Witness

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F)

/-- Inner radius of the zero shell. -/
def Xa : ℝ := W.controls.radius * Real.exp (Real.exp F.data.core.m)

/-- Outer radius of the zero shell. -/
def Xb : ℝ := W.controls.radius * Real.exp F.data.core.pulseStart

theorem Xa_pos : 0 < Xa W := mul_pos W.controls.radius_pos (Real.exp_pos _)

theorem Xa_lt_Xb : Xa W < Xb W :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (exp_m_lt_pulseStart F)) W.controls.radius_pos

theorem U_zero_on_shell {X η : ℝ} (h1 : Xa W ≤ X) (h2 : X ≤ Xb W) :
    W.controls.U (X, η) = 0 := by
  have hR := W.controls.radius_pos
  have hX : 0 < X := (Xa_pos W).trans_le h1
  have hlog : Real.log (X / W.controls.radius) ≤ F.data.core.pulseStart := by
    rw [Real.log_le_iff_le_exp (div_pos hX hR), div_le_iff₀ hR]
    have : X ≤ W.controls.radius * Real.exp F.data.core.pulseStart := h2
    linarith [mul_comm W.controls.radius (Real.exp F.data.core.pulseStart)]
  exact nominal_zero_shell W.controls h1 hlog

theorem superlevel_avoids_shell {κ A : ℝ} (hκ : 0 < κ) :
    ∀ p ∈ superlevel W.controls.U κ A, p.1 < Xa W ∨ Xb W < p.1 := by
  rintro ⟨X, η⟩ ⟨_, hη, hlev⟩
  by_contra h
  push Not at h
  have hU := U_zero_on_shell W (η := η) h.1 h.2
  have hpos := level_pos (A := A) hκ hη
  have hlev' : level κ A η ≤ W.controls.U (X, η) := hlev
  rw [hU] at hlev'
  linarith

theorem component_inside_shell {κ A : ℝ} (hκ : 0 < κ) {C : Set (ℝ × ℝ)}
    (hC : IsPreconnected C) (hCS : C ⊆ superlevel W.controls.U κ A)
    (hmeet : ∃ p ∈ C, p.1 < Xa W) : ∀ p ∈ C, p.1 < Xa W := by
  have hu : IsOpen {p : ℝ × ℝ | p.1 < Xa W} := isOpen_lt continuous_fst continuous_const
  have hv : IsOpen {p : ℝ × ℝ | Xb W < p.1} := isOpen_lt continuous_const continuous_fst
  have huv : Disjoint {p : ℝ × ℝ | p.1 < Xa W} {p : ℝ × ℝ | Xb W < p.1} := by
    rw [Set.disjoint_left]
    intro p h1 h2
    have := Xa_lt_Xb W
    simp only [Set.mem_ofPred_eq] at h1 h2
    linarith
  have hsub : C ⊆ {p : ℝ × ℝ | p.1 < Xa W} ∪ {p : ℝ × ℝ | Xb W < p.1} :=
    fun p hp => superlevel_avoids_shell W hκ p (hCS hp)
  obtain ⟨p, hp, hpa⟩ := hmeet
  exact hC.subset_left_of_subset_union hu hv huv hsub ⟨p, hp, hpa⟩

theorem profile_bound (Xr : ℝ) :
    ∃ M : ℝ, ∀ p ∈ Icc (0 : ℝ) Xr ×ˢ Icc (-1 : ℝ) 1, |W.controls.U p| ≤ M := by
  have hK : IsCompact (Icc (0 : ℝ) Xr ×ˢ Icc (-1 : ℝ) 1) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (0 : ℝ) Xr ×ˢ Icc (-1 : ℝ) 1 ⊆ W.domain.carrier :=
    fun p hp => W.domain_contains hp.1.1 hp.2
  have hcont : ContinuousOn W.controls.U (Icc (0 : ℝ) Xr ×ˢ Icc (-1 : ℝ) 1) :=
    (W.profiles.U_smooth.continuousOn).mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hcont
  exact ⟨M, fun p hp => by simpa [Real.norm_eq_abs] using hM p hp⟩

theorem height_cap {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ p ∈ superlevel W.controls.U κ A, p.1 ≤ Xa W → |p.2| ≤ a := by
  obtain ⟨M, hM⟩ := profile_bound W (Xa W)
  obtain ⟨a, ha, hcap⟩ := cap_exists hκ hA M
  refine ⟨a, ha, ?_⟩
  rintro p ⟨hX0, hη, hlev⟩ hXa
  by_contra h
  push Not at h
  have hlt := hcap p.2 h hη
  have hbox : p ∈ Icc (0 : ℝ) (Xa W) ×ˢ Icc (-1 : ℝ) 1 := by
    have := abs_lt.mp hη
    exact ⟨⟨hX0, hXa⟩, ⟨this.1.le, this.2.le⟩⟩
  have hb := hM p hbox
  have := le_abs_self (W.controls.U p)
  linarith

theorem plateau_rectangle {κ A η₁ η₂ : ℝ}
    (h : ∀ η ∈ Icc η₁ η₂, |η| < 1 ∧ level κ A η ≤ 4 * η) :
    Ioc (W.controls.radius * NominalProfile.matchFraction)
        (W.controls.radius * Real.exp 1) ×ˢ Icc η₁ η₂ ⊆ superlevel W.controls.U κ A := by
  rintro ⟨X, η⟩ ⟨hX, hη⟩
  obtain ⟨h1, h2⟩ := h η hη
  have hX0 : 0 ≤ X :=
    (mul_nonneg W.controls.radius_pos.le NominalProfile.matchFraction_pos.le).trans hX.1.le
  refine ⟨hX0, h1, ?_⟩
  rw [nominal_plateau W.controls hX.1 hX.2]
  exact h2

/-- The single nominal feature: the component through `(R_m, 7/10)` contains
an explicit rectangle and lies in an explicit box. -/
theorem single_feature_box {A j : ℝ} (hA : 0 < A) (hj0 : 0 < j) (hj1 : j < 7 / 10) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1,
      let S := superlevel W.controls.U (4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j))) A
      let K := connectedComponentIn S (W.controls.radius, 7 / 10)
      Ioc (W.controls.radius * NominalProfile.matchFraction)
          (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) ⊆ K ∧
      ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 < Xa W ∧ |p.2| ≤ a := by
  set κ : ℝ := 4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j)) with hκdef
  have hκ : 0 < κ := by
    have := Real.rpow_pos_of_pos (show (0 : ℝ) < 51 / 100 by norm_num) A
    positivity
  have href : level κ A (7 / 10) < 4 * (7 / 10) := by
    rw [hκdef, level_ref]
    linarith
  obtain ⟨δ, hδ, hδle, hnear⟩ := level_below_near_ref href
  obtain ⟨a, ha, hcap⟩ := height_cap W hκ hA
  refine ⟨δ, hδ, a, ha, ?_⟩
  intro S K
  have hR := W.controls.radius_pos
  have hrect : Ioc (W.controls.radius * NominalProfile.matchFraction)
      (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) ⊆ S := by
    apply plateau_rectangle W
    intro η hη
    refine ⟨?_, (hnear η hη).le⟩
    rw [abs_lt]
    constructor <;> linarith [hη.1, hη.2]
  have hp0 : ((W.controls.radius, 7 / 10) : ℝ × ℝ) ∈
      Ioc (W.controls.radius * NominalProfile.matchFraction)
        (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show W.controls.radius * NominalProfile.matchFraction < W.controls.radius
      have h := mul_lt_mul_of_pos_left NominalProfile.matchFraction_lt_one hR
      rwa [mul_one] at h
    · show W.controls.radius ≤ W.controls.radius * Real.exp 1
      have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr zero_le_one) hR.le
      rwa [mul_one] at h
    · show (7 / 10 : ℝ) - δ ≤ 7 / 10
      linarith
    · show (7 / 10 : ℝ) ≤ 7 / 10 + δ
      linarith
  have hpre : IsPreconnected (Ioc (W.controls.radius * NominalProfile.matchFraction)
      (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ)) :=
    isPreconnected_Ioc.prod isPreconnected_Icc
  refine ⟨hpre.subset_connectedComponentIn hp0 hrect, ?_⟩
  have hKS : K ⊆ S := connectedComponentIn_subset S _
  have hp0S : ((W.controls.radius, 7 / 10) : ℝ × ℝ) ∈ S := hrect hp0
  have hRXa : W.controls.radius < Xa W := by
    have : (1 : ℝ) < Real.exp (Real.exp F.data.core.m) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos _)
    have h := mul_lt_mul_of_pos_left this hR
    rw [mul_one] at h
    exact h
  have hinside := component_inside_shell W hκ (isPreconnected_connectedComponentIn) hKS
    ⟨_, mem_connectedComponentIn hp0S, hRXa⟩
  intro p hp
  have hpS := hKS hp
  have hXa := hinside p hp
  exact ⟨hpS.1, hXa, hcap p hpS hXa.le⟩

end Witness

/-! ## Physical radius on the box -/

theorem physical_radius_sq_le {τ X η a Xr : ℝ} (hτ : 0 ≤ τ) (hX0 : 0 ≤ X) (hX : X ≤ Xr)
    (ha1 : a < 1) (hη : |η| ≤ a) :
    2 * (τ / (1 - η ^ 2)) * X ≤ 2 * (τ / (1 - a ^ 2)) * Xr := by
  have ha0 : 0 ≤ a := (abs_nonneg η).trans hη
  have hsq : η ^ 2 ≤ a ^ 2 := by
    have h0 := abs_nonneg η
    nlinarith [sq_abs η]
  have h1 : 0 < 1 - a ^ 2 := by nlinarith
  have hq : τ / (1 - η ^ 2) ≤ τ / (1 - a ^ 2) :=
    div_le_div_of_nonneg_left hτ h1 (by linarith)
  have hq0 : 0 ≤ τ / (1 - η ^ 2) := div_nonneg hτ (by linarith)
  have := mul_le_mul hq hX hX0 (hq0.trans hq)
  linarith

end GEMLANS.NominalBoxBridge
