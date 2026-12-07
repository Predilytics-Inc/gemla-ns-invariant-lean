import GEMLANS.NominalBoxBridge
import GEMLANS.NaturalIdentificationBridge

/-!
# GEMLA-NS Actual Box Bridge — Task 1S-g5b-1 (transfer)

Transfer of the nominal single-feature box (`NominalBoxBridge`) to any profile
`V` within `1/10` of the nominal one on `X ≥ 0`, `|η| ≤ 1`, and in particular
to the actual leading axial coefficient of the selected construction.

The closeness is the upstream field
`ModulatedProfileAssembly.Witness.amplitude_close` (frequency chosen large
enough), and the actual leading coefficient is the modulated profile
(`EntranceAlignedBase.modulated_zero_fields`).

1. `transfer_avoids_shell`, `transfer_component_inside`: the zero shell stays
   a barrier, since there `V ≤ 1/10 < κ ≤ level`.
2. `transfer_height_cap`: height caps from the nominal compact bound plus
   `1/10`.
3. `transfer_single_feature_box`: for `κ = (4/5)(0.51)^A (14/5 + j)`,
   `0 < A ≤ 1`, `0 < j < 1/2`, the component of the superlevel set of `V`
   through `(R_m, 7/10)` contains a plateau rectangle and lies in
   `[0, X_a) × [−a, a]`.
4. `actual_close`, `dd_close`, `actual_single_feature_box`: the statements
   for the actual leading coefficient `dd.axial 0`.

The selected field itself (active-band corrections) is not addressed.
-/

noncomputable section

open Set Filter Topology
open NavierStokes
open GEMLANS.NominalCrossingBridge GEMLANS.NominalBoxBridge

namespace GEMLANS.ActualBoxBridge

/-! ## Elementary facts about the level -/

theorem kappa_le_level {κ A η : ℝ} (hκ : 0 ≤ κ) (hA : 0 ≤ A) (hη : |η| < 1) :
    κ ≤ level κ A η := by
  have ht := one_sub_sq_pos hη
  have hle : (1 - η ^ 2) ^ A ≤ 1 :=
    Real.rpow_le_one ht.le (by nlinarith [sq_nonneg η]) hA
  exact le_div_self hκ (Real.rpow_pos_of_pos ht A) hle

theorem level_plus_below_near_ref {κ A : ℝ}
    (href : level κ A (7 / 10) + 1 / 10 < 4 * (7 / 10)) :
    ∃ δ > 0, δ ≤ 1 / 10 ∧ ∀ η ∈ Icc (7 / 10 - δ) (7 / 10 + δ), level κ A η + 1 / 10 < 4 * η := by
  have hbase : ContinuousAt (fun η : ℝ => 1 - η ^ 2) (7 / 10) := by fun_prop
  have hb0 : (1 : ℝ) - (7 / 10) ^ 2 ≠ 0 := by norm_num
  have hpow : ContinuousAt (fun η : ℝ => (1 - η ^ 2) ^ A) (7 / 10) :=
    hbase.rpow_const (Or.inl hb0)
  have hp0 : ((1 : ℝ) - (7 / 10) ^ 2) ^ A ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) A).ne'
  have hlev : ContinuousAt (fun η => level κ A η + 1 / 10) (7 / 10) :=
    (continuousAt_const.div hpow hp0).add continuousAt_const
  have hlin : ContinuousAt (fun η : ℝ => 4 * η) (7 / 10) := by fun_prop
  have hev := hlev.eventually_lt hlin href
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min (ε / 2) (1 / 10), lt_min (half_pos hε) (by norm_num), min_le_right _ _, ?_⟩
  intro η hη
  apply hball
  rw [Real.dist_eq, abs_lt]
  have h1 := min_le_left (ε / 2) (1 / 10)
  constructor <;> linarith [hη.1, hη.2]

/-! ## Transfer to a nearby profile -/

section Transfer

variable {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) (V : ℝ × ℝ → ℝ)

/-- `V` is within `1/10` of the nominal profile on the closed chart band. -/
def Close : Prop :=
  ∀ p : ℝ × ℝ, 0 ≤ p.1 → |p.2| ≤ 1 → |V p - W.controls.U p| ≤ 1 / 10

variable {W V}

theorem transfer_avoids_shell (hV : Close W V) {κ A : ℝ} (hκ : 1 / 10 < κ) (hA : 0 ≤ A) :
    ∀ p ∈ superlevel V κ A, p.1 < Xa W ∨ Xb W < p.1 := by
  rintro ⟨X, η⟩ ⟨hX0, hη, hlev⟩
  by_contra h
  push Not at h
  have hU : W.controls.U (X, η) = 0 := U_zero_on_shell W h.1 h.2
  have hc := hV (X, η) hX0 hη.le
  rw [hU, sub_zero] at hc
  have hk : κ ≤ level κ A η := kappa_le_level (by linarith) hA hη
  have hlev' : level κ A η ≤ V (X, η) := hlev
  have := le_abs_self (V (X, η))
  linarith

theorem transfer_component_inside (hV : Close W V) {κ A : ℝ} (hκ : 1 / 10 < κ) (hA : 0 ≤ A)
    {C : Set (ℝ × ℝ)} (hC : IsPreconnected C) (hCS : C ⊆ superlevel V κ A)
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
    fun p hp => transfer_avoids_shell hV hκ hA p (hCS hp)
  obtain ⟨p, hp, hpa⟩ := hmeet
  exact hC.subset_left_of_subset_union hu hv huv hsub ⟨p, hp, hpa⟩

theorem transfer_height_cap (hV : Close W V) {κ A : ℝ} (hκ : 0 < κ) (hA : 0 < A) :
    ∃ a ∈ Ioo (0 : ℝ) 1, ∀ p ∈ superlevel V κ A, p.1 ≤ Xa W → |p.2| ≤ a := by
  obtain ⟨M, hM⟩ := profile_bound W (Xa W)
  obtain ⟨a, ha, hcap⟩ := cap_exists hκ hA (M + 1 / 10)
  refine ⟨a, ha, ?_⟩
  rintro p ⟨hX0, hη, hlev⟩ hXa
  by_contra h
  push Not at h
  have hlt := hcap p.2 h hη
  have hbox : p ∈ Icc (0 : ℝ) (Xa W) ×ˢ Icc (-1 : ℝ) 1 := by
    have := abs_lt.mp hη
    exact ⟨⟨hX0, hXa⟩, ⟨this.1.le, this.2.le⟩⟩
  have hb := hM p hbox
  have hc := hV p hX0 hη.le
  have h1 := le_abs_self (V p - W.controls.U p)
  have h2 := le_abs_self (W.controls.U p)
  linarith

theorem transfer_plateau_rectangle (hV : Close W V) {κ A η₁ η₂ : ℝ}
    (h : ∀ η ∈ Icc η₁ η₂, |η| < 1 ∧ level κ A η + 1 / 10 ≤ 4 * η) :
    Ioc (W.controls.radius * NominalProfile.matchFraction)
        (W.controls.radius * Real.exp 1) ×ˢ Icc η₁ η₂ ⊆ superlevel V κ A := by
  rintro ⟨X, η⟩ ⟨hX, hη⟩
  obtain ⟨h1, h2⟩ := h η hη
  have hX0 : 0 ≤ X :=
    (mul_nonneg W.controls.radius_pos.le NominalProfile.matchFraction_pos.le).trans hX.1.le
  refine ⟨hX0, h1, ?_⟩
  have hU : W.controls.U (X, η) = 4 * η := nominal_plateau W.controls hX.1 hX.2
  have hc := hV (X, η) hX0 h1.le
  rw [hU] at hc
  have h3 := neg_abs_le (V (X, η) - 4 * η)
  show level κ A η ≤ V (X, η)
  linarith

theorem kappa_ref_gt {A j : ℝ} (_hA0 : 0 < A) (hA1 : A ≤ 1) (hj0 : 0 < j) :
    1 / 10 < 4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j)) := by
  have hp : (51 / 100 : ℝ) ^ (1 : ℝ) ≤ (51 / 100 : ℝ) ^ A :=
    Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hA1
  rw [Real.rpow_one] at hp
  have h := mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ 14 / 5 + j)
  nlinarith

/-- The single feature of a profile within `1/10` of the nominal one. -/
theorem transfer_single_feature_box (hV : Close W V) {A j : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hj0 : 0 < j) (hj1 : j < 1 / 2) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1,
      let S := superlevel V (4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j))) A
      let K := connectedComponentIn S (W.controls.radius, 7 / 10)
      Ioc (W.controls.radius * NominalProfile.matchFraction)
          (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) ⊆ K ∧
      ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 < Xa W ∧ |p.2| ≤ a := by
  set κ : ℝ := 4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j)) with hκdef
  have hκ1 : 1 / 10 < κ := kappa_ref_gt hA0 hA1 hj0
  have hκ : 0 < κ := by linarith
  have href : level κ A (7 / 10) + 1 / 10 < 4 * (7 / 10) := by
    rw [hκdef, level_ref]
    linarith
  obtain ⟨δ, hδ, _, hnear⟩ := level_plus_below_near_ref href
  obtain ⟨a, ha, hcap⟩ := transfer_height_cap hV hκ hA0
  refine ⟨δ, hδ, a, ha, ?_⟩
  intro S K
  have hR := W.controls.radius_pos
  have hrect : Ioc (W.controls.radius * NominalProfile.matchFraction)
      (W.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) ⊆ S := by
    apply transfer_plateau_rectangle hV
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
  have hinside := transfer_component_inside hV hκ1 hA0.le isPreconnected_connectedComponentIn
    hKS ⟨_, mem_connectedComponentIn hp0S, hRXa⟩
  intro p hp
  have hpS := hKS hp
  have hXa := hinside p hp
  exact ⟨hpS.1, hXa, hcap p hpS hXa.le⟩

end Transfer

/-! ## The actual leading coefficient -/

open CorrectionInitialization

/-- The modulated profile of the selected construction is within `1/10` of
the nominal profile (`Witness.amplitude_close`). -/
theorem actual_close : Close ActualPrimary.nominal ActualPrimary.modulation.profiles.U := by
  intro p hX hη
  have he : p.2 ∈ ActualPrimary.profile.loop.parameters :=
    ActualPrimary.profile.loop.parameters_contains (abs_le.mp hη)
  exact ActualPrimary.modulation.amplitude_close p hX he

/-- The actual leading axial coefficient `dd.axial 0` is within `1/10` of the
nominal profile. -/
theorem dd_close : Close ActualPrimary.nominal (WindowProfileBoundBridge.dd.axial 0) := by
  intro p hX hη
  have h1 : WindowProfileBoundBridge.dd.axial 0 p = ActualPrimary.modulation.profiles.U p :=
    (EntranceAlignedBase.modulated_zero_fields ActualPrimary.certificate
      ActualPrimary.modulation (p := p) hX hη).2.1
  rw [h1]
  exact actual_close p hX hη

/-- **Single feature of the actual leading coefficient.** The component of
its chart superlevel set through `(R_m, 7/10)` contains an explicit plateau
rectangle and lies in `[0, X_a) × [−a, a]`. -/
theorem actual_single_feature_box {A j : ℝ} (hA0 : 0 < A) (hA1 : A ≤ 1)
    (hj0 : 0 < j) (hj1 : j < 1 / 2) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1,
      let S := superlevel (WindowProfileBoundBridge.dd.axial 0)
        (4 / 5 * ((51 / 100 : ℝ) ^ A * (14 / 5 + j))) A
      let K := connectedComponentIn S (ActualPrimary.nominal.controls.radius, 7 / 10)
      Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ) ⊆ K ∧
      ∀ p ∈ K, 0 ≤ p.1 ∧ p.1 < Xa ActualPrimary.nominal ∧ |p.2| ≤ a :=
  transfer_single_feature_box dd_close hA0 hA1 hj0 hj1

end GEMLANS.ActualBoxBridge
