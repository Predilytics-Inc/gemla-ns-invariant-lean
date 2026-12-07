import GEMLANS.StageDecompositionBridge
import GEMLANS.PrimaryVelocityBridge
import GEMLANS.SlowBaseBandBridge
import GEMLANS.ActualBoxBridge

/-!
# GEMLA-NS Stage Discharge Bridge — Task 1S-g5b-3N (Layers B and C)

Layer B bounds every term of the exact decomposition of
`StageDecompositionBridge`; Layer C feeds the result into
`SelectedFrameBridge.selected_component_in_box`.

* **Normalized smallness** (`SliceSmall F`). For every height bound
  `0 ≤ a' < 1`, radius bound `X_m` and `δ > 0`, for all small `τ`, every slice
  point with `|η| ≤ a'` and `X ≤ X_m` has `q^A |(curl F)_z| ≤ δ`.
* **Verified inputs.**
  - primary waves: `primary_slice_small` (from `primary_axial_small`);
  - tail: `tail_slice_small` (there is `J₀` with `SliceSmall (tail_J)` for
    `J ≥ J₀`, from `potential_tail_small` at order 1 and the curl operator
    norm);
  - slow base: `base_slice_close` (`|q^A u_z,base − dd.axial 0| ≤ δ` for all
    small `τ` on the band `X ≤ activeRight`, from `slice_base_axial_close`).
* **Open inputs (hypotheses).** `SliceSmall (meanPot n)` for every `n` (mean
  stream) and `SliceSmall (wavePot j)` for every `j` (particular + signed
  waves).
* **Layer B** (`selected_close`). Under the two hypotheses, for every `ε > 0`
  and all small `τ`, `|q^A u_z,sel − dd.axial 0 (X, η)| ≤ ε` at every slice
  point with `|η| ≤ a'` and `X ≤ activeRight`.
* **Layer C** (`selected_single_feature`). Under the two hypotheses, for
  `0 < j < 1/2` and level `lev = κ τ^(−A)` with `κ = (4/5)(0.51)^A(14/5 + j)`:
  there are `δ > 0` and `a < 1` such that for all small `τ` the superlevel
  component of the selected axial velocity through the anchor contains the
  plateau rectangle image and satisfies `r²/2 ≤ τ X_a/(1 − a²)` and
  `|z| ≤ a (τ/(1 − a²))^D`.
* `Xb_lt_activeRight` proves the step-5 lemma `X_b < activeRight`.
-/

noncomputable section

open Set Filter
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge

namespace GEMLANS.StageDischargeBridge

/-! ## Constants -/

/-- The normalization exponent `A = 1/2 + h`. -/
abbrev Aexp : ℝ := CoordinateAlgebra.A ActualPrimary.h

theorem Aexp_pos : 0 < Aexp := by
  show 0 < CoordinateAlgebra.A ActualPrimary.h
  unfold CoordinateAlgebra.A
  linarith [h_pos]

theorem Aexp_le_one : Aexp ≤ 1 := by
  show CoordinateAlgebra.A ActualPrimary.h ≤ 1
  unfold CoordinateAlgebra.A
  linarith [h_lt_half]

/-- The step-5 lemma: the outer edge of the zero shell lies inside the band. -/
theorem Xb_lt_activeRight' {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    NominalBoxBridge.Xb W < NominalConeAssembly.activeRight W := by
  unfold NominalBoxBridge.Xb NominalConeAssembly.activeRight
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) W.controls.radius_pos
  have h1 := F.data.core.pulseLength_pos
  have h2 := OutgoingProfile.Profile.tailEnd_after_endpoint F
  have h3 : F.data.core.endpoint = F.data.core.pulseStart + F.data.core.pulseLength := rfl
  linarith

theorem Xb_lt_activeRight :
    NominalBoxBridge.Xb ActualPrimary.nominal <
      NominalConeAssembly.activeRight ActualPrimary.nominal :=
  Xb_lt_activeRight' ActualPrimary.nominal

/-- The right end of the plateau lies inside the box. -/
theorem plateau_lt_Xa {F : OutgoingProfile.Profile} (W : NominalProfile.Witness F) :
    W.controls.radius * Real.exp 1 < NominalBoxBridge.Xa W := by
  unfold NominalBoxBridge.Xa
  exact mul_lt_mul_of_pos_left
    (Real.exp_lt_exp.mpr (Real.one_lt_exp_iff.mpr F.data.core.m_pos)) W.controls.radius_pos

theorem sliceChart_fst_nonneg {τ : ℝ} (hτ : 0 < τ) (x : Space) : 0 ≤ (sliceChart τ x).1 := by
  have hq0 := slice_q_pos hτ x
  have hE := slice_radialEnergy hτ x
  have hE0 : 0 ≤ AxisymmetricFields.radialEnergy x := by
    unfold AxisymmetricFields.radialEnergy
    positivity
  by_contra hneg
  have := mul_neg_of_pos_of_neg hq0 (not_le.mp hneg)
  linarith

/-! ## The axial curl through the curl operator -/

/-- Axial component of the spatial curl, as a linear map on full derivatives. -/
def curlZ : (SpaceTime →L[ℝ] Space) →L[ℝ] ℝ :=
  (AxisymmetricFields.projection 2).comp
    (SpatialCurl.curlLinear.comp (ResidualStability.spaceRestriction Space))

theorem curl_axial_eq {F : VelocityField} {z : SpaceTime} (hF : DifferentiableAt ℝ F z) :
    SpatialCurl.spatialCurl F z 2 = curlZ (fderiv ℝ F z) :=
  congrArg (fun v : Space => v 2) (BaseResidual.spatialCurl_eq_full hF)

theorem abs_curl_axial_le {F : VelocityField} {z : SpaceTime} (hF : DifferentiableAt ℝ F z) :
    |SpatialCurl.spatialCurl F z 2| ≤ ‖curlZ‖ * ‖fderiv ℝ F z‖ := by
  rw [curl_axial_eq hF, ← Real.norm_eq_abs]
  exact curlZ.le_opNorm _

theorem norm_fderiv_eq_one (F : VelocityField) (p : SpaceTime) :
    ‖fderiv ℝ F p‖ = ‖iteratedFDeriv ℝ 1 F p‖ := by
  simpa only [norm_iteratedFDeriv_zero, Nat.zero_add] using
    (norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (f := F) (x := p) (n := 0))

/-! ## Normalized smallness on the slice -/

/-- The normalized axial curl of `F` tends to `0` uniformly on bounded chart
sets of the slice `t = 1 − τ`. -/
def SliceSmall (F : VelocityField) : Prop :=
  ∀ a' : ℝ, 0 ≤ a' → a' < 1 → ∀ Xm : ℝ, ∀ δ : ℝ, 0 < δ → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
    ∀ x : Space, |(sliceChart τ x).2| ≤ a' → (sliceChart τ x).1 ≤ Xm →
      sliceQ τ x ^ Aexp * |SpatialCurl.spatialCurl F (1 - τ, x) 2| ≤ δ

theorem slice_q_small {a' : ℝ} (ha' : a' < 1) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧
      ∀ x : Space, |(sliceChart τ x).2| ≤ a' → sliceQ τ x < c := by
  have hT : Tendsto (fun τ : ℝ => τ / (1 - a' ^ 2)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    ((continuous_id.div_const (1 - a' ^ 2)).tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  have e0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  filter_upwards [e0, (tendsto_order.1 hT).2 c hc] with τ hτ h1
  exact ⟨hτ, fun x hη => (sliceQ_le hτ ha' hη).trans_lt h1⟩

/-- **Primary waves (verified).** -/
theorem primary_slice_small : SliceSmall primaryPot := by
  intro a' _ ha' Xm δ hδ
  obtain ⟨N₁, hN⟩ := PrimaryVelocityBridge.primary_axial_small
    (B := ActualCandidateConstruction.selectedBudget)
    (N0 := ActualCandidateConstruction.selectedThreshold) hδ
  filter_upwards [slice_q_small ha' (ChartScales.Q_pos N₁)] with τ hτ
  intro x hη _
  exact hN (1 - τ, x) (slice_preterminal τ hτ.1 x) (hτ.2 x hη).le

/-- **Tail (verified).** Past some `J₀` the tail has small normalized axial curl. -/
theorem tail_slice_small : ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → SliceSmall (tailPotential J) := by
  obtain ⟨J₀, hJ₀⟩ := potential_tail_small 1 1
  refine ⟨J₀, fun J hJ => ?_⟩
  intro a' ha'0 ha' Xm δ hδ
  have hC0 : 0 ≤ ‖curlZ‖ := ContinuousLinearMap.opNorm_nonneg curlZ
  have hC1 : (0 : ℝ) < ‖curlZ‖ + 1 := by linarith
  filter_upwards [slice_domain J (Xm := Xm) ha'0 ha', slice_q_small ha' (div_pos hδ hC1)]
    with τ hdom hsmall
  intro x hη hX
  obtain ⟨-, -, hU, hq0, hq1, hqJ⟩ := hdom x hη hX
  have hq0' : 0 < sliceQ τ x := hq0
  have hq1' : sliceQ τ x ≤ 1 := hq1
  have hlt : sliceQ τ x < δ / (‖curlZ‖ + 1) := hsmall.2 x hη
  have hcurl := abs_curl_axial_le (tail_diff J hU hqJ)
  have htail := hJ₀ J hJ (1 - τ, x) hU hq0 hq1
  rw [← norm_fderiv_eq_one, Real.rpow_one] at htail
  have ht' : ‖fderiv ℝ (tailPotential J) (1 - τ, x)‖ ≤ sliceQ τ x := htail
  have hqa : sliceQ τ x ^ Aexp ≤ 1 := Real.rpow_le_one hq0'.le hq1' Aexp_pos.le
  have h1 : |SpatialCurl.spatialCurl (tailPotential J) (1 - τ, x) 2| ≤ ‖curlZ‖ * sliceQ τ x :=
    hcurl.trans (mul_le_mul_of_nonneg_left ht' hC0)
  have h2 : sliceQ τ x ^ Aexp * |SpatialCurl.spatialCurl (tailPotential J) (1 - τ, x) 2| ≤
      1 * (‖curlZ‖ * sliceQ τ x) :=
    mul_le_mul hqa h1 (abs_nonneg _) zero_le_one
  have h3 : sliceQ τ x * (‖curlZ‖ + 1) < δ := (lt_div_iff₀ hC1).mp hlt
  linarith

/-! ## The slow base -/

theorem rpow_small {p : ℝ} (hp : 0 < p) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > 0, ∀ q : ℝ, 0 < q → q < c → q ^ p < ε := by
  refine ⟨ε ^ (1 / p), Real.rpow_pos_of_pos hε _, fun q hq hqc => ?_⟩
  have h1 : q ^ p < (ε ^ (1 / p)) ^ p := Real.rpow_lt_rpow hq.le hqc hp
  rwa [← Real.rpow_mul hε.le, one_div_mul_cancel hp.ne', Real.rpow_one] at h1

/-- **Slow base (verified).** On the band the normalized base velocity is
eventually within any `δ` of the leading coefficient. -/
theorem base_slice_close {a' : ℝ} (ha' : a' < 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x : Space, |(sliceChart τ x).2| ≤ a' →
      (sliceChart τ x).1 ≤ NominalConeAssembly.activeRight ActualPrimary.nominal →
      |sliceQ τ x ^ Aexp * FinalSlowBase.velocity ActualPrimary.certificate
          ActualPrimary.modulation ActualPrimary.upper ActualCandidateConstruction.selectedBudget
          (1 - τ, x) 2 - WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x)| ≤ δ := by
  obtain ⟨B, hB, hbase⟩ := SlowBaseBandBridge.slice_base_axial_close
  have h2h : 0 < 2 * ActualPrimary.h := by linarith [h_pos]
  obtain ⟨c, hc, hsmall⟩ := rpow_small h2h (div_pos hδ hB)
  filter_upwards [slice_q_small ha' (lt_min hc one_pos)] with τ hτ
  intro x hη hX
  have hq := hτ.2 x hη
  have hq0 := slice_q_pos hτ.1 x
  have hq1 : sliceQ τ x ≤ 1 := (hq.trans_le (min_le_right _ _)).le
  have hb := hbase τ hτ.1 x hq1 hX
  have hp := hsmall (sliceQ τ x) hq0 (hq.trans_le (min_le_left _ _))
  have hp' := (lt_div_iff₀ hB).mp hp
  have hBp : B * sliceQ τ x ^ (2 * ActualPrimary.h) ≤ δ := by linarith
  exact hb.trans hBp

/-! ## Layer B: the selected field is close to the leading coefficient -/

theorem abs_add2 (a b : ℝ) : |a + b| ≤ |a| + |b| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b]

theorem abs_add5 (a b c d e : ℝ) : |a + b + c + d + e| ≤ |a| + |b| + |c| + |d| + |e| := by
  rw [abs_le]
  constructor <;> linarith [le_abs_self a, neg_abs_le a, le_abs_self b, neg_abs_le b,
    le_abs_self c, neg_abs_le c, le_abs_self d, neg_abs_le d, le_abs_self e, neg_abs_le e]

/-- Arithmetic of the error budget. -/
theorem assemble {qa base dd cP cM0 cT d ε : ℝ} {J : ℕ} (cW cM : ℕ → ℝ) (hqa : 0 < qa)
    (hb : |qa * base - dd| ≤ d) (hp : qa * |cP| ≤ d) (hm0 : qa * |cM0| ≤ d)
    (hw : ∀ j ∈ Finset.range J, qa * |cW j| ≤ d) (hm : ∀ j ∈ Finset.range J, qa * |cM j| ≤ d)
    (ht : qa * |cT| ≤ d) (hdε : (2 * (J : ℝ) + 4) * d = ε) :
    |qa * (base + cP + cM0 + ∑ j ∈ Finset.range J, (cW j + cM j) + cT) - dd| ≤ ε := by
  have hS : qa * |∑ j ∈ Finset.range J, (cW j + cM j)| ≤ (J : ℝ) * (d + d) := by
    calc qa * |∑ j ∈ Finset.range J, (cW j + cM j)|
        ≤ qa * ∑ j ∈ Finset.range J, (|cW j| + |cM j|) :=
          mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ => abs_add2 _ _)) hqa.le
      _ = ∑ j ∈ Finset.range J, (qa * |cW j| + qa * |cM j|) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => mul_add _ _ _
      _ ≤ ∑ j ∈ Finset.range J, (d + d) :=
          Finset.sum_le_sum fun j hj => add_le_add (hw j hj) (hm j hj)
      _ = (J : ℝ) * (d + d) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have e1 : qa * (base + cP + cM0 + ∑ j ∈ Finset.range J, (cW j + cM j) + cT) - dd =
      (qa * base - dd) + qa * cP + qa * cM0 + qa * ∑ j ∈ Finset.range J, (cW j + cM j) +
        qa * cT := by ring
  rw [e1]
  refine (abs_add5 _ _ _ _ _).trans ?_
  rw [abs_mul qa cP, abs_mul qa cM0, abs_mul qa (∑ j ∈ Finset.range J, (cW j + cM j)),
    abs_mul qa cT, abs_of_pos hqa]
  linarith

/-- **Layer B.** If the mean stream and the cycle waves have small normalized
axial curl, then the normalized selected axial velocity is eventually within
any `ε` of the leading coefficient on the band. -/
theorem selected_close (hmean : ∀ n, SliceSmall (meanPot n))
    (hwave : ∀ j, SliceSmall (wavePot j)) {a' : ℝ} (ha'0 : 0 ≤ a') (ha' : a' < 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x : Space, |(sliceChart τ x).2| ≤ a' →
      (sliceChart τ x).1 ≤ NominalConeAssembly.activeRight ActualPrimary.nominal →
      |sliceQ τ x ^ Aexp * selectedAxial sched τ x -
        WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x)| ≤ ε := by
  obtain ⟨J, hJ⟩ := tail_slice_small
  have hJ4 : (0 : ℝ) < 2 * (J : ℝ) + 4 := by positivity
  obtain ⟨d, hd0, hdε⟩ : ∃ d : ℝ, 0 < d ∧ (2 * (J : ℝ) + 4) * d = ε :=
    ⟨ε / (2 * (J : ℝ) + 4), div_pos hε hJ4, by
      rw [mul_div_assoc']
      exact mul_div_cancel_left₀ ε hJ4.ne'⟩
  have e0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  filter_upwards [e0,
    slice_axial_decomp J (Xm := NominalConeAssembly.activeRight ActualPrimary.nominal) ha'0 ha',
    base_slice_close ha' hd0,
    primary_slice_small a' ha'0 ha' (NominalConeAssembly.activeRight ActualPrimary.nominal) d hd0,
    hmean 0 a' ha'0 ha' (NominalConeAssembly.activeRight ActualPrimary.nominal) d hd0,
    (Filter.eventually_all_finset (Finset.range J)).2 (fun j _ =>
      hwave j a' ha'0 ha' (NominalConeAssembly.activeRight ActualPrimary.nominal) d hd0),
    (Filter.eventually_all_finset (Finset.range J)).2 (fun j _ =>
      hmean (j + 1) a' ha'0 ha' (NominalConeAssembly.activeRight ActualPrimary.nominal) d hd0),
    hJ J le_rfl a' ha'0 ha' (NominalConeAssembly.activeRight ActualPrimary.nominal) d hd0]
    with τ hτ hdec hB hP hM0 hW hM hT
  intro x hη hX
  rw [hdec x hη hX]
  exact assemble (fun i => SpatialCurl.spatialCurl (wavePot i) (1 - τ, x) 2)
    (fun i => SpatialCurl.spatialCurl (meanPot (i + 1)) (1 - τ, x) 2)
    (Real.rpow_pos_of_pos (slice_q_pos hτ x) _) (hB x hη hX) (hP x hη hX) (hM0 x hη hX)
    (fun i hi => hW i hi x hη hX) (fun i hi => hM i hi x hη hX) (hT x hη hX) hdε

/-! ## Layer C: discharge into `selected_component_in_box` -/

/-- `κ = (4/5)(0.51)^A (14/5 + j)`. -/
def kap (j : ℝ) : ℝ := 4 / 5 * ((51 / 100 : ℝ) ^ Aexp * (14 / 5 + j))

/-- The physical level `κ τ^(−A)`. -/
def lev (j τ : ℝ) : ℝ := kap j / τ ^ Aexp

/-- The chart level at a slice point is the physical level times `q^A`. -/
theorem level_eq_lev (j : ℝ) {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    NominalBoxBridge.level (kap j) Aexp (sliceChart τ x).2 = sliceQ τ x ^ Aexp * lev j τ := by
  have hq := slice_q_pos hτ x
  have hmul := slice_q_mul hτ x
  have h1 : 1 - (sliceChart τ x).2 ^ 2 = τ / sliceQ τ x := by
    rw [eq_div_iff hq.ne']
    linarith
  unfold NominalBoxBridge.level lev
  rw [h1, Real.div_rpow hτ.le hq.le, div_div_eq_mul_div]
  ring

/-- `level_plus_below_near_ref` with a general constant in place of `1/10`. -/
theorem level_c_below_near_ref {κ A c : ℝ}
    (href : NominalBoxBridge.level κ A (7 / 10) + c < 4 * (7 / 10)) :
    ∃ δ > 0, δ ≤ 1 / 10 ∧ ∀ η ∈ Icc (7 / 10 - δ) (7 / 10 + δ),
      NominalBoxBridge.level κ A η + c < 4 * η := by
  have hbase : ContinuousAt (fun η : ℝ => 1 - η ^ 2) (7 / 10) := by fun_prop
  have hb0 : (1 : ℝ) - (7 / 10) ^ 2 ≠ 0 := by norm_num
  have hpow : ContinuousAt (fun η : ℝ => (1 - η ^ 2) ^ A) (7 / 10) :=
    hbase.rpow_const (Or.inl hb0)
  have hp0 : ((1 : ℝ) - (7 / 10) ^ 2) ^ A ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) A).ne'
  have hlev : ContinuousAt (fun η => NominalBoxBridge.level κ A η + c) (7 / 10) :=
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

/-- **Layer C (conditional single feature of the selected field).** If the
mean stream and the cycle waves have small normalized axial curl, then for
`0 < j < 1/2` there are `δ > 0` and `a < 1` such that for all small `τ` the
component of `{u_z,sel ≥ κ τ^(−A)}` through the anchor contains the image of
the plateau rectangle and has `r²/2 ≤ τ X_a/(1 − a²)` and
`|z| ≤ a (τ/(1 − a²))^D`. -/
theorem selected_single_feature (hmean : ∀ n, SliceSmall (meanPot n))
    (hwave : ∀ j, SliceSmall (wavePot j)) {j : ℝ} (hj0 : 0 < j) (hj1 : j < 1 / 2) :
    ∃ δ > 0, ∃ a ∈ Ioo (0 : ℝ) 1, ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      fwd τ '' (Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
          (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ
          Icc (7 / 10 - δ) (7 / 10 + δ)) ⊆
        connectedComponentIn {x : Space | lev j τ ≤ selectedAxial sched τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)) ∧
      ∀ x ∈ connectedComponentIn {x : Space | lev j τ ≤ selectedAxial sched τ x}
          (fwd τ (ActualPrimary.nominal.controls.radius, 7 / 10)),
        AxisymmetricFields.radialEnergy x ≤
            τ / (1 - a ^ 2) * NominalBoxBridge.Xa ActualPrimary.nominal ∧
          |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
  have hA0 := Aexp_pos
  have hA1 := Aexp_le_one
  have hκ1 : 1 / 10 < kap j := ActualBoxBridge.kappa_ref_gt hA0 hA1 hj0
  have hκ : 0 < kap j := by linarith
  -- rectangle margin
  obtain ⟨μ, hμ0, href⟩ : ∃ μ : ℝ, 0 < μ ∧
      NominalBoxBridge.level (kap j) Aexp (7 / 10) + (1 / 10 + μ) < 4 * (7 / 10) :=
    ⟨(23 / 50 - 4 / 5 * j) / 2, by linarith, by
      unfold kap
      rw [NominalBoxBridge.level_ref]
      linarith⟩
  obtain ⟨δ, hδ, hδ1, hnear⟩ := level_c_below_near_ref href
  -- cap
  obtain ⟨M, hM⟩ := NominalBoxBridge.profile_bound ActualPrimary.nominal
    (NominalBoxBridge.Xa ActualPrimary.nominal)
  obtain ⟨a₀, ha₀, hcap⟩ := NominalBoxBridge.cap_exists hκ hA0 (M + 1 / 10 + 1)
  have ha₀1 : a₀ < 1 := (Set.mem_Ioo.mp ha₀).2
  obtain ⟨a, ha₀a, ha9, ha1⟩ : ∃ a : ℝ, a₀ < a ∧ 9 / 10 ≤ a ∧ a < 1 :=
    ⟨max ((a₀ + 1) / 2) (9 / 10), lt_max_of_lt_left (by linarith), le_max_right _ _,
      max_lt (by linarith) (by norm_num)⟩
  obtain ⟨a', haa', ha'1⟩ : ∃ a' : ℝ, a < a' ∧ a' < 1 := ⟨(a + 1) / 2, by linarith, by linarith⟩
  have ha'0 : 0 ≤ a' := by linarith
  -- tolerance
  have hm0 : 0 < min μ (min (kap j - 1 / 10) 1) := lt_min hμ0 (lt_min (by linarith) one_pos)
  have hm1 := min_le_left μ (min (kap j - 1 / 10) 1)
  have hm2 := (min_le_right μ (min (kap j - 1 / 10) 1)).trans (min_le_left _ _)
  have hm3 := (min_le_right μ (min (kap j - 1 / 10) 1)).trans (min_le_right _ _)
  obtain ⟨ε, hε0, hεμ, hεκ, hε1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < μ ∧ ε < kap j - 1 / 10 ∧ ε < 1 :=
    ⟨min μ (min (kap j - 1 / 10) 1) / 2, by linarith, by linarith, by linarith, by linarith⟩
  -- geometry of the box
  have hR := ActualPrimary.nominal.controls.radius_pos
  have hXaXb := NominalBoxBridge.Xa_lt_Xb ActualPrimary.nominal
  have hXbR := Xb_lt_activeRight
  have hX₂ : ActualPrimary.nominal.controls.radius * Real.exp 1 <
      NominalBoxBridge.Xa ActualPrimary.nominal := plateau_lt_Xa ActualPrimary.nominal
  have hX₁ : 0 ≤ ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction :=
    mul_nonneg hR.le NominalProfile.matchFraction_pos.le
  have hp₀ : ((ActualPrimary.nominal.controls.radius, 7 / 10) : ℝ × ℝ) ∈
      Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
        (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · show ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction <
        ActualPrimary.nominal.controls.radius
      have h := mul_lt_mul_of_pos_left NominalProfile.matchFraction_lt_one hR
      rwa [mul_one] at h
    · show ActualPrimary.nominal.controls.radius ≤
        ActualPrimary.nominal.controls.radius * Real.exp 1
      have h := mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr zero_le_one) hR.le
      rwa [mul_one] at h
    · show (7 / 10 : ℝ) - δ ≤ 7 / 10
      linarith
    · show (7 / 10 : ℝ) ≤ 7 / 10 + δ
      linarith
  refine ⟨δ, hδ, a, Set.mem_Ioo.mpr ⟨by linarith, ha1⟩, ?_⟩
  have e0 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  filter_upwards [e0, selected_close hmean hwave ha'0 ha'1 hε0] with τ hτ hcl
  -- the rectangle
  have hrect : ∀ p ∈ Ioc (ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction)
      (ActualPrimary.nominal.controls.radius * Real.exp 1) ×ˢ Icc (7 / 10 - δ) (7 / 10 + δ),
      lev j τ ≤ selectedAxial sched τ (fwd τ p) := by
    rintro ⟨X, η⟩ ⟨⟨hXl, hXr⟩, hη⟩
    have hXl' : ActualPrimary.nominal.controls.radius * NominalProfile.matchFraction < X := hXl
    have hXr' : X ≤ ActualPrimary.nominal.controls.radius * Real.exp 1 := hXr
    have hη' : 7 / 10 - δ ≤ η ∧ η ≤ 7 / 10 + δ := hη
    have hX0 : 0 ≤ X := hX₁.trans hXl'.le
    have hη1 : |η| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hη'.1, hη'.2]
    have hηa' : |η| ≤ a' := by
      rw [abs_le]
      constructor <;> linarith [hη'.1, hη'.2]
    have hXact : X ≤ NominalConeAssembly.activeRight ActualPrimary.nominal := by linarith
    have hch : sliceChart τ (fwd τ (X, η)) = (X, η) := sliceChart_fwd hτ hX0 hη1
    have hc := hcl (fwd τ (X, η)) (by rw [hch]; exact hηa') (by rw [hch]; exact hXact)
    rw [hch] at hc
    have hlev : NominalBoxBridge.level (kap j) Aexp η =
        sliceQ τ (fwd τ (X, η)) ^ Aexp * lev j τ := by
      have := level_eq_lev j hτ (fwd τ (X, η))
      rw [hch] at this
      exact this
    have hdd := ActualBoxBridge.dd_close (X, η) hX0 hη1.le
    have hU := NominalCrossingBridge.nominal_plateau ActualPrimary.nominal.controls (η := η) hXl' hXr'
    rw [hU] at hdd
    have hn := hnear η hη
    have hqa := Real.rpow_pos_of_pos (slice_q_pos hτ (fwd τ (X, η))) Aexp
    have h1 := neg_abs_le (sliceQ τ (fwd τ (X, η)) ^ Aexp * selectedAxial sched τ (fwd τ (X, η)) -
      WindowProfileBoundBridge.dd.axial 0 (X, η))
    have h2 := neg_abs_le (WindowProfileBoundBridge.dd.axial 0 (X, η) - 4 * η)
    have h3 : sliceQ τ (fwd τ (X, η)) ^ Aexp * lev j τ <
        sliceQ τ (fwd τ (X, η)) ^ Aexp * selectedAxial sched τ (fwd τ (X, η)) := by
      linarith
    exact (lt_of_mul_lt_mul_left h3 hqa.le).le
  -- the frame
  have hframe : ∀ x : Space, sliceChart τ x ∈ frameSet (NominalBoxBridge.Xa ActualPrimary.nominal)
      (NominalBoxBridge.Xb ActualPrimary.nominal) a a' → selectedAxial sched τ x < lev j τ := by
    intro x hx
    obtain ⟨hXb, hηa', hnb⟩ := hx
    have hq0 := slice_q_pos hτ x
    have hqa := Real.rpow_pos_of_pos hq0 Aexp
    have hX0 := sliceChart_fst_nonneg hτ x
    have hη1 : |(sliceChart τ x).2| < 1 := hηa'.trans_lt ha'1
    have hc := hcl x hηa' (hXb.trans hXbR.le)
    have hlev := level_eq_lev j hτ x
    have hdd := ActualBoxBridge.dd_close (sliceChart τ x) hX0 hη1.le
    have h1 := le_abs_self (sliceQ τ x ^ Aexp * selectedAxial sched τ x -
      WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x))
    have hlt : sliceQ τ x ^ Aexp * selectedAxial sched τ x < sliceQ τ x ^ Aexp * lev j τ := by
      by_cases hXa : NominalBoxBridge.Xa ActualPrimary.nominal ≤ (sliceChart τ x).1
      · -- the zero shell
        have hU : ActualPrimary.nominal.controls.U (sliceChart τ x) = 0 :=
          NominalBoxBridge.U_zero_on_shell (X := (sliceChart τ x).1) (η := (sliceChart τ x).2)
            ActualPrimary.nominal hXa hXb
        rw [hU] at hdd
        have h2 := le_abs_self (WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x) - 0)
        have hk := ActualBoxBridge.kappa_le_level hκ.le hA0.le hη1
        linarith
      · -- the caps
        have hXlt : (sliceChart τ x).1 < NominalBoxBridge.Xa ActualPrimary.nominal :=
          not_le.mp hXa
        have hηa : a ≤ |(sliceChart τ x).2| := by
          by_contra hlt
          exact hnb (⟨hXlt, not_le.mp hlt⟩ :
            (sliceChart τ x).1 < NominalBoxBridge.Xa ActualPrimary.nominal ∧
              |(sliceChart τ x).2| < a)
        have hbox : sliceChart τ x ∈
            Icc (0 : ℝ) (NominalBoxBridge.Xa ActualPrimary.nominal) ×ˢ Icc (-1 : ℝ) 1 := by
          have := abs_lt.mp hη1
          exact ⟨⟨hX0, hXlt.le⟩, ⟨this.1.le, this.2.le⟩⟩
        have hb := hM _ hbox
        have h2 := le_abs_self (WindowProfileBoundBridge.dd.axial 0 (sliceChart τ x) -
          ActualPrimary.nominal.controls.U (sliceChart τ x))
        have h3 := le_abs_self (ActualPrimary.nominal.controls.U (sliceChart τ x))
        have hcp := hcap _ (ha₀a.trans_le hηa) hη1
        linarith
    exact lt_of_mul_lt_mul_left hlt hqa.le
  exact selected_component_in_box sched hτ hXaXb haa' hX₁ hX₂ (by linarith) (by linarith) ha1
    hrect hframe hp₀

end GEMLANS.StageDischargeBridge
