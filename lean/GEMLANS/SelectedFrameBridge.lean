import GEMLANS.WindowTransferBridge
import NavierStokes.LocalAngularGrowth

/-!
# GEMLA-NS Selected Frame Bridge — Task 1S-g5b-3 (conditional transfer)

A conditional statement: if a scalar field on the time slice `t = 1 − τ` is
at or above a level on the forward image of a chart rectangle, and strictly
below it on the chart preimage of a closed frame, then the connected component
of its superlevel set through a rectangle point contains the whole rectangle
image and stays inside the chart box enclosed by the frame. Physical bounds on
`r² / 2` and `|z|` follow.

Chart at time `1 − τ` (upstream `SimilarityProfile`): `q` with
`q (1 − η²) = τ` (`slice_q_mul`), `X = (r²/2)/q` (`slice_radialEnergy`) and
`z = η q^D` (`slice_axial`). The chart is continuous on the slice
(`continuous_sliceChart`), and the forward map
`fwd τ (X, η) = windowPosition (τ/(1 − η²)) √(2X) η` has chart coordinates
exactly `(X, η)` (`sliceChart_fwd`).

Box `{X < X_a, |η| < a}`; frame `{X ≤ X_b, |η| ≤ a'} \ box` with `X_a < X_b`,
`a < a'`: the shell strip `X_a ≤ X ≤ X_b` and the caps `a ≤ |η| ≤ a'`.

* `frame_separates`: topological core, for any continuous chart.
* `component_in_box`: the conditional theorem for any field `u`.
* `component_physical_bounds`: `r²/2 ≤ τ X_a/(1 − a²)` and
  `|z| ≤ a (τ/(1 − a²))^D` on the component; the rectangle image gives the
  matching lower bounds (`fwd_radialEnergy`, `fwd_axial`).
* `selected_component_in_box`: the same for the selected axial velocity.

The hypotheses on the rectangle and the frame are not discharged here; they
are the targets of the amplitude audit (tasks 1 and 2).
-/

noncomputable section

open Set Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement
open NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge

namespace GEMLANS.SelectedFrameBridge

/-! ## Box, frame and the topological core -/

def boxSet (Xa a : ℝ) : Set (ℝ × ℝ) := {p | p.1 < Xa ∧ |p.2| < a}

def frameSet (Xa Xb a a' : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ≤ Xb ∧ |p.2| ≤ a' ∧ p ∉ boxSet Xa a}

theorem frame_separates {Y : Type*} [TopologicalSpace Y] {c : Y → ℝ × ℝ} (hc : Continuous c)
    {Xa Xb a a' : ℝ} (hXab : Xa < Xb) (haa : a < a') {S C : Set Y}
    (hS : ∀ y ∈ S, c y ∉ frameSet Xa Xb a a') (hC : IsPreconnected C) (hCS : C ⊆ S)
    (hmeet : ∃ y ∈ C, c y ∈ boxSet Xa a) : ∀ y ∈ C, c y ∈ boxSet Xa a := by
  have hb1 : IsOpen {p : ℝ × ℝ | p.1 < Xa} := isOpen_lt continuous_fst continuous_const
  have hb2 : IsOpen {p : ℝ × ℝ | |p.2| < a} :=
    isOpen_lt (continuous_abs.comp continuous_snd) continuous_const
  have ho1 : IsOpen {p : ℝ × ℝ | Xb < p.1} := isOpen_lt continuous_const continuous_fst
  have ho2 : IsOpen {p : ℝ × ℝ | a' < |p.2|} :=
    isOpen_lt continuous_const (continuous_abs.comp continuous_snd)
  have hbox : IsOpen (boxSet Xa a) := hb1.inter hb2
  have hout : IsOpen {p : ℝ × ℝ | Xb < p.1 ∨ a' < |p.2|} := ho1.union ho2
  have hu : IsOpen (c ⁻¹' boxSet Xa a) := hc.isOpen_preimage _ hbox
  have hv : IsOpen (c ⁻¹' {p : ℝ × ℝ | Xb < p.1 ∨ a' < |p.2|}) := hc.isOpen_preimage _ hout
  have huv : Disjoint (c ⁻¹' boxSet Xa a) (c ⁻¹' {p : ℝ × ℝ | Xb < p.1 ∨ a' < |p.2|}) := by
    rw [Set.disjoint_left]
    intro y h1 h2
    obtain ⟨h1a, h1b⟩ := h1
    rcases h2 with h2 | h2
    · linarith
    · linarith
  have hsub : C ⊆ c ⁻¹' boxSet Xa a ∪ c ⁻¹' {p : ℝ × ℝ | Xb < p.1 ∨ a' < |p.2|} := by
    intro y hy
    have hn := hS y (hCS hy)
    by_cases hb : c y ∈ boxSet Xa a
    · exact Or.inl hb
    · right
      show Xb < (c y).1 ∨ a' < |(c y).2|
      by_contra hcon
      push Not at hcon
      exact hn ⟨hcon.1, hcon.2, hb⟩
  obtain ⟨y, hy, hyb⟩ := hmeet
  exact hC.subset_left_of_subset_union hu hv huv hsub ⟨y, hy, hyb⟩

/-! ## The chart on the time slice `t = 1 − τ` -/

/-- Similarity scale of a point of the slice. -/
def sliceQ (τ : ℝ) (x : Space) : ℝ :=
  SimilarityProfile.q ActualPrimary.h (AxisymmetricFields.profilePoint (1 - τ) x)

/-- Chart coordinates `(X, η)` of a point of the slice. -/
def sliceChart (τ : ℝ) (x : Space) : ℝ × ℝ :=
  (SimilarityProfile.X ActualPrimary.h (AxisymmetricFields.profilePoint (1 - τ) x),
    SimilarityProfile.eta ActualPrimary.h (AxisymmetricFields.profilePoint (1 - τ) x))

theorem slice_time_lt {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    (AxisymmetricFields.profilePoint (1 - τ) x).1 < 1 := by
  show 1 - τ < 1
  linarith

theorem slice_q_pos {τ : ℝ} (hτ : 0 < τ) (x : Space) : 0 < sliceQ τ x :=
  SimilarityProfile.q_pos h_pos h_lt_half (p := AxisymmetricFields.profilePoint (1 - τ) x)
    (slice_time_lt hτ x)

theorem continuous_sliceChart {τ : ℝ} (hτ : 0 < τ) : Continuous (sliceChart τ) := by
  have hP : Continuous (AxisymmetricFields.profilePoint (1 - τ)) :=
    (AxisymmetricFields.contDiff_profilePoint_slice (1 - τ) (n := 0)).continuous
  apply continuous_iff_continuousAt.mpr
  intro x
  have hlt := slice_time_lt hτ x
  have hq := (SimilarityProfile.q_smoothAt h_pos h_lt_half hlt).continuousAt
  have hqpos := SimilarityProfile.q_pos h_pos h_lt_half hlt
  have heta := (SimilarityProfile.eta_smoothAt h_pos h_lt_half hlt).continuousAt
  have hX : ContinuousAt (SimilarityProfile.X ActualPrimary.h)
      (AxisymmetricFields.profilePoint (1 - τ) x) :=
    continuous_snd.fst.continuousAt.div hq hqpos.ne'
  exact (hX.comp hP.continuousAt).prodMk (heta.comp hP.continuousAt)

/-- The coordinate identity `q (1 − η²) = τ` for the upstream coordinates. -/
theorem coord_q_mul {a : ℝ} (ha : 0 < a) (ha1 : a < 1) {p : ℝ × ℝ} (hp : 0 < p.1) :
    SimilarityCoordinates.coordinateQ a p *
      (1 - SimilarityCoordinates.coordinateEta a p ^ 2) = p.1 := by
  have hs := SimilarityCoordinates.coordinateQ_spec ha ha1 hp
  rw [SimilarityCoordinates.coordinateEta_sq ha ha1 hp, mul_sub, mul_one, mul_div_assoc',
    mul_div_cancel_left₀ _ hs.1.ne']
  have h2 := hs.2
  simp only [SimilarityCoordinates.forwardScalar] at h2
  linarith

/-- `q (1 − η²) = τ` on the slice. -/
theorem slice_q_mul {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    sliceQ τ x * (1 - (sliceChart τ x).2 ^ 2) = τ := by
  have ha : (0 : ℝ) < 2 * ActualPrimary.h := by linarith [h_pos]
  have ha1 : 2 * ActualPrimary.h < 1 := by linarith [h_lt_half]
  have hp : (0 : ℝ) < (1 - (1 - τ), x 2).1 := by
    show (0 : ℝ) < 1 - (1 - τ)
    linarith
  change SimilarityCoordinates.coordinateQ (2 * ActualPrimary.h) (1 - (1 - τ), x 2) *
      (1 - SimilarityCoordinates.coordinateEta (2 * ActualPrimary.h) (1 - (1 - τ), x 2) ^ 2) = τ
  rw [coord_q_mul ha ha1 hp]
  show 1 - (1 - τ) = τ
  ring

/-- `r² / 2 = q X` on the slice. -/
theorem slice_radialEnergy {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    AxisymmetricFields.radialEnergy x = sliceQ τ x * (sliceChart τ x).1 := by
  have hq := slice_q_pos hτ x
  change _ = sliceQ τ x * (AxisymmetricFields.radialEnergy x / sliceQ τ x)
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hq.ne']

/-- `z = η q^D` on the slice. -/
theorem slice_axial {τ : ℝ} (hτ : 0 < τ) (x : Space) :
    x 2 = (sliceChart τ x).2 * sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h := by
  have hq := slice_q_pos hτ x
  have hpow : 0 < sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h := Real.rpow_pos_of_pos hq _
  have hD : (1 - 2 * ActualPrimary.h) / 2 = CoordinateAlgebra.D ActualPrimary.h := by
    unfold CoordinateAlgebra.D
    ring
  change x 2 = (x 2 / sliceQ τ x ^ ((1 - 2 * ActualPrimary.h) / 2)) *
    sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h
  rw [hD, div_mul_cancel₀ _ hpow.ne']

/-- Points whose chart lies in the box satisfy explicit physical bounds. -/
theorem slice_bounds_of_box {τ Xa a : ℝ} (hτ : 0 < τ) (ha1 : a < 1) {x : Space}
    (hx : sliceChart τ x ∈ boxSet Xa a) :
    AxisymmetricFields.radialEnergy x ≤ τ / (1 - a ^ 2) * Xa ∧
      |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
  have hq := slice_q_pos hτ x
  have hmul := slice_q_mul hτ x
  obtain ⟨hXa, hηa⟩ := hx
  have ha0 : 0 < a := lt_of_le_of_lt (abs_nonneg _) hηa
  have hη2 : (sliceChart τ x).2 ^ 2 < a ^ 2 := by
    have h0 := abs_nonneg (sliceChart τ x).2
    nlinarith [sq_abs (sliceChart τ x).2]
  have h1a : 0 < 1 - a ^ 2 := by nlinarith
  have hqle : sliceQ τ x ≤ τ / (1 - a ^ 2) := by
    rw [le_div_iff₀ h1a]
    nlinarith [mul_pos hq (sub_pos.mpr hη2), hmul]
  have hX0 : 0 ≤ (sliceChart τ x).1 :=
    div_nonneg (AxisymmetricFields.radialEnergy_nonneg x) hq.le
  constructor
  · rw [slice_radialEnergy hτ x]
    exact mul_le_mul hqle hXa.le hX0 (div_nonneg hτ.le h1a.le)
  · have hpow : 0 < sliceQ τ x ^ CoordinateAlgebra.D ActualPrimary.h :=
      Real.rpow_pos_of_pos hq _
    rw [slice_axial hτ x, abs_mul, abs_of_pos hpow]
    exact mul_le_mul hηa.le (Real.rpow_le_rpow hq.le hqle D_pos.le) hpow.le ha0.le

/-! ## The forward map -/

/-- The slice point with chart coordinates `(X, η)` (at angle zero). -/
def fwd (τ : ℝ) (p : ℝ × ℝ) : Space :=
  windowPosition (τ / (1 - p.2 ^ 2)) (Real.sqrt (2 * p.1)) p.2

theorem window_eta {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    SimilarityProfile.eta ActualPrimary.h
      (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) = η := by
  rw [window_profile_eq_chart hQ.le, SimilarityHomogeneity.eta_chartToPhysical h_pos h_lt_half hQ
    (show 0 < (windowChart R η).2.2 from one_sub_sq_pos hη)]
  have h1 := windowChart_Q_eq_one hη R
  change η / SimilarityHomogeneity.chartQ ActualPrimary.h (windowChart R η) ^
    ((1 - 2 * ActualPrimary.h) / 2) = η
  rw [h1, Real.one_rpow, div_one]

theorem sliceChart_fwd {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} (hX : 0 ≤ p.1) (hη : |p.2| < 1) :
    sliceChart τ (fwd τ p) = p := by
  have hden := one_sub_sq_pos hη
  have hQ : 0 < τ / (1 - p.2 ^ 2) := div_pos hτ hden
  have ht : (windowPoint (τ / (1 - p.2 ^ 2)) (Real.sqrt (2 * p.1)) p.2).1 = 1 - τ := by
    show 1 - τ / (1 - p.2 ^ 2) * (1 - p.2 ^ 2) = 1 - τ
    rw [div_mul_cancel₀ τ hden.ne']
  have hP : AxisymmetricFields.profilePoint (1 - τ) (fwd τ p) =
      AxisymmetricFields.profilePoint
        (windowPoint (τ / (1 - p.2 ^ 2)) (Real.sqrt (2 * p.1)) p.2).1
        (windowPoint (τ / (1 - p.2 ^ 2)) (Real.sqrt (2 * p.1)) p.2).2 := by
    exact congrArg (fun t => AxisymmetricFields.profilePoint t (fwd τ p)) ht.symm
  apply Prod.ext
  · show SimilarityProfile.X ActualPrimary.h
      (AxisymmetricFields.profilePoint (1 - τ) (fwd τ p)) = p.1
    rw [hP, window_physicalX hQ hη, Real.sq_sqrt (by linarith)]
    ring
  · show SimilarityProfile.eta ActualPrimary.h
      (AxisymmetricFields.profilePoint (1 - τ) (fwd τ p)) = p.2
    rw [hP, window_eta hQ hη]

theorem fwd_continuousOn (τ : ℝ) {s : Set (ℝ × ℝ)} (hs : ∀ p ∈ s, |p.2| < 1) :
    ContinuousOn (fwd τ) s := by
  have hden : ∀ p ∈ s, (1 - p.2 ^ 2) ≠ 0 := fun p hp => (one_sub_sq_pos (hs p hp)).ne'
  have hQ : ContinuousOn (fun p : ℝ × ℝ => τ / (1 - p.2 ^ 2)) s :=
    continuousOn_const.div (by fun_prop) hden
  have h1 : ContinuousOn
      (fun p : ℝ × ℝ => Real.sqrt (τ / (1 - p.2 ^ 2)) * Real.sqrt (2 * p.1)) s :=
    (Real.continuous_sqrt.comp_continuousOn hQ).mul
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_fst)).continuousOn
  have h2 : ContinuousOn
      (fun p : ℝ × ℝ => (τ / (1 - p.2 ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h * p.2) s :=
    (hQ.rpow_const (fun _ _ => Or.inr D_pos.le)).mul continuous_snd.continuousOn
  exact (h1.smul continuousOn_const).add (h2.smul continuousOn_const)

theorem fwd_radialEnergy {τ : ℝ} (hτ : 0 < τ) {p : ℝ × ℝ} (hX : 0 ≤ p.1) (hη : |p.2| < 1) :
    AxisymmetricFields.radialEnergy (fwd τ p) = τ / (1 - p.2 ^ 2) * p.1 := by
  unfold fwd
  rw [windowPosition_radialEnergy (div_pos hτ (one_sub_sq_pos hη)).le, Real.sq_sqrt (by linarith)]
  ring

theorem fwd_axial (τ : ℝ) (p : ℝ × ℝ) :
    fwd τ p 2 = (τ / (1 - p.2 ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h * p.2 :=
  windowPosition_axial _ _ _

/-! ## The conditional theorem -/

/-- **Conditional component theorem.** If `u ≥ lev` on the forward image of
the rectangle `(X₁, X₂] × [η₁, η₂]` (inside the box) and `u < lev` at every
slice point whose chart lies in the frame, then the component of `{u ≥ lev}`
through a rectangle point contains the rectangle image and lies in the
chart preimage of the box. -/
theorem component_in_box {τ lev Xa Xb a a' X₁ X₂ η₁ η₂ : ℝ} (hτ : 0 < τ)
    (hXab : Xa < Xb) (haa : a < a') (u : Space → ℝ)
    (hX₁ : 0 ≤ X₁) (hX₂ : X₂ < Xa) (hη₁ : -a < η₁) (hη₂ : η₂ < a) (ha1 : a < 1)
    (hrect : ∀ p ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂, lev ≤ u (fwd τ p))
    (hframe : ∀ x : Space, sliceChart τ x ∈ frameSet Xa Xb a a' → u x < lev)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂) :
    let S := {x : Space | lev ≤ u x}
    let K := connectedComponentIn S (fwd τ p₀)
    fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂) ⊆ K ∧ ∀ x ∈ K, sliceChart τ x ∈ boxSet Xa a := by
  intro S K
  have hRη : ∀ p ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂, |p.2| < 1 := by
    intro p hp
    rw [abs_lt]
    constructor <;> linarith [hp.2.1, hp.2.2]
  have hpre : IsPreconnected (fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂)) :=
    (isPreconnected_Ioc.prod isPreconnected_Icc).image _ (fwd_continuousOn τ hRη)
  have himgS : fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂) ⊆ S := by
    rintro _ ⟨p, hp, rfl⟩
    exact hrect p hp
  have hmem : fwd τ p₀ ∈ fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂) := ⟨p₀, hp₀, rfl⟩
  refine ⟨hpre.subset_connectedComponentIn hmem himgS, ?_⟩
  have hS : ∀ y ∈ S, sliceChart τ y ∉ frameSet Xa Xb a a' := by
    intro y hy hF
    exact (not_le.mpr (hframe y hF)) hy
  have hbox0 : sliceChart τ (fwd τ p₀) ∈ boxSet Xa a := by
    rw [sliceChart_fwd hτ (hX₁.trans hp₀.1.1.le) (hRη p₀ hp₀)]
    refine ⟨hp₀.1.2.trans_lt hX₂, ?_⟩
    rw [abs_lt]
    constructor <;> linarith [hp₀.2.1, hp₀.2.2]
  exact frame_separates (continuous_sliceChart hτ) hXab haa hS
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _)
    ⟨fwd τ p₀, mem_connectedComponentIn (himgS hmem), hbox0⟩

/-- Physical bounds for the component of `component_in_box`. -/
theorem component_physical_bounds {τ lev Xa Xb a a' X₁ X₂ η₁ η₂ : ℝ} (hτ : 0 < τ)
    (hXab : Xa < Xb) (haa : a < a') (u : Space → ℝ)
    (hX₁ : 0 ≤ X₁) (hX₂ : X₂ < Xa) (hη₁ : -a < η₁) (hη₂ : η₂ < a) (ha1 : a < 1)
    (hrect : ∀ p ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂, lev ≤ u (fwd τ p))
    (hframe : ∀ x : Space, sliceChart τ x ∈ frameSet Xa Xb a a' → u x < lev)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂) :
    let K := connectedComponentIn {x : Space | lev ≤ u x} (fwd τ p₀)
    fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂) ⊆ K ∧
      ∀ x ∈ K, AxisymmetricFields.radialEnergy x ≤ τ / (1 - a ^ 2) * Xa ∧
        |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h := by
  intro K
  obtain ⟨h1, h2⟩ := component_in_box hτ hXab haa u hX₁ hX₂ hη₁ hη₂ ha1 hrect hframe hp₀
  exact ⟨h1, fun x hx => slice_bounds_of_box hτ ha1 (h2 x hx)⟩

/-! ## The selected field -/

/-- Axial component of the selected velocity on the slice `t = 1 − τ`. -/
def selectedAxial (sched : ℕ → ℕ) (τ : ℝ) (x : Space) : ℝ :=
  LocalAngularGrowth.selectedVelocity sched (1 - τ, x) 2

/-- `component_physical_bounds` for the selected axial velocity. The two
hypotheses `hrect` and `hframe` are the open discharge targets. -/
theorem selected_component_in_box (sched : ℕ → ℕ) {τ lev Xa Xb a a' X₁ X₂ η₁ η₂ : ℝ}
    (hτ : 0 < τ) (hXab : Xa < Xb) (haa : a < a')
    (hX₁ : 0 ≤ X₁) (hX₂ : X₂ < Xa) (hη₁ : -a < η₁) (hη₂ : η₂ < a) (ha1 : a < 1)
    (hrect : ∀ p ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂, lev ≤ selectedAxial sched τ (fwd τ p))
    (hframe : ∀ x : Space, sliceChart τ x ∈ frameSet Xa Xb a a' →
      selectedAxial sched τ x < lev)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ Ioc X₁ X₂ ×ˢ Icc η₁ η₂) :
    let K := connectedComponentIn {x : Space | lev ≤ selectedAxial sched τ x} (fwd τ p₀)
    fwd τ '' (Ioc X₁ X₂ ×ˢ Icc η₁ η₂) ⊆ K ∧
      ∀ x ∈ K, AxisymmetricFields.radialEnergy x ≤ τ / (1 - a ^ 2) * Xa ∧
        |x 2| ≤ a * (τ / (1 - a ^ 2)) ^ CoordinateAlgebra.D ActualPrimary.h :=
  component_physical_bounds hτ hXab haa (selectedAxial sched τ) hX₁ hX₂ hη₁ hη₂ ha1
    hrect hframe hp₀

end GEMLANS.SelectedFrameBridge
