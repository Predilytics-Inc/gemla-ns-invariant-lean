import GEMLANS.SingleFeatureLimitBridge
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# GEMLA-NS Level Average Bridge — obligation G4, route (c)

The single-feature extents of `SingleFeatureLimitBridge` converge for every
level parameter outside a countable set. Averaging over a pre-specified band of
levels turns this into convergence with no exceptional level.

* **Level band** (`jBot`, `jTop`, `lev_band`): `j ∈ [j_A, 7/20 + (9/8) j_A]`,
  i.e. thresholds from `(4/5) U_ref` to `(9/10) U_ref`. The level fraction
  `α_j = (4/5)(14/5 + j)/(14/5 + j_A)` is affine in `j`, so normalized
  averages over `α` and over `j` agree.
* **One box for the whole band** (`region_above`): Layer C at the bottom level
  `j_A` places every component of the band in a fixed chart region `|η| ≤ a`.
* **Finite-`τ` bounds and monotonicity** (`radial_bounds`, `axial_bounds`,
  `radExt_antitoneOn`, `axExt_antitoneOn`): on that event the extents are
  bounded uniformly in the level and antitone in it, hence measurable.
* **Dominated convergence** (`band_integral_tendsto`): pointwise convergence
  outside a countable (Lebesgue-null) set, under a uniform bound.
* **Results** (`level_average_of_close`, `selected_level_average`,
  `raw_level_average`): the band averages of `ℓ_r²/(2τ)` and `ℓ_z/τ^D`
  converge to positive limits `∫ e_R`, `∫ e_Z`; the averaged transport ratio
  `U_ref ⟨ℓ_r²⟩/⟨ℓ_z⟩` converges to `2 c_ref ∫e_R / ∫e_Z`; and the band
  average of the single-feature ratio `K_𝒮` converges to the average of
  `2 c_ref e_R/e_Z`.

The pointwise question at `j_A` itself is left where `SingleFeatureLimitBridge`
leaves it.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff BigOperators
open NavierStokes NavierStokes.ProblemStatement NavierStokes.CorrectionInitialization
open GEMLANS.WindowTransferBridge GEMLANS.SelectedFrameBridge GEMLANS.StageTailBridge
  GEMLANS.StageDecompositionBridge GEMLANS.StageDischargeBridge GEMLANS.CycleWaveVelocityBridge
  GEMLANS.MeanStreamVelocityBridge GEMLANS.RawFeatureBridge GEMLANS.SingleFeatureLimitBridge

namespace GEMLANS.LevelAverageBridge

/-! ## The level band -/

/-- Bottom of the band: the construction's own level parameter, threshold `(4/5) U_ref`. -/
abbrev jBot : ℝ := AxisLevelBridge.jA

/-- Top of the band: threshold `(9/10) U_ref`. -/
def jTop : ℝ := 7 / 20 + 9 / 8 * AxisLevelBridge.jA

/-- Width of the band in the level parameter. -/
abbrev wid : ℝ := jTop - jBot

theorem jBot_pos : 0 < jBot := AxisLevelBridge.j_pos

theorem jBot_lt_jTop : jBot < jTop := by
  have h1 := AxisLevelBridge.j_pos
  show AxisLevelBridge.jA < 7 / 20 + 9 / 8 * AxisLevelBridge.jA
  linarith

theorem jTop_lt_half : jTop < 1 / 2 := by
  have h2 := AxisLevelBridge.j_le
  show 7 / 20 + 9 / 8 * AxisLevelBridge.jA < 1 / 2
  linarith

theorem wid_pos : 0 < wid := sub_pos.mpr jBot_lt_jTop

/-- The top threshold is `(9/10) U_ref`. -/
theorem lev_top (τ : ℝ) :
    lev jTop τ = 9 / 10 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA := by
  rw [AxisLevelBridge.cref_eq]
  show 4 / 5 * ((51 / 100 : ℝ) ^ Aexp * (14 / 5 + jTop)) / τ ^ Aexp =
    9 / 10 * ((51 / 100 : ℝ) ^ Aexp * (14 / 5 + AxisLevelBridge.jA)) / τ ^ Aexp
  unfold jTop
  ring

/-- Every threshold of the band lies between `(4/5) U_ref` and `(9/10) U_ref`. -/
theorem lev_band {j τ : ℝ} (hj0 : jBot ≤ j) (hj1 : j ≤ jTop) (hτ : 0 < τ) :
    4 / 5 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA ≤ lev j τ ∧
      lev j τ ≤ 9 / 10 * AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA := by
  rw [← lev_ref, ← lev_top]
  exact ⟨lev_mono hj0 hτ, lev_mono hj1 hτ⟩

/-! ## One chart region for the whole band -/

/-- Layer C at the bottom level places, for small `τ`, the component of every
level `j ≥ j_A` in the chart region `|η| ≤ a`. -/
theorem region_above (G : ℝ → Space → ℝ) (hG : CloseOnBand G) :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧ ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      ∀ j, jBot ≤ j → ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a := by
  obtain ⟨_, _, a, ha, ha9, hev⟩ :=
    single_feature_box_of_close G hG AxisLevelBridge.j_pos jA_lt_half
  refine ⟨a, ha9, ha.2, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hb
  intro j hj x hx
  have hx₁ : x ∈ Kc G jBot τ := Kc_mono G hj hτ hx
  obtain ⟨hXa, hηa⟩ := hb.2 x hx₁
  exact ⟨sliceChart_fst_nonneg hτ x, (hXa.trans_le Xa_le_aR).le, hηa.le⟩

/-! ## Uniform bounds at fixed `τ` -/

/-- Bound for `radExt/τ` on the region `|η| ≤ a`. -/
def MR (a : ℝ) : ℝ := aR / (1 - a ^ 2)

/-- Bound for `ℓ_z/τ^D` on the region `|η| ≤ a`. -/
def MZ (a : ℝ) : ℝ := 2 * (a / (1 - a ^ 2) ^ Dexp)

theorem MR_nonneg {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) : 0 ≤ MR a :=
  div_nonneg (Rm_pos.le.trans Rm_le_aR) (oneSub_pos ha1 (abs_of_nonneg ha0).le).le

theorem radial_bounds (G : ℝ → Space → ℝ) {a τ j : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hτ : 0 < τ)
    (hreg : ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a) :
    BddAbove (AxisymmetricFields.radialEnergy '' Kc G j τ) ∧
      (∀ y ∈ AxisymmetricFields.radialEnergy '' Kc G j τ, 0 ≤ y) ∧
      0 ≤ radExt G j τ ∧ radExt G j τ ≤ MR a * τ := by
  have hy : ∀ y ∈ AxisymmetricFields.radialEnergy '' Kc G j τ, 0 ≤ y ∧ y ≤ MR a * τ := by
    rintro _ ⟨x, hx, rfl⟩
    have h1 := radFn_nonneg ha1 (hreg x hx)
    have h2 := radFn_le ha1 (hreg x hx)
    rw [radialEnergy_chart hτ x]
    refine ⟨mul_nonneg hτ.le h1, ?_⟩
    calc τ * radFn (sliceChart τ x) ≤ τ * (aR / (1 - a ^ 2)) :=
          mul_le_mul_of_nonneg_left h2 hτ.le
      _ = MR a * τ := by
          unfold MR
          ring
  have hM : 0 ≤ MR a * τ := mul_nonneg (MR_nonneg ha0 ha1) hτ.le
  exact ⟨⟨MR a * τ, fun y hy' => (hy y hy').2⟩, fun y hy' => (hy y hy').1,
    Real.sSup_nonneg (fun y hy' => (hy y hy').1), Real.sSup_le (fun y hy' => (hy y hy').2) hM⟩

theorem axial_bounds (G : ℝ → Space → ℝ) {a τ j : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) (hτ : 0 < τ)
    (hreg : ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a) :
    BddAbove ((fun x : Space => x 2) '' Kc G j τ) ∧
      BddBelow ((fun x : Space => x 2) '' Kc G j τ) ∧
      0 ≤ axExt G j τ ∧ axExt G j τ ≤ MZ a * τ ^ Dexp := by
  have hτD := Real.rpow_pos_of_pos hτ Dexp
  have hd : 0 < 1 - a ^ 2 := oneSub_pos ha1 (abs_of_nonneg ha0).le
  have hB0 : 0 ≤ a / (1 - a ^ 2) ^ Dexp := div_nonneg ha0 (Real.rpow_pos_of_pos hd _).le
  have hy : ∀ y ∈ (fun x : Space => x 2) '' Kc G j τ,
      -(a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp) ≤ y ∧ y ≤ a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp := by
    rintro _ ⟨x, hx, rfl⟩
    have h := gzFn_abs_le ha1 (hreg x hx).2.2
    have hab : |x 2| ≤ a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp := by
      rw [axial_chart hτ x, abs_mul, abs_of_pos hτD, mul_comm (τ ^ Dexp)]
      exact mul_le_mul_of_nonneg_right h hτD.le
    exact abs_le.mp hab
  have hM : 0 ≤ a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp := mul_nonneg hB0 hτD.le
  have hA : BddAbove ((fun x : Space => x 2) '' Kc G j τ) :=
    ⟨a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp, fun y hy' => (hy y hy').2⟩
  have hBl : BddBelow ((fun x : Space => x 2) '' Kc G j τ) :=
    ⟨-(a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp), fun y hy' => (hy y hy').1⟩
  have hs : sSup ((fun x : Space => x 2) '' Kc G j τ) ≤ a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp :=
    Real.sSup_le (fun y hy' => (hy y hy').2) hM
  have hi : -(a / (1 - a ^ 2) ^ Dexp * τ ^ Dexp) ≤ sInf ((fun x : Space => x 2) '' Kc G j τ) :=
    Real.le_sInf (fun y hy' => (hy y hy').1) (by linarith)
  have hsi := Real.sInf_le_sSup _ hBl hA
  refine ⟨hA, hBl, ?_, ?_⟩
  · unfold axExt
    linarith
  · unfold axExt MZ
    linarith

/-! ## Monotonicity in the level at fixed `τ` -/

theorem sup_mono_nonneg_real {s t : Set ℝ} (hst : s ⊆ t) (ht : BddAbove t)
    (h0 : ∀ y ∈ t, 0 ≤ y) : sSup s ≤ sSup t := by
  rcases s.eq_empty_or_nonempty with h | hne
  · rw [h, Real.sSup_empty]
    exact Real.sSup_nonneg h0
  · exact csSup_le_csSup ht hne hst

theorem diam_mono_real {s t : Set ℝ} (hst : s ⊆ t) (hta : BddAbove t) (htb : BddBelow t) :
    sSup s - sInf s ≤ sSup t - sInf t := by
  rcases s.eq_empty_or_nonempty with h | hne
  · rw [h, Real.sSup_empty, Real.sInf_empty, sub_self]
    exact sub_nonneg.mpr (Real.sInf_le_sSup t htb hta)
  · have h1 := csSup_le_csSup hta hne hst
    have h2 := csInf_le_csInf htb hne hst
    linarith

theorem radExt_antitoneOn (G : ℝ → Space → ℝ) {a τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hτ : 0 < τ) (hreg : ∀ j, jBot ≤ j → ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a) :
    AntitoneOn (fun j => radExt G j τ) (Ici jBot) := by
  intro j hj j' _ hjj
  obtain ⟨hbdd, hnn, _, _⟩ := radial_bounds G ha0 ha1 hτ (hreg j hj)
  exact sup_mono_nonneg_real (Set.image_mono (Kc_mono G hjj hτ)) hbdd hnn

theorem axExt_antitoneOn (G : ℝ → Space → ℝ) {a τ : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1)
    (hτ : 0 < τ) (hreg : ∀ j, jBot ≤ j → ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a) :
    AntitoneOn (fun j => axExt G j τ) (Ici jBot) := by
  intro j hj j' _ hjj
  obtain ⟨hA, hB, _, _⟩ := axial_bounds G ha0 ha1 hτ (hreg j hj)
  exact diam_mono_real (Set.image_mono (Kc_mono G hjj hτ)) hA hB

theorem antitoneOn_div {f : ℝ → ℝ} {s : Set ℝ} (hf : AntitoneOn f s) {c : ℝ} (hc : 0 ≤ c) :
    AntitoneOn (fun j => f j / c) s :=
  fun _ hj _ hj' hjj => div_le_div_r (hf hj hj' hjj) hc

theorem aem_antitoneOn {f : ℝ → ℝ} {lo hi : ℝ} (hf : AntitoneOn f (Ici lo)) :
    AEMeasurable f (volume.restrict (Ioc lo hi)) :=
  aemeasurable_restrict_of_antitoneOn measurableSet_Ioc (hf.mono fun _ hx => le_of_lt hx.1)

/-! ## Integration over the band -/

/-- Dominated convergence on `[lo, hi]` along `τ → 0⁺`, with pointwise
convergence outside a countable set. -/
theorem band_integral_tendsto {F : ℝ → ℝ → ℝ} {e : ℝ → ℝ} {C lo hi : ℝ} (hlh : lo ≤ hi)
    (hmeas : ∀ᶠ τ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (F τ) (volume.restrict (Ioc lo hi)))
    (hbd : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ j ∈ Ioc lo hi, |F τ j| ≤ C)
    {E : Set ℝ} (hE : E.Countable)
    (hlim : ∀ j ∈ Ioc lo hi, j ∉ E → Tendsto (fun τ => F τ j) (𝓝[>] 0) (𝓝 (e j))) :
    Tendsto (fun τ => ∫ j in lo..hi, F τ j) (𝓝[>] 0) (𝓝 (∫ j in lo..hi, e j)) := by
  have hI : Set.uIoc lo hi = Ioc lo hi := Set.uIoc_of_le hlh
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => C)
    ?_ ?_ ?_ ?_
  · rw [hI]
    exact hmeas
  · filter_upwards [hbd] with τ hτ
    refine MeasureTheory.ae_of_all _ (fun j hj => ?_)
    rw [hI] at hj
    rw [Real.norm_eq_abs]
    exact hτ j hj
  · exact intervalIntegrable_const
  · filter_upwards [hE.ae_notMem volume] with j hjE hj
    rw [hI] at hj
    exact hlim j hj hjE

/-- The integral of an antitone function that is positive at the right end is positive. -/
theorem band_integral_pos {e : ℝ → ℝ} (he : Antitone e) {lo hi : ℝ} (hlt : lo < hi)
    (hpos : 0 < e hi) : 0 < ∫ j in lo..hi, e j := by
  have h : ∫ _ in lo..hi, e hi ≤ ∫ j in lo..hi, e j :=
    intervalIntegral.integral_mono_on hlt.le intervalIntegrable_const he.intervalIntegrable
      (fun x hx => he hx.2)
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h
  have h2 : 0 < (hi - lo) * e hi := mul_pos (by linarith) hpos
  linarith

/-! ## Pointwise limits with one fixed box -/

/-- At a continuity point of `eR a` and `eZ a`, the rescaled extents and the
single-feature ratio converge to `eR a j`, `eZ a j` and `2 c_ref eR a j / eZ a j`. -/
theorem tendsto_extents (G : ℝ → Space → ℝ) (hG : CloseOnBand G) {a : ℝ} (ha9 : 9 / 10 ≤ a)
    (ha1 : a < 1) {j : ℝ} (hj : j < 1 / 2)
    (hreg : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a)
    (hcR : ContinuousAt (eR a) j) (hcZ : ContinuousAt (eZ a) j) :
    Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 (eR a j)) ∧
      Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 (eZ a j)) ∧
      Tendsto (fun τ => KS G j τ) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * eR a j / eZ a j)) := by
  have hδ₀ : 0 < 1 / 2 - j := by linarith
  have hbd : ∀ δ, 0 < δ → δ < 1 / 2 - j → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (eR a (j + δ) ≤ radExt G j τ / τ ∧ radExt G j τ / τ ≤ eR a (j - δ)) ∧
      (eZ a (j + δ) ≤ axExt G j τ / τ ^ Dexp ∧ axExt G j τ / τ ^ Dexp ≤ eZ a (j - δ)) :=
    fun δ hδ hδj => extent_bounds G hG ha9 ha1 hδ (by linarith) hreg
  have hTR : Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 (eR a j)) :=
    tendsto_of_sandwich hδ₀ hcR (fun δ hδ hδj => (hbd δ hδ hδj).mono (fun _ h => h.1))
  have hTZ : Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 (eZ a j)) :=
    tendsto_of_sandwich hδ₀ hcZ (fun δ hδ hδj => (hbd δ hδ hδj).mono (fun _ h => h.2))
  have hZ0 := eZ_pos ha9 ha1 hj
  refine ⟨hTR, hTZ, ?_⟩
  have hlim : Tendsto
      (fun τ => 2 * AxisLevelBridge.cref * (radExt G j τ / τ) / (axExt G j τ / τ ^ Dexp))
      (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * eR a j / eZ a j)) :=
    (hTR.const_mul _).div hTZ hZ0.ne'
  have hδh : 0 < (1 / 2 - j) / 2 := by linarith
  have hz := eZ_pos ha9 ha1 (show j + (1 / 2 - j) / 2 < 1 / 2 by linarith)
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < axExt G j τ := by
    filter_upwards [self_mem_nhdsWithin, hbd _ hδh (by linarith)] with τ hτ h
    have hτD := Real.rpow_pos_of_pos (show (0 : ℝ) < τ from hτ) Dexp
    have h1 : 0 < axExt G j τ / τ ^ Dexp := lt_of_lt_of_le hz h.2.1
    rw [lt_div_iff₀ hτD, zero_mul] at h1
    exact h1
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hpos] with τ hτ hZ
  exact (KS_eq G hτ hZ).symm

/-! ## Band averages -/

/-- Band average of `radExt/τ = ℓ_r²/(2τ)`. -/
def avgR (G : ℝ → Space → ℝ) (τ : ℝ) : ℝ := wid⁻¹ * ∫ j in jBot..jTop, radExt G j τ / τ

/-- Band average of `ℓ_z/τ^D`. -/
def avgZ (G : ℝ → Space → ℝ) (τ : ℝ) : ℝ := wid⁻¹ * ∫ j in jBot..jTop, axExt G j τ / τ ^ Dexp

/-- Averaged transport ratio `U_ref ⟨ℓ_r²⟩ / ⟨ℓ_z⟩` over the band, with
`U_ref = c_ref τ^(−A)` and `ℓ_r² = 2 radExt`. The normalizations `1/|I|` of the
two averages cancel. -/
def KSavg (G : ℝ → Space → ℝ) (τ : ℝ) : ℝ :=
  AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA * (∫ j in jBot..jTop, 2 * radExt G j τ) /
    (∫ j in jBot..jTop, axExt G j τ)

/-- Band average of the single-feature ratio `K_𝒮`. -/
def KSmean (G : ℝ → Space → ℝ) (τ : ℝ) : ℝ := wid⁻¹ * ∫ j in jBot..jTop, KS G j τ

theorem KSavg_eq (G : ℝ → Space → ℝ) {τ : ℝ} (hτ : 0 < τ)
    (hZ : 0 < ∫ j in jBot..jTop, axExt G j τ) :
    KSavg G τ = 2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, radExt G j τ / τ) /
      (∫ j in jBot..jTop, axExt G j τ / τ ^ Dexp) := by
  have hA := Real.rpow_pos_of_pos hτ AxisLevelBridge.expA
  have hD := Real.rpow_pos_of_pos hτ Dexp
  have hsum : AxisLevelBridge.expA + Dexp = 1 := by
    show (1 / 2 + ActualPrimary.h) + (1 / 2 - ActualPrimary.h) = 1
    ring
  have hAD : τ ^ AxisLevelBridge.expA * τ ^ Dexp = τ := by
    rw [← Real.rpow_add hτ, hsum, Real.rpow_one]
  unfold KSavg
  simp only [intervalIntegral.integral_div, intervalIntegral.integral_const_mul]
  exact ratio_identity hA hD hZ hAD

/-! ## Convergence of the band averages -/

/-- **Level-averaged single feature.** For any slice field close to the leading
coefficient on the band, with one chart half-width `a ∈ [9/10, 1)` from Layer C
at the bottom level: the band averages of `ℓ_r²/(2τ)` and `ℓ_z/τ^D` converge to
the band averages of the limit extents `eR a`, `eZ a`, both positive; the
averaged transport ratio `U_ref ⟨ℓ_r²⟩/⟨ℓ_z⟩` converges to
`2 c_ref ∫e_R / ∫e_Z`; and the band average of `K_𝒮` converges to the band
average of `2 c_ref e_R/e_Z`. No level of the band is excluded. -/
theorem level_average_of_close (G : ℝ → Space → ℝ) (hG : CloseOnBand G) :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < (∫ j in jBot..jTop, eR a j) ∧ 0 < (∫ j in jBot..jTop, eZ a j) ∧
      Tendsto (avgR G) (𝓝[>] 0) (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eR a j)) ∧
      Tendsto (avgZ G) (𝓝[>] 0) (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eZ a j)) ∧
      Tendsto (KSavg G) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j))) ∧
      Tendsto (KSmean G) (𝓝[>] 0)
        (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, 2 * AxisLevelBridge.cref * eR a j / eZ a j)) := by
  obtain ⟨a, ha9, ha1, hreg⟩ := region_above G hG
  have ha0 : 0 ≤ a := by linarith
  have hlt := jBot_lt_jTop
  have hle := hlt.le
  have htop := jTop_lt_half
  have hc2 : 0 ≤ 2 * AxisLevelBridge.cref := by linarith [AxisLevelBridge.cref_pos]
  have hMR := MR_nonneg ha0 ha1
  -- the exceptional set: discontinuities of the limit extents
  obtain ⟨E, hE, hEc⟩ : ∃ E : Set ℝ, E.Countable ∧
      ∀ j, j ∉ E → ContinuousAt (eR a) j ∧ ContinuousAt (eZ a) j := by
    refine ⟨{j | ¬ ContinuousAt (eR a) j} ∪ {j | ¬ ContinuousAt (eZ a) j},
      (anti_countable (eR_anti ha1)).union (anti_countable (eZ_anti ha1)), ?_⟩
    intro j hj
    constructor
    · by_contra h
      exact hj (Or.inl h)
    · by_contra h
      exact hj (Or.inr h)
  -- pointwise limits on the band
  have hpt : ∀ j ∈ Ioc jBot jTop, j ∉ E →
      Tendsto (fun τ => radExt G j τ / τ) (𝓝[>] 0) (𝓝 (eR a j)) ∧
      Tendsto (fun τ => axExt G j τ / τ ^ Dexp) (𝓝[>] 0) (𝓝 (eZ a j)) ∧
      Tendsto (fun τ => KS G j τ) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * eR a j / eZ a j)) := by
    intro j hj hjE
    have hj1 : j < 1 / 2 := lt_of_le_of_lt hj.2 htop
    have hregj : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a :=
      hreg.mono (fun τ h => h j (le_of_lt hj.1))
    exact tendsto_extents G hG ha9 ha1 hj1 hregj (hEc j hjE).1 (hEc j hjE).2
  have hτev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ ∧
      ∀ j, jBot ≤ j → ∀ x ∈ Kc G j τ, sliceChart τ x ∈ chartRegion a := by
    filter_upwards [self_mem_nhdsWithin, hreg] with τ hτ h
    exact ⟨hτ, h⟩
  -- radial average
  have hIR : Tendsto (fun τ => ∫ j in jBot..jTop, radExt G j τ / τ) (𝓝[>] 0)
      (𝓝 (∫ j in jBot..jTop, eR a j)) := by
    refine band_integral_tendsto (C := MR a) hle ?_ ?_ hE (fun j hj hjE => (hpt j hj hjE).1)
    · filter_upwards [hτev] with τ hτ
      exact AEMeasurable.aestronglyMeasurable
        (aem_antitoneOn (antitoneOn_div (radExt_antitoneOn G ha0 ha1 hτ.1 hτ.2) hτ.1.le))
    · filter_upwards [hτev] with τ hτ j hj
      obtain ⟨_, _, h0, h1⟩ := radial_bounds G ha0 ha1 hτ.1 (hτ.2 j (le_of_lt hj.1))
      rw [abs_of_nonneg (div_nonneg h0 hτ.1.le), div_le_iff₀ hτ.1]
      exact h1
  -- axial average
  have hIZ : Tendsto (fun τ => ∫ j in jBot..jTop, axExt G j τ / τ ^ Dexp) (𝓝[>] 0)
      (𝓝 (∫ j in jBot..jTop, eZ a j)) := by
    refine band_integral_tendsto (C := MZ a) hle ?_ ?_ hE (fun j hj hjE => (hpt j hj hjE).2.1)
    · filter_upwards [hτev] with τ hτ
      exact AEMeasurable.aestronglyMeasurable
        (aem_antitoneOn (antitoneOn_div (axExt_antitoneOn G ha0 ha1 hτ.1 hτ.2)
          (Real.rpow_pos_of_pos hτ.1 Dexp).le))
    · filter_upwards [hτev] with τ hτ j hj
      have hτD := Real.rpow_pos_of_pos hτ.1 Dexp
      obtain ⟨_, _, h0, h1⟩ := axial_bounds G ha0 ha1 hτ.1 (hτ.2 j (le_of_lt hj.1))
      rw [abs_of_nonneg (div_nonneg h0 hτD.le), div_le_iff₀ hτD]
      exact h1
  -- positivity of the limits
  have hRpos : 0 < ∫ j in jBot..jTop, eR a j :=
    band_integral_pos (eR_anti ha1) hlt (eR_pos ha9 ha1 htop)
  have hZpos : 0 < ∫ j in jBot..jTop, eZ a j :=
    band_integral_pos (eZ_anti ha1) hlt (eZ_pos ha9 ha1 htop)
  -- ratio of averages
  have hK : Tendsto (KSavg G) (𝓝[>] 0)
      (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
        (∫ j in jBot..jTop, eZ a j))) := by
    have hlimK : Tendsto (fun τ => 2 * AxisLevelBridge.cref *
        (∫ j in jBot..jTop, radExt G j τ / τ) / (∫ j in jBot..jTop, axExt G j τ / τ ^ Dexp))
        (𝓝[>] 0) (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j))) :=
      (hIR.const_mul _).div hIZ hZpos.ne'
    have hZev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < ∫ j in jBot..jTop, axExt G j τ / τ ^ Dexp :=
      hIZ.eventually (lt_mem_nhds hZpos)
    refine hlimK.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hZev] with τ hτ hZ
    have hτ' : (0 : ℝ) < τ := hτ
    have hτD := Real.rpow_pos_of_pos hτ' Dexp
    rw [intervalIntegral.integral_div, lt_div_iff₀ hτD, zero_mul] at hZ
    exact (KSavg_eq G hτ' hZ).symm
  -- average of the individual ratios
  have hδ : 0 < (1 / 2 - jTop) / 2 := by linarith
  have hm : 0 < eZ a (jTop + (1 / 2 - jTop) / 2) := eZ_pos ha9 ha1 (by linarith)
  have hregT : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ x ∈ Kc G jTop τ, sliceChart τ x ∈ chartRegion a :=
    hreg.mono (fun τ h => h jTop hle)
  have hlow : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      eZ a (jTop + (1 / 2 - jTop) / 2) ≤ axExt G jTop τ / τ ^ Dexp :=
    (extent_bounds G hG ha9 ha1 hδ (by linarith) hregT).mono (fun _ h => h.2.1)
  have hIK : Tendsto (fun τ => ∫ j in jBot..jTop, KS G j τ) (𝓝[>] 0)
      (𝓝 (∫ j in jBot..jTop, 2 * AxisLevelBridge.cref * eR a j / eZ a j)) := by
    refine band_integral_tendsto
      (C := 2 * AxisLevelBridge.cref * MR a / eZ a (jTop + (1 / 2 - jTop) / 2)) hle ?_ ?_ hE
      (fun j hj hjE => (hpt j hj hjE).2.2)
    · filter_upwards [hτev] with τ hτ
      have hR : AEMeasurable (fun j => radExt G j τ) (volume.restrict (Ioc jBot jTop)) :=
        aem_antitoneOn (radExt_antitoneOn G ha0 ha1 hτ.1 hτ.2)
      have hZ : AEMeasurable (fun j => axExt G j τ) (volume.restrict (Ioc jBot jTop)) :=
        aem_antitoneOn (axExt_antitoneOn G ha0 ha1 hτ.1 hτ.2)
      have hfun : (fun j => KS G j τ) =
          (fun j => AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA * (2 * radExt G j τ)) /
            (fun j => axExt G j τ) := by
        funext j
        rfl
      rw [hfun]
      exact AEMeasurable.aestronglyMeasurable (((hR.const_mul 2).const_mul
        (AxisLevelBridge.cref / τ ^ AxisLevelBridge.expA)).div hZ)
    · filter_upwards [hτev, hlow] with τ hτ hm' j hj
      have hτD := Real.rpow_pos_of_pos hτ.1 Dexp
      have hjB : jBot ≤ j := le_of_lt hj.1
      have hanti : axExt G jTop τ ≤ axExt G j τ :=
        axExt_antitoneOn G ha0 ha1 hτ.1 hτ.2 (show j ∈ Ici jBot from hjB)
          (show jTop ∈ Ici jBot from hle) hj.2
      have hZj : eZ a (jTop + (1 / 2 - jTop) / 2) ≤ axExt G j τ / τ ^ Dexp :=
        hm'.trans (div_le_div_r hanti hτD.le)
      have hden : 0 < axExt G j τ / τ ^ Dexp := lt_of_lt_of_le hm hZj
      have hZj0 : 0 < axExt G j τ := by
        have h1 := hden
        rw [lt_div_iff₀ hτD, zero_mul] at h1
        exact h1
      obtain ⟨_, _, h0, h1⟩ := radial_bounds G ha0 ha1 hτ.1 (hτ.2 j hjB)
      have hR0 : 0 ≤ radExt G j τ / τ := div_nonneg h0 hτ.1.le
      have hR1 : radExt G j τ / τ ≤ MR a := by
        rw [div_le_iff₀ hτ.1]
        exact h1
      rw [KS_eq G hτ.1 hZj0, abs_of_nonneg (div_nonneg (mul_nonneg hc2 hR0) hden.le)]
      calc 2 * AxisLevelBridge.cref * (radExt G j τ / τ) / (axExt G j τ / τ ^ Dexp)
          ≤ 2 * AxisLevelBridge.cref * MR a / (axExt G j τ / τ ^ Dexp) :=
            div_le_div_r (mul_le_mul_of_nonneg_left hR1 hc2) hden.le
        _ ≤ 2 * AxisLevelBridge.cref * MR a / eZ a (jTop + (1 / 2 - jTop) / 2) :=
            div_le_div_of_nonneg_left (mul_nonneg hc2 hMR) hm hZj
  exact ⟨a, ha9, ha1, hRpos, hZpos, hIR.const_mul wid⁻¹, hIZ.const_mul wid⁻¹, hK,
    hIK.const_mul wid⁻¹⟩

/-! ## The selected and raw fields -/

/-- **The selected field.** -/
theorem selected_level_average :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < (∫ j in jBot..jTop, eR a j) ∧ 0 < (∫ j in jBot..jTop, eZ a j) ∧
      Tendsto (avgR (selectedAxial sched)) (𝓝[>] 0)
        (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eR a j)) ∧
      Tendsto (avgZ (selectedAxial sched)) (𝓝[>] 0)
        (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eZ a j)) ∧
      Tendsto (KSavg (selectedAxial sched)) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j))) ∧
      Tendsto (KSmean (selectedAxial sched)) (𝓝[>] 0)
        (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, 2 * AxisLevelBridge.cref * eR a j / eZ a j)) :=
  level_average_of_close (selectedAxial sched) selected_close_band

/-- **The raw field.** -/
theorem raw_level_average :
    ∃ a : ℝ, 9 / 10 ≤ a ∧ a < 1 ∧
      0 < (∫ j in jBot..jTop, eR a j) ∧ 0 < (∫ j in jBot..jTop, eZ a j) ∧
      Tendsto (avgR rawAxial) (𝓝[>] 0) (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eR a j)) ∧
      Tendsto (avgZ rawAxial) (𝓝[>] 0) (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, eZ a j)) ∧
      Tendsto (KSavg rawAxial) (𝓝[>] 0)
        (𝓝 (2 * AxisLevelBridge.cref * (∫ j in jBot..jTop, eR a j) /
          (∫ j in jBot..jTop, eZ a j))) ∧
      Tendsto (KSmean rawAxial) (𝓝[>] 0)
        (𝓝 (wid⁻¹ * ∫ j in jBot..jTop, 2 * AxisLevelBridge.cref * eR a j / eZ a j)) :=
  level_average_of_close rawAxial raw_close_band

end GEMLANS.LevelAverageBridge
