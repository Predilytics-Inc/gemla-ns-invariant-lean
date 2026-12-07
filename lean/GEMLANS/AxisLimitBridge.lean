import GEMLANS.AxisSandwichBridge

/-!
# GEMLA-NS Axis Limit Bridge — Task 1S-g2c

Exact asymptotic axial length of the selected field on the window.

1. `Fax_hasDerivAt`, `deriv_factor`: `F'(η) = (1-η²)^(A-1) · [4(1-η²) - 2Aη(4η+j)]`.
2. `Fax_strictMonoOn`, `Fax_strictAntiOn`: `F` is strictly increasing on
   `[0, 7/10]` and strictly decreasing on `[71/100, 1]` (using `A ≤ 501/1000`,
   `j ≤ 1/1000`, and `A ≥ 1/2`).
3. `Z_continuity`: the leading length `Z(s)` is continuous at `s₀ = (4/5)·c_ref`,
   in the two one-sided forms needed below. The set `{F ≥ s₀}` is compact, its
   extreme points `m ≤ 3/5 < 4/5 ≤ p` lie on the two monotone branches, and
   `gz` is continuous and increasing there.
4. `windowed_selected_axis_length_limit`: `Z(s₀) > 0` and
   `ℓ_sel(τ) / τ^D → Z(s₀)` as `τ → 0⁺`, where `ℓ_sel(τ)` is the physical axial
   length of the windowed selected superlevel set at level `s₀` at time `1 - τ`.
-/

noncomputable section

open Filter Set
open scoped Topology Pointwise
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.AxisLimitBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open FixedTimeBridge
open AxisLevelBridge
open AxisSandwichBridge

/-! ## Calculus of the on-axis profile -/

theorem expA_le_small : expA ≤ 501 / 1000 := by
  show 1 / 2 + ActualPrimary.h ≤ 501 / 1000
  linarith [ActualPrimary.nominal.axis.small.h_le]

theorem Fax_continuous : Continuous Fax := by
  have h1 : Continuous (fun y : ℝ => (1 - y ^ 2) ^ expA) :=
    (continuous_const.sub (continuous_pow 2)).rpow_const (fun _ => Or.inr expA_pos.le)
  exact h1.mul ((continuous_const.mul continuous_id).add continuous_const)

theorem Fax_hasDerivAt {x : ℝ} (hx : 0 < 1 - x ^ 2) :
    HasDerivAt Fax (-(2 * x) * expA * (1 - x ^ 2) ^ (expA - 1) * (4 * x + jA) +
      (1 - x ^ 2) ^ expA * (4 * 1)) x := by
  have h0 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * x)) x := h0.const_sub 1
  have h2 : HasDerivAt (fun y : ℝ => (1 - y ^ 2) ^ expA)
      (-(2 * x) * expA * (1 - x ^ 2) ^ (expA - 1)) x := h1.rpow_const (Or.inl hx.ne')
  have h3 : HasDerivAt (fun y : ℝ => 4 * y + jA) (4 * 1) x :=
    ((hasDerivAt_id' x).const_mul 4).add_const jA
  exact h2.mul h3

theorem deriv_factor {x : ℝ} (hb : 0 < 1 - x ^ 2) :
    deriv Fax x = (1 - x ^ 2) ^ expA / (1 - x ^ 2) *
      (4 * (1 - x ^ 2) - 2 * x * expA * (4 * x + jA)) := by
  rw [(Fax_hasDerivAt hb).deriv, Real.rpow_sub_one hb.ne']
  have hPb : (1 - x ^ 2) ^ expA / (1 - x ^ 2) * (1 - x ^ 2) = (1 - x ^ 2) ^ expA :=
    div_mul_cancel₀ _ hb.ne'
  linear_combination (-4) * hPb

/-- `F` is strictly increasing on `[0, 7/10]`. -/
theorem Fax_strictMonoOn : StrictMonoOn Fax (Icc 0 (7 / 10)) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 (7 / 10)) Fax_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨h0, h1⟩ := hx
  have hb : 0 < 1 - x ^ 2 := by nlinarith
  rw [deriv_factor hb]
  apply mul_pos (div_pos (Real.rpow_pos_of_pos hb _) hb)
  have hj := j_le
  have hj0 := j_pos
  have hA := expA_le_small
  have hy : 0 ≤ x * (4 * x + jA) := mul_nonneg h0.le (by linarith)
  have hy1 : x * (4 * x + jA) ≤ 7 / 10 * (2801 / 1000) :=
    mul_le_mul h1.le (by linarith) (by linarith) (by norm_num)
  have h3 : expA * (x * (4 * x + jA)) ≤ 501 / 1000 * (7 / 10 * (2801 / 1000)) :=
    mul_le_mul hA hy1 hy (by norm_num)
  have hx2 : x ^ 2 < 49 / 100 := by nlinarith
  nlinarith

/-- `F` is strictly decreasing on `[71/100, 1]`. -/
theorem Fax_strictAntiOn : StrictAntiOn Fax (Icc (71 / 100) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc (71 / 100) 1) Fax_continuous.continuousOn
  intro x hx
  rw [interior_Icc] at hx
  obtain ⟨h0, h1⟩ := hx
  have hb : 0 < 1 - x ^ 2 := by nlinarith
  rw [deriv_factor hb]
  apply mul_neg_of_pos_of_neg (div_pos (Real.rpow_pos_of_pos hb _) hb)
  have hj0 := j_pos
  have hA := expA_ge
  have hy : 4 * x ^ 2 ≤ x * (4 * x + jA) := by
    nlinarith [mul_pos (by linarith : (0 : ℝ) < x) hj0]
  have hy0 : 0 ≤ x * (4 * x + jA) := by nlinarith
  have h3 := mul_le_mul_of_nonneg_right (by linarith : (1 : ℝ) ≤ 2 * expA) hy0
  have hx2 : 5041 / 10000 < x ^ 2 := by nlinarith
  nlinarith

/-! ## Facts about the level set and the height map -/

theorem eight_mem : (4 / 5 : ℝ) ∈ Lset (4 / 5 * cref) := by
  refine ⟨by norm_num, ?_⟩
  have e1 : (1 : ℝ) - (4 / 5) ^ 2 = 9 / 25 := by norm_num
  have e2 : (4 : ℝ) * (4 / 5) = 16 / 5 := by norm_num
  have hF : Fax (4 / 5) = (9 / 25 : ℝ) ^ expA * (16 / 5 + jA) := by
    unfold Fax
    rw [e1, e2]
  have hsplit : (9 / 25 : ℝ) ^ expA = (12 / 17 : ℝ) ^ expA * (51 / 100 : ℝ) ^ expA := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12 / 17) (by norm_num : (0 : ℝ) ≤ 51 / 100)]
    norm_num
  have hr : (12 / 17 : ℝ) ≤ (12 / 17 : ℝ) ^ expA := by
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0 : ℝ) < 12 / 17)
      (by norm_num) expA_le
    rwa [Real.rpow_one] at h
  have hx0 : 0 < (51 / 100 : ℝ) ^ expA := Real.rpow_pos_of_pos (by norm_num) _
  have hj := j_le
  have hj0 := j_pos
  rw [hF, hsplit, cref_eq]
  have h3 := mul_le_mul_of_nonneg_right hr
    (mul_nonneg hx0.le (by linarith : (0 : ℝ) ≤ 16 / 5 + jA))
  nlinarith [mul_pos hx0 (by linarith : (0 : ℝ) < 8 / 425 - 8 / 85 * jA)]

theorem Lset_compact (s : ℝ) : IsCompact (Lset s) := by
  have h : Lset s = Icc (-1 : ℝ) 1 ∩ {η | s ≤ Fax η} := rfl
  rw [h]
  exact isCompact_Icc.inter_right (isClosed_le continuous_const Fax_continuous)

theorem gz_le {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) : gz x ≤ gz y := by
  have hbx : 0 < 1 - x ^ 2 := by nlinarith
  have hby : 0 < 1 - y ^ 2 := by nlinarith
  have hpx := Real.rpow_pos_of_pos hbx expD
  have hpy := Real.rpow_pos_of_pos hby expD
  have hp : (1 - y ^ 2) ^ expD ≤ (1 - x ^ 2) ^ expD :=
    Real.rpow_le_rpow hby.le (by nlinarith) expD_pos.le
  unfold gz
  rw [div_le_div_iff₀ hpx hpy]
  exact mul_le_mul hxy hp hpy.le (by linarith)

theorem gz_continuousAt {x : ℝ} (hb : 0 < 1 - x ^ 2) : ContinuousAt gz x := by
  have h1 : ContinuousAt (fun y : ℝ => (1 - y ^ 2) ^ expD) x :=
    (continuousAt_const.sub (continuous_pow 2).continuousAt).rpow_const (Or.inr expD_pos.le)
  exact continuousAt_id.div h1 (Real.rpow_pos_of_pos hb _).ne'

theorem levLength_pos : 0 < levLength (4 / 5 * cref) := by
  have hc := cref_pos
  have h7 : (7 / 10 : ℝ) ∈ Lset (4 / 5 * cref) := ref_in (by linarith)
  have h3 : (3 / 5 : ℝ) ∈ Lset (4 / 5 * cref) := second_mem
  have hmem : |gz (7 / 10) - gz (3 / 5)| ∈ diffs (gz '' Lset (4 / 5 * cref)) :=
    ⟨gz (7 / 10), ⟨7 / 10, h7, rfl⟩, gz (3 / 5), ⟨3 / 5, h3, rfl⟩, rfl⟩
  have hpos : 0 < |gz (7 / 10) - gz (3 / 5)| := abs_pos.mpr (sub_ne_zero.mpr gz_lt.ne')
  exact lt_of_lt_of_le hpos
    (le_csSup (diffs_bdd_of_subset (Lset_subset (by linarith))) hmem)

/-! ## Continuity of the leading length at `s₀ = (4/5)·c_ref` -/

theorem Z_continuity {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 / 10 * cref ∧
      levLength (4 / 5 * cref - δ) ≤ levLength (4 / 5 * cref) + ε ∧
      levLength (4 / 5 * cref) - ε ≤ levLength (4 / 5 * cref + δ) := by
  have hc := cref_pos
  have hcg := cref_ge
  have hj := j_le
  have hj0 := j_pos
  have hs7 : 7 / 10 * cref ≤ 4 / 5 * cref := by linarith
  have h35 : (3 / 5 : ℝ) ∈ Lset (4 / 5 * cref) := second_mem
  have hne : (Lset (4 / 5 * cref)).Nonempty := ⟨_, eight_mem⟩
  obtain ⟨p, hpG⟩ := (Lset_compact (4 / 5 * cref)).exists_isGreatest hne
  obtain ⟨m, hmL⟩ := (Lset_compact (4 / 5 * cref)).exists_isLeast hne
  have hp := hpG.1
  have hm := hmL.1
  have hp8 : 4 / 5 ≤ p := hpG.2 eight_mem
  have hm6 : m ≤ 3 / 5 := hmL.2 h35
  obtain ⟨hp0, hp1⟩ := Lset_subset hs7 hp
  obtain ⟨hm0, hm1⟩ := Lset_subset hs7 hm
  have hpF : 4 / 5 * cref ≤ Fax p := hp.2
  have hmF : 4 / 5 * cref ≤ Fax m := hm.2
  -- the leading length at `s₀` is `gz p - gz m`
  have hZ0 : levLength (4 / 5 * cref) = gz p - gz m := by
    have hmp : m ≤ p := hmL.2 hp
    have hgmp : gz m ≤ gz p := gz_le hm0.le hmp (by linarith)
    unfold levLength
    apply le_antisymm
    · apply csSup_le (diffs_nonempty (hne.image _))
      rintro x ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
      have hu1 : m ≤ u := hmL.2 hu
      have hu2 : u ≤ p := hpG.2 hu
      have hw1 : m ≤ w := hmL.2 hw
      have hw2 : w ≤ p := hpG.2 hw
      have a1 := gz_le hm0.le hu1 (by linarith)
      have a2 := gz_le (by linarith) hu2 (by linarith)
      have a3 := gz_le hm0.le hw1 (by linarith)
      have a4 := gz_le (by linarith) hw2 (by linarith)
      exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    · have hb := diffs_bdd_of_subset (Lset_subset hs7)
      have hmem : |gz p - gz m| ∈ diffs (gz '' Lset (4 / 5 * cref)) :=
        ⟨gz p, ⟨p, hp, rfl⟩, gz m, ⟨m, hm, rfl⟩, rfl⟩
      have h := le_csSup hb hmem
      rwa [abs_of_nonneg (sub_nonneg.mpr hgmp)] at h
  -- continuity of `gz` at the extreme points
  have hbp : 0 < 1 - p ^ 2 := by nlinarith
  have hbm : 0 < 1 - m ^ 2 := by nlinarith
  obtain ⟨ρp, hρp, hcp⟩ :=
    Metric.continuousAt_iff.mp (gz_continuousAt hbp) (ε / 2) (by linarith)
  obtain ⟨ρm, hρm, hcm⟩ :=
    Metric.continuousAt_iff.mp (gz_continuousAt hbm) (ε / 2) (by linarith)
  obtain ⟨e, he0, he1, he2, he3, he4⟩ : ∃ e : ℝ, 0 < e ∧ e ≤ ρp / 2 ∧ e ≤ ρm / 2 ∧
      e ≤ 1 / 40 ∧ e ≤ m / 2 :=
    ⟨min (min (ρp / 2) (ρm / 2)) (min (1 / 40) (m / 2)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by norm_num) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _),
      (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have gp_up : gz (p + e) < gz p + ε / 2 := by
    have h := hcp (show dist (p + e) p < ρp by
      rw [Real.dist_eq, show p + e - p = e by ring, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have gp_dn : gz p - ε / 2 < gz (p - e) := by
    have h := hcp (show dist (p - e) p < ρp by
      rw [Real.dist_eq, show p - e - p = -e by ring, abs_neg, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  have gm_up : gz (m + e) < gz m + ε / 2 := by
    have h := hcm (show dist (m + e) m < ρm by
      rw [Real.dist_eq, show m + e - m = e by ring, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).2]
  have gm_dn : gz m - ε / 2 < gz (m - e) := by
    have h := hcm (show dist (m - e) m < ρm by
      rw [Real.dist_eq, show m - e - m = -e by ring, abs_neg, abs_of_pos he0]; linarith)
    rw [Real.dist_eq] at h
    linarith [(abs_lt.mp h).1]
  -- strict values at the four test points
  have hFp' : Fax p < Fax (p - e) :=
    Fax_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hFm' : Fax m < Fax (m + e) :=
    Fax_strictMonoOn ⟨hm0.le, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
  have hFa : Fax (m - e) < 4 / 5 * cref := by
    by_contra h
    have hmem : m - e ∈ Lset (4 / 5 * cref) := ⟨⟨by linarith, by linarith⟩, not_lt.mp h⟩
    have := hmL.2 hmem
    linarith
  have hFb : Fax (p + e) < 4 / 5 * cref := by
    by_contra h
    have hmem : p + e ∈ Lset (4 / 5 * cref) := ⟨⟨by linarith, by linarith⟩, not_lt.mp h⟩
    have := hpG.2 hmem
    linarith
  obtain ⟨δ, hδ0, hδa, hδb, hδp, hδm, hδc⟩ : ∃ δ : ℝ, 0 < δ ∧
      δ ≤ 4 / 5 * cref - Fax (m - e) ∧ δ ≤ 4 / 5 * cref - Fax (p + e) ∧
      δ ≤ Fax (p - e) - 4 / 5 * cref ∧ δ ≤ Fax (m + e) - 4 / 5 * cref ∧
      δ ≤ 1 / 10 * cref :=
    ⟨min (min (min (4 / 5 * cref - Fax (m - e)) (4 / 5 * cref - Fax (p + e)))
        (min (Fax (p - e) - 4 / 5 * cref) (Fax (m + e) - 4 / 5 * cref))) (1 / 10 * cref),
      lt_min (lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)))
        (by linarith),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)),
      min_le_right _ _⟩
  refine ⟨δ, hδ0, hδc, ?_, ?_⟩
  · -- upper: the set at level `s₀ - δ` lies in `[m - e, p + e]`
    have hsub : Lset (4 / 5 * cref - δ) ⊆ Icc (m - e) (p + e) := by
      rintro η ⟨⟨h1, h2⟩, hF⟩
      constructor
      · by_contra hlt
        have hlt' : η < m - e := not_le.mp hlt
        by_cases h0 : η ≤ 0
        · have := Fax_le_j h1 h0
          linarith
        · have hlt2 : Fax η < Fax (m - e) :=
            Fax_strictMonoOn ⟨(not_le.mp h0).le, by linarith⟩ ⟨by linarith, by linarith⟩ hlt'
          linarith
      · by_contra hlt
        have hlt' : p + e < η := not_le.mp hlt
        have hlt2 : Fax η < Fax (p + e) :=
          Fax_strictAntiOn ⟨by linarith, by linarith⟩ ⟨by linarith, h2⟩ hlt'
        linarith
    have hne' : (Lset (4 / 5 * cref - δ)).Nonempty :=
      ⟨_, Lset_anti (by linarith) eight_mem⟩
    rw [hZ0]
    unfold levLength
    apply csSup_le (diffs_nonempty (hne'.image _))
    rintro x ⟨_, ⟨u, hu, rfl⟩, _, ⟨w, hw, rfl⟩, rfl⟩
    obtain ⟨hu1, hu2⟩ := hsub hu
    obtain ⟨hw1, hw2⟩ := hsub hw
    have a1 := gz_le (by linarith) hu1 (by linarith)
    have a2 := gz_le (by linarith) hu2 (by linarith)
    have a3 := gz_le (by linarith) hw1 (by linarith)
    have a4 := gz_le (by linarith) hw2 (by linarith)
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  · -- lower: `p - e` and `m + e` lie in the set at level `s₀ + δ`
    have hmem1 : p - e ∈ Lset (4 / 5 * cref + δ) := ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hmem2 : m + e ∈ Lset (4 / 5 * cref + δ) := ⟨⟨by linarith, by linarith⟩, by linarith⟩
    have hb := diffs_bdd_of_subset (Lset_subset (by linarith : 7 / 10 * cref ≤ 4 / 5 * cref + δ))
    have hmem : |gz (p - e) - gz (m + e)| ∈ diffs (gz '' Lset (4 / 5 * cref + δ)) :=
      ⟨gz (p - e), ⟨p - e, hmem1, rfl⟩, gz (m + e), ⟨m + e, hmem2, rfl⟩, rfl⟩
    have h := le_csSup hb hmem
    rw [hZ0]
    unfold levLength
    linarith [le_abs_self (gz (p - e) - gz (m + e))]

/-! ## The limit for the selected field -/

/-- **Asymptotic axial length of the selected field on the window.** The leading
length `Z(s₀)` at `s₀ = (4/5)·c_ref` is positive, and the physical axial length of
the windowed selected superlevel set at level `s₀`, divided by `τ^D`, tends to
`Z(s₀)` as `τ → 0⁺`. -/
theorem windowed_selected_axis_length_limit {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    0 < levLength (4 / 5 * cref) ∧
      Tendsto (fun τ => selLength a τ (4 / 5 * cref) / τ ^ expD) (𝓝[>] 0)
        (𝓝 (levLength (4 / 5 * cref))) := by
  refine ⟨levLength_pos, ?_⟩
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δz, hδz0, hδzc, hup, hlow⟩ := Z_continuity (half_pos hε)
  have hc := cref_pos
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = δz / cref := ⟨_, rfl⟩
  have hd0 : 0 < d := by rw [hd]; exact div_pos hδz0 hc
  have hd1 : d ≤ 1 / 10 := by rw [hd, div_le_iff₀ hc]; linarith
  obtain ⟨τ₁, hτ₁, hb⟩ := windowed_length_bounds ha hd0 hd1
  refine ⟨τ₁, hτ₁, ?_⟩
  intro τ hτ hdist
  have hτ0 : 0 < τ := hτ
  have hτ1 : τ < τ₁ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hτ0] at hdist
    exact hdist
  obtain ⟨-, -, hlo, hhi⟩ := hb τ hτ0 hτ1
  have e1 : (4 / 5 + d) * cref = 4 / 5 * cref + δz := by
    rw [hd, add_mul, div_mul_cancel₀ δz hc.ne']
  have e2 : (4 / 5 - d) * cref = 4 / 5 * cref - δz := by
    rw [hd, sub_mul, div_mul_cancel₀ δz hc.ne']
  rw [e1] at hlo
  rw [e2] at hhi
  have hpow : 0 < τ ^ expD := Real.rpow_pos_of_pos hτ0 _
  have h1 : levLength (4 / 5 * cref + δz) ≤ selLength a τ (4 / 5 * cref) / τ ^ expD := by
    rw [le_div_iff₀ hpow]
    linarith
  have h2 : selLength a τ (4 / 5 * cref) / τ ^ expD ≤ levLength (4 / 5 * cref - δz) := by
    rw [div_le_iff₀ hpow]
    linarith
  rw [Real.dist_eq]
  show |selLength a τ (4 / 5 * cref) / τ ^ expD - levLength (4 / 5 * cref)| < ε
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

end GEMLANS.AxisLimitBridge
