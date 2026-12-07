import Mathlib

/-!
# Lei–Ren axis bridge (GEMLA Track B, step B2-G)

Primary sources for this module:
- Z. Lei, X. Ren, "A Simplified Proof of Finite-time Blowup of Navier–Stokes with Smooth
  Forcing", arXiv:2611.41379v1 (30 Nov 2026):
  Theorem 1.2(ii) and (1.10) (the physical background equals the exact core for `R ≤ R_in`,
  with axis data `λ^(1+δ) u_z(t, 0, z) = 4Z + j₀`, p. 3);
  (2.2) similarity variables `1 - t = λ² (1 - Z²)`, `Z = z / λ^(1-δ)`;
  (3.14) definitions of `U₀`, `H₀`, `g` (p. 17); (3.16) exact axis data of the core,
  `λ^(1+δ) u_z(t, 0, z) = 4Z + j₀` (p. 17);
  Theorem 3.6 (exact core, holomorphic in `λ̄ = λ^(2δ)`, p. 17);
  (3.30) and the proof of Proposition 3.7 (leading radial slope `2 L_δ ∂_R U^z(0) = -g`,
  pp. 20–21); (5.2b) and §6 (corrections off the axis, pp. 70, 92); proof of Corollary 1.3
  (axis trace (1.11), pp. 115–116).
- GEMLA record `research/p6-track-b-b2-g.md`: statement (LR1)–(LR4) and proof of B2-G.

These references document the manual source correspondence of the formalization. Lean does
not itself verify fidelity to the source text. The results of Lei–Ren enter only as
hypotheses. `mixed_ratio_limit` (compiled 2026-12-06, standard axioms) takes them in scale form,
with the windowed on-axis superlevel set given as an interval. The closure sections below derive
that interval and the radial-curvature identity from the axial velocity field itself
(`axis_profile_exact`, `axis_superlevel_interval`, `axial_diameter_exact`,
`radial_curvature_of_core`), and `mixed_ratio_limit_from_axis_field` states the limit with only
pointwise field hypotheses taken from Lei–Ren (record `research/p6-track-b-b2-g-closure.md`).

Location: `lean/GEMLANS/LeiRenAxisBridge.lean`, module `GEMLANS.LeiRenAxisBridge`, built with the
other GEMLANS modules through the library globs. Lemma names and signatures were checked against
Mathlib source at commit `85e3a25` (21 Aug 2026), the revision pinned by NavierStokesAndEuler
`f9e8bc5` (Lean v4.34.0-rc2). Compile records: `research/p6-track-b-b2-g.md` for the sections
up to `slope_pos`, and `research/p6-track-b-b2-g-closure.md` for the closure sections.

Notation at the reference axis point `Z = Z_ref`, with `c = 1 - Z_ref²`, `D = (1-δ)/2`:
`lam τ` is the similarity scale `λ` (so `τ = c λ²`), `Uref τ` the axial speed `u_z`,
`curv τ` the radial curvature `∂_r² u_z`, `Sz τ` the windowed on-axis superlevel set,
`S` the normalized radial slope `∂_R U^z(λ̄, 0, Z_ref)` as a function of `λ̄`, and
`w = 4 Z_ref + j₀`. The GEMLA ratio is `K = Uref · ℓ_r² / ℓ_z` with `ℓ_r² = Uref / curv` and
`ℓ_z = diam (Sz τ)`.
-/

noncomputable section

open Filter
open scoped Topology

namespace GEMLANS.LeiRenAxisBridge

/-! ### Scale identities -/

/-- The GEMLA scale identity in `λ`-form, `λ^(3+δ) = (λ^(1+δ))² · λ^(1-δ)`: the persistence
relation `A + D = 1` with `A = (1+δ)/2`, `D = (1-δ)/2`. -/
theorem scale_identity {lam δ : ℝ} (hlam : 0 < lam) :
    lam ^ (3 + δ) = (lam ^ (1 + δ)) ^ 2 * lam ^ (1 - δ) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
  congr 1
  push_cast
  ring

/-- `τ^D = c^D · λ^(1-δ)` when `τ = c λ²` (reference point of (2.2)). -/
theorem tau_rpow_D {τ c lam δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hrel : τ = c * lam ^ 2) :
    τ ^ ((1 - δ) / 2) = c ^ ((1 - δ) / 2) * lam ^ (1 - δ) := by
  rw [hrel, Real.mul_rpow hc.le (sq_nonneg lam), ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  congr 2
  push_cast
  ring

/-- `λ̄ = λ^(2δ) = (τ / c)^δ` when `τ = c λ²`. -/
theorem lamBar_eq {τ c lam δ : ℝ} (hc : 0 < c) (hlam : 0 < lam) (hrel : τ = c * lam ^ 2) :
    lam ^ (2 * δ) = (τ / c) ^ δ := by
  rw [hrel, mul_div_cancel_left₀ _ hc.ne', ← Real.rpow_natCast, ← Real.rpow_mul hlam.le]
  norm_num

/-- `(τ / c)^δ → 0` as `τ → 0⁺`, for `δ > 0`. -/
theorem rpow_div_tendsto_zero {c δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun τ : ℝ => (τ / c) ^ δ) (𝓝[>] 0) (𝓝 0) := by
  have hcont : ContinuousAt (fun τ : ℝ => (τ / c) ^ δ) 0 :=
    (continuousAt_id.div_const c).rpow_const (Or.inr hδ.le)
  have h := hcont.tendsto
  simp only [zero_div, Real.zero_rpow hδ.ne'] at h
  exact h.mono_left nhdsWithin_le_nhds

/-! ### The axial length is an exact power of `τ` -/

/-- The diameter of the scaled interval `[τ^D φ₁, τ^D φ₂]` is `τ^D (φ₂ - φ₁)`. -/
theorem diam_scaled_interval {τD φ₁ φ₂ : ℝ} (hτD : 0 ≤ τD) (hφ : φ₁ ≤ φ₂) :
    Metric.diam (Set.Icc (τD * φ₁) (τD * φ₂)) = τD * (φ₂ - φ₁) := by
  rw [Real.diam_Icc (mul_le_mul_of_nonneg_left hφ hτD)]
  ring

/-! ### The ratio at one time -/

/-- Field algebra of the GEMLA ratio: with `Uref · L1 = w`, `curv · L3 = s`,
`ℓ_z = A · L0` and the scale identity `L3 = L1² · L0`, the ratio is `w² / (A s)`. -/
theorem ratio_algebra {Uref curv dZ w s L1 L3 L0 A : ℝ}
    (hL1 : L1 ≠ 0) (hL0 : L0 ≠ 0) (hs : s ≠ 0) (hA : A ≠ 0)
    (hscale : L3 = L1 ^ 2 * L0) (hU : Uref * L1 = w) (hC : curv * L3 = s)
    (hz : dZ = A * L0) :
    Uref * (Uref / curv) / dZ = w ^ 2 / (A * s) := by
  have hU' : Uref = w / L1 := eq_div_of_mul_eq hL1 hU
  have hL3 : L3 ≠ 0 := by rw [hscale]; exact mul_ne_zero (pow_ne_zero 2 hL1) hL0
  have hC' : curv = s / L3 := eq_div_of_mul_eq hL3 hC
  rw [hU', hC', hz, hscale]
  field_simp

/-! ### B2-G: the mixed-ratio limit -/

/-- **B2-G, mixed-ratio limit for the Lei–Ren construction.**
Hypotheses, eventually as `τ → 0⁺` (record, (LR1)–(LR4)):
`0 < lam τ` and `τ = c (lam τ)²` (reference point of (2.2));
`Uref τ · (lam τ)^(1+δ) = w` (exact axis data (1.10), (3.16));
`curv τ · (lam τ)^(3+δ) = S ((lam τ)^(2δ))` (radial curvature of the core at the axis, which
the solution equals there by Theorem 1.2(ii));
`Sz τ = [τ^D φ₁, τ^D φ₂]` (the windowed superlevel set; record, Lemmas 1–3).
With `S → s₀ > 0` at `λ̄ = 0` (Theorem 3.6 and Proposition 3.7), the GEMLA ratio converges to
`w² / ((φ₂ - φ₁) · c^D · s₀)`, the form `c_ref R² / Z_ℓ` of the NS-track theorem. -/
theorem mixed_ratio_limit {δ c w φ₁ φ₂ s₀ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hφ : φ₁ < φ₂)
    (hs₀ : 0 < s₀) (S : ℝ → ℝ) (hS : Tendsto S (𝓝 0) (𝓝 s₀))
    (lam Uref curv : ℝ → ℝ) (Sz : ℝ → Set ℝ)
    (h : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < lam τ ∧ τ = c * lam τ ^ 2 ∧
        Uref τ * lam τ ^ (1 + δ) = w ∧
        curv τ * lam τ ^ (3 + δ) = S (lam τ ^ (2 * δ)) ∧
        Sz τ = Set.Icc (τ ^ ((1 - δ) / 2) * φ₁) (τ ^ ((1 - δ) / 2) * φ₂)) :
    Tendsto (fun τ => Uref τ * (Uref τ / curv τ) / Metric.diam (Sz τ)) (𝓝[>] 0)
      (𝓝 (w ^ 2 / ((φ₂ - φ₁) * c ^ ((1 - δ) / 2) * s₀))) := by
  -- the slope argument `λ̄ = λ^(2δ)` tends to zero
  have hlb : Tendsto (fun τ => lam τ ^ (2 * δ)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (rpow_div_tendsto_zero (c := c) hδ).congr'
      (h.mono fun τ hτ => (lamBar_eq hc hτ.1 hτ.2.1).symm)
  have hSl : Tendsto (fun τ => S (lam τ ^ (2 * δ))) (𝓝[>] (0 : ℝ)) (𝓝 s₀) := hS.comp hlb
  have hSpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < S (lam τ ^ (2 * δ)) :=
    hSl.eventually (eventually_gt_nhds hs₀)
  have hA : (φ₂ - φ₁) * c ^ ((1 - δ) / 2) ≠ 0 :=
    mul_ne_zero (sub_pos.mpr hφ).ne' (Real.rpow_pos_of_pos hc _).ne'
  have hne : (φ₂ - φ₁) * c ^ ((1 - δ) / 2) * s₀ ≠ 0 := mul_ne_zero hA hs₀.ne'
  have hlim : Tendsto
      (fun τ => w ^ 2 * ((φ₂ - φ₁) * c ^ ((1 - δ) / 2) * S (lam τ ^ (2 * δ)))⁻¹)
      (𝓝[>] (0 : ℝ)) (𝓝 (w ^ 2 * ((φ₂ - φ₁) * c ^ ((1 - δ) / 2) * s₀)⁻¹)) :=
    ((hSl.const_mul ((φ₂ - φ₁) * c ^ ((1 - δ) / 2))).inv₀ hne).const_mul (w ^ 2)
  rw [div_eq_mul_inv (w ^ 2) ((φ₂ - φ₁) * c ^ ((1 - δ) / 2) * s₀)]
  refine hlim.congr' ?_
  filter_upwards [h, hSpos] with τ hτ hsτ
  obtain ⟨hlam, hrel, hU, hC, hSz⟩ := hτ
  have hτ0 : 0 ≤ τ := by rw [hrel]; exact mul_nonneg hc.le (sq_nonneg _)
  have hz : Metric.diam (Sz τ) = ((φ₂ - φ₁) * c ^ ((1 - δ) / 2)) * lam τ ^ (1 - δ) := by
    rw [hSz, diam_scaled_interval (Real.rpow_nonneg hτ0 ((1 - δ) / 2)) hφ.le,
      tau_rpow_D (δ := δ) hc hlam hrel]
    ring
  rw [ratio_algebra (Real.rpow_pos_of_pos hlam (1 + δ)).ne'
      (Real.rpow_pos_of_pos hlam (1 - δ)).ne' hsτ.ne' hA (scale_identity (δ := δ) hlam)
      hU hC hz,
    div_eq_mul_inv (w ^ 2) ((φ₂ - φ₁) * c ^ ((1 - δ) / 2) * S (lam τ ^ (2 * δ)))]

/-! ### Sign of the leading radial slope at `Z_ref = 7/10` -/

/-- The expression `g` of Lei–Ren (3.14), which gives the leading radial slope at the axis,
`2 L_δ ∂_R U^z(0) = -g` ((3.30), proof of Proposition 3.7); `U₀ = 4Z + j₀`,
`H₀ = (1-δ)Z/2 + (1-Z²)U₀`,
`P₀ = -3P*²/(1+Z²)²`, `∂_Z P₀ = 12 P*² Z/(1+Z²)³`. -/
def gSlope (δ j₀ P Z : ℝ) : ℝ :=
  -(1 + δ) / 2 * (1 - 2 * Z * (4 * Z + j₀)) * (4 * Z + j₀) -
    4 * ((1 - δ) * Z / 2 + (1 - Z ^ 2) * (4 * Z + j₀)) +
    2 * (1 + δ) * Z * (-3 * P ^ 2 / (1 + Z ^ 2) ^ 2) -
    (1 - Z ^ 2) * (12 * P ^ 2 * Z / (1 + Z ^ 2) ^ 3)

/-- `g` at the reference point `Z = 7/10` as an explicit polynomial in `δ`, `j₀`, `P*`
(record, Lemma 5; checked in exact rational arithmetic in `b2g_checks.py`). -/
theorem gSlope_ref_eq (δ j₀ P : ℝ) :
    gSlope δ j₀ P (7 / 10) =
      -378 / 125 + 69 / 50 * j₀ + 7 / 10 * j₀ ^ 2 +
        δ * (686 / 125 + 171 / 50 * j₀ + 7 / 10 * j₀ ^ 2) -
        42000 / 22201 * (1 + δ) * P ^ 2 - 4284000 / 3307949 * P ^ 2 := by
  unfold gSlope
  ring

/-- On the admissible box `0 ≤ δ ≤ 1/200`, `0 ≤ j₀ ≤ 1/20` and for every `P*`,
`g(7/10) ≤ -14/5` (the maximum over the box is about `-2.925`, at `P* = 0`). -/
theorem gSlope_ref_le {δ j₀ P : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 200) (hj0 : 0 ≤ j₀)
    (hj1 : j₀ ≤ 1 / 20) : gSlope δ j₀ P (7 / 10) ≤ -(14 / 5) := by
  have hP : 0 ≤ P ^ 2 := sq_nonneg P
  have hj2 : j₀ ^ 2 ≤ j₀ / 20 := by nlinarith
  have hdj : δ * j₀ ≤ j₀ / 200 := by nlinarith
  have hdj2 : δ * j₀ ^ 2 ≤ j₀ ^ 2 / 200 := by nlinarith [sq_nonneg j₀]
  have hdP : 0 ≤ δ * P ^ 2 := mul_nonneg hδ0 hP
  rw [gSlope_ref_eq]
  linarith [hP, hj2, hdj, hdj2, hdP]

/-- Hence the leading normalized radial slope `s₀ = -g(7/10) / (2 L_δ(7/10))` is positive on the
admissible box, which discharges `0 < s₀` in `mixed_ratio_limit`. -/
theorem slope_pos {δ j₀ P : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 200) (hj0 : 0 ≤ j₀)
    (hj1 : j₀ ≤ 1 / 20) :
    0 < -gSlope δ j₀ P (7 / 10) / (2 * (1 - δ * (7 / 10) ^ 2)) := by
  have hg := gSlope_ref_le (P := P) hδ0 hδ1 hj0 hj1
  have hL : 0 < 2 * (1 - δ * (7 / 10) ^ 2) := by nlinarith
  exact div_pos (by linarith) hL

/-! ### Axial closure (record Lemmas 1–3)

`a(Z) = (1 - Z²)^A (4Z + j₀)` is the on-axis profile, `φ(Z) = Z (1 - Z²)^(-D)` the axial
coordinate map (by (2.2), `z = τ^D φ(Z)`), and the windowed superlevel set in `Z` is
`{|Z| ≤ 19/20, a(Z) ≥ (4/5) a(7/10)}`. The interval property is proved through log-concavity of
`a` on `(-j₀/4, 1)`; the endpoints are the infimum and supremum of the set. -/

/-- On-axis profile `a(Z) = (1 - Z²)^((1+δ)/2) (4Z + j₀)` (record, Lemma 1). -/
def axisProfile (δ j₀ Z : ℝ) : ℝ := (1 - Z ^ 2) ^ ((1 + δ) / 2) * (4 * Z + j₀)

/-- Axial coordinate map `φ(Z) = Z (1 - Z²)^(-(1-δ)/2)`, so that `z = τ^D φ(Z)` (record, Lemma 3). -/
def zCoord (δ Z : ℝ) : ℝ := Z * (1 - Z ^ 2) ^ (-((1 - δ) / 2))

/-- The windowed `4/5` superlevel set of the on-axis profile, in the similarity variable `Z`. -/
def windowSuperlevel (δ j₀ : ℝ) : Set ℝ :=
  {Z | |Z| ≤ 19 / 20 ∧ 4 / 5 * axisProfile δ j₀ (7 / 10) ≤ axisProfile δ j₀ Z}

/-- Lower end `Z₁` of the windowed superlevel set. -/
def zLow (δ j₀ : ℝ) : ℝ := sInf (windowSuperlevel δ j₀)

/-- Upper end `Z₂` of the windowed superlevel set. -/
def zHigh (δ j₀ : ℝ) : ℝ := sSup (windowSuperlevel δ j₀)

/-- `log a(Z)` as a sum of logarithms of affine functions (valid for `-j₀/4 < Z < 1`). -/
def logProfile (δ j₀ x : ℝ) : ℝ :=
  (1 + δ) / 2 * Real.log (1 + (-1) * x) + (1 + δ) / 2 * Real.log (1 + 1 * x) +
    1 * Real.log (j₀ + 4 * x)

theorem mem_windowSuperlevel {δ j₀ Z : ℝ} :
    Z ∈ windowSuperlevel δ j₀ ↔
      |Z| ≤ 19 / 20 ∧ 4 / 5 * axisProfile δ j₀ (7 / 10) ≤ axisProfile δ j₀ Z :=
  Iff.rfl

/-- **Lemma 1 (axis profile), `axis_profile_exact`.** From the exact axis data
`λ^(1+δ) u = 4Z + j₀` ((1.10), (3.16)) and the similarity relation `τ = λ² (1 - Z²)` ((2.2)):
`u = τ^(-A) a(Z)`. -/
theorem axis_profile_exact {δ j₀ τ lam Z u : ℝ} (hlam : 0 < lam) (hZ : Z ^ 2 < 1)
    (hτ : τ = lam ^ 2 * (1 - Z ^ 2)) (hu : u * lam ^ (1 + δ) = 4 * Z + j₀) :
    u = τ ^ (-((1 + δ) / 2)) * axisProfile δ j₀ Z := by
  have hs : 0 < 1 - Z ^ 2 := by linarith
  have hτpos : 0 < τ := by rw [hτ]; exact mul_pos (by positivity) hs
  have hL : lam ^ (1 + δ) = τ ^ ((1 + δ) / 2) * (1 - Z ^ 2) ^ (-((1 + δ) / 2)) := by
    rw [hτ, Real.mul_rpow (sq_nonneg lam) hs.le, ← Real.rpow_two lam, ← Real.rpow_mul hlam.le,
      mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]
    congr 1
    ring
  have hτ1 : τ ^ ((1 + δ) / 2) * τ ^ (-((1 + δ) / 2)) = 1 := by
    rw [← Real.rpow_add hτpos, add_neg_cancel, Real.rpow_zero]
  have hs1 : (1 - Z ^ 2) ^ (-((1 + δ) / 2)) * (1 - Z ^ 2) ^ ((1 + δ) / 2) = 1 := by
    rw [← Real.rpow_add hs, neg_add_cancel, Real.rpow_zero]
  unfold axisProfile
  calc u = u * (τ ^ ((1 + δ) / 2) * τ ^ (-((1 + δ) / 2))) *
        ((1 - Z ^ 2) ^ (-((1 + δ) / 2)) * (1 - Z ^ 2) ^ ((1 + δ) / 2)) := by
          rw [hτ1, hs1]; ring
    _ = u * lam ^ (1 + δ) * (τ ^ (-((1 + δ) / 2)) * (1 - Z ^ 2) ^ ((1 + δ) / 2)) := by
          rw [hL]; ring
    _ = τ ^ (-((1 + δ) / 2)) * ((1 - Z ^ 2) ^ ((1 + δ) / 2) * (4 * Z + j₀)) := by
          rw [hu]; ring

/-- The similarity relations (2.2), `τ = λ² (1 - Z²)` and `z = Z λ^(1-δ)`, give `z = τ^D φ(Z)`. -/
theorem coord_of_chart {δ τ lam Z z : ℝ} (hlam : 0 < lam) (hZ : Z ^ 2 < 1)
    (hτ : τ = lam ^ 2 * (1 - Z ^ 2)) (hz : z = Z * lam ^ (1 - δ)) :
    z = τ ^ ((1 - δ) / 2) * zCoord δ Z := by
  have hs : 0 < 1 - Z ^ 2 := by linarith
  have hL : lam ^ (1 - δ) = τ ^ ((1 - δ) / 2) * (1 - Z ^ 2) ^ (-((1 - δ) / 2)) := by
    rw [hτ, Real.mul_rpow (sq_nonneg lam) hs.le, ← Real.rpow_two lam, ← Real.rpow_mul hlam.le,
      mul_assoc, ← Real.rpow_add hs, add_neg_cancel, Real.rpow_zero, mul_one]
    congr 1
    ring
  rw [hz, hL]
  unfold zCoord
  ring

theorem axisProfile_pos {δ j₀ Z : ℝ} (hZ : Z ^ 2 < 1) (hj : 0 < 4 * Z + j₀) :
    0 < axisProfile δ j₀ Z := by
  unfold axisProfile
  exact mul_pos (Real.rpow_pos_of_pos (by linarith) _) hj

theorem axisProfile_continuous {δ j₀ : ℝ} (hδ : -1 ≤ δ) : Continuous (axisProfile δ j₀) := by
  have hA : 0 ≤ (1 + δ) / 2 := by linarith
  show Continuous fun Z : ℝ => (1 - Z ^ 2) ^ ((1 + δ) / 2) * (4 * Z + j₀)
  exact ((continuous_const.sub (continuous_pow 2)).rpow_const fun _ => Or.inr hA).mul
    ((continuous_const.mul continuous_id').add continuous_const)

theorem windowSuperlevel_isClosed {δ j₀ : ℝ} (hδ : -1 ≤ δ) : IsClosed (windowSuperlevel δ j₀) := by
  show IsClosed ({Z : ℝ | |Z| ≤ 19 / 20} ∩
    {Z | 4 / 5 * axisProfile δ j₀ (7 / 10) ≤ axisProfile δ j₀ Z})
  exact (isClosed_le continuous_abs continuous_const).inter
    (isClosed_le continuous_const (axisProfile_continuous hδ))

/-- `x ↦ k log(c + b x)` is concave where `c + b x > 0`, for `k ≥ 0`. -/
theorem concaveOn_mul_log_affine {s : Set ℝ} {k c b : ℝ} (hk : 0 ≤ k) (hs : Convex ℝ s)
    (hpos : ∀ x ∈ s, 0 < c + b * x) : ConcaveOn ℝ s (fun x => k * Real.log (c + b * x)) := by
  refine ⟨hs, fun x hx y hy p q hp hq hpq => ?_⟩
  have key := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (hpos x hx))
    (Set.mem_Ioi.mpr (hpos y hy)) hp hq hpq
  have e : p * (c + b * x) + q * (c + b * y) = c + b * (p * x + q * y) := by
    linear_combination c * hpq
  simp only [smul_eq_mul] at key ⊢
  rw [e] at key
  linarith [mul_le_mul_of_nonneg_left key hk]

theorem log_axisProfile {δ j₀ Z : ℝ} (h1 : 0 < 1 + (-1) * Z) (h2 : 0 < 1 + 1 * Z)
    (h3 : 0 < j₀ + 4 * Z) : Real.log (axisProfile δ j₀ Z) = logProfile δ j₀ Z := by
  have hs : 1 - Z ^ 2 = (1 + (-1) * Z) * (1 + 1 * Z) := by ring
  have hj : 4 * Z + j₀ = j₀ + 4 * Z := by ring
  have hP : 0 < (1 + (-1) * Z) * (1 + 1 * Z) := mul_pos h1 h2
  unfold axisProfile logProfile
  rw [hs, hj, Real.log_mul (Real.rpow_pos_of_pos hP _).ne' h3.ne', Real.log_rpow hP,
    Real.log_mul h1.ne' h2.ne']
  ring

theorem logProfile_concaveOn {δ j₀ : ℝ} (hδ : -1 ≤ δ) (hj : j₀ ≤ 4) :
    ConcaveOn ℝ (Set.Ioo (-j₀ / 4) 1) (logProfile δ j₀) := by
  have hA : 0 ≤ (1 + δ) / 2 := by linarith
  have hU : Convex ℝ (Set.Ioo (-j₀ / 4) (1 : ℝ)) := convex_Ioo _ _
  have h1 : ConcaveOn ℝ (Set.Ioo (-j₀ / 4) 1) (fun x => (1 + δ) / 2 * Real.log (1 + (-1) * x)) :=
    concaveOn_mul_log_affine hA hU fun x hx => by linarith [hx.2]
  have h2 : ConcaveOn ℝ (Set.Ioo (-j₀ / 4) 1) (fun x => (1 + δ) / 2 * Real.log (1 + 1 * x)) :=
    concaveOn_mul_log_affine hA hU fun x hx => by linarith [hx.1]
  have h3 : ConcaveOn ℝ (Set.Ioo (-j₀ / 4) 1) (fun x => 1 * Real.log (j₀ + 4 * x)) :=
    concaveOn_mul_log_affine zero_le_one hU fun x hx => by linarith [hx.1]
  exact ((h1.add h2).add h3).congr fun x _ => rfl

theorem mem_windowSuperlevel_iff_log {δ j₀ Z : ℝ} (hj0 : 0 ≤ j₀) (hZ : |Z| ≤ 19 / 20) :
    Z ∈ windowSuperlevel δ j₀ ↔
      Z ∈ {x | x ∈ Set.Ioo (-j₀ / 4) 1 ∧
        Real.log (4 / 5 * axisProfile δ j₀ (7 / 10)) ≤ logProfile δ j₀ x} := by
  have hθ : 0 < 4 / 5 * axisProfile δ j₀ (7 / 10) :=
    mul_pos (by norm_num) (axisProfile_pos (by norm_num) (by linarith))
  obtain ⟨hZl, hZu⟩ := abs_le.mp hZ
  have h1 : 0 < 1 + (-1) * Z := by linarith
  have h2 : 0 < 1 + 1 * Z := by linarith
  have hs : 0 < 1 - Z ^ 2 := by nlinarith [mul_pos h1 h2]
  constructor
  · rintro ⟨-, hle⟩
    have hapos : 0 < axisProfile δ j₀ Z := lt_of_lt_of_le hθ hle
    have hlin : 0 < 4 * Z + j₀ := by
      unfold axisProfile at hapos
      exact pos_of_mul_pos_right hapos (Real.rpow_pos_of_pos hs _).le
    have h3 : 0 < j₀ + 4 * Z := by linarith
    refine ⟨⟨by linarith, by linarith⟩, ?_⟩
    rw [← log_axisProfile h1 h2 h3]
    exact Real.log_le_log hθ hle
  · rintro ⟨hmem, hle⟩
    have h3 : 0 < j₀ + 4 * Z := by linarith [hmem.1]
    have hapos : 0 < axisProfile δ j₀ Z := axisProfile_pos (by linarith) (by linarith)
    rw [← log_axisProfile h1 h2 h3] at hle
    exact ⟨hZ, (Real.log_le_log_iff hθ hapos).mp hle⟩

theorem windowSuperlevel_ordConnected {δ j₀ : ℝ} (hδ : -1 ≤ δ) (hj0 : 0 ≤ j₀) (hj4 : j₀ ≤ 4) :
    (windowSuperlevel δ j₀).OrdConnected := by
  have hV := ((logProfile_concaveOn hδ hj4).convex_ge
    (Real.log (4 / 5 * axisProfile δ j₀ (7 / 10)))).ordConnected
  refine ⟨fun x hx y hy m hm => ?_⟩
  have hx19 := (mem_windowSuperlevel.mp hx).1
  have hy19 := (mem_windowSuperlevel.mp hy).1
  have hm19 : |m| ≤ 19 / 20 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hx19).1, hm.1], by linarith [(abs_le.mp hy19).2, hm.2]⟩
  exact (mem_windowSuperlevel_iff_log hj0 hm19).mpr
    (hV.out ((mem_windowSuperlevel_iff_log hj0 hx19).mp hx)
      ((mem_windowSuperlevel_iff_log hj0 hy19).mp hy) hm)

/-- **Lemma 2 (the superlevel set is an interval), `axis_superlevel_interval`.** The windowed
`4/5` superlevel set of `a` is the closed interval `[Z₁, Z₂]`, `Z₁ = zLow`, `Z₂ = zHigh`, with
`Z₁ < Z₂` and both ends in the window. -/
theorem axis_superlevel_interval {δ j₀ : ℝ} (hδ : -1 < δ) (hj0 : 0 ≤ j₀) (hj1 : j₀ ≤ 1 / 20) :
    windowSuperlevel δ j₀ = Set.Icc (zLow δ j₀) (zHigh δ j₀) ∧ zLow δ j₀ < zHigh δ j₀ ∧
      -(19 / 20) ≤ zLow δ j₀ ∧ zHigh δ j₀ ≤ 19 / 20 := by
  have hsub : windowSuperlevel δ j₀ ⊆ Set.Icc (-(19 / 20)) (19 / 20) :=
    fun Z hZ => abs_le.mp (mem_windowSuperlevel.mp hZ).1
  have hcpt : IsCompact (windowSuperlevel δ j₀) :=
    isCompact_Icc.of_isClosed_subset (windowSuperlevel_isClosed hδ.le) hsub
  have hpos7 : 0 < axisProfile δ j₀ (7 / 10) := axisProfile_pos (by norm_num) (by linarith)
  have hmem7 : (7 / 10 : ℝ) ∈ windowSuperlevel δ j₀ :=
    mem_windowSuperlevel.mpr
      ⟨by rw [abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]; norm_num, by linarith⟩
  have hne : (windowSuperlevel δ j₀).Nonempty := ⟨_, hmem7⟩
  have hlow : zLow δ j₀ ∈ windowSuperlevel δ j₀ := hcpt.sInf_mem hne
  have hhigh : zHigh δ j₀ ∈ windowSuperlevel δ j₀ := hcpt.sSup_mem hne
  have hbb := hcpt.bddBelow
  have hba := hcpt.bddAbove
  have hev : ∀ᶠ Z in 𝓝 (7 / 10 : ℝ),
      4 / 5 * axisProfile δ j₀ (7 / 10) < axisProfile δ j₀ Z ∧ Z < 19 / 20 :=
    (((axisProfile_continuous hδ.le).tendsto (7 / 10 : ℝ)).eventually
      (eventually_gt_nhds (by linarith))).and (eventually_lt_nhds (by norm_num))
  obtain ⟨Z', ⟨hZ'a, hZ'b⟩, hZ'c⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Set.Ioi (7 / 10 : ℝ) ∈ 𝓝[>] (7 / 10 : ℝ))).exists
  have hZ'gt : (7 / 10 : ℝ) < Z' := hZ'c
  have hZ'mem : Z' ∈ windowSuperlevel δ j₀ :=
    mem_windowSuperlevel.mpr ⟨abs_le.mpr ⟨by linarith, hZ'b.le⟩, hZ'a.le⟩
  refine ⟨Set.Subset.antisymm (fun Z hZ => ⟨csInf_le hbb hZ, le_csSup hba hZ⟩)
      ((windowSuperlevel_ordConnected hδ.le hj0 (by linarith)).out hlow hhigh),
    ?_, (hsub hlow).1, (hsub hhigh).2⟩
  calc zLow δ j₀ ≤ 7 / 10 := csInf_le hbb hmem7
    _ < Z' := hZ'gt
    _ ≤ zHigh δ j₀ := le_csSup hba hZ'mem

theorem zCoord_zero (δ : ℝ) : zCoord δ 0 = 0 := by
  simp [zCoord]

theorem zCoord_neg (δ Z : ℝ) : zCoord δ (-Z) = -zCoord δ Z := by
  unfold zCoord
  rw [neg_sq]
  ring

theorem zCoord_lt_of_nonneg {δ x y : ℝ} (hδ : δ ≤ 1) (hx : 0 ≤ x) (hxy : x < y) (hy : y < 1) :
    zCoord δ x < zCoord δ y := by
  have hy0 : 0 < y := by linarith
  have hsy : 0 < 1 - y ^ 2 := by nlinarith [mul_nonneg hy0.le (by linarith : (0 : ℝ) ≤ 1 - y)]
  have hle : 1 - y ^ 2 ≤ 1 - x ^ 2 := by nlinarith [mul_self_le_mul_self hx hxy.le]
  have hD : -((1 - δ) / 2) ≤ 0 := by linarith
  have hPy : 0 < (1 - y ^ 2) ^ (-((1 - δ) / 2)) := Real.rpow_pos_of_pos hsy _
  have hP : (1 - x ^ 2) ^ (-((1 - δ) / 2)) ≤ (1 - y ^ 2) ^ (-((1 - δ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos hsy hle hD
  unfold zCoord
  calc x * (1 - x ^ 2) ^ (-((1 - δ) / 2)) ≤ x * (1 - y ^ 2) ^ (-((1 - δ) / 2)) :=
        mul_le_mul_of_nonneg_left hP hx
    _ < y * (1 - y ^ 2) ^ (-((1 - δ) / 2)) := mul_lt_mul_of_pos_right hxy hPy

/-- The axial coordinate map is strictly increasing on `(-1, 1)`. -/
theorem zCoord_strictMonoOn {δ : ℝ} (hδ : δ ≤ 1) : StrictMonoOn (zCoord δ) (Set.Ioo (-1) 1) := by
  intro x hx y hy hxy
  rcases le_or_gt 0 x with h0x | hx0
  · exact zCoord_lt_of_nonneg hδ h0x hxy hy.2
  · rcases le_or_gt y 0 with hy0 | h0y
    · have h := zCoord_lt_of_nonneg hδ (by linarith : (0 : ℝ) ≤ -y) (by linarith : -y < -x)
        (by linarith [hx.1] : -x < 1)
      rw [zCoord_neg, zCoord_neg] at h
      linarith
    · have h1 := zCoord_lt_of_nonneg hδ le_rfl (by linarith : (0 : ℝ) < -x)
        (by linarith [hx.1] : -x < 1)
      have h2 := zCoord_lt_of_nonneg hδ le_rfl h0y hy.2
      rw [zCoord_neg, zCoord_zero] at h1
      rw [zCoord_zero] at h2
      linarith

/-- **Lemma 3, interval form.** With the similarity coordinates (2.2) and the exact axis data
(1.10) on the window, the windowed superlevel set of the on-axis velocity at time `1 - τ` is the
interval `[τ^D φ(Z₁), τ^D φ(Z₂)]`. -/
theorem axial_superlevel_exact {δ j₀ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200) (hj0 : 0 ≤ j₀)
    (hj1 : j₀ ≤ 1 / 20) (hτ : 0 < τ) (lamOf Zc u : ℝ → ℝ) (zref : ℝ)
    (hchart : ∀ z, 0 < lamOf z ∧ τ = lamOf z ^ 2 * (1 - Zc z ^ 2) ∧ z = Zc z * lamOf z ^ (1 - δ))
    (haxis : ∀ z, |Zc z| ≤ 19 / 20 → u z * lamOf z ^ (1 + δ) = 4 * Zc z + j₀)
    (hzref : Zc zref = 7 / 10) :
    {z | |Zc z| ≤ 19 / 20 ∧ 4 / 5 * u zref ≤ u z} =
      Set.Icc (τ ^ ((1 - δ) / 2) * zCoord δ (zLow δ j₀))
        (τ ^ ((1 - δ) / 2) * zCoord δ (zHigh δ j₀)) := by
  obtain ⟨hW, hlt, hlo, hhi⟩ := axis_superlevel_interval (δ := δ) (j₀ := j₀) (by linarith) hj0 hj1
  have hmono := zCoord_strictMonoOn (δ := δ) (by linarith)
  have hZsq : ∀ z, Zc z ^ 2 < 1 := fun z => by
    obtain ⟨-, ht, -⟩ := hchart z
    have h1 : 0 < lamOf z ^ 2 * (1 - Zc z ^ 2) := by rw [← ht]; exact hτ
    have h2 := pos_of_mul_pos_right h1 (sq_nonneg _)
    linarith
  have hZI : ∀ z, Zc z ∈ Set.Ioo (-1 : ℝ) 1 := fun z =>
    abs_lt.mp ((sq_lt_one_iff_abs_lt_one _).mp (hZsq z))
  have hcoord : ∀ z, z = τ ^ ((1 - δ) / 2) * zCoord δ (Zc z) := fun z => by
    obtain ⟨hl, ht, hz⟩ := hchart z
    exact coord_of_chart hl (hZsq z) ht hz
  have hprof : ∀ z, |Zc z| ≤ 19 / 20 → u z = τ ^ (-((1 + δ) / 2)) * axisProfile δ j₀ (Zc z) :=
    fun z hz => by
      obtain ⟨hl, ht, -⟩ := hchart z
      exact axis_profile_exact hl (hZsq z) ht (haxis z hz)
  have h19 : |Zc zref| ≤ 19 / 20 := by
    rw [hzref, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]; norm_num
  have href : u zref = τ ^ (-((1 + δ) / 2)) * axisProfile δ j₀ (7 / 10) := by
    rw [hprof zref h19, hzref]
  have hT : 0 < τ ^ (-((1 + δ) / 2)) := Real.rpow_pos_of_pos hτ _
  have hD : 0 < τ ^ ((1 - δ) / 2) := Real.rpow_pos_of_pos hτ _
  have hlowI : zLow δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhighI : zHigh δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  ext z
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hz19, hzu⟩
    have hθ : 4 / 5 * axisProfile δ j₀ (7 / 10) ≤ axisProfile δ j₀ (Zc z) := by
      rw [href, hprof z hz19] at hzu
      have h' : τ ^ (-((1 + δ) / 2)) * (4 / 5 * axisProfile δ j₀ (7 / 10)) ≤
          τ ^ (-((1 + δ) / 2)) * axisProfile δ j₀ (Zc z) := by linarith
      exact le_of_mul_le_mul_left h' hT
    have hmem : Zc z ∈ Set.Icc (zLow δ j₀) (zHigh δ j₀) := by
      rw [← hW]; exact mem_windowSuperlevel.mpr ⟨hz19, hθ⟩
    have hz := hcoord z
    constructor
    · calc τ ^ ((1 - δ) / 2) * zCoord δ (zLow δ j₀) ≤ τ ^ ((1 - δ) / 2) * zCoord δ (Zc z) :=
            mul_le_mul_of_nonneg_left ((hmono.le_iff_le hlowI (hZI z)).mpr hmem.1) hD.le
        _ = z := hz.symm
    · calc z = τ ^ ((1 - δ) / 2) * zCoord δ (Zc z) := hz
        _ ≤ τ ^ ((1 - δ) / 2) * zCoord δ (zHigh δ j₀) :=
            mul_le_mul_of_nonneg_left ((hmono.le_iff_le (hZI z) hhighI).mpr hmem.2) hD.le
  · rintro ⟨hz1, hz2⟩
    have hz := hcoord z
    have hlowle : zLow δ j₀ ≤ Zc z := by
      refine (hmono.le_iff_le hlowI (hZI z)).mp (le_of_mul_le_mul_left ?_ hD)
      calc τ ^ ((1 - δ) / 2) * zCoord δ (zLow δ j₀) ≤ z := hz1
        _ = τ ^ ((1 - δ) / 2) * zCoord δ (Zc z) := hz
    have hlehigh : Zc z ≤ zHigh δ j₀ := by
      refine (hmono.le_iff_le (hZI z) hhighI).mp (le_of_mul_le_mul_left ?_ hD)
      calc τ ^ ((1 - δ) / 2) * zCoord δ (Zc z) = z := hz.symm
        _ ≤ τ ^ ((1 - δ) / 2) * zCoord δ (zHigh δ j₀) := hz2
    have hmem : Zc z ∈ windowSuperlevel δ j₀ := by
      rw [hW]; exact ⟨hlowle, hlehigh⟩
    obtain ⟨hz19, hθ⟩ := mem_windowSuperlevel.mp hmem
    refine ⟨hz19, ?_⟩
    rw [href, hprof z hz19]
    linarith [mul_le_mul_of_nonneg_left hθ hT.le]

/-- **Lemma 3 (exact axial length), `axial_diameter_exact`.** Under the hypotheses of
`axial_superlevel_exact`, `ℓ_z = diam S_τ = Z_ℓ τ^D` with `Z_ℓ = φ(Z₂) - φ(Z₁)`. -/
theorem axial_diameter_exact {δ j₀ τ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200) (hj0 : 0 ≤ j₀)
    (hj1 : j₀ ≤ 1 / 20) (hτ : 0 < τ) (lamOf Zc u : ℝ → ℝ) (zref : ℝ)
    (hchart : ∀ z, 0 < lamOf z ∧ τ = lamOf z ^ 2 * (1 - Zc z ^ 2) ∧ z = Zc z * lamOf z ^ (1 - δ))
    (haxis : ∀ z, |Zc z| ≤ 19 / 20 → u z * lamOf z ^ (1 + δ) = 4 * Zc z + j₀)
    (hzref : Zc zref = 7 / 10) :
    Metric.diam {z | |Zc z| ≤ 19 / 20 ∧ 4 / 5 * u zref ≤ u z} =
      (zCoord δ (zHigh δ j₀) - zCoord δ (zLow δ j₀)) * τ ^ ((1 - δ) / 2) := by
  obtain ⟨-, hlt, hlo, hhi⟩ := axis_superlevel_interval (δ := δ) (j₀ := j₀) (by linarith) hj0 hj1
  have hlowI : zLow δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhighI : zHigh δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφ : zCoord δ (zLow δ j₀) ≤ zCoord δ (zHigh δ j₀) :=
    (zCoord_strictMonoOn (δ := δ) (by linarith) hlowI hhighI hlt).le
  rw [axial_superlevel_exact hδ0 hδ1 hj0 hj1 hτ lamOf Zc u zref hchart haxis hzref,
    diam_scaled_interval (Real.rpow_nonneg hτ.le ((1 - δ) / 2)) hφ]
  ring

/-! ### Field closure: the radial curvature at the axis -/

/-- **Field closure, `radial_curvature_of_core`.** If near the axis the axial velocity has the
exact-core form `f r = C · F(r²/(2L))` (`C = λ^(-(1+δ))`, `L = λ²`, `F = U^z(λ̄, ·, Z)`; LR (3.16),
(3.17) with Theorem 1.2(ii)), where `F` is differentiable near `R = 0` and `F'` is differentiable
at `0` (holomorphy in `R`, LR Theorem 3.6), then `∂_r² f(0) = C · F'(0) / L`. Here `r` is the
signed distance from the axis along a line through it, so `f` is even in `r`. -/
theorem radial_curvature_of_core {f F F' : ℝ → ℝ} {C L F2 : ℝ}
    (hrep : ∀ᶠ r in 𝓝 (0 : ℝ), f r = C * F (r * r / (2 * L)))
    (hF : ∀ᶠ R in 𝓝 (0 : ℝ), HasDerivAt F (F' R) R) (hF' : HasDerivAt F' F2 0) :
    deriv (deriv f) 0 = C * F' 0 / L := by
  have hg : ∀ r : ℝ, HasDerivAt (fun x : ℝ => x * x / (2 * L)) (r / L) r := fun r =>
    (((hasDerivAt_id' (x := r)).mul (hasDerivAt_id' (x := r))).div_const (2 * L)).congr_deriv
      (by ring)
  have hgc : Filter.Tendsto (fun x : ℝ => x * x / (2 * L)) (𝓝 0) (𝓝 0) :=
    ((continuous_id'.mul continuous_id').div_const (2 * L)).tendsto' 0 0 (by simp)
  have hFg : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun x => C * F (x * x / (2 * L)))
      (C * (F' (r * r / (2 * L)) * (r / L))) r := by
    filter_upwards [hgc.eventually hF] with r hr
    exact (hr.comp_of_eq r (hg r) rfl).const_mul C
  have hderiv : ∀ᶠ r in 𝓝 (0 : ℝ), deriv f r = C * (F' (r * r / (2 * L)) * (r / L)) := by
    filter_upwards [hFg, hrep.eventually_nhds] with r hr hr'
    exact (hr.congr_of_eventuallyEq hr').deriv
  have h1 : HasDerivAt (fun r => F' (r * r / (2 * L))) (F2 * (0 / L)) 0 :=
    hF'.comp_of_eq 0 (hg 0) (by simp)
  have h2 : HasDerivAt (fun r : ℝ => r / L) (1 / L) 0 := (hasDerivAt_id' (x := (0 : ℝ))).div_const L
  have hD : HasDerivAt (fun r => C * (F' (r * r / (2 * L)) * (r / L)))
      (C * (F2 * (0 / L) * (0 / L) + F' (0 * 0 / (2 * L)) * (1 / L))) 0 :=
    (h1.mul h2).const_mul C
  rw [(hD.congr_of_eventuallyEq hderiv).deriv]
  simp only [mul_zero, zero_div, zero_add]
  ring

/-- `λ^(-(1+δ)) X / λ² · λ^(3+δ) = X`: the curvature of the core in scale form. -/
theorem curvature_scale {lam δ X : ℝ} (hlam : 0 < lam) :
    lam ^ (-(1 + δ)) * X / lam ^ 2 * lam ^ (3 + δ) = X := by
  have h1 : lam ^ (-(1 + δ)) * lam ^ (3 + δ) = lam ^ 2 := by
    rw [← Real.rpow_add hlam, ← Real.rpow_two lam]
    congr 1
    ring
  have h2 : lam ^ 2 ≠ 0 := by positivity
  calc lam ^ (-(1 + δ)) * X / lam ^ 2 * lam ^ (3 + δ)
      = X * (lam ^ (-(1 + δ)) * lam ^ (3 + δ)) / lam ^ 2 := by ring
    _ = X := by rw [h1, mul_div_cancel_right₀ X h2]

/-! ### B2-G from the axial velocity field -/

/-- **B2-G with the axial geometry and the radial curvature derived from the field,
`mixed_ratio_limit_from_axis_field`.** The GEMLA ratio is built directly from the axial velocity
`uField τ r z` at time `1 - τ` (`r` the signed distance from the axis): reference speed
`uField τ 0 (zref τ)`, radial curvature `∂_r² uField τ · (zref τ)` at `r = 0`, and the windowed
`4/5` on-axis superlevel set. Hypotheses, eventually as `τ → 0⁺`, all pointwise statements of
Lei–Ren: `hchart`, the similarity coordinates (2.2) for every `z`; `haxis`, the exact axis data
(1.10) on the window `|Z| ≤ 19/20` (Theorem 1.2(ii)); `hzref`, the reference point `Z = 7/10`;
`hcore`, the exact-core form (3.16)–(3.17) near the axis at `zref` (Theorem 1.2(ii)), with
`Uz λ̄ R = U^z(λ̄, R, 7/10)`; `hreg`, radial differentiability of the core at the axis
(Theorem 3.6); and `hslope`, continuity of the axis slope `UzR λ̄ 0` at `λ̄ = 0` with limit `s₀`
(Theorem 3.6; `s₀ = -g(7/10)/(2 L_δ)` by (3.30) and Proposition 3.7, positive by `slope_pos`).
The limit is `w² / ((φ(Z₂) - φ(Z₁)) c^D s₀)`, the form `c_ref R² / Z_ℓ` of the NS-track theorem. -/
theorem mixed_ratio_limit_from_axis_field {δ j₀ s₀ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 200)
    (hj0 : 0 ≤ j₀) (hj1 : j₀ ≤ 1 / 20) (hs₀ : 0 < s₀)
    (lamOf Zc : ℝ → ℝ → ℝ) (uField : ℝ → ℝ → ℝ → ℝ) (zref : ℝ → ℝ) (Uz UzR : ℝ → ℝ → ℝ)
    (hchart : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z, 0 < lamOf τ z ∧
      τ = lamOf τ z ^ 2 * (1 - Zc τ z ^ 2) ∧ z = Zc τ z * lamOf τ z ^ (1 - δ))
    (haxis : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ z, |Zc τ z| ≤ 19 / 20 →
      uField τ 0 z * lamOf τ z ^ (1 + δ) = 4 * Zc τ z + j₀)
    (hzref : ∀ᶠ τ in 𝓝[>] (0 : ℝ), Zc τ (zref τ) = 7 / 10)
    (hcore : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ∀ᶠ r in 𝓝 (0 : ℝ), uField τ r (zref τ) =
      lamOf τ (zref τ) ^ (-(1 + δ)) *
        Uz (lamOf τ (zref τ) ^ (2 * δ)) (r * r / (2 * lamOf τ (zref τ) ^ 2)))
    (hreg : ∀ᶠ τ in 𝓝[>] (0 : ℝ),
      (∀ᶠ R in 𝓝 (0 : ℝ), HasDerivAt (Uz (lamOf τ (zref τ) ^ (2 * δ)))
        (UzR (lamOf τ (zref τ) ^ (2 * δ)) R) R) ∧
      DifferentiableAt ℝ (UzR (lamOf τ (zref τ) ^ (2 * δ))) 0)
    (hslope : Tendsto (fun lb => UzR lb 0) (𝓝 0) (𝓝 s₀)) :
    Tendsto (fun τ => uField τ 0 (zref τ) *
        (uField τ 0 (zref τ) / deriv (deriv fun r => uField τ r (zref τ)) 0) /
        Metric.diam {z | |Zc τ z| ≤ 19 / 20 ∧ 4 / 5 * uField τ 0 (zref τ) ≤ uField τ 0 z})
      (𝓝[>] 0)
      (𝓝 ((4 * (7 / 10) + j₀) ^ 2 / ((zCoord δ (zHigh δ j₀) - zCoord δ (zLow δ j₀)) *
        (1 - (7 / 10) ^ 2) ^ ((1 - δ) / 2) * s₀))) := by
  obtain ⟨-, hlt, hlo, hhi⟩ := axis_superlevel_interval (δ := δ) (j₀ := j₀) (by linarith) hj0 hj1
  have hlowI : zLow δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hhighI : zHigh δ j₀ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hφ : zCoord δ (zLow δ j₀) < zCoord δ (zHigh δ j₀) :=
    zCoord_strictMonoOn (δ := δ) (by linarith) hlowI hhighI hlt
  have hc : (0 : ℝ) < 1 - (7 / 10) ^ 2 := by norm_num
  refine mixed_ratio_limit hδ0 hc hφ hs₀ (fun lb => UzR lb 0) hslope
    (fun τ => lamOf τ (zref τ)) (fun τ => uField τ 0 (zref τ))
    (fun τ => deriv (deriv fun r => uField τ r (zref τ)) 0)
    (fun τ => {z | |Zc τ z| ≤ 19 / 20 ∧ 4 / 5 * uField τ 0 (zref τ) ≤ uField τ 0 z}) ?_
  filter_upwards [hchart, haxis, hzref, hcore, hreg, self_mem_nhdsWithin]
    with τ hch hax hzr hco hrg hτ
  obtain ⟨hl, ht, -⟩ := hch (zref τ)
  rw [hzr] at ht
  have h19 : |Zc τ (zref τ)| ≤ 19 / 20 := by
    rw [hzr, abs_of_pos (by norm_num : (0 : ℝ) < 7 / 10)]; norm_num
  have hU := hax (zref τ) h19
  rw [hzr] at hU
  refine ⟨hl, ht.trans (mul_comm _ _), hU, ?_, ?_⟩
  · rw [radial_curvature_of_core (f := fun r => uField τ r (zref τ))
      (F := Uz (lamOf τ (zref τ) ^ (2 * δ))) (F' := UzR (lamOf τ (zref τ) ^ (2 * δ)))
      (C := lamOf τ (zref τ) ^ (-(1 + δ))) (L := lamOf τ (zref τ) ^ 2) hco hrg.1
      hrg.2.hasDerivAt]
    exact curvature_scale hl
  · exact axial_superlevel_exact hδ0 hδ1 hj0 hj1 hτ (lamOf τ) (Zc τ) (fun z => uField τ 0 z)
      (zref τ) hch hax hzr


end GEMLANS.LeiRenAxisBridge
