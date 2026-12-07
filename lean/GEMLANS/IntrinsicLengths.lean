import GEMLANS.TransportInvariant
import NavierStokes.SimilarityHomogeneity

/-!
# GEMLA-NS Intrinsic Lengths — Task 1S, step 1: the fixed-time dilation lemma

Coordinates on a time slice: `τ = 1 - t > 0`, `s = r²/2` (radial),
`z` (axial). The anisotropic dilation is

    Λ_μ (s, z) = (μ s, μ^d z),     d = D = 1/2 - h.

Upstream (`SimilarityHomogeneity.coordinateQ_scale_h`, `coordinateX_scale_h`,
`coordinateEta_scale_h`) proves that `(τ, s, z) ↦ (μτ, μs, μ^D z)` multiplies the
similarity scale `q` by `μ` and leaves `X` and `η` fixed.

Results:
* `levelSet_dilation`: for any field with the scaling law
  `G(μτ, μs, μ^d z) = μ^{-A} G(τ, s, z)` and reference speed
  `U(μτ) = μ^{-A} U(τ)`, the superlevel set `{G ≥ α U}` at time `μτ` is exactly
  `Λ_μ` of the superlevel set at time `τ`.
* `axialExtent_dil`, `radialExtent_dil`: axial extent scales by `μ^d`,
  radial extent (in `s`) by `μ`.
* `intrinsicK_invariant`: the transport ratio built from the axis speed and
  the level-set lengths `ℓ_r = √(2·radialExtent)`, `ℓ_z = axialExtent` is
  exactly time-invariant for every such field (with `A = 1/2 + h`, `d = 1/2 - h`).
* `profileField_scaling`: every leading-profile field
  `q^{-A} Φ(X, η)` built from the upstream similarity coordinates has the
  scaling law, so the previous results apply to it.

These are the exact statements for the leading profile. Transferring them to
the full selected field is the next step of Task 1S and needs the uniform
correction bound (H1).
-/

noncomputable section

open Set
open scoped Pointwise
open NavierStokes

namespace GEMLANS.IntrinsicLengths

open TransportInvariant

/-! ## Dilation and level sets -/

/-- Anisotropic dilation of a time slice: `(s, z) ↦ (μ s, μ^d z)`. -/
def dil (μ d : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (μ * p.1, μ ^ d * p.2)

/-- Superlevel set of `G` at level `α` relative to the reference speed `U`. -/
def levelSet (G : ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (α τ : ℝ) : Set (ℝ × ℝ) :=
  {p | α * U τ ≤ G τ p.1 p.2}

/-- The scaling law for a field. -/
def ScalingField (G : ℝ → ℝ → ℝ → ℝ) (A d : ℝ) : Prop :=
  ∀ μ τ s z : ℝ, 0 < μ → 0 < τ → G (μ * τ) (μ * s) (μ ^ d * z) = μ ^ (-A) * G τ s z

/-- The scaling law for a reference speed. -/
def ScalingSpeed (U : ℝ → ℝ) (A : ℝ) : Prop :=
  ∀ μ τ : ℝ, 0 < μ → 0 < τ → U (μ * τ) = μ ^ (-A) * U τ

/-- **Fixed-time dilation lemma.** The superlevel set at time `μτ` is the
dilation of the superlevel set at time `τ`. -/
theorem levelSet_dilation {G : ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} {A d α τ μ : ℝ}
    (hG : ScalingField G A d) (hU : ScalingSpeed U A) (hμ : 0 < μ) (hτ : 0 < τ) :
    levelSet G U α (μ * τ) = dil μ d '' levelSet G U α τ := by
  have hc : 0 < μ ^ (-A) := Real.rpow_pos_of_pos hμ _
  have hd : μ ^ d ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have hμ0 : μ ≠ 0 := hμ.ne'
  ext p
  constructor
  · intro hp
    change α * U (μ * τ) ≤ G (μ * τ) p.1 p.2 at hp
    have e1 : μ * (p.1 / μ) = p.1 := by field_simp
    have e2 : μ ^ d * (p.2 / μ ^ d) = p.2 := by field_simp
    refine ⟨(p.1 / μ, p.2 / μ ^ d), ?_, ?_⟩
    · change α * U τ ≤ G τ (p.1 / μ) (p.2 / μ ^ d)
      have h1 := hG μ τ (p.1 / μ) (p.2 / μ ^ d) hμ hτ
      rw [e1, e2] at h1
      rw [hU μ τ hμ hτ, h1] at hp
      have hmul : μ ^ (-A) * (α * U τ) ≤ μ ^ (-A) * G τ (p.1 / μ) (p.2 / μ ^ d) := by
        calc μ ^ (-A) * (α * U τ) = α * (μ ^ (-A) * U τ) := by ring
          _ ≤ μ ^ (-A) * G τ (p.1 / μ) (p.2 / μ ^ d) := hp
      exact le_of_mul_le_mul_left hmul hc
    · show (μ * (p.1 / μ), μ ^ d * (p.2 / μ ^ d)) = p
      exact Prod.ext e1 e2
  · rintro ⟨q, hq, rfl⟩
    change α * U τ ≤ G τ q.1 q.2 at hq
    change α * U (μ * τ) ≤ G (μ * τ) (μ * q.1) (μ ^ d * q.2)
    rw [hU μ τ hμ hτ, hG μ τ q.1 q.2 hμ hτ]
    calc α * (μ ^ (-A) * U τ) = μ ^ (-A) * (α * U τ) := by ring
      _ ≤ μ ^ (-A) * G τ q.1 q.2 := mul_le_mul_of_nonneg_left hq hc.le

/-! ## Extents and their scaling -/

/-- Axial separations within a set. -/
def axialDiffs (S : Set (ℝ × ℝ)) : Set ℝ := {x | ∃ p ∈ S, ∃ q ∈ S, x = |p.2 - q.2|}

/-- Axial extent: supremum of axial separations. -/
def axialExtent (S : Set (ℝ × ℝ)) : ℝ := sSup (axialDiffs S)

/-- Radial extent in `s = r²/2`: supremum of `s` over the set. -/
def radialExtent (S : Set (ℝ × ℝ)) : ℝ := sSup (Prod.fst '' S)

theorem axialDiffs_dil {μ d : ℝ} (hμ : 0 < μ) (S : Set (ℝ × ℝ)) :
    axialDiffs (dil μ d '' S) = (μ ^ d) • axialDiffs S := by
  have hpos : 0 < μ ^ d := Real.rpow_pos_of_pos hμ _
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, _, ⟨q, hq, rfl⟩, rfl⟩
    refine Set.mem_smul_set.mpr ⟨|p.2 - q.2|, ⟨p, hp, q, hq, rfl⟩, ?_⟩
    show μ ^ d • |p.2 - q.2| = |μ ^ d * p.2 - μ ^ d * q.2|
    rw [smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hpos]
  · intro hx
    obtain ⟨y, ⟨p, hp, q, hq, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hx
    refine ⟨dil μ d p, ⟨p, hp, rfl⟩, dil μ d q, ⟨q, hq, rfl⟩, ?_⟩
    show μ ^ d • |p.2 - q.2| = |μ ^ d * p.2 - μ ^ d * q.2|
    rw [smul_eq_mul, ← mul_sub, abs_mul, abs_of_pos hpos]

theorem radialValues_dil (μ d : ℝ) (S : Set (ℝ × ℝ)) :
    Prod.fst '' (dil μ d '' S) = μ • (Prod.fst '' S) := by
  ext x
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
    exact Set.mem_smul_set.mpr ⟨p.1, ⟨p, hp, rfl⟩, by rw [smul_eq_mul]; rfl⟩
  · intro hx
    obtain ⟨y, ⟨p, hp, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hx
    exact ⟨dil μ d p, ⟨p, hp, rfl⟩, by rw [smul_eq_mul]; rfl⟩

theorem axialExtent_dil {μ d : ℝ} (hμ : 0 < μ) (S : Set (ℝ × ℝ)) :
    axialExtent (dil μ d '' S) = μ ^ d * axialExtent S := by
  unfold axialExtent
  rw [axialDiffs_dil hμ, Real.sSup_smul_of_nonneg (Real.rpow_pos_of_pos hμ _).le,
    smul_eq_mul]

theorem radialExtent_dil {μ d : ℝ} (hμ : 0 < μ) (S : Set (ℝ × ℝ)) :
    radialExtent (dil μ d '' S) = μ * radialExtent S := by
  unfold radialExtent
  rw [radialValues_dil, Real.sSup_smul_of_nonneg hμ.le, smul_eq_mul]

/-- Level-set extents of a scaling field scale exactly. -/
theorem levelSet_extents {G : ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} {A d α τ μ : ℝ}
    (hG : ScalingField G A d) (hU : ScalingSpeed U A) (hμ : 0 < μ) (hτ : 0 < τ) :
    axialExtent (levelSet G U α (μ * τ)) = μ ^ d * axialExtent (levelSet G U α τ) ∧
      radialExtent (levelSet G U α (μ * τ)) = μ * radialExtent (levelSet G U α τ) := by
  rw [levelSet_dilation hG hU hμ hτ]
  exact ⟨axialExtent_dil hμ _, radialExtent_dil hμ _⟩

/-! ## Exact invariance of the intrinsic transport ratio -/

/-- Transport ratio from the reference speed and the level-set lengths
`ℓ_r = √(2·radialExtent)`, `ℓ_z = axialExtent` (unit viscosity). -/
def intrinsicK (G : ℝ → ℝ → ℝ → ℝ) (U : ℝ → ℝ) (α τ : ℝ) : ℝ :=
  K (U τ) (Real.sqrt (2 * radialExtent (levelSet G U α τ)))
    (axialExtent (levelSet G U α τ)) 1

/-- **Exact invariance for scaling fields.** With `A = 1/2 + h` and
`d = 1/2 - h`, the intrinsic transport ratio is the same at times `τ` and
`μτ`. -/
theorem intrinsicK_invariant {G : ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} {h α τ μ : ℝ}
    (hG : ScalingField G (1 / 2 + h) (1 / 2 - h)) (hU : ScalingSpeed U (1 / 2 + h))
    (hμ : 0 < μ) (hτ : 0 < τ) :
    intrinsicK G U α (μ * τ) = intrinsicK G U α τ := by
  obtain ⟨hz, hr⟩ := levelSet_extents (α := α) hG hU hμ hτ
  unfold intrinsicK
  rw [hz, hr, hU μ τ hμ hτ]
  set Er := radialExtent (levelSet G U α τ)
  set Ez := axialExtent (levelSet G U α τ)
  have hsq : Real.sqrt (2 * (μ * Er)) = Real.sqrt μ * Real.sqrt (2 * Er) := by
    rw [show 2 * (μ * Er) = μ * (2 * Er) by ring, Real.sqrt_mul hμ.le]
  have hs2 : Real.sqrt μ ^ 2 = μ := Real.sq_sqrt hμ.le
  have h2 : μ ^ (-(1 / 2 + h)) * μ = μ ^ (1 / 2 - h) := by
    rw [← Real.rpow_add_one hμ.ne']; congr 1; ring
  have hpos : μ ^ (1 / 2 - h) ≠ 0 := (Real.rpow_pos_of_pos hμ _).ne'
  have key : μ ^ (-(1 / 2 + h)) * μ * (μ ^ (1 / 2 - h))⁻¹ = 1 := by
    rw [h2]; exact mul_inv_cancel₀ hpos
  rw [hsq]
  calc K (μ ^ (-(1 / 2 + h)) * U τ) (Real.sqrt μ * Real.sqrt (2 * Er)) (μ ^ (1 / 2 - h) * Ez) 1
      = (μ ^ (-(1 / 2 + h)) * μ * (μ ^ (1 / 2 - h))⁻¹) *
          K (U τ) (Real.sqrt (2 * Er)) Ez 1 := by
        unfold K
        rw [mul_pow, hs2]
        simp only [div_eq_mul_inv, mul_inv]
        ring
    _ = K (U τ) (Real.sqrt (2 * Er)) Ez 1 := by rw [key, one_mul]

/-- Normalized form: the intrinsic ratio at any time `τ > 0` equals its value
at `τ = 1`. -/
theorem intrinsicK_const {G : ℝ → ℝ → ℝ → ℝ} {U : ℝ → ℝ} {h α τ : ℝ}
    (hG : ScalingField G (1 / 2 + h) (1 / 2 - h)) (hU : ScalingSpeed U (1 / 2 + h))
    (hτ : 0 < τ) :
    intrinsicK G U α τ = intrinsicK G U α 1 := by
  have := intrinsicK_invariant (α := α) hG hU hτ one_pos
  rwa [mul_one] at this

/-! ## The axis speed and leading-profile fields have the scaling law -/

/-- The exact axis speed `j τ^{-A}` scales correctly. -/
theorem axisSpeed_scaling (j A : ℝ) :
    ScalingSpeed (fun τ => j * τ ^ (-A)) A := by
  intro μ τ hμ hτ
  show j * (μ * τ) ^ (-A) = μ ^ (-A) * (j * τ ^ (-A))
  rw [Real.mul_rpow hμ.le hτ.le]
  ring

/-- Leading-profile field built from the upstream similarity coordinates:
`q^{-A} Φ(X, η)`. -/
def profileField (h : ℝ) (Φ : ℝ → ℝ → ℝ) (τ s z : ℝ) : ℝ :=
  SimilarityCoordinates.coordinateQ (2 * h) (τ, z) ^ (-(1 / 2 + h)) *
    Φ (SimilarityCoordinates.coordinateX (2 * h) s (τ, z))
      (SimilarityCoordinates.coordinateEta (2 * h) (τ, z))

/-- **Leading profiles obey the scaling law.** For `0 < h < 1/2`, every
leading-profile field has `G(μτ, μs, μ^D z) = μ^{-A} G(τ, s, z)`. -/
theorem profileField_scaling {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2) (Φ : ℝ → ℝ → ℝ) :
    ScalingField (profileField h Φ) (1 / 2 + h) (1 / 2 - h) := by
  intro μ τ s z hμ hτ
  have hD : (1 / 2 - h : ℝ) = CoordinateAlgebra.D h := rfl
  have hq : 0 < SimilarityCoordinates.coordinateQ (2 * h) (τ, z) :=
    (SimilarityCoordinates.coordinateQ_spec (by linarith) (by linarith)
      (show (0 : ℝ) < (τ, z).1 from hτ)).1
  unfold profileField
  rw [hD, SimilarityHomogeneity.coordinateQ_scale_h hh hh1 hμ hτ,
    SimilarityHomogeneity.coordinateX_scale_h hh hh1 hμ hτ,
    SimilarityHomogeneity.coordinateEta_scale_h hh hh1 hμ hτ,
    Real.mul_rpow hμ.le hq.le]
  ring

/-- **Exact intrinsic invariance for the leading profile.** For every
profile `Φ` and every level `α`, the transport ratio built from the exact axis
speed and the level-set lengths of `q^{-A} Φ(X, η)` is constant in time. -/
theorem profile_intrinsicK_const {h : ℝ} (hh : 0 < h) (hh1 : h < 1 / 2)
    (Φ : ℝ → ℝ → ℝ) (j α : ℝ) {τ : ℝ} (hτ : 0 < τ) :
    intrinsicK (profileField h Φ) (fun τ => j * τ ^ (-(1 / 2 + h))) α τ =
      intrinsicK (profileField h Φ) (fun τ => j * τ ^ (-(1 / 2 + h))) α 1 :=
  intrinsicK_const (profileField_scaling hh hh1 Φ) (axisSpeed_scaling j _) hτ

end GEMLANS.IntrinsicLengths
