import GEMLANS.ScalingDefinitions
import GEMLANS.OpenAIProfileBridge
import GEMLANS.CartesianTwoPointFinalNonzeroBridge
import NavierStokes.R3.ViscosityScaling

/-!
# GEMLA-NS Transport Invariant — Tasks 1R and 1S

Baseline: gemla-ns-invariant @ 84adf9874b035a9b4ec99e2344d81e900d4cbd04 (Task 1Q-M)
Upstream: NavierStokesAndEuler @ f9e8bc5b38b6e212696e8a30e3e91517af887bbd
Toolchain: leanprover/lean4:v4.34.0-rc2

Status: DRAFT, NOT BUILT. No Lean toolchain was available in the drafting
environment. Every upstream and GEMLA name below was checked against the
source trees at the pinned commits; tactic steps may need adjustment.

Part A: algebra (Mathlib only).
Part B: 1R-C witness-anchored exact ratio and 1R-D viscosity independence,
        stated against the actual selected field.
Part C: 1S intrinsic tier (see IntrinsicLengths.lean).
-/

noncomputable section

open Filter Topology

namespace GEMLANS.TransportInvariant

/-! ## Part A — algebraic layer -/

/-- Local name for the GEMLA ratio `U ℓ_r² / (ν ℓ_z)`. -/
def K (U lr lz ν : ℝ) : ℝ := U * lr ^ 2 / (ν * lz)

/-- `K` is definitionally the existing `GEMLANS.transportRatio`. -/
theorem K_eq_transportRatio (U lr lz ν : ℝ) :
    K U lr lz ν = GEMLANS.transportRatio U lr lz ν := rfl

theorem K_pos {U lr lz ν : ℝ} (hU : 0 < U) (hr : 0 < lr) (hz : 0 < lz)
    (hν : 0 < ν) : 0 < K U lr lz ν := by
  unfold K; positivity

/-- **1R-A.** Invariance under `u ↦ a·u(bt, cx)`, `ν ↦ ν b / c²`, `a = b/c`. -/
theorem K_scaling {U lr lz ν b c : ℝ} (hb : b ≠ 0) (hc : c ≠ 0)
    (hz : lz ≠ 0) (hν : ν ≠ 0) :
    K ((b / c) * U) (lr / c) (lz / c) (ν * b / c ^ 2) = K U lr lz ν := by
  unfold K
  field_simp

/-- **1R-A′.** The upstream viscosity family scales speeds and lengths by
`s = √ν` and viscosity by `s²`. -/
theorem K_viscosity_family {U lr lz s : ℝ} (hs : s ≠ 0) (hz : lz ≠ 0) :
    K (s * U) (s * lr) (s * lz) (s ^ 2) = K U lr lz 1 := by
  unfold K
  field_simp

/-- **1R-B.** For `h ≠ 0`, the only dimensionless, τ-neutral monomials
`U^a ℓ_r^b ℓ_z^c ν^d` are powers of `K`. -/
theorem neutral_monomial_unique {h a b c d : ℝ} (hh : h ≠ 0)
    (hL : a + b + c + 2 * d = 0) (hT : -a - d = 0)
    (hτ : -a * (1 / 2 + h) + b / 2 + c * (1 / 2 - h) = 0) :
    b = 2 * a ∧ c = -a ∧ d = -a := by
  have hd : d = -a := by linarith
  have hbc : b + c = a := by linarith
  have hac : h * (a + c) = 0 := by linear_combination -hτ + (1 / 2 : ℝ) * hbc
  have hac' : a + c = 0 := by
    rcases mul_eq_zero.mp hac with h0 | h0
    · exact absurd h0 hh
    · exact h0
  exact ⟨by linarith, by linarith, hd⟩

/-- Exact anisotropic power laws give an exactly constant `K`. -/
theorem K_powerLaw {τ h U₀ R₀ Z₀ ν : ℝ} (hτ : 0 < τ) (hZ : Z₀ ≠ 0)
    (hν : ν ≠ 0) :
    K (U₀ * τ ^ (-(1 / 2 + h))) (R₀ * τ ^ (1 / 2 : ℝ)) (Z₀ * τ ^ (1 / 2 - h)) ν
      = U₀ * R₀ ^ 2 / (ν * Z₀) := by
  unfold K
  have h1 : (τ ^ (1 / 2 : ℝ)) ^ 2 = τ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hτ.le]; norm_num
  have h2 : τ ^ (-(1 / 2 + h)) * τ = τ ^ (1 / 2 - h) := by
    rw [← Real.rpow_add_one hτ.ne']
    congr 1; ring
  have hpos : τ ^ (1 / 2 - h) ≠ 0 := (Real.rpow_pos_of_pos hτ _).ne'
  rw [mul_pow, h1]
  calc U₀ * τ ^ (-(1 / 2 + h)) * (R₀ ^ 2 * τ) / (ν * (Z₀ * τ ^ (1 / 2 - h)))
      = U₀ * R₀ ^ 2 * (τ ^ (-(1 / 2 + h)) * τ) / (ν * Z₀ * τ ^ (1 / 2 - h)) := by ring
    _ = U₀ * R₀ ^ 2 / (ν * Z₀) := by rw [h2]; field_simp

/-- Algebraic core of 1R-C: at `τ = 3Q/4`, `K` does not depend on `Q`. -/
theorem witness_ratio {Q h j ρ : ℝ} (hQ : 0 < Q) :
    K (j * (Q * (3 / 4)) ^ (-(1 / 2 + h))) (ρ * Real.sqrt Q) (Q ^ (1 / 2 - h)) 1
      = j * (4 / 3 : ℝ) ^ (1 / 2 + h) * ρ ^ 2 := by
  unfold K
  have hs : (ρ * Real.sqrt Q) ^ 2 = ρ ^ 2 * Q := by
    rw [mul_pow, Real.sq_sqrt hQ.le]
  have hsplit : (Q * (3 / 4)) ^ (-(1 / 2 + h))
      = Q ^ (-(1 / 2 + h)) * (4 / 3 : ℝ) ^ (1 / 2 + h) := by
    rw [Real.mul_rpow hQ.le (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3 / 4),
      ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3 / 4)]
    norm_num
  have hcancel : Q ^ (-(1 / 2 + h)) * Q = Q ^ (1 / 2 - h) := by
    rw [← Real.rpow_add_one hQ.ne']; congr 1; ring
  have hD : Q ^ (1 / 2 - h) ≠ 0 := (Real.rpow_pos_of_pos hQ _).ne'
  rw [hs, hsplit]
  calc j * (Q ^ (-(1 / 2 + h)) * (4 / 3 : ℝ) ^ (1 / 2 + h)) * (ρ ^ 2 * Q)
        / (1 * Q ^ (1 / 2 - h))
      = j * (4 / 3 : ℝ) ^ (1 / 2 + h) * ρ ^ 2 * (Q ^ (-(1 / 2 + h)) * Q)
        / Q ^ (1 / 2 - h) := by ring
    _ = j * (4 / 3 : ℝ) ^ (1 / 2 + h) * ρ ^ 2 := by rw [hcancel]; field_simp

/-- **Asymptotic tier (draft Proposition 6.1).** If each observable equals
its leading power law times a factor tending to one, `K` tends to the
leading ratio. -/
theorem K_tendsto {ι : Type*} {l : Filter ι} {τ : ι → ℝ} (hτ : ∀ i, 0 < τ i)
    {h U₀ R₀ Z₀ ν : ℝ} {εU εr εz : ι → ℝ}
    (hU : Tendsto εU l (𝓝 1)) (hr : Tendsto εr l (𝓝 1)) (hz : Tendsto εz l (𝓝 1)) :
    Tendsto (fun i => K (U₀ * τ i ^ (-(1 / 2 + h)) * εU i)
        (R₀ * τ i ^ (1 / 2 : ℝ) * εr i) (Z₀ * τ i ^ (1 / 2 - h) * εz i) ν)
      l (𝓝 (U₀ * R₀ ^ 2 / (ν * Z₀))) := by
  have hid : ∀ i, K (U₀ * τ i ^ (-(1 / 2 + h)) * εU i)
      (R₀ * τ i ^ (1 / 2 : ℝ) * εr i) (Z₀ * τ i ^ (1 / 2 - h) * εz i) ν =
      (U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (εU i * εr i ^ 2 * (εz i)⁻¹) := by
    intro i
    have hτi := hτ i
    have h1 : (τ i ^ (1 / 2 : ℝ)) ^ 2 = τ i := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hτi.le]; norm_num
    have h2 : τ i ^ (-(1 / 2 + h)) * τ i = τ i ^ (1 / 2 - h) := by
      rw [← Real.rpow_add_one hτi.ne']; congr 1; ring
    have hpos : τ i ^ (1 / 2 - h) ≠ 0 := (Real.rpow_pos_of_pos hτi _).ne'
    have key : τ i ^ (-(1 / 2 + h)) * τ i * (τ i ^ (1 / 2 - h))⁻¹ = 1 := by
      rw [h2]; exact mul_inv_cancel₀ hpos
    calc K (U₀ * τ i ^ (-(1 / 2 + h)) * εU i)
          (R₀ * τ i ^ (1 / 2 : ℝ) * εr i) (Z₀ * τ i ^ (1 / 2 - h) * εz i) ν
        = (U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (εU i * εr i ^ 2 * (εz i)⁻¹) *
            (τ i ^ (-(1 / 2 + h)) * τ i * (τ i ^ (1 / 2 - h))⁻¹) := by
          unfold K
          rw [mul_pow, mul_pow, h1]
          simp only [div_eq_mul_inv, mul_inv]
          ring
      _ = (U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (εU i * εr i ^ 2 * (εz i)⁻¹) := by
          rw [key, mul_one]
  have hlim : Tendsto (fun i => (U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (εU i * εr i ^ 2 * (εz i)⁻¹))
      l (𝓝 ((U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (1 * 1 ^ 2 * (1 : ℝ)⁻¹))) :=
    tendsto_const_nhds.mul ((hU.mul (hr.pow 2)).mul (hz.inv₀ one_ne_zero))
  have hval : (U₀ * R₀ ^ 2 * ν⁻¹ * Z₀⁻¹) * (1 * 1 ^ 2 * (1 : ℝ)⁻¹) =
      U₀ * R₀ ^ 2 / (ν * Z₀) := by
    rw [div_eq_mul_inv, mul_inv]; ring
  rw [hval] at hlim
  exact hlim.congr (fun i => (hid i).symm)

/-! ## Part B — bridges to the selected field (1R-C, 1R-D) -/

open NavierStokes CorrectionInitialization
open GEMLANS.ExplicitCartesianExteriorWitnessBridge

/-- The field used by Tasks 1Q-K/1Q-M and the field used by Task 1F are the
same term: `LocalScheduleWitness` opens `ActualPrimary` and
`ActualCandidateAssembly`, so both unfold to the same stage sums. -/
theorem selectedVelocity_eq_schedule (a : ℕ → ℕ) :
    LocalAngularGrowth.selectedVelocity a =
      R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
        (LocalScheduleWitness.directSum a) := rfl

/-- The witness time approaches the blow-up time from below. -/
theorem witnessTime_tendsto :
    Tendsto witnessTime (𝓝[>] (0 : ℝ)) (𝓝[<] (1 : ℝ)) := by
  apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
  · have hc : Continuous witnessTime := by unfold witnessTime; fun_prop
    have h0 : witnessTime 0 = 1 := by unfold witnessTime; ring
    have hlim : Tendsto witnessTime (𝓝[>] (0 : ℝ)) (𝓝 (witnessTime 0)) :=
      (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    rwa [h0] at hlim
  · filter_upwards [self_mem_nhdsWithin] with Q hQ
    simp only [Set.mem_Iio, witnessTime]
    linarith [Set.mem_Ioi.mp hQ]

/-- **1R-C (witness-anchored exact tier).** For every admissible selected
schedule, eventually as `Q → 0⁺`: the final selected velocity is nonzero at
both witnesses, and the ratio built from the axis speed at the witness
time, the witness radius `√Q · exteriorRadius`, and the exact witness
separation equals `j (4/3)^A exteriorRadius²` (unit viscosity). Since
`exteriorRadius² = 2 · innerRadius`, the constant is `2 j (4/3)^A innerRadius`. -/
theorem selected_witness_ratio_exact {a : ℕ → ℕ}
    (ha : LocalScheduleWitness.Selected a) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ),
      LocalAngularGrowth.selectedVelocity a (positivePoint Q) ≠ 0 ∧
      LocalAngularGrowth.selectedVelocity a (negativePoint Q) ≠ 0 ∧
      K ‖LocalAngularGrowth.selectedVelocity a (witnessTime Q, 0)‖
        (Real.sqrt Q * ExplicitExteriorRadiusBridge.exteriorRadius)
        (positivePosition Q 2 - negativePosition Q 2) 1
      = ActualPrimary.nominal.axis.j *
          (4 / 3 : ℝ) ^ CoordinateAlgebra.A ActualPrimary.h *
          ExplicitExteriorRadiusBridge.exteriorRadius ^ 2 := by
  -- `Selected a` unfolds to `SelectedSchedule …`; its fifth conjunct is `Tendsto`.
  have htend : Tendsto (fun j => (a j : ℝ)) atTop atTop := by
    unfold LocalScheduleWitness.Selected MixedCandidateWitness.SelectedSchedule at ha
    exact ha.2.2.2.2.1
  have hnz := CartesianTwoPointFinalNonzeroBridge.pair_eventually_final_nonzero htend
  have hamp := witnessTime_tendsto.eventually
    (OpenAIProfileBridge.selected_localized_normalized_amplitude ha)
  filter_upwards [hnz, hamp, self_mem_nhdsWithin] with Q hQnz hQamp hQpos
  refine ⟨hQnz.1, hQnz.2, ?_⟩
  have hQ : (0 : ℝ) < Q := hQpos
  have hτ : 1 - witnessTime Q = Q * (3 / 4) := by unfold witnessTime; ring
  rw [hτ] at hQamp
  -- hQamp : (Q*(3/4))^A * ‖u(witnessTime Q, 0)‖ = j
  have hA : CoordinateAlgebra.A ActualPrimary.h = 1 / 2 + ActualPrimary.h := rfl
  have hDdef : CoordinateAlgebra.D ActualPrimary.h = 1 / 2 - ActualPrimary.h := rfl
  have hQ34 : (0 : ℝ) < Q * (3 / 4) := by linarith
  have hbase : 0 < (Q * (3 / 4)) ^ CoordinateAlgebra.A ActualPrimary.h :=
    Real.rpow_pos_of_pos hQ34 _
  have hn : ‖R3CompactCandidate.velocity (LocalScheduleWitness.potentialSum a)
        (LocalScheduleWitness.directSum a) (witnessTime Q, 0)‖ =
      ActualPrimary.nominal.axis.j /
        (Q * (3 / 4)) ^ CoordinateAlgebra.A ActualPrimary.h :=
    eq_div_of_mul_eq hbase.ne' (by rw [mul_comm]; exact hQamp)
  have hnorm : ‖LocalAngularGrowth.selectedVelocity a (witnessTime Q, 0)‖ =
      ActualPrimary.nominal.axis.j *
        (Q * (3 / 4)) ^ (-(1 / 2 + ActualPrimary.h)) := by
    rw [selectedVelocity_eq_schedule, hn, div_eq_mul_inv,
      ← Real.rpow_neg hQ34.le, hA]
  rw [hnorm, axial_difference, hDdef, hA, mul_comm (Real.sqrt Q)]
  exact witness_ratio hQ

/-- **1R-D (viscosity independence).** On the upstream family
`scaledVelocity ν u = √ν • u(t, (√ν)⁻¹ • x)`, with lengths scaled by `√ν`,
the axis-speed ratio at viscosity `ν` equals the unit-viscosity ratio. -/
theorem axis_ratio_viscosity {ν : ℝ} (hν : 0 < ν)
    (u : NavierStokes.ProblemStatement.VelocityField) (t lr lz : ℝ) (hz : lz ≠ 0) :
    K ‖NavierStokesR3.ViscosityScaling.scaledVelocity ν u (t, 0)‖
        (Real.sqrt ν * lr) (Real.sqrt ν * lz) ν = K ‖u (t, 0)‖ lr lz 1 := by
  have hs : Real.sqrt ν ≠ 0 := (Real.sqrt_pos.mpr hν).ne'
  have hnorm : ‖NavierStokesR3.ViscosityScaling.scaledVelocity ν u (t, 0)‖ =
      Real.sqrt ν * ‖u (t, 0)‖ := by
    simp [NavierStokesR3.ViscosityScaling.scaledVelocity,
      NavierStokesR3.ViscosityScaling.rescale, norm_smul,
      abs_of_nonneg (Real.sqrt_nonneg ν)]
  have key := K_viscosity_family (U := ‖u (t, 0)‖) (lr := lr) hs hz
  rw [Real.sq_sqrt hν.le] at key
  rw [hnorm]
  exact key

/-! ## Part C — 1S intrinsic tier (documented target)

Hypothesis (H1) is largely available upstream:
`NavierStokes.SlowBorelBase.normalized_tangential_bounds` gives, for every
jet order `m`, `‖blownJet m (normalizedSwirl - leadingSwirl)‖ ≤ B q^(2h)`
and the same for the axial slow sum, UNIFORMLY over
`innerBox lo hi = [lo, hi] × [-1, 1]`, `0 < lo`, `0 < q ≤ 1`.
Remaining for (H1):
  (i)   eventual selected = base agreement uniformly on the box
        (Tasks 1Q-H/1Q-I give it at the two witnesses only);
  (ii)  the radial component (`u_r = O(τ^{-1/2})`, relatively O(τ^h));
  (iii) the axis neighborhood `X < lo`, covered by the exact axis formula
        of Task 1E plus continuity.
(H2) template regularity at level α is new work.
Conclusion target: `K(‖u(t,0)‖, ℓ_r^α, ℓ_z^α, 1) → j L_r(α)² / L_z(α)`. -/

end GEMLANS.TransportInvariant
