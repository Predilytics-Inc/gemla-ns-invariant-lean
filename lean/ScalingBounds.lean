import GEMLANS.ScalingDefinitions

/-!
# GEMLA Phase I — first conditional scaling lemmas

These are elementary algebraic lemmas for strictly positive characteristic
quantities. They are not, by themselves, statements about OpenAI's full flow.
The nontrivial work remaining is to link physical profiles and their corrections
to the hypotheses of these lemmas.
-/

namespace GEMLANS

/-- The proposed transport ratio is positive if all characteristics are positive. -/
theorem transportRatio_pos
    {u lr lz nu : ℝ}
    (hu : 0 < u) (hr : 0 < lr) (hz : 0 < lz) (hnu : 0 < nu) :
    0 < transportRatio u lr lz nu := by
  unfold transportRatio
  exact div_pos (mul_pos hu (pow_pos hr 2)) (mul_pos hnu hz)

/-- A two-sided bound follows from *explicit numerator/denominator bounds*.
    Establishing these hypotheses for the paper's specific profiles is future work. -/
theorem transportRatio_bounds
    {u lr lz nu kmin kmax : ℝ}
    (hnu : 0 < nu) (hz : 0 < lz)
    (hlo : kmin * (nu * lz) ≤ u * lr ^ 2)
    (hhi : u * lr ^ 2 ≤ kmax * (nu * lz)) :
    kmin ≤ transportRatio u lr lz nu ∧
    transportRatio u lr lz nu ≤ kmax := by
  have hden : 0 < nu * lz := mul_pos hnu hz
  constructor
  · unfold transportRatio
    exact (le_div_iff₀ hden).2 hlo
  · unfold transportRatio
    exact (div_le_iff₀ hden).2 hhi

/-- An exact ratio is an elementary algebraic consequence of an exact
    multiplicative relation; this does NOT establish physical conservation. -/
theorem transportRatio_eq_of_balance
    {u lr lz nu k : ℝ}
    (hnu : 0 < nu) (hz : 0 < lz)
    (hbalance : u * lr ^ 2 = k * (nu * lz)) :
    transportRatio u lr lz nu = k := by
  have hden : nu * lz ≠ 0 := ne_of_gt (mul_pos hnu hz)
  unfold transportRatio
  rw [hbalance]
  exact (div_eq_iff hden).2 rfl

end GEMLANS
