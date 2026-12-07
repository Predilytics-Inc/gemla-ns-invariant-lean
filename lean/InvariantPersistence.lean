import Mathlib

noncomputable section

namespace GEMLANS.InvariantPersistence

/--
Candidate dimensionless Navier-Stokes transport ratio.

Uz: characteristic axial velocity
lr: characteristic radial length
lz: characteristic axial length
nu: kinematic viscosity

This definition does not assert invariance.
-/
def transportRatio
    (Uz lr lz nu : ℝ) : ℝ :=
  Uz * lr ^ 2 / (nu * lz)

/--
The candidate transport ratio is strictly positive
when all four input quantities are positive.
-/
theorem transportRatio_pos
    {Uz lr lz nu : ℝ}
    (hUz : 0 < Uz)
    (hlr : 0 < lr)
    (hlz : 0 < lz)
    (hnu : 0 < nu) :
    0 < transportRatio Uz lr lz nu := by
  unfold transportRatio
  apply div_pos
  · exact mul_pos hUz (pow_pos hlr 2)
  · exact mul_pos hnu hlz

end GEMLANS.InvariantPersistence