import GEMLANS.TransportInvariant

/-!
# GEMLA Persistence Law — the cross-domain scaling identity

A domain-independent statement. Let four positive observables follow power
laws along an evolution variable `s > 0`:

    v = V₀ s^a,   ℓ_⊥ = L₀ s^b,   ℓ_∥ = P₀ s^c,   𝒟 = D₀ s^d.

The K-type ratio `K = v ℓ_⊥² / (𝒟 ℓ_∥)` then equals
`(V₀ L₀² / (D₀ P₀)) · s^(a + 2b − c − d)`, and it is independent of `s`
exactly when

    a + 2b − c − d = 0.

1. `Kpow_eq`: the closed form.
2. `persistence_law`: `K` is constant in `s` iff `a + 2b − c − d = 0`.
3. `required_diffusivity_exponent`: persistence iff `d = a + 2b − c` (the
   falsifiable prediction for the transport coefficient).
4. `navierStokes_instance`: the exponents `a = −(1/2 + h)`, `b = 1/2`,
   `c = 1/2 − h`, `d = 0` satisfy the law for every `h`.

The law concerns exponents only. It says nothing about the limiting value of
`K`, which depends on the prefactors of each system.
-/

noncomputable section

namespace GEMLANS.PersistenceLaw

/-- The K-type ratio for power-law observables. -/
def Kpow (V0 L0 P0 D0 a b c d s : ℝ) : ℝ :=
  V0 * s ^ a * (L0 * s ^ b) ^ 2 / (D0 * s ^ d * (P0 * s ^ c))

theorem Kpow_eq {V0 L0 P0 D0 a b c d s : ℝ} (hs : 0 < s) (hP : P0 ≠ 0) (hD : D0 ≠ 0) :
    Kpow V0 L0 P0 D0 a b c d s = V0 * L0 ^ 2 / (D0 * P0) * s ^ (a + 2 * b - c - d) := by
  have h2 : (s ^ b) ^ 2 = s ^ (2 * b) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs.le]
    congr 1
    push_cast
    ring
  have e : s ^ (a + 2 * b - c - d) = s ^ a * s ^ (2 * b) / (s ^ c * s ^ d) := by
    rw [Real.rpow_sub hs, Real.rpow_sub hs, Real.rpow_add hs, div_div]
  have hsc : s ^ c ≠ 0 := (Real.rpow_pos_of_pos hs c).ne'
  have hsd : s ^ d ≠ 0 := (Real.rpow_pos_of_pos hs d).ne'
  unfold Kpow
  rw [mul_pow, h2, e]
  field_simp

/-- **Persistence law.** With positive prefactors, the K-type ratio is
independent of the evolution variable iff `a + 2b − c − d = 0`. -/
theorem persistence_law {V0 L0 P0 D0 a b c d : ℝ}
    (hV : 0 < V0) (hL : 0 < L0) (hP : 0 < P0) (hD : 0 < D0) :
    (∀ s : ℝ, 0 < s → Kpow V0 L0 P0 D0 a b c d s = Kpow V0 L0 P0 D0 a b c d 1) ↔
      a + 2 * b - c - d = 0 := by
  have hC : 0 < V0 * L0 ^ 2 / (D0 * P0) := div_pos (mul_pos hV (pow_pos hL 2)) (mul_pos hD hP)
  constructor
  · intro h
    have h2 := h 2 (by norm_num)
    rw [Kpow_eq (by norm_num) hP.ne' hD.ne', Kpow_eq one_pos hP.ne' hD.ne', Real.one_rpow] at h2
    have hpow : (2 : ℝ) ^ (a + 2 * b - c - d) = 1 := mul_left_cancel₀ hC.ne' h2
    have hlog := congrArg Real.log hpow
    rw [Real.log_rpow (by norm_num), Real.log_one] at hlog
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (mul_eq_zero.mp hlog).resolve_right hl2.ne'
  · intro h s hs
    rw [Kpow_eq hs hP.ne' hD.ne', Kpow_eq one_pos hP.ne' hD.ne', h, Real.rpow_zero,
      Real.rpow_zero]

/-- The exponent the transport coefficient must have for persistence. -/
theorem required_diffusivity_exponent {V0 L0 P0 D0 a b c d : ℝ}
    (hV : 0 < V0) (hL : 0 < L0) (hP : 0 < P0) (hD : 0 < D0) :
    (∀ s : ℝ, 0 < s → Kpow V0 L0 P0 D0 a b c d s = Kpow V0 L0 P0 D0 a b c d 1) ↔
      d = a + 2 * b - c := by
  rw [persistence_law hV hL hP hD]
  constructor <;> intro h <;> linarith

/-- The Navier–Stokes exponents satisfy the law for every `h`. -/
theorem navierStokes_instance (h : ℝ) :
    -(1 / 2 + h) + 2 * (1 / 2 : ℝ) - (1 / 2 - h) - 0 = 0 := by ring

end GEMLANS.PersistenceLaw
