import NavierStokes.LocalAngularGrowth

/-!
# GEMLA-NS Final Velocity Nonvanishing Bridge

Phase I - Task 1P-A

Derive nonvanishing of the selected localized angular
velocity from OpenAI's quantitative angular-growth bound.

This proves nonvanishing on the selected physical ray
under a small-error condition.

It does not establish two separated axial points
in the final velocity support.
-/

noncomputable section

open Filter
open scoped Topology

namespace GEMLANS.FinalVelocityNonvanishingBridge

/-- A positive leading amplitude cannot be cancelled
when the approximation error is strictly smaller. -/
theorem nonzero_of_angular_error
    {e0 err v : ℝ}
    (he0 : 0 < e0)
    (herr : |v - e0| ≤ err)
    (hsmall : err < e0) :
    v ≠ 0 := by
  intro hv
  have hbound : e0 ≤ err := by
    simpa [hv, abs_of_pos he0] using herr
  exact (not_le_of_gt hsmall) hbound

/-- OpenAI's angular-growth theorem implies nonzero
selected angular velocity whenever its normalized
error is smaller than its positive leading amplitude. -/
theorem selected_angular_component_nonzero
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ))
      atTop atTop) :
    ∃ e0 C δ : ℝ,
      0 < e0 ∧ 0 < C ∧ 0 < δ ∧ δ ≤ 1 ∧
      ∀ τ : ℝ, 0 < τ → τ < δ →
      C * τ ^ (2 *
        NavierStokes.CorrectionInitialization.ActualPrimary.h) < e0 →
      NavierStokes.LocalAngularGrowth.selectedVelocity a
        (1 - τ,
          NavierStokes.BaseAngularGrowth.ray
            NavierStokes.LocalAngularGrowth.innerRadius τ)
        1 ≠ 0 := by
  obtain ⟨e0, C, δ, he0, hC, hδ, hδ1, hb⟩ :=
    NavierStokes.LocalAngularGrowth.selectedVelocity_angularGrowth ha
  refine ⟨e0, C, δ, he0, hC, hδ, hδ1, ?_⟩
  intro τ hτ hτδ hsmall
  have hnorm :=
    nonzero_of_angular_error he0
      (hb τ hτ hτδ) hsmall
  intro hv
  apply hnorm
  simp [hv]


/-- The selected localized angular velocity is
eventually nonzero along OpenAI's physical ray
as the remaining time approaches zero from above. -/
theorem selected_angular_eventually_nonzero
    {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ))
      atTop atTop) :
    ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ),
      NavierStokes.LocalAngularGrowth.selectedVelocity a
        (1 - τ,
          NavierStokes.BaseAngularGrowth.ray
            NavierStokes.LocalAngularGrowth.innerRadius τ)
        1 ≠ 0 := by
  obtain ⟨e0, C, δ, he0, hC, hδ, hδ1, hb⟩ :=
    selected_angular_component_nonzero ha

  have hh : 0 <
      2 * NavierStokes.CorrectionInitialization.ActualPrimary.h := by
    have hs :=
      NavierStokes.LocalAngularGrowth.selected_exponent_small
    linarith

  have hlim0 :
      Tendsto
        (fun τ : ℝ =>
          τ ^ (2 *
            NavierStokes.CorrectionInitialization.ActualPrimary.h))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    have hc :=
      (Real.continuousAt_rpow_const
        (0 : ℝ)
        (2 *
          NavierStokes.CorrectionInitialization.ActualPrimary.h)
        (Or.inr hh.le)).tendsto
    simpa [Real.zero_rpow hh.ne'] using hc

  have hlim :
      Tendsto
        (fun τ : ℝ =>
          C * τ ^ (2 *
            NavierStokes.CorrectionInitialization.ActualPrimary.h))
        (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hlim0.const_mul C

  have hsmall :
      ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ),
        C * τ ^ (2 *
          NavierStokes.CorrectionInitialization.ActualPrimary.h)
          < e0 :=
    hlim.eventually (eventually_lt_nhds he0)

  have hδsmall :
      ∀ᶠ τ : ℝ in 𝓝 (0 : ℝ), τ < δ :=
    Iio_mem_nhds hδ

  have hpos :
      ∀ᶠ τ : ℝ in 𝓝[>] (0 : ℝ), 0 < τ :=
    self_mem_nhdsWithin

  filter_upwards
    [hsmall.filter_mono nhdsWithin_le_nhds,
     hδsmall.filter_mono nhdsWithin_le_nhds,
     hpos]
    with τ hs hτδ hτpos

  exact hb τ hτpos hτδ hs

end GEMLANS.FinalVelocityNonvanishingBridge