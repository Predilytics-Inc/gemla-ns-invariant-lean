import GEMLANS.RadialSlopeBridge

/-!
# GEMLA-NS Natural Identification Bridge — Task 1S-g3b

On the entrance region `0 ≤ X ≤ 4/Λ` (which contains the window `X ≤ X_c = 3/Λ`),
the actual leading axial coefficient equals the natural entrance axial profile:

    dd.axial 0 (X, η) = U_nat(X, η),   |η| ≤ 1.

Chain (all upstream):
1. `EntranceAlignedBase.modulated_zero_fields`: the leading axial coefficient is
   the modulated profile's `U`.
2. `ModulatedProfileAssembly.Witness.finiteModification`: the modulated profile
   agrees with the nominal profile for `X ≤ lo`, where `lo` is the modulation's
   left end and `4/Λ < lo` (`LoopData.after_initial`).
3. The nominal profile's `U` is the controls' `U` (definition of
   `extendedProfiles`).
4. `Controls.physical_before_Xi`: the controls' `U` equals the seed `U` for
   `X ≤ Xi = 110`; `Controls.activation_collar_le_Xi` gives `4/Λ ≤ Xi`.
5. `Controls.seed_initial`: the seed `U` equals the natural entrance `U` for
   `X ≤ 4/Λ`.

With Task 1S-g3a this transfers the radial-slope bound at `(0, 7/10)` to the
actual leading coefficient.
-/

noncomputable section

open Filter Set
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.NaturalIdentificationBridge

open CorrectionInitialization
open WindowTransferBridge
open WindowProfileBoundBridge
open AxisLevelBridge
open RadialSlopeBridge

theorem four_div_le_Xi : 4 / stage.scale ≤ NominalProfile.Xi := by
  have h := ActualPrimary.nominal.controls.activation_collar_le_Xi
  have hw := ActualPrimary.nominal.controls.referenceWidth_pos
  have hpos : 0 ≤ 4 / stage.scale := (div_pos (by norm_num) stage.scale_pos).le
  have hexp : 1 ≤ Real.exp ActualPrimary.nominal.controls.referenceWidth :=
    Real.one_le_exp hw.le
  calc 4 / stage.scale ≤ 4 / stage.scale * Real.exp ActualPrimary.nominal.controls.referenceWidth :=
        le_mul_of_one_le_right hpos hexp
    _ ≤ NominalProfile.Xi := h

/-- **Identification on the entrance region.** -/
theorem axial_eq_natural {X η : ℝ} (hX : 0 ≤ X) (hX4 : X ≤ 4 / stage.scale) (hη : |η| ≤ 1) :
    dd.axial 0 (X, η) = Unat (X, η) := by
  have h1 := (EntranceAlignedBase.modulated_zero_fields ActualPrimary.certificate
    ActualPrimary.modulation (p := (X, η)) hX hη).2.1
  have hlo : X ≤ ActualPrimary.profile.loop.modulation.left :=
    hX4.trans ActualPrimary.profile.loop.after_initial.le
  have heS : η ∈ ActualPrimary.modulation.slowParameters :=
    ActualPrimary.modulation.finiteModification.contains (abs_le.mp hη)
  have h2 := (ActualPrimary.modulation.finiteModification.fields (X, η) hX heS
    (Or.inl hlo)).2
  have hXi : X ≤ NominalProfile.Xi := hX4.trans four_div_le_Xi
  have h3 := (ActualPrimary.nominal.controls.physical_before_Xi ActualPrimary.nominal.separated
    (p := (X, η)) hXi).1
  have h4 := (ActualPrimary.nominal.controls.seed_initial (p := (X, η)) hX4).2
  exact h1.trans (h2.trans (h3.trans h4))

/-- `X_c ≤ 4/Λ`: the window lies in the entrance region. -/
theorem Xc_le_entrance : Xc ≤ 4 / stage.scale := by
  have hpos : 0 < 4 / stage.scale := div_pos (by norm_num) stage.scale_pos
  have h : NominalConeAssembly.activeLeft ActualPrimary.nominal = 4 / stage.scale := rfl
  unfold Xc
  rw [h]
  linarith

/-- **Identification on the window.** -/
theorem window_axial_eq_natural {X η : ℝ} (hX : 0 ≤ X) (hXc : X ≤ Xc) (hη : |η| ≤ 1) :
    dd.axial 0 (X, η) = Unat (X, η) :=
  axial_eq_natural hX (hXc.trans Xc_le_entrance) hη

/-- The two functions agree on the radial segment `[0, 4/Λ]` at height `7/10`. -/
theorem eqOn_reference_segment :
    EqOn (fun X => dd.axial 0 (X, 7 / 10)) (fun X => Unat (X, 7 / 10))
      (Icc 0 (4 / stage.scale)) := fun _ hX =>
  axial_eq_natural hX.1 hX.2 (by norm_num)

end GEMLANS.NaturalIdentificationBridge
