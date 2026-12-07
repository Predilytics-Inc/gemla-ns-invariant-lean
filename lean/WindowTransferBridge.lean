import GEMLANS.AxialTwoPointNonvanishingBridge
import GEMLANS.ExplicitExteriorRadiusBridge
import NavierStokes.SimilarityHomogeneity
import NavierStokes.ActualExteriorPrefix
import NavierStokes.SpatialLocalization

/-!
# GEMLA-NS Window Transfer Bridge — Task 1S-d

Uniform selected = base agreement on the inner window

    W = {(R, η) : R²/2 ≤ X_c, |η| ≤ η_c},   X_c = (3/4)·activeLeft,  η_c = 19/20,

at every physical scale `Q` below an explicit threshold. The window point
with chart radius `R` and axial similarity coordinate `η` is

    t = 1 - Q (1 - η²),   x = (√Q R) e₀ + (Q^D η) e₂,

whose similarity coordinates are exactly `q = Q`, `X = R²/2`, `η`. The window
stays strictly inside the inner exterior (`X_c < activeLeft`, `η_c < 1`), where
Task 1Q-B (`selectedVelocity_eq_base_at_exterior`) applies; it contains both
1Q witnesses as interior points (`X = innerRadius = activeLeft/2`, `η = ±1/2`).

This generalizes Tasks 1Q-H1 to 1Q-H4 and 1Q-I from two points to the window.
-/

noncomputable section

open Filter
open scoped Topology
open NavierStokes
open NavierStokes.ProblemStatement

namespace GEMLANS.WindowTransferBridge

open CorrectionInitialization

/-! ## Window constants and points -/

/-- Radial edge of the window in the similarity coordinate `X`. -/
def Xc : ℝ := 3 / 4 * NominalConeAssembly.activeLeft ActualPrimary.nominal

/-- Axial edge of the window in the similarity coordinate `η`. -/
def ηc : ℝ := 19 / 20

theorem activeLeft_pos : 0 < NominalConeAssembly.activeLeft ActualPrimary.nominal :=
  NominalConeAssembly.activeLeft_pos ActualPrimary.nominal

theorem Xc_lt_activeLeft : Xc < NominalConeAssembly.activeLeft ActualPrimary.nominal := by
  unfold Xc; linarith [activeLeft_pos]

theorem h_pos : 0 < ActualPrimary.h := ActualPrimary.outgoing.data.h_pos

theorem h_lt_half : ActualPrimary.h < 1 / 2 := ActualPrimary.outgoing.data.h_lt_half

theorem D_pos : 0 < CoordinateAlgebra.D ActualPrimary.h := CoordinateAlgebra.D_pos h_lt_half

/-- Chart point `(R, (η, 1 - η²))` (upstream order `(R, (Z, T))`). -/
def windowChart (R η : ℝ) : SimilarityHomogeneity.ChartPoint := (R, (η, 1 - η ^ 2))

/-- Spatial position of the window point. -/
def windowPosition (Q R η : ℝ) : Space :=
  (Real.sqrt Q * R) • coordinateVector 0 +
    (Q ^ CoordinateAlgebra.D ActualPrimary.h * η) • coordinateVector 2

/-- Spacetime window point. -/
def windowPoint (Q R η : ℝ) : SpaceTime := (1 - Q * (1 - η ^ 2), windowPosition Q R η)

/-! ## Similarity coordinates of window points -/

theorem one_sub_sq_pos {η : ℝ} (hη : |η| < 1) : 0 < 1 - η ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_lt.mp hη
  nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 - η) (by linarith : (0 : ℝ) < 1 + η)]

/-- The window chart point has unit normalized scale. -/
theorem windowChart_Q_eq_one {η : ℝ} (hη : |η| < 1) (R : ℝ) :
    SimilarityHomogeneity.chartQ ActualPrimary.h (windowChart R η) = 1 := by
  have hq : (1 : ℝ) =
      SimilarityCoordinates.coordinateQ (2 * ActualPrimary.h) (1 - η ^ 2, η) := by
    apply SimilarityCoordinates.eq_coordinateQ (by linarith [h_pos]) (by linarith [h_lt_half])
      (one_sub_sq_pos hη) one_pos
    simp [SimilarityCoordinates.forwardScalar]
  simpa [SimilarityHomogeneity.chartQ, windowChart] using hq.symm

theorem chart_physicalQ_eq {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    SimilarityProfile.q ActualPrimary.h
      (SimilarityHomogeneity.chartToPhysical ActualPrimary.h Q (windowChart R η)) = Q := by
  rw [SimilarityHomogeneity.q_chartToPhysical h_pos h_lt_half hQ
    (show 0 < (windowChart R η).2.2 from one_sub_sq_pos hη),
    windowChart_Q_eq_one hη]
  ring

theorem chart_physicalX_eq {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    SimilarityProfile.X ActualPrimary.h
      (SimilarityHomogeneity.chartToPhysical ActualPrimary.h Q (windowChart R η)) =
      R ^ 2 / 2 := by
  rw [SimilarityHomogeneity.X_chartToPhysical h_pos h_lt_half hQ
    (show 0 < (windowChart R η).2.2 from one_sub_sq_pos hη)]
  change (R ^ 2 / 2) / SimilarityHomogeneity.chartQ ActualPrimary.h (windowChart R η) =
    R ^ 2 / 2
  rw [windowChart_Q_eq_one hη, div_one]

theorem windowPosition_radialEnergy {Q : ℝ} (hQ : 0 ≤ Q) (R η : ℝ) :
    AxisymmetricFields.radialEnergy (windowPosition Q R η) = Q * R ^ 2 / 2 := by
  simp [AxisymmetricFields.radialEnergy, windowPosition, coordinateVector,
    mul_pow, Real.sq_sqrt hQ]

theorem windowPosition_axial (Q R η : ℝ) :
    windowPosition Q R η 2 = Q ^ CoordinateAlgebra.D ActualPrimary.h * η := by
  simp [windowPosition, coordinateVector]

/-- The Cartesian window point is the upstream chart point. -/
theorem window_profile_eq_chart {Q : ℝ} (hQ : 0 ≤ Q) (R η : ℝ) :
    AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2 =
      SimilarityHomogeneity.chartToPhysical ActualPrimary.h Q (windowChart R η) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · change AxisymmetricFields.radialEnergy (windowPosition Q R η) = Q * (R ^ 2 / 2)
      rw [windowPosition_radialEnergy hQ]
      ring
    · change windowPosition Q R η 2 = Q ^ CoordinateAlgebra.D ActualPrimary.h * η
      exact windowPosition_axial Q R η

theorem window_physicalQ {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    PhysicalWaveSum.physicalQ ActualPrimary.h (windowPoint Q R η) = Q := by
  change SimilarityProfile.q ActualPrimary.h
    (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) = Q
  rw [window_profile_eq_chart hQ.le, chart_physicalQ_eq hQ hη]

theorem window_physicalX {Q η : ℝ} (hQ : 0 < Q) (hη : |η| < 1) (R : ℝ) :
    SimilarityProfile.X ActualPrimary.h
      (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) =
      R ^ 2 / 2 := by
  rw [window_profile_eq_chart hQ.le, chart_physicalX_eq hQ hη]

/-! ## The four transfer conditions -/

/-- Exterior-domain membership: preterminal, small scale, outside the active band. -/
theorem window_exterior {Nr : ℕ} {Q R η : ℝ} (hQ : 0 < Q)
    (hQs : Q < ChartScales.Q Nr) (hη : |η| < 1)
    (hX : R ^ 2 / 2 < NominalConeAssembly.activeLeft ActualPrimary.nominal) :
    windowPoint Q R η ∈ ActualExteriorPrefix.exteriorDomain Nr := by
  apply ActualExteriorPrefix.mem_exteriorDomain.mpr
  refine ⟨?_, ?_, ?_⟩
  · change 1 - Q * (1 - η ^ 2) < 1
    linarith [mul_pos hQ (one_sub_sq_pos hη)]
  · rw [window_physicalQ hQ hη]
    exact hQs
  · intro hactive
    have hr : (SlowBorelBase.cartesianChart ActualPrimary.h (windowPoint Q R η)).2.1 =
        R ^ 2 / 2 := by
      change SimilarityProfile.X ActualPrimary.h
        (AxisymmetricFields.profilePoint (windowPoint Q R η).1 (windowPoint Q R η).2) =
        R ^ 2 / 2
      exact window_physicalX hQ hη R
    change (SlowBorelBase.cartesianChart ActualPrimary.h (windowPoint Q R η)).2.1 ∈
        Set.Icc (NominalConeAssembly.activeLeft ActualPrimary.nominal)
          (NominalConeAssembly.activeRight ActualPrimary.nominal) at hactive
    rw [hr] at hactive
    exact (not_le_of_gt hX) hactive.1

/-- Plateau membership for small radial and axial extent. -/
theorem window_mem_plateau {Q R η : ℝ} (hQ : 0 ≤ Q) (hr : Q * R ^ 2 < 1 / 32)
    (hz : Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| < 1 / 8) :
    windowPosition Q R η ∈ SpatialLocalization.plateau := by
  have hrad : SpatialLocalization.radialSquare (windowPosition Q R η) = Q * R ^ 2 := by
    simp [SpatialLocalization.radialSquare, windowPosition, coordinateVector,
      mul_pow, Real.sq_sqrt hQ]
  have hax : |windowPosition Q R η 2| = Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| := by
    rw [windowPosition_axial, abs_mul, abs_of_nonneg (Real.rpow_nonneg hQ _)]
  refine ⟨?_, ?_⟩
  · rw [hrad]; exact hr
  · rw [hax]; exact hz

/-- Late time. -/
theorem window_time {Q R η : ℝ} (hQ : 0 ≤ Q) (hQ4 : Q ≤ 1 / 4) :
    3 / 4 ≤ (windowPoint Q R η).1 := by
  change 3 / 4 ≤ 1 - Q * (1 - η ^ 2)
  nlinarith [mul_nonneg hQ (sq_nonneg η)]

/-- Zeroth-stage cutoff. -/
theorem window_cutoff {a : ℕ → ℕ} {Q R η : ℝ} (hQ : 0 < Q) (hη : |η| < 1)
    (hsmall : |(a 0 : ℝ) * Q| < 1 / 2) :
    |(a 0 : ℝ) * PhysicalWaveSum.physicalQ ActualPrimary.h (windowPoint Q R η)| < 1 / 2 := by
  rw [window_physicalQ hQ hη]
  exact hsmall

/-! ## Uniform selected = base agreement on the window -/

/-- **Task 1S-d.** For every admissible selected sequence, there is a scale
threshold below which the final selected velocity equals the slow base at every
point of the window `R²/2 ≤ X_c`, `|η| ≤ η_c`. -/
theorem window_eventually_selected_eq_base {a : ℕ → ℕ}
    (ha : Tendsto (fun j => (a j : ℝ)) atTop atTop) :
    ∀ᶠ Q : ℝ in 𝓝[>] (0 : ℝ), ∀ R η : ℝ, R ^ 2 / 2 ≤ Xc → |η| ≤ ηc →
      LocalAngularGrowth.selectedVelocity a (windowPoint Q R η) =
        FinalSlowBase.velocity ActualPrimary.certificate ActualPrimary.modulation
          ActualPrimary.upper ActualCandidateConstruction.selectedBudget
          (windowPoint Q R η) := by
  set Nr := ActualCandidateConstruction.residualBand
    ActualCandidateConstruction.selectedBudget ActualCandidateConstruction.selectedThreshold
  have hscale : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q < ChartScales.Q Nr :=
    Iio_mem_nhds (ChartScales.Q_pos Nr)
  have htime : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q < 1 / 4 := Iio_mem_nhds (by norm_num)
  have hcut : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), |(a 0 : ℝ) * Q| < 1 / 2 := by
    have hc : ContinuousAt (fun Q : ℝ => |(a 0 : ℝ) * Q|) (0 : ℝ) :=
      (continuousAt_const.mul continuousAt_id).abs
    have hlim : Tendsto (fun Q : ℝ => |(a 0 : ℝ) * Q|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  have hrad : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q * (2 * Xc) < 1 / 32 := by
    have hc : ContinuousAt (fun Q : ℝ => Q * (2 * Xc)) (0 : ℝ) :=
      continuousAt_id.mul continuousAt_const
    have hlim : Tendsto (fun Q : ℝ => Q * (2 * Xc)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  have hax : ∀ᶠ Q : ℝ in 𝓝 (0 : ℝ), Q ^ CoordinateAlgebra.D ActualPrimary.h < 1 / 8 := by
    have hc := (Real.continuousAt_rpow_const (0 : ℝ) (CoordinateAlgebra.D ActualPrimary.h)
      (Or.inr D_pos.le)).tendsto
    have hlim : Tendsto (fun Q : ℝ => Q ^ CoordinateAlgebra.D ActualPrimary.h)
        (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow D_pos.ne'] using hc
    exact hlim.eventually (eventually_lt_nhds (by norm_num))
  filter_upwards [hscale.filter_mono nhdsWithin_le_nhds, htime.filter_mono nhdsWithin_le_nhds,
    hcut.filter_mono nhdsWithin_le_nhds, hrad.filter_mono nhdsWithin_le_nhds,
    hax.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
    with Q hQs hQ4 hQc hQr hQa hQpos R η hR hη
  have hQ : (0 : ℝ) < Q := hQpos
  have hη1 : |η| < 1 := by unfold ηc at hη; linarith
  have hX : R ^ 2 / 2 < NominalConeAssembly.activeLeft ActualPrimary.nominal :=
    lt_of_le_of_lt hR Xc_lt_activeLeft
  have hRsq : Q * R ^ 2 < 1 / 32 := by
    have : Q * R ^ 2 ≤ Q * (2 * Xc) :=
      mul_le_mul_of_nonneg_left (by linarith) hQ.le
    linarith
  have hz : Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| < 1 / 8 := by
    have hpow : 0 ≤ Q ^ CoordinateAlgebra.D ActualPrimary.h := Real.rpow_nonneg hQ.le _
    have : Q ^ CoordinateAlgebra.D ActualPrimary.h * |η| ≤
        Q ^ CoordinateAlgebra.D ActualPrimary.h * 1 :=
      mul_le_mul_of_nonneg_left hη1.le hpow
    linarith
  exact AxialTwoPointNonvanishingBridge.selectedVelocity_eq_base_at_exterior ha
    (window_exterior hQ hQs hη1 hX) (window_cutoff (R := R) hQ hη1 hQc)
    (window_time (R := R) (η := η) hQ.le hQ4.le) (window_mem_plateau hQ.le hRsq hz)

/-- The 1Q witnesses lie inside the window. -/
theorem witnesses_in_window :
    ExplicitExteriorRadiusBridge.exteriorRadius ^ 2 / 2 ≤ Xc ∧ |(1 / 2 : ℝ)| ≤ ηc ∧
      |(-1 / 2 : ℝ)| ≤ ηc := by
  refine ⟨?_, by norm_num [ηc], by norm_num [ηc]⟩
  rw [ExplicitExteriorRadiusBridge.exteriorRadius_squared]
  unfold LocalAngularGrowth.innerRadius Xc
  linarith [activeLeft_pos]

end GEMLANS.WindowTransferBridge
