import PeriodicAffineMetricUniformClassGenerator
import AffineEuclideanFrameBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => C³ →L[ℂ] C³
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The generator bound and the scale threshold can be fixed before the
    chart. On every admissible heat-floor chart the resulting adjoint
    acts by the exact diffusion, drift, and affine stretch formula. -/
theorem SolvesOn.exists_periodicAffine_heatFloor_generator
    {T ν E D Rcut Kcut rin rout : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hE : 0 ≤ E) (hD : 0 ≤ D) (hRcut : 0 ≤ Rcut) (hKcut : 0 ≤ Kcut)
    (hrin : 0 < rin) (hrout : 0 ≤ rout)
    {K : Set V} (hK : IsCompact K) (hinner : ∀ ξ ∈ K, rin ≤ ‖ξ‖)
    (houter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ Kcut)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 Rcut)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ cap ≥ (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale : ℝˣ, Λ ≤ (scale : ℝ) →
      ∀ M ≥ 1, M ≤ D * (scale : ℝ) ^ (5 / 9 : ℝ) →
      ∀ a b : ℝ, a ≤ b → ∀ origin : ℝ, ∀ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      SolvesAffineChartOn
        (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
        ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b) →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))
      let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
        (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
          (center t)).comp (F t).toContinuousLinearMap
      letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∃ B Diff : ℝ → Packet →L[ℝ] Packet,
        (∀ t ∈ Icc a b, ‖B t‖ ≤ cap) ∧ ContinuousOn B (Icc a b) ∧
        (∀ t ∈ Icc a b, ∀ v ∈ annularEuclideanSolenoidalBand K,
          (B t).adjoint v ∈ annularEuclideanSolenoidalBand K) ∧
        (∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂(volume : Measure V),
          (𝓕 (Diff t v) : Packet) ξ =
            ((ν * (-affineMetricDiffusionSymbol (euclideanPressureFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ) ∧
        ∀ t v, (B t).adjoint v = Diff t v + P (L
          ((affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineCompactBandDrift hK C (ρ t)).adjoint (L (P v)) -
              (affineFramePacketStretch (F t) (Fprime t)).adjoint (L (P v))))) := by
  obtain ⟨c, hc₀, hstrain⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν.le
  obtain ⟨h, hh₀, hhessian⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := E) hν.le hE
  let h₀ := h * D ^ (7 / 2 : ℝ)
  let jet := c * D ^ (5 / 2 : ℝ) * E
  let E₀ := 1 + ‖chart.symm.toContinuousLinearMap‖ * E * ‖chart.toContinuousLinearMap‖
  let W := ν * ((2 * Real.pi) ^ 2 * rin ^ 2)
  let κ := W / (2 * E₀ ^ 2)
  let Hess := W / (3 * E₀ ^ 2 * (1 + Rcut ^ 2 * Kcut))
  let Λ := max 1 (h₀ / Hess)
  let cap := ν * (2 * Real.pi) ^ 2 * (E₀ * rout) ^ 2 +
    (((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) *
      ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E)) *
    (((9 * (2 * Real.pi) * (Hess * Rcut ^ 2)) * ‖C‖) +
      ‖complexAffineOperator‖ * ((‖spatialTranspose‖ * jet) * (‖spatialTranspose‖ * E)))
  have hh₀' : 0 ≤ h₀ := by dsimp only [h₀]; positivity
  have hjet : 0 ≤ jet := by dsimp only [jet]; positivity
  have hE₀ : 0 < E₀ := by dsimp only [E₀]; positivity
  have hW : 0 < W := by dsimp only [W]; positivity
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  have hHess : 0 < Hess := by dsimp only [Hess]; positivity
  have hcap : 0 ≤ cap := by dsimp only [cap]; positivity
  refine ⟨cap, hcap, Λ, le_max_left _ _, ?_⟩
  intro scale hscale M hM hcut a b hab origin center F hclock hchart hframe ρ Fprime
  let q : ℝ := scale
  have hq₁ : 1 ≤ q := (le_max_left _ _).trans hscale
  have hq : 0 < q := zero_lt_one.trans_le hq₁
  have qpow₁ : q⁻¹ ^ (2 : ℕ) * (q ^ (5 / 9 : ℝ)) ^ (5 / 2 : ℝ) = q ^ (-(11 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    norm_num
  have qpow₂ : q⁻¹ ^ (3 : ℕ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ) = q ^ (-(19 / 18 : ℝ)) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hq.le, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    norm_num
  have hMpow (s : ℝ) (hs : 0 ≤ s) : M ^ s ≤ D ^ s * (q ^ (5 / 9 : ℝ)) ^ s := by
    rw [← Real.mul_rpow hD (by positivity)]
    exact Real.rpow_le_rpow (zero_le_one.trans hM) hcut hs
  have hHessbound : h₀ * q ^ (-(19 / 18 : ℝ)) ≤ Hess := by
    have hpower : q ^ (-(19 / 18 : ℝ)) ≤ q⁻¹ := by
      rw [← Real.rpow_neg_one q]
      exact Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)
    refine (mul_le_mul_of_nonneg_left hpower hh₀').trans ?_
    rw [← div_eq_mul_inv]
    exact (div_le_iff₀ hq).mpr (by
      simpa only [mul_comm] using (div_le_iff₀ hHess).mp ((le_max_right _ _).trans hscale))
  have hphysicalHess (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∈ Metric.closedBall (0 : V) Rcut) :
      ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity q (F t)
        (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t))) y‖ ≤ Hess := by
    calc
      _ ≤ h * (q⁻¹ ^ 3 * M ^ (7 / 2 : ℝ)) :=
        hhessian _ (hclock ht) q hq M hM (F t) (hframe t ht).1 (hframe t ht).2 _ _
      _ ≤ h * (q⁻¹ ^ 3 * (D ^ (7 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (7 / 2 : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMpow _ (by norm_num)) (by positivity)) hh₀
      _ = h₀ * q ^ (-(19 / 18 : ℝ)) := by rw [← qpow₂]; dsimp only [h₀]; ring
      _ ≤ _ := hHessbound
  have hFjet (t : ℝ) (ht : t ∈ Icc a b) : ‖Fprime t‖ ≤ jet := by
    let A := fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t)
    have hA : ‖A‖ ≤ c * M ^ (5 / 2 : ℝ) := (hstrain _ (hclock ht) M hM (center t)).1
    have hprod : ‖A.comp (F t).toContinuousLinearMap‖ ≤ (c * M ^ (5 / 2 : ℝ)) * E :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hA (hframe t ht).1 (norm_nonneg _) (by positivity))
    change ‖q⁻¹ ^ 2 • A.comp (F t).toContinuousLinearMap‖ ≤ jet
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left hprod (sq_nonneg _)).trans ?_
    calc
      _ ≤ q⁻¹ ^ 2 * ((c * (D ^ (5 / 2 : ℝ) * (q ^ (5 / 9 : ℝ)) ^ (5 / 2 : ℝ))) * E) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hMpow _ (by norm_num)) hc₀) hE) (sq_nonneg _)
      _ = jet * q ^ (-(11 / 18 : ℝ)) := by rw [← qpow₁]; dsimp only [jet]; ring
      _ ≤ jet := by
        have hh : q ^ (-(11 / 18 : ℝ)) ≤ 1 := by
          rw [← Real.rpow_zero q]
          exact Real.rpow_le_rpow_of_exponent_le hq₁ (by norm_num)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hh hjet
  have hframe₀ (A : Space ≃L[ℝ] Space) (hA : ‖A.toContinuousLinearMap‖ ≤ E) :
      ‖(euclideanPressureFrame A).toContinuousLinearMap‖ ≤ E₀ := by
    refine (norm_euclideanPressureFrame_le A).trans ?_
    dsimp only [E₀]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hA (norm_nonneg _)) (norm_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hframe_inv (t : ℝ) (ht : t ∈ Icc a b) :
      ‖(euclideanPressureFrame (F t)).symm.toContinuousLinearMap‖ ≤ E₀ := by
    have heq : (euclideanPressureFrame (F t)).symm.toContinuousLinearMap =
        (euclideanPressureFrame (F t).symm).toContinuousLinearMap := by ext x; rfl
    rw [heq]
    exact hframe₀ _ (hframe t ht).2
  have hbudget : (κ + 3 * ((Hess * Rcut ^ 2) * Kcut) / 2) * E₀ ^ 2 ≤ W := by
    let v := Rcut ^ 2 * Kcut
    have hv : 0 ≤ v := by dsimp only [v]; positivity
    have hd₀ : 0 < 1 + v := by linarith
    have hfrac : v / (1 + v) ≤ 1 := (div_le_iff₀ hd₀).mpr (by linarith)
    have hcomp :
        (κ + 3 * ((Hess * Rcut ^ 2) * Kcut) / 2) * E₀ ^ 2 =
          W / 2 + (W / 2) * (v / (1 + v)) := by
      dsimp only [κ, Hess, v]
      field_simp [hE₀.ne', show 1 + Rcut ^ 2 * Kcut ≠ 0 from hd₀.ne']
      <;> ring
    rw [hcomp]
    nlinarith [mul_le_mul_of_nonneg_left hfrac (show 0 ≤ W / 2 from by positivity)]
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L
  obtain ⟨B, Diff, hBcap, hsymbol, hformula, hBc, hInv, _⟩ :=
    hu.exists_periodicLowFrequency_metricDrift_uniformClassGenerator hK hν.le hM hab hκ scale center F
      hclock hchart χ hχ hc hHess.le hRcut hKcut hχ₁ hχ' hsupp hphysicalHess hrin.le hE₀
      (fun t ht => hframe₀ (F t) (hframe t ht).1) hinner hbudget C hC hE₀.le hrout hE hE hjet
      hframe_inv houter (fun t ht => (hframe t ht).1) (fun t ht => (hframe t ht).2) hFjet
  exact ⟨B, Diff, hBcap, hBc, hInv, hsymbol, hformula⟩

end NavierStokes
