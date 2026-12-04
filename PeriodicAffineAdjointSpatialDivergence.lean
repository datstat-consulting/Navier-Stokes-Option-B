import AffineAnnularSolenoidalDensity
import AffineLerayAdjointRange
import RootBandedAffineDivergence

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem spatialTranspose_refl_apply (v : Space) :
    spatialTranspose (ContinuousLinearEquiv.refl ℝ Space).toContinuousLinearMap v = v := by
  funext i
  simp [spatialTranspose_apply, basis, Pi.single_apply]

private theorem affineFrameInverseTranspose_refl :
    affineFrameInverseTranspose (ContinuousLinearEquiv.refl ℝ Space) =
      ContinuousLinearEquiv.refl ℂ C³ := by
  let F := ContinuousLinearEquiv.refl ℝ Space
  let D := affineFrameInverseTranspose F
  have hreal (v : Space) : D (complexAffineVelocity v) = complexAffineVelocity v := by
    rw [affineFrameInverseTranspose_apply_real]
    exact congrArg complexAffineVelocity (spatialTranspose_refl_apply v)
  apply ContinuousLinearEquiv.ext
  funext z
  change D z = z
  let r (j : Fin 3) := (z j).re
  let s (j : Fin 3) := (z j).im
  have hsplit : complexAffineVelocity r + Complex.I • complexAffineVelocity s = z := by
    apply PiLp.ext
    intro j
    change ((z j).re : ℂ) + Complex.I * ((z j).im : ℂ) = z j
    rw [mul_comm Complex.I, Complex.re_add_im]
  calc
    D z = D (complexAffineVelocity r + Complex.I • complexAffineVelocity s) := congrArg D hsplit.symm
    _ = complexAffineVelocity r + Complex.I • complexAffineVelocity s := by
      simp only [map_add, map_smul, hreal]
    _ = z := hsplit

private theorem affineSharp_refl_apply (v : Space) :
    affineSharp (ContinuousLinearEquiv.refl ℝ Space) v = v := by
  simpa only [spatialTranspose_refl_apply, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply] using
    (affineSharp_spatialTranspose (ContinuousLinearEquiv.refl ℝ Space) v)

/-- A continuous real readout of a compact-band packet agrees everywhere with
    the canonical spatial reconstruction. -/
theorem cutoffAdjointRealRepresentative_eq_rootBandRealEvaluation
    {K : Set V} (hK : IsCompact K) {w : Packet} (hw : w ∈ packetFourierBand K)
    (Φ : V → C³) (hΦc : Continuous Φ) (hΦ : Φ =ᵐ[vol] (w : V → C³)) :
    (fun x => complexPacketRealVelocity (Φ (chart.symm x))) =
      (fun x => rootBandRealEvaluation K hK x w) := by
  let f (x : V) := complexPacketRealVelocity (Φ x)
  let g (x : V) := rootBandRealEvaluation K hK (chart x) w
  have hf : Continuous f := complexPacketRealVelocity.continuous.comp hΦc
  have hg : Continuous g := (contDiff_rootBandRealEvaluation K hK w).continuous.comp chart.continuous
  have hfg : f = g := (hf.ae_eq_iff_eq vol hg).mp <| by
    filter_upwards [hΦ, ae_rootBandRealEvaluation hK hw] with x hx hreal
    exact (congrArg complexPacketRealVelocity hx).trans hreal
  funext x
  simpa only [f, g, chart.apply_symm_apply] using congrFun hfg (chart.symm x)

/-- The real representative of a compact-band packet fixed by ordinary Leray
    has zero spatial divergence in the chart used for the adjoint test. -/
theorem spatialDivergence_cutoffAdjointRealRepresentative_eq_zero
    {K : Set V} (hK : IsCompact K) {w : Packet} (hw : w ∈ packetFourierBand K)
    (hsol : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) w = w)
    (Φ : V → C³) (hΦc : Continuous Φ) (hΦ : Φ =ᵐ[vol] (w : V → C³))
    (y : Space) :
    spatialDivergence (fun x => complexPacketRealVelocity (Φ (chart.symm x))) y = 0 := by
  have hL : affinePhysicalLeray
      (affineFrameInverseTranspose (ContinuousLinearEquiv.refl ℝ Space)) w = w := by
    rw [affineFrameInverseTranspose_refl, hsol]
  rw [cutoffAdjointRealRepresentative_eq_rootBandRealEvaluation hK hw Φ hΦc hΦ]
  simpa only [affineSharp_refl_apply] using
    (spatialDivergence_affineSharp_rootBandRealEvaluation_eq_zero
      (ContinuousLinearEquiv.refl ℝ Space) hK hw hL y)

private theorem continuous_cutoffAdjointSlice {J : Set ℝ} {Φ : V × ℝ → C³}
    (hΦ : ContinuousOn Φ (univ ×ˢ J)) {t : ℝ} (ht : t ∈ J) :
    Continuous (fun x : V => Φ (x, t)) := by
  apply continuousOn_univ.mp
  exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x, ht⟩)

/-- Compact Fourier support gives smooth spatial slices for the owned adjoint
    representative throughout the active time set. -/
theorem contDiff_projectedCutoffAdjointSlice
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (z : ℝ → Packet) (hz : ∀ τ ∈ J, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ J))
    (hrep : ∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {t : ℝ} (ht : t ∈ J) :
    ContDiff ℝ ∞ (fun x => complexPacketRealVelocity (Φ (chart.symm x, t))) := by
  rw [cutoffAdjointRealRepresentative_eq_rootBandRealEvaluation hK
    (affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht))
    (fun x => Φ (x, t)) (continuous_cutoffAdjointSlice hΦ ht) (hrep t ht)]
  exact contDiff_rootBandRealEvaluation K hK _

/-- The continuous representative of the owned adjoint trajectory after ordinary
    Leray projection has zero spatial divergence on each active time slice. -/
theorem spatialDivergence_projectedCutoffAdjointSlice_eq_zero
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (z : ℝ → Packet) (hz : ∀ τ ∈ J, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ J))
    (hrep : ∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {t : ℝ} (ht : t ∈ J) (y : Space) :
    spatialDivergence (fun x => complexPacketRealVelocity (Φ (chart.symm x, t))) y = 0 := by
  exact spatialDivergence_cutoffAdjointRealRepresentative_eq_zero hK
    (affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht))
    (affinePhysicalLeray_idempotent _ (z t)) (fun x => Φ (x, t))
    (continuous_cutoffAdjointSlice hΦ ht) (hrep t ht) y

end NavierStokes
