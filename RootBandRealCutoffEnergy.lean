import RootBandRealSpatialJets
import RootBandedAffineDivergence
import RootBandedPacketMomentum
import AffineCutoffEnergyBalance

open MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem continuous_slice_of_continuousOn_strip
    {E : Type*} [TopologicalSpace E] {J : Set ℝ} {g : Spacetime → E}
    (hg : ContinuousOn g (univ ×ˢ J)) {t : ℝ} (ht : t ∈ J) : Continuous (fun x => g (x, t)) := by
  rw [← continuousOn_univ]
  exact hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun _ _ => ⟨mem_univ _, ht⟩)

set_option maxHeartbeats 2000000 in
/-- The real velocity recovered from the compact-band affine Leray packet
    satisfies the cutoff energy identity on a strip of exact momentum.
    The advecting velocity is the affine sharp of the same field. -/
theorem affineCutoffEnergy_balance_of_rootBandRealVelocity
    {a b ν γ : ℝ} (hab : a ≤ b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) (u : ℝ → Packet)
    (hu : ContinuousOn u (Icc a b)) (hBand : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hLeray : ∀ t ∈ Icc a b, affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t)
    (R : Velocity) (p : Pressure) :
    let J := Icc a b
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    ContinuousOn R (univ ×ˢ J) →
    ContinuousOn p (univ ×ˢ J) →
    ContinuousOn (spatialPressureGradient p) (univ ×ˢ J) →
    (∀ t ∈ J, ContDiff ℝ ∞ (fun x => p (x, t))) →
    (∀ t ∈ J, ∀ x, HasDerivWithinAt (fun r => w (x, r))
      (spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t))) +
        (ν • affineDiffusion (F t) w (x, t) - spatialFDeriv w (x, t) (v (x, t)) -
          γ • spatialPressureGradient p (x, t) + R (x, t))) J t) →
    affineCutoffEnergy χ F w b +
      ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
      affineCutoffEnergy χ F w a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
        (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν γ (x, t)) := by
  intro J w v hR hp hpGrad hpSlice hMomentum
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  obtain ⟨hw, hwGrad, hwDiff, hwSlice⟩ := rootBandRealVelocity_spatialJets_on_strip hK u hu hBand F hInv
  have hSharp : ContinuousOn (fun t => affineSharp (F t)) J :=
    hInv.clm_comp (spatialTranspose.continuous.comp_continuousOn hInv)
  have hv : ContinuousOn v (univ ×ˢ J) :=
    (hSharp.comp continuous_snd.continuousOn (fun _ hz => hz.2)).clm_apply hw
  have hvSlice (t : ℝ) (ht : t ∈ J) : ContDiff ℝ ∞ (fun x => v (x, t)) :=
    (affineSharp (F t)).contDiff.comp (hwSlice t ht)
  have hdiv (t : ℝ) (ht : t ∈ J) (x : Space) :
      spatialDivergence (fun y => affineSharp (F t) (w (y, t))) x = 0 := by
    simpa only [w, rootBandRealVelocity] using
      @spatialDivergence_affineSharp_rootBandRealEvaluation_eq_zero (F t) K hK (u t)
        (hBand t ht) (hLeray t ht) x
  exact affineCutoffEnergy_balance_of_spatiallySmoothFields hab hχ hχc
    hw hwGrad hwDiff hwSlice hv hvSlice hR hp hpGrad hpSlice hF
    (fun t ht x => hdiv t ht x) hdiv hMomentum

set_option maxHeartbeats 1500000 in
/-- The cutoff energy identity follows from the almost-everywhere
    signed packet equation on a closed strip. The spatial evaluation lifts
    that equation to the physical time derivative used in the energy test. -/
theorem affineCutoffEnergy_balance_of_rootBandRealPacketMomentum
    {a b ν γ : ℝ} (hab : a < b) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) (u du : ℝ → Packet)
    (hdu : ∀ t ∈ Icc a b, HasDerivWithinAt u (du t) (Icc a b) t)
    (hBand : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hLeray : ∀ t ∈ Icc a b, affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t)
    (R : Velocity) (p : Pressure) :
    let J := Icc a b
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let rhs (x : Space) (t : ℝ) :=
      spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t))) +
        (ν • affineDiffusion (F t) w (x, t) - spatialFDeriv w (x, t) (v (x, t)) -
          γ • spatialPressureGradient p (x, t) + R (x, t))
    ContinuousOn R (univ ×ˢ J) →
    ContinuousOn p (univ ×ˢ J) →
    ContinuousOn (spatialPressureGradient p) (univ ×ˢ J) →
    (∀ t ∈ J, ContDiff ℝ ∞ (fun x => p (x, t))) →
    (∀ t ∈ J, ∀ᵐ x ∂(volume : Measure V), rootPacketRealProjection (du t) x =
      complexAffineVelocity (rhs (chart x) t)) →
    affineCutoffEnergy χ F w b +
      ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)) =
      affineCutoffEnergy χ F w a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
        (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F w v p ν γ (x, t)) := by
  intro J w v rhs hR hp hpGrad hpSlice hEq
  have hu : ContinuousOn u J := fun t ht => (hdu t ht).continuousWithinAt
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  obtain ⟨hw, hwGrad, hwDiff, _⟩ := rootBandRealVelocity_spatialJets_on_strip hK u hu hBand F hInv
  refine affineCutoffEnergy_balance_of_rootBandRealVelocity hab.le hχ hχc hK u hu hBand F F' hF hLeray R p
    hR hp hpGrad hpSlice ?_
  intro t ht
  have hwt : Continuous (fun x => w (x, t)) := continuous_slice_of_continuousOn_strip hw ht
  have hvt : Continuous (fun x => v (x, t)) := (affineSharp (F t)).continuous.comp hwt
  have hConv : Continuous (fun x => spatialFDeriv w (x, t) (v (x, t))) :=
    (continuous_slice_of_continuousOn_strip hwGrad ht).clm_apply hvt
  have hStretch : Continuous (fun x => spatialTranspose (F' t)
      (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t)))) :=
    (spatialTranspose (F' t)).continuous.comp ((spatialTranspose (F t).symm.toContinuousLinearMap).continuous.comp hwt)
  have hDynamics := ((((continuous_slice_of_continuousOn_strip hwDiff ht).const_smul ν).sub hConv).sub
    ((continuous_slice_of_continuousOn_strip hpGrad ht).const_smul γ)).add
    (continuous_slice_of_continuousOn_strip hR ht)
  have hRhs : Continuous (fun x => rhs x t) := hStretch.add hDynamics
  exact hasDerivWithinAt_rootBandRealVelocity_of_ae_packet_momentum hK hab ht hBand (hdu t ht) hRhs (hEq t ht)

end NavierStokes
