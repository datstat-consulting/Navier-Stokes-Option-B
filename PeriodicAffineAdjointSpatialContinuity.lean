import PeriodicAffineAdjointSpatialDivergence
import RootBandRealSpatialJets

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The first spatial derivative of the owned adjoint representative is
    continuous on the same strip as its projected compact-band path. -/
theorem continuousOn_spatialFDeriv_projectedCutoffAdjoint
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (z : ℝ → Packet) (hzc : ContinuousOn z J) (hz : ∀ τ ∈ J, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ J))
    (hrep : ∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³)) :
    ContinuousOn (spatialFDeriv (fun p => complexPacketRealVelocity (Φ (chart.symm p.1, p.2))))
      (univ ×ˢ J) := by
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  let w (t : ℝ) := L (z t)
  have hw : ContinuousOn w J := L.continuous.comp_continuousOn hzc
  have hband (t : ℝ) (ht : t ∈ J) : w t ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht)
  have hCanon := (rootBandRealVelocity_spatialJets_on_strip hK w hw hband
    (fun _ => ContinuousLinearEquiv.refl ℝ Space) continuousOn_const).2.1
  refine hCanon.congr ?_
  intro p hp
  have hslice : Continuous (fun x : V => Φ (x, p.2)) := by
    apply continuousOn_univ.mp
    exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun x _ => ⟨mem_univ x, hp.2⟩)
  have hEq := cutoffAdjointRealRepresentative_eq_rootBandRealEvaluation hK
    (hband p.2 hp.2) (fun x => Φ (x, p.2)) hslice (hrep p.2 hp.2)
  exact congrArg (fun f : Space → Space => fderiv ℝ f p.1) hEq

/-- Multiplication by the spatial cutoff preserves strip continuity of the
    first spatial derivative used by the finite affine receiver. -/
theorem continuousOn_spatialFDeriv_cutoffProjectedAdjoint
    {K : Set V} (hK : IsCompact K) {J : Set ℝ}
    (z : ℝ → Packet) (hzc : ContinuousOn z J) (hz : ∀ τ ∈ J, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ J))
    (hrep : ∀ τ ∈ J, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) :
    ContinuousOn (spatialFDeriv
      (fun p => χ p.1 • complexPacketRealVelocity (Φ (chart.symm p.1, p.2)))) (univ ×ˢ J) := by
  let S : Set Spacetime := univ ×ˢ J
  let Ψ (p : Spacetime) := complexPacketRealVelocity (Φ (chart.symm p.1, p.2))
  have hΨ : ContinuousOn Ψ S := complexPacketRealVelocity.continuous.comp_continuousOn
    (hΦ.comp ((chart.symm.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p hp => ⟨mem_univ _, hp.2⟩))
  have hDΨ : ContinuousOn (spatialFDeriv Ψ) S :=
    continuousOn_spatialFDeriv_projectedCutoffAdjoint hK z hzc hz Φ hΦ hrep
  have hχC : ContinuousOn (fun p : Spacetime => χ p.1) S :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hDχ : ContinuousOn (fun p : Spacetime => fderiv ℝ χ p.1) S :=
    ((hχ.continuous_fderiv one_ne_zero).comp continuous_fst).continuousOn
  have hχΨ : ContinuousOn
      (fun p : Spacetime => (fderiv ℝ χ p.1).smulRight (Ψ p)) S :=
    ((ContinuousLinearMap.smulRightL ℝ Space Space).continuous.comp_continuousOn hDχ).clm_apply hΨ
  refine ((hχC.smul hDΨ).add hχΨ).congr ?_
  intro p hp
  change fderiv ℝ (χ • fun x => Ψ (x, p.2)) p.1 = _
  have hΨd : DifferentiableAt ℝ (fun x => Ψ (x, p.2)) p.1 :=
    (contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hp.2).differentiable (by simp) p.1
  exact fderiv_smul (hχ.differentiable one_ne_zero p.1) hΨd

end NavierStokes
