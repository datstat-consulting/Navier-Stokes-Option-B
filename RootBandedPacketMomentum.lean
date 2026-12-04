import RootRealMaskTimeMomentum

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The signed identity for the derivative packet gives a pointwise
    within-time derivative when the represented momentum is continuous in
    space. Both representatives use the same compact velocity band. -/
theorem hasDerivWithinAt_rootBandRealVelocity_of_ae_packet_momentum
    {K : Set V} (hK : IsCompact K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {u : ℝ → Packet} {du : Packet} (hBand : ∀ r ∈ Icc a b, u r ∈ packetFourierBand K)
    (hdu : HasDerivWithinAt u du (Icc a b) t) {rhs : Space → Space} (hrhs : Continuous rhs)
    (hEq : ∀ᵐ x ∂vol, rootPacketRealProjection du x = complexAffineVelocity (rhs (chart x))) :
    ∀ x, HasDerivWithinAt (fun r => rootBandRealVelocity K hK u (x, r))
      (rhs x) (Icc a b) t := by
  have hduBand : du ∈ packetFourierBand K :=
    hasDerivWithinAt_mem_packetFourierBand hK.isClosed.measurableSet hab ht hBand hdu
  let f (x : V) := rootBandRealEvaluation K hK (chart x) du
  let g (x : V) := rhs (chart x)
  have hf : Continuous f := (contDiff_rootBandRealEvaluation K hK du).continuous.comp chart.continuous
  have hg : Continuous g := hrhs.comp chart.continuous
  have hAE : f =ᵐ[vol] g := by
    filter_upwards [ae_rootPacketRealProjection_eq_rootBandRealEvaluation hK hduBand, hEq] with x hread hR
    have h := hread.symm.trans hR
    funext i
    exact congrArg (fun z : EuclideanSpace ℂ (Fin 3) => (z i).re) h
  have hFG : f = g := (hf.ae_eq_iff_eq vol hg).mp hAE
  intro x
  have hx : rootBandRealEvaluation K hK x du = rhs x := by
    simpa only [f, g, chart.apply_symm_apply] using congrFun hFG (chart.symm x)
  simpa only [hx] using HasDerivWithinAt.rootBandRealVelocity_timeSlice hK hdu x

end NavierStokes
