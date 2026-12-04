import AffineBandDiffusionCancellation

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- An interval derivative of a trajectory in a fixed measurable Fourier
    band stays in that band, including at either endpoint. -/
theorem hasDerivWithinAt_mem_packetFourierBand
    {K : Set V} (hK : MeasurableSet K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {u : ℝ → Packet} {v : Packet} (hu : ∀ s ∈ Icc a b, u s ∈ packetFourierBand K)
    (hd : HasDerivWithinAt u v (Icc a b) t) : v ∈ packetFourierBand K := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  let P := (packetFourierBand K).starProjection
  have hfixed (s : ℝ) (hs : s ∈ Icc a b) : P (u s) = u s :=
    (Submodule.starProjection_eq_self_iff).2 (hu s hs)
  have hp := P.hasFDerivAt.comp_hasDerivWithinAt t hd
  have hd' : HasDerivWithinAt (fun s => P (u s)) v (Icc a b) t :=
    hd.congr hfixed (hfixed t ht)
  have heq := (uniqueDiffOn_Icc hab).eq ht hp hd'
  have heval := congrArg (fun L : ℝ →L[ℝ] Packet => L 1) heq
  have hderivEq : P v = v := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using heval
  exact (Submodule.starProjection_eq_self_iff).mp hderivEq

/-- Time differentiation and spatially constant physical affine diffusion
    preserve the Fourier support of a shell increment. -/
theorem derivative_sub_affinePhysicalMetricDiffusion_mem_packetFourierBand
    {K : Set V} (hK : MeasurableSet K) {a b t : ℝ} (hab : a < b) (ht : t ∈ Icc a b)
    {u : ℝ → Packet} {v z : Packet} (hu : ∀ s ∈ Icc a b, u s ∈ packetFourierBand K)
    (hd : HasDerivWithinAt u v (Icc a b) t) (hz : RepresentsFourierSobolev 2 (u t) z)
    (A : V ≃L[ℝ] V) (ν : ℝ) :
    v - ν • affinePhysicalMetricDiffusion A z ∈ packetFourierBand K := by
  have hv := hasDerivWithinAt_mem_packetFourierBand hK hab ht hu hd
  have hdiff : affinePhysicalMetricDiffusion A z ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affinePhysicalMetricDiffusion A z) : Packet) ξ = 0
    have hut := hu t ht
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (u t) : Packet) ξ = 0 at hut
    filter_upwards [ae_fourier_physicalMetricDiffusion A (u t) z hz, hut] with ξ hξ hzero hout
    rw [hξ, hzero hout]
    apply PiLp.ext
    intro i
    change affineMetricDiffusionSymbol A ξ • (0 : ℂ) = 0
    exact smul_zero _
  exact (packetFourierBand K).sub_mem hv ((packetFourierBand K).smul_mem ν hdiff)

end NavierStokes
