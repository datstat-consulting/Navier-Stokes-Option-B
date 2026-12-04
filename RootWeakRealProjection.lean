import RootAffineLerayRealProjection

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1100000 in
/-- The radial negative Bessel weight commutes with the physical real
    projection. The conjugate reflected frequencies carry the same weight. -/
theorem negativeBesselSnapshot_rootPacketRealProjection
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    (s : ℝ) (hs : 0 ≤ s) :
    negativeBesselSnapshot s hs (rootPacketRealProjection u) =
      (𝓕 (rootPacketRealProjection (𝓕⁻ (negativeBesselSnapshot s hs u) : Packet)) : Packet) := by
  let z := negativeBesselSnapshot s hs u
  let v : Packet := 𝓕⁻ z
  have hFv : (𝓕 v : Packet) = z := (Lp.fourierTransformₗᵢ V C³).apply_symm_apply z
  have hv : v ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 v : Packet) ξ = 0
    rw [hFv]
    filter_upwards [hu, represents_negativeBesselSnapshot s hs u] with ξ hξ hW hOut
    change z ξ = annularSobolevWeight (-s) ξ • (𝓕 u : Packet) ξ at hW
    rw [hW, hξ hOut]
    apply PiLp.ext
    intro i
    change annularSobolevWeight (-s) ξ • (0 : ℂ) = 0
    exact smul_zero _
  have hRealV := ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hv
  rw [hFv] at hRealV
  have hWeight := represents_negativeBesselSnapshot s hs u
  have hWeightNeg := (volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hWeight
  apply Lp.ext
  filter_upwards [represents_negativeBesselSnapshot s hs (rootPacketRealProjection u),
    ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hu, hRealV, hWeight, hWeightNeg]
    with ξ hMain hReal hν hξ hneg
  change negativeBesselSnapshot s hs (rootPacketRealProjection u) ξ = (𝓕 (rootPacketRealProjection v) : Packet) ξ
  change negativeBesselSnapshot s hs (rootPacketRealProjection u) ξ =
    annularSobolevWeight (-s) ξ • (𝓕 (rootPacketRealProjection u) : Packet) ξ at hMain
  rw [hMain]
  apply PiLp.ext
  intro i
  change (annularSobolevWeight (-s) ξ : ℂ) * ((𝓕 (rootPacketRealProjection u) : Packet) ξ i) =
    (𝓕 (rootPacketRealProjection v) : Packet) ξ i
  rw [hReal i, hν i]
  have hCoord : z ξ i = (annularSobolevWeight (-s) ξ : ℂ) * (𝓕 u : Packet) ξ i := by
    have he := congrArg (fun y : C³ => y i) hξ
    change z ξ i = annularSobolevWeight (-s) ξ • (𝓕 u : Packet) ξ i at he
    exact he.trans Complex.real_smul
  have hNegCoord : z (-ξ) i = (annularSobolevWeight (-s) ξ : ℂ) * (𝓕 u : Packet) (-ξ) i := by
    have he := congrArg (fun y : C³ => y i) hneg
    change z (-ξ) i = annularSobolevWeight (-s) (-ξ) • (𝓕 u : Packet) (-ξ) i at he
    simpa only [annularSobolevWeight, norm_neg, Complex.real_smul] using he
  rw [hCoord, hNegCoord, star_mul]
  simp only [Complex.star_def, Complex.conj_ofReal]
  ring

/-- Taking the real part costs no factor in negative Bessel order. -/
theorem norm_negativeBesselSnapshot_rootPacketRealProjection_le
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    (s : ℝ) (hs : 0 ≤ s) :
    ‖negativeBesselSnapshot s hs (rootPacketRealProjection u)‖ ≤ ‖negativeBesselSnapshot s hs u‖ := by
  let v : Packet := 𝓕⁻ (negativeBesselSnapshot s hs u)
  rw [negativeBesselSnapshot_rootPacketRealProjection hK hu s hs, Lp.norm_fourier_eq]
  have h := rootPacketRealProjection.le_of_opNorm_le norm_rootPacketRealProjection_le_one v
  have hv : ‖v‖ = ‖negativeBesselSnapshot s hs u‖ := (Lp.fourierTransformₗᵢ V C³).symm.norm_map _
  rw [one_mul, hv] at h
  exact h

/-- The weak norm of the real affine-Leray readout is controlled by the
    frame condition number on the same band. -/
theorem norm_negativeBesselSnapshot_realAffineLeray_le
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    (D : C³ ≃L[ℂ] C³) (s : ℝ) (hs : 0 ≤ s) :
    ‖negativeBesselSnapshot s hs (rootPacketRealProjection (affinePhysicalLeray D u))‖ ≤
      (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) * ‖negativeBesselSnapshot s hs u‖ := by
  have hBand := affinePhysicalLeray_mem_packetFourierBand D K hu
  refine (norm_negativeBesselSnapshot_rootPacketRealProjection_le hK hBand s hs).trans ?_
  rw [← affineBesselLerayCoordinate_negativeBesselSnapshot]
  exact (affineBesselLerayCoordinate D).le_of_opNorm_le (norm_affineBesselLerayCoordinate_le D) _

end NavierStokes
