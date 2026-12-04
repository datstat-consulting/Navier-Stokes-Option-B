import AffineAnnularEnergyTest
import AffineDualMetricUniformDecay
import AffineLerayAdjointRange
import AffineEuclideanLerayOrthogonal

open MeasureTheory Set
open scoped FourierTransform SchwartzMap InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option synthInstance.maxHeartbeats 900000 in
set_option maxHeartbeats 4200000 in
/-- The localized, projected affine adjoint retains the exponential decay
    in every fixed nonnegative Fourier Sobolev order. The cutoff can
    include a Schwartz spatial weight chosen before the chart or packet. -/
theorem exists_affineDualAdjoint_localizedSobolev_decay
    {K : Set V} (hK : IsCompact K) (χ : 𝓢(V, ℂ)) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R), ∃ B : Packet →L[ℝ] Packet, ‖B‖ ≤ C ∧
      ∀ {a b κ E : ℝ} (F : ℝ → Space ≃L[ℝ] Space) (z : ℝ → Packet) (φ : Packet),
      0 ≤ E → b ∈ Icc a b → ‖φ‖ ≤ 1 →
      (∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
        ‖(F t).symm.toContinuousLinearMap‖ ≤ E) →
      (∀ t ∈ Icc a b, z t ∈ packetFourierBand K) →
      (∀ t ∈ Icc a b, ‖affineFramePacketDualMetric (F t) (z t)‖ ≤
        Real.exp (-κ * (b - t)) * ‖affineFramePacketDualMetric (F b) φ‖) →
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      let amp := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
      ∀ t ∈ Icc a b,
        RepresentsFourierSobolev s
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (L (z t))) (B (L (z t))) ∧
        ‖B (L (z t))‖ ≤ (C * amp) * Real.exp (-κ * (b - t)) := by
  obtain ⟨C, hC, hcutoff⟩ := @exists_spatiallyLocalizedBand_fourierSobolevOperator
    C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK χ s hs
  refine ⟨C, hC, ?_⟩
  intro R hR
  obtain ⟨B, hB, hrep⟩ := hcutoff R hR
  refine ⟨B, hB, ?_⟩
  intro a b κ E F z φ hE hb hφ hframe hband hdecay L amp t ht
  have hLband : L (z t) ∈ packetFourierBand K :=
    affinePhysicalLeray_mem_packetFourierBand (ContinuousLinearEquiv.refl ℂ C³) K (hband t ht)
  obtain ⟨_, hnorm⟩ := affineDualMetric_decay_norm_uniform hE F z φ hφ hb hframe hdecay
  have hLnorm : ‖L (z t)‖ ≤ ‖z t‖ :=
    (L.le_opNorm (z t)).trans (mul_le_of_le_one_left (norm_nonneg _) norm_affineEuclideanLeray_le_one)
  refine ⟨hrep (L (z t)) hLband, ?_⟩
  calc
    _ ≤ C * ‖L (z t)‖ := B.le_of_opNorm_le hB _
    _ ≤ C * (amp * Real.exp (-κ * (b - t))) :=
      mul_le_mul_of_nonneg_left (hLnorm.trans (hnorm t ht)) hC
    _ = _ := by ring

#print axioms exists_affineDualAdjoint_localizedSobolev_decay

end NavierStokes
