import AffineMetricOrderZeroDetectorBand
import ContinuousInteriorDefect

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2300000 in
/-- On the original Fourier band, the complement of the solenoidal
    projector is band-limited and annihilated by Euclidean Leray. -/
theorem bandDetector_solenoidalComplement_properties
    {K : Set V} (hK : IsCompact K) (g : Packet) (hg : g ∈ packetFourierBand K) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    (g - Q g) ∈ packetFourierBand K ∧ L (g - Q g) = 0 ∧ ‖g - Q g‖ ≤ 2 * ‖g‖ := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro Q L
  have hLg : L g ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hg
  have hQ : Q g = L g :=
    (annularSolenoidalProjection_eq_bandLeray hK g).trans ((Submodule.starProjection_eq_self_iff).2 hLg)
  have hmem : g - Q g ∈ packetFourierBand K := by
    rw [hQ]
    exact (packetFourierBand K).sub_mem hg hLg
  have hzero : L (g - Q g) = 0 := by
    rw [hQ, map_sub]
    change affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) g -
      affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
        (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) g) = 0
    rw [affinePhysicalLeray_idempotent, sub_self]
  have hnorm : ‖g - Q g‖ ≤ 2 * ‖g‖ := calc
    _ ≤ ‖g‖ + ‖Q g‖ := norm_sub_le _ _
    _ ≤ ‖g‖ + ‖g‖ := add_le_add le_rfl
      ((annularEuclideanSolenoidalBand K).norm_starProjection_apply_le g)
    _ = _ := (two_mul _).symm
  exact ⟨hmem, hzero, hnorm⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- Charged complementary work from a band detector produces an earlier
    unit gradient packet in that same band, with quantitative pairing. -/
theorem bandDetector_complement_work_forces_gradient_packet
    {K : Set V} (hK : IsCompact K) {a b δ Z : ℝ} (hab : a < b)
    (hδ : 0 < δ) (hZ : 0 < Z)
    (U g : ℝ → Packet) (hU : ContinuousOn U (Icc a b)) (hg : ContinuousOn g (Icc a b))
    (hband : ∀ t ∈ Icc a b, g t ∈ packetFourierBand K)
    (hgnorm : ∀ t ∈ Icc a b, ‖g t‖ ≤ Z) :
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    δ ≤ |∫ t in a..b, ⟪U t, g t - Q (g t)⟫_ℝ| →
      ∃ t ∈ Ioo a b, ∃ ψ : Packet, ‖ψ‖ = 1 ∧ ψ ∈ packetFourierBand K ∧ L ψ = 0 ∧
        (δ / (b - a) / 2) / (2 * Z) ≤ |⟪U t, ψ⟫_ℝ| := by
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro Q L hcharge
  let d (t : ℝ) := g t - Q (g t)
  let work (t : ℝ) := ⟪U t, d t⟫_ℝ
  have hc : ContinuousOn work (Icc a b) := hU.inner (hg.sub (Q.continuous.comp_continuousOn hg))
  have hpoint (t : ℝ) (_ht : t ∈ Icc a b) : |work t| ≤ (1 : ℝ) * ‖work t‖ := by
    rw [one_mul, Real.norm_eq_abs]
  obtain ⟨t, ht, hsize⟩ := continuous_boundedWork_forces_interior_state_norm
    hab hδ zero_lt_one work work hc hc hpoint hcharge
  have ht' : t ∈ Icc a b := ⟨ht.1.le, ht.2.le⟩
  have htime : 0 < b - a := sub_pos.mpr hab
  let η := δ / (b - a) / 2
  have hη : 0 < η := by dsimp only [η]; positivity
  have htc : η ≤ |⟪U t, d t⟫_ℝ| := by
    simpa only [one_mul, Real.norm_eq_abs] using hsize.le
  obtain ⟨hd, hdL, hdBound⟩ := bandDetector_solenoidalComplement_properties hK (g t) (hband t ht')
  have hcap : ‖d t‖ ≤ 2 * Z := hdBound.trans (mul_le_mul_of_nonneg_left (hgnorm t ht') (by norm_num))
  have hdpos : 0 < ‖d t‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, inner_zero_right, abs_zero] at htc
    exact (not_le_of_gt hη) htc
  let ψ := ‖d t‖⁻¹ • d t
  have hψ : ‖ψ‖ = 1 := by
    dsimp only [ψ]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdpos.le), inv_mul_cancel₀ hdpos.ne']
  have hψband : ψ ∈ packetFourierBand K := (packetFourierBand K).smul_mem _ hd
  have hψL : L ψ = 0 := by
    dsimp only [ψ]
    rw [map_smul, hdL, smul_zero]
  have hpair : |⟪U t, d t⟫_ℝ| = ‖d t‖ * |⟪U t, ψ⟫_ℝ| := by
    have hscale : ‖d t‖ • ψ = d t := by
      dsimp only [ψ]
      rw [smul_smul, mul_inv_cancel₀ hdpos.ne', one_smul]
    have hinner : ⟪U t, ‖d t‖ • ψ⟫_ℝ = ‖d t‖ * ⟪U t, ψ⟫_ℝ :=
      real_inner_smul_right (U t) ψ ‖d t‖
    rw [hscale] at hinner
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg _)]
  rw [hpair] at htc
  refine ⟨t, ht, ψ, hψ, hψband, hψL, ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < 2 * Z)).mpr
  rw [mul_comm]
  exact htc.trans (mul_le_mul_of_nonneg_right hcap (abs_nonneg _))

end NavierStokes
