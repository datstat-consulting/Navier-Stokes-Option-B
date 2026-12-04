import PeriodicAffineSourceTest
import OwnershipVelocityParent
import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7500000 in
/-- The terminal comparison with a recorded velocity test follows from
    the sampled affine packet's retained-mode error and the omitted
    Fourier mass. The recorded detector and its scale factor stay fixed. -/
theorem SolvesOn.abs_recordedVelocity_affine_terminal_comparison_le
    {T ν origin b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (hb : physicalTime scale origin b ∈ Ico 0 T)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (U φ : Packet) (Ψ : V → C³) (hΨ : Continuous Ψ)
    (hrep : ∀ᵐ y ∂(volume : Measure V), φ y = Ψ y)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, b)))
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let w (x : Space) := u (x, physicalTime scale origin b)
    let c := velocityFourierCoeff w
    let B : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (F b).toContinuousLinearMap
    let θ (y : Space) := (F b) (χ (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y)))
    let err (k : WaveVector) (i : Fin 3) :=
      (starRingEnd ℂ) (affineFourierTestCoefficient B (center b) θ k i) -
        (((scale : ℝ) * Real.sqrt (scale : ℝ) : ℝ) : ℂ) * v k i
    |⟪U, φ⟫_ℝ - Real.sqrt (scale : ℝ) * (periodicBandPairing D v c).re| ≤
      (scale : ℝ)⁻¹ * ((3 * ∫ y, ‖θ y‖) * (∑' k : {k // k ∉ D}, ‖c k‖) +
        Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖err k i‖ ^ 2) *
          Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c k i‖ ^ 2)) := by
  intro w c B θ err
  have hθ : Continuous θ :=
    (F b).continuous.comp ((hχ.comp chart.symm.continuous).smul
      (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)))
  have hχS : HasCompactSupport (fun y : Space => χ (chart.symm y)) :=
    hc.comp_homeomorph chart.symm.toHomeomorph
  have hθc : HasCompactSupport θ := by
    apply hχS.mono'
    intro y hy
    by_contra hn
    have hz := image_eq_zero_of_notMem_tsupport hn
    apply hy
    dsimp only [θ]
    rw [hz, zero_smul, map_zero]
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice hb
  let value := ∫ y : Space, dotVelocity (θ y) (w (B y + center b))
  let band := ∑ i : Fin 3, (∑ k ∈ D, c k i * affineFourierTestCoefficient B (center b) θ k i).re
  let target := (scale : ℝ) * Real.sqrt (scale : ℝ) * (periodicBandPairing D v c).re
  have hTail : |value - band| ≤ (3 * ∫ y, ‖θ y‖) * ∑' k : {k // k ∉ D}, ‖c k‖ :=
    abs_integral_dotVelocity_affine_sub_fourierSum_le hw B (center b) hθ hθc D
  have hPair : ⟪U, φ⟫_ℝ = (scale : ℝ)⁻¹ * value := by
    let field (y : V) := χ y • affineOneForm (physicalTime scale origin) center
      (parabolicFrame (fun _ => scale) F) u (chart y, b)
    have hpair := (realField_complexPacket_pairing U φ field Ψ hU hrep).2
    have hchart : MeasurePreserving (chart : V → Space) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    rw [← hpair, ← integral_const_mul,
      ← hchart.integral_comp chart.toHomeomorph.measurableEmbedding
        (fun y : Space => (scale : ℝ)⁻¹ * dotVelocity (θ y) (w (B y + center b)))]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [field, parabolicOneForm_eq, θ, chart.symm_apply_apply, B, w,
      ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe]
    have hcomm (a d : Space) : dotVelocity a d = dotVelocity d a := by
      simp only [dotVelocity, mul_comm]
    have hsmul (r : ℝ) (a d : Space) : dotVelocity (r • a) d = r * dotVelocity a d := by
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hcomm (complexPacketRealVelocity (Ψ y)), hsmul, hsmul, dotVelocity_spatialTranspose,
      (F b).map_smul, hsmul, hcomm ((F b) _)]
    simp only [ContinuousLinearEquiv.coe_coe]
    ring
  have hBand : band - target = (periodicBandPairing D err c).re := by
    let raw := ∑ k ∈ D, ∑ i : Fin 3, c k i * affineFourierTestCoefficient B (center b) θ k i
    have hRaw : periodicBandPairing D err c = raw -
        (((scale : ℝ) * Real.sqrt (scale : ℝ) : ℝ) : ℂ) * periodicBandPairing D v c := by
      simp only [periodicBandPairing, err, raw, map_sub, map_mul, Complex.conj_conj, Complex.conj_ofReal,
        sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      · apply Finset.sum_congr rfl
        intro k _
        exact Finset.sum_congr rfl fun i _ => mul_assoc _ _ _
    have hBandRaw : band = raw.re := by
      dsimp only [band, raw]
      simp only [← Complex.reCLM_apply, ← map_sum]
      rw [Finset.sum_comm]
    rw [hBandRaw, hRaw, Complex.sub_re, Complex.mul_re]
    simp only [target, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hErr := (Complex.abs_re_le_norm (periodicBandPairing D err c)).trans
    (norm_periodicBandPairing_le_component_power D err c)
  have hScaled : |⟪U, φ⟫_ℝ - Real.sqrt (scale : ℝ) * (periodicBandPairing D v c).re| =
      (scale : ℝ)⁻¹ * |value - target| := by
    have hcancel : (scale : ℝ)⁻¹ * target = Real.sqrt (scale : ℝ) * (periodicBandPairing D v c).re := by
      simp only [target, ← mul_assoc, inv_mul_cancel₀ hscale.ne', one_mul]
    rw [hPair, ← hcancel, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hscale)]
  rw [hScaled]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hscale.le)
  calc
    |value - target| = |(value - band) + (band - target)| := by ring_nf
    _ ≤ |value - band| + |band - target| := abs_add_le _ _
    _ ≤ _ := add_le_add hTail (by rw [hBand]; exact hErr)

#print axioms SolvesOn.abs_recordedVelocity_affine_terminal_comparison_le

end NavierStokes
