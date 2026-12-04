import PeriodicRecordedAffineTerminalCellPairing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6300000 in
/-- The terminal comparison can use a spatially weighted velocity
    energy on the containing cell. The weight factors the difference
    between the lifted chart test and the original Fourier detector. -/
theorem SolvesOn.abs_recordedVelocity_affine_terminal_comparison_le_weightedCell
    {T ν origin b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (hb : physicalTime scale origin b ∈ Ico 0 T)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hdet : LinearMap.det (F b).toLinearEquiv.toLinearMap = 1) (corner : Space)
    (χ : V → ℝ) (hχ : Continuous χ)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) (center b) (F b) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (U φ : Packet) (Ψ : V → C³) (hΨ : Continuous Ψ)
    (hrep : ∀ᵐ y ∂(volume : Measure V), φ y = Ψ y)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, b)))
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (ρ : Space → ℝ) (δ : Space → Space) (hρ : Continuous ρ) (hδ : Continuous δ) :
    let w (x : Space) := u (x, physicalTime scale origin b)
    let θ (y : Space) := (F b) (χ (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y)))
    let push (x : Space) := θ ((scale : ℝ) • (F b).symm (x - center b))
    let detector := realFourierPacket D (fun q => conjugateVelocity (v q))
    (∀ x ∈ periodicCell corner,
      ((scale : ℝ) * Real.sqrt (scale : ℝ)) • push x - detector x = ρ x • δ x) →
    |⟪U, φ⟫_ℝ - Real.sqrt (scale : ℝ) * (periodicBandPairing D v (velocityFourierCoeff w)).re| ≤
      Real.sqrt (scale : ℝ) *
        (Real.sqrt (cellEnergy corner δ) * Real.sqrt (cellEnergy corner (fun x => ρ x • w x))) := by
  intro w θ push detector hFactor
  let σ : ℝ := scale
  let left (x : Space) := dotVelocity (push x) (w x)
  let right (x : Space) := dotVelocity (detector x) (w x)
  let test (x : Space) := dotVelocity (δ x) (ρ x • w x)
  have hw := hu.smoothPeriodicSolenoidal_slice hb
  have hθ : Continuous θ :=
    (F b).continuous.comp ((hχ.comp chart.symm.continuous).smul
      (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)))
  have hPush : Continuous push := hθ.comp (continuous_const.smul
    ((F b).symm.continuous.comp (continuous_id.sub continuous_const)))
  have hLeft : Continuous left := continuous_dotVelocity hPush hw.1.continuous
  have hRight : Continuous right := continuous_dotVelocity
    (smooth_realFourierPacket D (fun q => conjugateVelocity (v q))).continuous hw.1.continuous
  have hPair : ⟪U, φ⟫_ℝ = σ ^ 2 * cellIntegral corner left :=
    hu.recordedAffine_cutoffPairing_eq_cellIntegral scale hscale hb center F hdet corner χ hχ hCell U φ Ψ hΨ hrep hU
  have hTarget : cellIntegral corner right = (periodicBandPairing D v (velocityFourierCoeff w)).re :=
    cellIntegral_realFourierDetector_eq_bandPairing hw.1.continuous hw.2.1 corner D v
  have hPoint (x : Space) (hx : x ∈ periodicCell corner) :
      test x = (σ * Real.sqrt σ) * left x - right x := by
    have hsmul (a : ℝ) (y z : Space) : dotVelocity (a • y) z = a * dotVelocity y z := by
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    have hsub (y z v : Space) : dotVelocity (y - z) v = dotVelocity y v - dotVelocity z v := by
      simp only [dotVelocity, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
    have hsymm (y z : Space) : dotVelocity y z = dotVelocity z y := by simp only [dotVelocity, mul_comm]
    have heq : dotVelocity (ρ x • δ x) (w x) = test x := by
      rw [hsmul, show test x = dotVelocity (δ x) (ρ x • w x) from rfl, hsymm (δ x) (ρ x • w x), hsmul,
        hsymm (w x) (δ x)]
    rw [← heq, ← hFactor x hx, hsub, hsmul]
  have hTest : cellIntegral corner test = (σ * Real.sqrt σ) * cellIntegral corner left - cellIntegral corner right := by
    have he : cellIntegral corner test = cellIntegral corner (fun x => (σ * Real.sqrt σ) * left x - right x) :=
      setIntegral_congr_fun measurableSet_Icc hPoint
    rw [he, cellIntegral_sub (hLeft.const_mul _) hRight, cellIntegral_mul_const]
  have hfac : Real.sqrt σ * (σ * Real.sqrt σ) = σ ^ 2 := by
    calc
      _ = σ * Real.sqrt σ ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hscale.le]; ring
  have hDiff : ⟪U, φ⟫_ℝ - Real.sqrt σ * (periodicBandPairing D v (velocityFourierCoeff w)).re =
      Real.sqrt σ * cellIntegral corner test := by
    rw [hPair, ← hTarget, hTest, mul_sub, ← mul_assoc, hfac]
  change |⟪U, φ⟫_ℝ - Real.sqrt σ * (periodicBandPairing D v (velocityFourierCoeff w)).re| ≤ _
  rw [hDiff, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul_of_nonneg_left (abs_cellIntegral_dotVelocity_le hδ (hρ.smul hw.1.continuous) corner)
    (Real.sqrt_nonneg _)

#print axioms SolvesOn.abs_recordedVelocity_affine_terminal_comparison_le_weightedCell

end NavierStokes
