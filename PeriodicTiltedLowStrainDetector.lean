import PeriodicTiltedLowStrain
import PeriodicIntermediateStrainPointDetector

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Field" => 𝓢(V, C³)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- At a tilted first crossing, the signed strain charge supplies either
    the earlier lower neighbor or a paid intermediate detector on the
    same physical prefix. The upper cutoff in the detector is exactly
    the cutoff of the charged strain work. -/
theorem SolvesOn.exists_earlier_lowerHit_or_paid_intermediatePointDetector_of_tiltedLowStrain
    {T ν r : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (base : Space) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ χ : V → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, |χ y| ≤ 1) ∧
      ∃ ρ > (0 : ℝ), ∃ R ≥ ρ, ∃ Ψ : Fin 3 → Field, ∃ d > (0 : ℝ), ∃ M > (0 : ℝ),
      let B : Set V := {ξ | ρ ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact B ∧
      (∀ i, (∀ y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
        (∀ ξ ∉ B, (𝓕 (Ψ i) : Field) ξ = 0) ∧ (Ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand B) ∧
      ∀ {θ b L t : ℝ} {K j : ℤ}, K ≤ j → 0 ≤ θ → θ ≤ 1 → 0 < b → t ∈ Ioo r T →
        let root := periodicDyadicScale j
        Λ ≤ root → root ^ (5 / 9 : ℝ) < L → 2 * L ≤ root →
        periodicTiltedH3BandEnergy u θ K j t = b →
        (∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b) →
        (j = K → periodicTiltedH3BandEnergy u θ K (j - 1) r < b) →
        (ν / 6) * (root ^ 2 * ∑ n ∈ periodicDyadicBandModes j,
          velocityModeEnergy (fun x => u (x, t)) n) ≤ periodicTiltedLowStrainWork u t L j →
        (j = K ∧ ∃ q ∈ Ioo r t, periodicTiltedH3BandEnergy u θ K (j - 1) q = b ∧
          ∀ s ∈ Ico r q, periodicTiltedH3BandEnergy u θ K (j - 1) s < b) ∨
        (∃ x ∈ periodicCell base, (ν / 432) * root ^ 2 ≤
            ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ ∧
          ∃ k : ℤ, 0 ≤ k ∧ (root ^ (5 / 9 : ℝ)) / 2 ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ L ∧
            let a := periodicDyadicScale k
            let S := periodicIntermediateDyadicModes (root ^ (5 / 9 : ℝ)) L k
            let v (τ : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, τ))
            let E (τ : ℝ) := a * ∑ n ∈ S, velocityModeEnergy (fun y => u (y, τ)) n
            ∃ q ∈ Ioo r t, ∃ center ∈ periodicCell base,
              ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
              (∀ τ ∈ Ico r q, ∀ y, ‖v τ y‖ < c * a) ∧
              ∃ (W : Packet) (w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularPointPayment ν c)),
                (∀ᵐ y ∂vol, W y = complexAffineVelocity (χ y • (a⁻¹ • v q (center + a⁻¹ • chart y)))) ∧
                ‖W‖ ≤ M ∧ (∃ i : Fin 3, ∀ D : C³ ≃L[ℂ] C³, d ≤ |⟪affinePhysicalLeray D W, (Ψ i).toLp 2 vol⟫_ℝ|) ∧
                r < w.left ∧ w.right ≤ q ∧ w.scale = a ∧ a ^ 2 * (w.right - w.left) ≤ Real.log 4 / ν ∧
                ((w.right = q ∧ ∀ τ ∈ Icc r q, E τ ≤ (2 * (c / 100)) ^ 2) ∨
                  (w.right < q ∧ E w.right = (2 * (c / 100)) ^ 2))) := by
  have hκ : 0 < ν / 432 := div_pos hν (by norm_num)
  obtain ⟨c, hC, Λ, hΛ, χ, hχ, hχS, hχBound, ρ, hρ, R, hR, Ψ, d, hd, M, hM, hB, hΨ, hPaid⟩ :=
    hu.exists_paid_intermediatePointDetector_of_rootStrain hmean hν hr hκ base
  refine ⟨c, hC, Λ, hΛ, χ, hχ, hχS, hχBound, ρ, hρ, R, hR, Ψ, d, hd, M, hM, hB, hΨ, ?_⟩
  intro θ b L t K j hj hθ₀ hθ₁ hb ht root hLarge hFloor hLow hHit hCap hReset hCharge
  have hRoot : 0 < root := periodicDyadicScale_pos j
  have hL : 0 ≤ L := (Real.rpow_nonneg hRoot.le (5 / 9 : ℝ)).trans hFloor.le
  have hLRoot : L ≤ root := by linarith only [hL, hLow]
  have ht' : t ∈ Ioo 0 T := ⟨hr.1.trans_lt ht.1, ht.2⟩
  rcases hu.exists_earlier_lowerHit_or_pointwise_lowStrain hν hr.1 ht.1 ht' hj hθ₀ hθ₁ hL
    hLow hb hHit hCap hReset hCharge base with hEarlier | ⟨x, hx, hStrain⟩
  · exact Or.inl hEarlier
  · obtain ⟨k, hk, hklo, hkhi, q, hq, center, hcenter, hPoint, hAmp, hPrior,
      W, w, hW, hWnorm, hRead, hLeft, hScale, hWidth, hEnd⟩ :=
      hPaid root hLarge L hFloor hLRoot t ⟨ht.1.le, ht.2⟩ x hStrain
    have hRight : w.right ≤ q := hEnd.elim (fun h => h.1.le) (fun h => h.1.le)
    exact Or.inr ⟨x, hx, hStrain, k, hk, hklo, hkhi, q, hq, center, hcenter, hPoint, hAmp, hPrior,
      W, w, hW, hWnorm, hRead, hLeft, hRight, hScale, hWidth, hEnd⟩

#print axioms SolvesOn.exists_earlier_lowerHit_or_paid_intermediatePointDetector_of_tiltedLowStrain

end NavierStokes
