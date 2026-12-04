import PeriodicTiltedLowStrain
import PeriodicIntermediateStrainRootSigned

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2100000 in
/-- The signed low-strain source at a tilted crossing gives either an
    earlier crossing at the same tilted level on the lower neighbor, or
    the paid point and guarded detector alternatives for the actual low cutoff. -/
theorem SolvesOn.exists_earlier_lowerHit_or_wholeRootSignedDetector_or_paid_of_tiltedLowStrain
    {T ν reset upper : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hReset : reset ∈ Ico 0 T)
    (hUpper : 0 < upper) (base : Space)
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) (hχreal : ∀ y, χ y = (χ y).re)
    (hχabs : ∀ y, |(χ y).re| ≤ 1) (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1)
    (g : 𝓢(V, ℂ)) (hg : (∫⁻ y : V, ‖g y‖ₑ ^ (2 : ℕ)) = 1) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), ∃ R ≥ (4 : ℝ), ∃ δ > (0 : ℝ),
    ∃ K : Set V, IsCompact K ∧ (0 : V) ∉ K ∧
    ∃ p : V → ℝ, ∃ hp : Measurable p, ∃ hb : ∀ ξ, |p ξ| ≤ 1,
      (∀ ξ ∉ K, p ξ = 0) ∧ (∀ ξ ∈ K, p ξ = 1) ∧
    ∃ cap > (0 : ℝ), ∃ d > (0 : ℝ), ∃ n : ℕ,
    ∃ test : Fin 3 → Packet, ∃ testReal : Fin 3 → V → Space,
      (∀ i, test i ∈ annularEuclideanSolenoidalBand K ∧ ‖test i‖ ≤ 1 ∧
        (∀ᵐ y ∂vol, test i y = complexAffineVelocity (testReal i y)) ∧
        ‖cutoffL2 ((measurableSet_closedBall (x := (0 : V × V)) (ε := (n + 1 : ℝ))).compl)
          (rootVelocityPacketAnalysis p hp hb g hg (test i))‖ ≤ d / (2 * cap)) ∧
      ∀ {θ b L t : ℝ} {J j : ℤ}, J ≤ j → 0 ≤ θ → θ ≤ 1 → 0 < b → t ∈ Ioo reset T →
        let root := periodicDyadicScale j
        let low := root ^ (5 / 9 : ℝ)
        Λ ≤ root → low < L → 2 * L ≤ root →
        periodicTiltedH3BandEnergy u θ J j t = b →
        (∀ k ≥ J, periodicTiltedH3BandEnergy u θ J k t ≤ b) →
        (j = J → periodicTiltedH3BandEnergy u θ J (j - 1) reset < b) →
        (ν / 6) * (root ^ 2 * ∑ k ∈ periodicDyadicBandModes j,
          velocityModeEnergy (fun x => u (x, t)) k) ≤ periodicTiltedLowStrainWork u t L j →
        (j = J ∧ ∃ q ∈ Ioo reset t, periodicTiltedH3BandEnergy u θ J (j - 1) q = b ∧
          ∀ s ∈ Ico reset q, periodicTiltedH3BandEnergy u θ J (j - 1) s < b) ∨
        (∃ x ∈ periodicCell base, (ν / 432) * root ^ 2 ≤
            ‖fderiv ℝ (periodicLowFrequencyVelocity L (fun y => u (y, t))) x‖ ∧
          ∃ k : ℤ, 0 ≤ k ∧ low / 2 ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ L ∧
            let a := periodicDyadicScale k
            let S := periodicIntermediateDyadicModes low L k
            let O := guardedAnnularModes ρ R k
            let v (q : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, q))
            let ES (q : ℝ) := a * ∑ m ∈ S, velocityModeEnergy (fun y => u (y, q)) m
            ∃ q ∈ Ioo reset t, ∃ center ∈ periodicCell base,
              ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
              (∀ τ ∈ Ico reset q, ∀ y, ‖v τ y‖ < c * a) ∧
              ∃ wPoint : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularPointPayment ν c),
                reset < wPoint.left ∧ wPoint.scale = a ∧ a ^ 2 * (wPoint.right - wPoint.left) ≤ Real.log 4 / ν ∧
                ((wPoint.right < q ∧ ES wPoint.right = (2 * (c / 100)) ^ 2) ∨
                  (wPoint.right = q ∧ (∀ τ ∈ Icc reset q, ES τ ≤ (2 * (c / 100)) ^ 2) ∧
                    ((∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T
                      (periodicCoreCrossingPayment ν ρ R upper 0 (Real.log 2 / (ν * ρ ^ 2))),
                      reset < w.left ∧ w.right ≤ q ∧ w.scale = a ∧
                      upper ^ 2 = a * ∑ m ∈ O, velocityModeEnergy (fun y => u (y, w.right)) m ∧
                      a ^ 2 * (w.right - w.left) ≤ Real.log 2 / (ν * ρ ^ 2)) ∨
                    (∃ l : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
                      reset < w.left ∧ w.right ≤ q ∧ (ρ / 4) * a ≤ w.scale ∧ w.scale ≤ R * a ∧
                      w.scale = periodicDyadicScale l ∧
                      δ ^ 2 = w.scale * ∑ m ∈ periodicDyadicBandModes l,
                        velocityModeEnergy (fun y => u (y, w.right)) m ∧
                      w.scale ^ 2 * (w.right - w.left) ≤ Real.log 2 / ν) ∨
                    ∃ U : Packet,
                      (∀ᵐ y ∂vol, U y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
                        (a⁻¹ • u (center + a⁻¹ • chart y, q)))) ∧
                      ‖rootFrequencyProjectedForce p hp hb U‖ ≤ cap ∧
                      (∀ τ ∈ Icc reset q,
                        a * ∑ m ∈ O, velocityModeEnergy (fun y => u (y, τ)) m ≤ upper ^ 2) ∧
                      (∀ τ ∈ Icc reset q, ∀ X : Packet,
                        (∀ᵐ y ∂vol, X y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
                          (a⁻¹ • u (center + a⁻¹ • chart y, τ)))) →
                        ‖rootFrequencyProjectedForce p hp hb X‖ ≤ cap) ∧
                      ∃ i, d ≤ |(⟪U, test i⟫_ℂ).re|)))) := by
  have hκ : 0 < ν / 432 := div_pos hν (by norm_num)
  obtain ⟨c, hc, Λ, hΛ, ρ, hρ, R, hR, δ, hδ, K, hK, hKzero, p, hp, hb, hpZero, hpOne,
    cap, hCap, d, hd, n, test, testReal, hTest, hRead⟩ :=
    hu.exists_wholeRootSignedDetector_or_paid_of_rootStrain hu₀ hν hmean hReset hκ hUpper
      base χ hχ hχreal hχabs hχone g hg
  refine ⟨c, hc, Λ, hΛ, ρ, hρ, R, hR, δ, hδ, K, hK, hKzero, p, hp, hb, hpZero, hpOne,
    cap, hCap, d, hd, n, test, testReal, hTest, ?_⟩
  intro θ b L t J j hj hθ₀ hθ₁ hb₀ ht root low hLarge hFloor hLow hHit hTiltedCap hNeighbor hCharge
  have hL : 0 ≤ L := (Real.rpow_nonneg (periodicDyadicScale_pos j).le (5 / 9 : ℝ)).trans hFloor.le
  have hLRoot : L ≤ root := by linarith only [hL, hLow]
  have ht' : t ∈ Ioo 0 T := ⟨hReset.1.trans_lt ht.1, ht.2⟩
  rcases hu.exists_earlier_lowerHit_or_pointwise_lowStrain hν hReset.1 ht.1 ht' hj hθ₀ hθ₁ hL
    hLow hb₀ hHit hTiltedCap hNeighbor hCharge base with hEarlier | ⟨x, hx, hStrain⟩
  · exact Or.inl hEarlier
  · exact Or.inr ⟨x, hx, hStrain, hRead root hLarge L hFloor hLRoot t ⟨ht.1.le, ht.2⟩ x hStrain⟩

#print axioms SolvesOn.exists_earlier_lowerHit_or_wholeRootSignedDetector_or_paid_of_tiltedLowStrain

end NavierStokes
