import PeriodicIntermediateStrainPointCore
import PeriodicAnnularPointDetector
import PeriodicAnnularPointPayment

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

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
set_option maxHeartbeats 3700000 in
/-- A failed strain comparator selects an earlier oriented intermediate
    section and a real solenoidal detector for the same first-hit state.
    The cutoff and detector band are fixed across all roots and centers. -/
theorem SolvesOn.exists_intermediatePointDetector_at_firstHit_of_rootStrain
    {T ν r κ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : r ∈ Ico 0 T) (hκ : 0 < κ) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ χ : V → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, |χ y| ≤ 1) ∧
      ∃ ρ > (0 : ℝ), ∃ R ≥ ρ, ∃ Ψ : Fin 3 → Field, ∃ d > (0 : ℝ), ∃ M > (0 : ℝ),
      let K : Set V := {ξ | ρ ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      (∀ i, (∀ y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
        (∀ ξ ∉ K, (𝓕 (Ψ i) : Field) ξ = 0) ∧ (Ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ root ≥ Λ, ∀ U : ℝ, let L := root ^ (5 / 9 : ℝ)
      L < U → U ≤ root → ∀ t ∈ Ico r T, ∀ x : Space,
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity U (fun y => u (y, t))) x‖ →
      ∀ corner : Space,
      ∃ j : ℤ, 0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
        let a := periodicDyadicScale j
        let S := periodicIntermediateDyadicModes L U j
        let v (τ : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, τ))
        ∃ q ∈ Ioo r t, ∃ center ∈ periodicCell corner,
          ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
          (∀ τ ∈ Ico r q, ∀ y, ‖v τ y‖ < c * a) ∧
          ∃ W : Packet, (∀ᵐ y ∂vol, W y = complexAffineVelocity (χ y • (a⁻¹ • v q (center + a⁻¹ • chart y)))) ∧
            ‖W‖ ≤ M ∧ ∃ i : Fin 3, ∀ D : C³ ≃L[ℂ] C³, d ≤ |⟪affinePhysicalLeray D W, (Ψ i).toLp 2 vol⟫_ℝ| := by
  obtain ⟨c, hc, Λ, hΛ, D₀, hD₀, χ₀, hχ₀, hCompact₀, hχBound₀, m, hm, hCore⟩ :=
    hu.exists_intermediatePointCore_at_firstHit_of_rootStrain hν hr hκ
  obtain ⟨χ, hχ, hCompact, hχBound, ρ, hρ, R, hR, Ψ, d, hd, M, hM, hK, hΨ, hDetector⟩ :=
    exists_periodicTerminalAnnular_bandedPointRead hc hc
  refine ⟨c, hc, Λ, hΛ, χ, hχ, hCompact, hχBound, ρ, hρ, R, hR, Ψ, d, hd, M, hM, hK, hΨ, ?_⟩
  intro root hroot U L hLU hUR t ht x hStrain corner
  obtain ⟨j, hj, hjlo, hjhi, q, hq, center, hcenter, hCrossing, hCap, hEarlier, hMass, hCoreField⟩ :=
    hCore root hroot U hLU hUR t ht x hStrain corner
  let a := periodicDyadicScale j
  let S := periodicIntermediateDyadicModes L U j
  have ha := periodicDyadicScale_pos j
  have hFreq (k : WaveVector) (hk : k ∈ S) : frequencyMagnitude k ≤ 4 * a :=
    ((mem_periodicIntermediateDyadicModes.mp hk).2.2.2.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) ha.le)
  have hqt : q ∈ Ico 0 T := ⟨hr.1.trans hq.1.le, hq.2.trans ht.2⟩
  obtain ⟨W, hW, hNorm, i, hRead, hProjected⟩ := hDetector
    (hu.smoothPeriodicSolenoidal_slice hqt) S (neg_mem_periodicIntermediateDyadicModes L U j)
    ha hFreq hCap center hCrossing.ge
  exact ⟨j, hj, hjlo, hjhi, q, hq, center, hcenter, hCrossing, hCap, hEarlier, W, hW, hNorm, i, hProjected⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3900000 in
/-- The earlier point detector comes with a short physical payment on
    its own annular section. Unless that section has an even earlier
    energy crossing, the paid interval ends at the detector itself. -/
theorem SolvesOn.exists_paid_intermediatePointDetector_of_rootStrain
    {T ν r κ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hκ : 0 < κ) (base : Space) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ χ : V → ℝ,
      ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ y, |χ y| ≤ 1) ∧
      ∃ ρ > (0 : ℝ), ∃ R ≥ ρ, ∃ Ψ : Fin 3 → Field, ∃ d > (0 : ℝ), ∃ M > (0 : ℝ),
      let K : Set V := {ξ | ρ ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      (∀ i, (∀ y, Ψ i y = complexAffineVelocity (complexPacketRealVelocity (Ψ i y))) ∧
        (∀ ξ ∉ K, (𝓕 (Ψ i) : Field) ξ = 0) ∧ (Ψ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K) ∧
      ∀ root ≥ Λ, ∀ U : ℝ, let L := root ^ (5 / 9 : ℝ)
      L < U → U ≤ root → ∀ t ∈ Ico r T, ∀ x : Space,
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity U (fun y => u (y, t))) x‖ →
      ∃ j : ℤ, 0 ≤ j ∧ L / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ U ∧
        let a := periodicDyadicScale j
        let S := periodicIntermediateDyadicModes L U j
        let v (τ : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, τ))
        let E (τ : ℝ) := a * ∑ k ∈ S, velocityModeEnergy (fun y => u (y, τ)) k
        ∃ q ∈ Ioo r t, ∃ center ∈ periodicCell base,
          ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
          (∀ τ ∈ Ico r q, ∀ y, ‖v τ y‖ < c * a) ∧
          ∃ (W : Packet) (w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularPointPayment ν c)),
            (∀ᵐ y ∂vol, W y = complexAffineVelocity (χ y • (a⁻¹ • v q (center + a⁻¹ • chart y)))) ∧
            ‖W‖ ≤ M ∧ (∃ i : Fin 3, ∀ D : C³ ≃L[ℂ] C³, d ≤ |⟪affinePhysicalLeray D W, (Ψ i).toLp 2 vol⟫_ℝ|) ∧
            r < w.left ∧ w.scale = a ∧ a ^ 2 * (w.right - w.left) ≤ Real.log 4 / ν ∧
            ((w.right = q ∧ ∀ τ ∈ Icc r q, E τ ≤ (2 * (c / 100)) ^ 2) ∨
              (w.right < q ∧ E w.right = (2 * (c / 100)) ^ 2)) := by
  obtain ⟨c, hc, Λdetector, hΛdetector, χ, hχ, hCompact, hχBound, ρ, hρ, R, hR, Ψ, d, hd,
    M, hM, hK, hΨ, hDetector⟩ := hu.exists_intermediatePointDetector_at_firstHit_of_rootStrain hν.le hr hκ
  obtain ⟨Λpay, _, hPay⟩ := hu.exists_paid_annularPoint_or_earlierEnergyCrossing hmean hν hr hc base
  have hPower := tendsto_rpow_atTop (show (0 : ℝ) < 5 / 9 by norm_num)
  obtain ⟨Λrate, hΛrate⟩ := eventually_atTop.mp (tendsto_atTop.1 hPower (2 * Λpay))
  let Λ := max Λdetector Λrate
  refine ⟨c, hc, Λ, hΛdetector.trans (le_max_left _ _), χ, hχ, hCompact, hχBound, ρ, hρ,
    R, hR, Ψ, d, hd, M, hM, hK, hΨ, ?_⟩
  intro root hRoot U L hLU hUR t ht x hStrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, center, hcenter, hCrossing, hCap, hEarlier, W, hW, hNorm, i, hRead⟩ :=
    hDetector root ((le_max_left _ _).trans hRoot) U hLU hUR t ht x hStrain base
  let a := periodicDyadicScale j
  let S := periodicIntermediateDyadicModes L U j
  have hRate := hΛrate root ((le_max_right _ _).trans hRoot)
  have ha : Λpay ≤ a := ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    ((mul_comm Λpay 2).le.trans hRate)).trans hjlo
  have hZero : (0 : WaveVector) ∉ S := by
    intro hz
    have h := (mem_periodicIntermediateDyadicModes.mp hz).2.2.1
    simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at h
    exact (periodicDyadicScale_pos j).not_ge h
  have hLo (k : WaveVector) (hk : k ∈ S) : a ≤ frequencyMagnitude k :=
    (mem_periodicIntermediateDyadicModes.mp hk).2.2.1
  have hHi (k : WaveVector) (hk : k ∈ S) : frequencyMagnitude k ≤ 4 * a :=
    ((mem_periodicIntermediateDyadicModes.mp hk).2.2.2.le).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (periodicDyadicScale_pos j).le)
  obtain ⟨w, hLeft, hScale, hWidth, hCase⟩ :=
    hPay a ha S hZero hLo hHi hq.1.le (hq.2.trans ht.2) center hCrossing.ge
  exact ⟨j, hj, hjlo, hjhi, q, hq, center, hcenter, hCrossing, hCap, hEarlier,
    W, w, hW, hNorm, ⟨i, hRead⟩, hLeft, hScale, hWidth, hCase⟩

#print axioms SolvesOn.exists_intermediatePointDetector_at_firstHit_of_rootStrain
#print axioms SolvesOn.exists_paid_intermediatePointDetector_of_rootStrain

end NavierStokes
