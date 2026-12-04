import AffineCutoffPiecewiseEnergy
import RootBandRealCutoffEnergy

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1600000 in
/-- A piecewise signed packet momentum equation gives one cutoff energy
    identity for the real velocity. The left and right derivatives at a
    switch may use different packets and force representatives. -/
theorem affineCutoffEnergy_balance_of_piecewise_rootPacketMomentum
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {K : Set V} (hK : IsCompact K) (u : ℝ → Packet)
    {ν γ : ℝ} (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℕ → ℝ → Space →L[ℝ] Space)
    (du : ℕ → ℝ → Packet) (Rpiece : ℕ → Velocity) (ppiece : ℕ → Pressure)
    (R : Velocity) (p : Pressure) :
    let J (j : ℕ) := Icc (τ j) (τ (j + 1))
    let w := rootBandRealVelocity K hK u
    let v : Velocity := fun z => affineSharp (F z.2) (w z)
    let rhs (j : ℕ) (x : Space) (t : ℝ) :=
      spatialTranspose (F' j t) (spatialTranspose (F t).symm.toContinuousLinearMap (w (x, t))) +
        (ν • affineDiffusion (F t) w (x, t) - spatialFDeriv w (x, t) (v (x, t)) -
          γ • spatialPressureGradient (ppiece j) (x, t) + Rpiece j (x, t))
    let diss (t : ℝ) := ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) w (x, t)
    let work (t : ℝ) := ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))
    let flux (t : ℝ) := ∫ x, affineCutoffBoundaryWork χ F w v p ν γ (x, t)
    (∀ t ∈ Icc (τ 0) (τ N), u t ∈ packetFourierBand K) →
    (∀ t ∈ Icc (τ 0) (τ N), affinePhysicalLeray (affineFrameInverseTranspose (F t)) (u t) = u t) →
    (∀ j < N, τ j < τ (j + 1) → ∀ t ∈ J j, HasDerivWithinAt u (du j t) (J j) t) →
    (∀ j < N, τ j < τ (j + 1) → ∀ t ∈ J j,
      HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' j t) (J j) t) →
    (∀ j < N, τ j < τ (j + 1) → ContinuousOn (Rpiece j) (univ ×ˢ J j)) →
    (∀ j < N, τ j < τ (j + 1) → ContinuousOn (ppiece j) (univ ×ˢ J j) ∧
      ContinuousOn (spatialPressureGradient (ppiece j)) (univ ×ˢ J j) ∧
      ∀ t ∈ J j, ContDiff ℝ ∞ (fun x => ppiece j (x, t))) →
    (∀ j < N, τ j < τ (j + 1) → ∀ t ∈ J j, ∀ᵐ x ∂(volume : Measure V),
      rootPacketRealProjection (du j t) x = complexAffineVelocity (rhs j (chart x) t)) →
    (∀ j < N, ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc (τ j) (τ (j + 1)))),
      ∀ᵐ x ∂(volume : Measure Space),
        (χ x ≠ 0 → Rpiece j (x, t) = R (x, t)) ∧ ppiece j (x, t) = p (x, t)) →
    IntervalIntegrable diss volume (τ 0) (τ N) →
    IntervalIntegrable work volume (τ 0) (τ N) →
    IntervalIntegrable flux volume (τ 0) (τ N) →
    affineCutoffEnergy χ F w (τ N) + ν * (∫ t in τ 0..τ N, diss t) =
      affineCutoffEnergy χ F w (τ 0) + (∫ t in τ 0..τ N, work t) + (∫ t in τ 0..τ N, flux t) := by
  intro J w v rhs diss work flux hBand hLeray hdu hF hR hp hEq hMatch hD hWork hFlux
  refine affineCutoffEnergy_balance_of_piecewise_work τ hτ N Rpiece ppiece hMatch hD hWork hFlux ?_
  intro j hj
  rcases lt_or_eq_of_le (hτ (Nat.le_succ j)) with hTime | hTime
  · have hSubset : J j ⊆ Icc (τ 0) (τ N) := fun _ ht =>
      ⟨(hτ (Nat.zero_le j)).trans ht.1, ht.2.trans (hτ hj)⟩
    obtain ⟨hpc, hpg, hps⟩ := hp j hj hTime
    exact affineCutoffEnergy_balance_of_rootBandRealPacketMomentum hTime hχ hχc hK u (du j)
      (hdu j hj hTime) (fun t ht => hBand t (hSubset ht)) F (F' j) (hF j hj hTime)
      (fun t ht => hLeray t (hSubset ht)) (Rpiece j) (ppiece j)
      (hR j hj hTime) hpc hpg hps (hEq j hj hTime)
  · simp [hTime]

end NavierStokes
