import PeriodicAffineHighCanonicalSlice

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- Any choice of the cutoff-adjoint source bundle has the same exact
    high-convection pairing on a regular time slice. -/
theorem SolvesOn.periodicAffine_highConvection_eq_selected_source_slice
    {K : Set V} (hK : IsCompact K) {T ν M origin t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (corner : Space)
    (hdet : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hcore : tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition (scale : ℝ) (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (test : Packet) (htest : test ∈ packetFourierBand K) (Φ : V → C³) (hΦc : Continuous Φ)
    (hΦ : Φ =ᵐ[vol] (test : V → C³)) (g : PhysicalPeriodicSource)
    (hg : ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel (scale : ℝ) (F t) (center t)
        (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x)))
        {n | M < frequencyMagnitude n} j i)),
      g = ∑ k : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel (scale : ℝ) (F t) (center t)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x)))
          {n | M < frequencyMagnitude n} k.1 k.2) (hk k.1 k.2)) :
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Φ y))
      (periodicAffineLowCutoffHighConvection M scale origin F center (fun x => χ (chart.symm x)) u (chart y, t))) =
      (⟪g, normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  obtain ⟨hkc, hwork⟩ := hu.periodicAffine_highConvection_eq_canonical_sourceBundle_slice
    hK scale hscale F center corner hdet ht hmean χ hχ hc hcore test htest Φ hΦc hΦ
  obtain ⟨hkg, hg⟩ := hg
  have heq : hkg = hkc := Subsingleton.elim _ _
  rw [heq] at hg
  rw [hg]
  exact hwork

end NavierStokes
