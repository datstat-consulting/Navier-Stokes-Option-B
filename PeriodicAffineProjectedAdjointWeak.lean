import AffineProjectedAdjointContinuumTest
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 8000000 in
/-- The fixed solenoidal projection of a continuum annular adjoint can be
    used in the cutoff momentum equation. Its projected evolution retains
    the coupling to the discarded component as an explicit residual. -/
theorem SolvesOn.exists_periodicAffine_projectedAdjoint_weakTest
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let w' (t : ℝ) := L ((A t).adjoint (z t))
    let residual (t : ℝ) := L ((A t).adjoint (z t - w t))
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    ∃ Ψ Ψ' : V × ℝ → C³,
      ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Ψ (y, s)) (Ψ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (w' t : V → C³)) ∧
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt w
        (L ((A t).adjoint (w t)) + residual t) (Icc a b) t) ∧
      (∀ t, ‖residual t‖ ≤ ‖L‖ * (‖A t‖ * ‖z t - w t‖)) ∧
      (∫ y, dotVelocity (complexPacketRealVelocity (Ψ (y, b))) (Vcut (y, b))) -
        (∫ y, dotVelocity (complexPacketRealVelocity (Ψ (y, a))) (Vcut (y, a))) =
        ∫ t in a..b, ∫ y,
          (dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
            dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) := by
  intro L w w' residual χS W N Vcut
  obtain ⟨Ψ, Ψ', hΨ, hΨ', htime, hrep, hrep', hsol, hwband, hwevol, hres⟩ :=
    exists_projected_compactBand_adjoint_test hK hab A hA z hz hband
  have hsolTest : ∀ t ∈ Icc a b, ∃ v : Packet, ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y = Ψ (y, t) := by
    intro t ht
    refine ⟨w t, ?_⟩
    rw [hsol t ht (affineFrameInverseTranspose (F t))]
    exact (hrep t ht).symm
  have hΨcut : ContinuousOn Ψ (tsupport χ ×ˢ Icc a b) :=
    hΨ.mono (fun q hq => ⟨mem_univ _, hq.2⟩)
  have hΨ'cut : ContinuousOn Ψ' (tsupport χ ×ˢ Icc a b) :=
    hΨ'.mono (fun q hq => ⟨mem_univ _, hq.2⟩)
  have htimeCut : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Ψ (y, s)) (Ψ' (y, t)) (Icc a b) t :=
    fun y _ t ht => htime y t ht
  have hweak := hu.periodicAffineLowCutoffMomentum_complexAdjoint_movingTest
    hν hM hab scale F center hclock hchart χ hχ hc Ψ Ψ' hΨcut hΨ'cut htimeCut hsolTest
  exact ⟨Ψ, Ψ', hΨ, hΨ', htime, hrep, hrep', hwband, hwevol, hres, hweak⟩

end NavierStokes
