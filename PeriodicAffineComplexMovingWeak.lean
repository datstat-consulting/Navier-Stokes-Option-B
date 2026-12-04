import PeriodicAffineCutoffPressureFreeWeak
import PeriodicAffineComplexPressureTest

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

noncomputable def complexPacketRealVelocity : C³ →L[ℝ] Space :=
  ({ toFun := fun z i => (z.ofLp i).re
     map_add' := fun z y => funext fun i => Complex.add_re (z.ofLp i) (y.ofLp i)
     map_smul' := fun a z => funext fun i => Complex.reCLM.map_smul a (z.ofLp i) } :
       C³ →ₗ[ℝ] Space).toContinuousLinearMap

set_option maxHeartbeats 8000000 in
/-- The real part of a complex moving Leray-adjoint test satisfies the
    cutoff weak momentum identity with the full pressure gradient removed. -/
theorem SolvesOn.periodicAffineLowCutoffMomentum_complexAdjoint_movingTest
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Ψ Ψ' : V × ℝ → C³)
    (hΨ : ContinuousOn Ψ (tsupport χ ×ˢ Icc a b))
    (hΨ' : ContinuousOn Ψ' (tsupport χ ×ˢ Icc a b))
    (hΨderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Ψ (y, s)) (Ψ' (y, t)) (Icc a b) t)
    (hsol : ∀ t ∈ Icc a b, ∃ v : Packet, ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y = Ψ (y, t)) :
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let Vcut (z : V × ℝ) := χS (chart z.1) • W (chart z.1, z.2)
    let f (z : V × ℝ) := dotVelocity (complexPacketRealVelocity (Ψ z)) (Vcut z)
    let g (z : V × ℝ) := dotVelocity (complexPacketRealVelocity (Ψ' z)) (Vcut z) +
      dotVelocity (complexPacketRealVelocity (Ψ z)) (N (chart z.1, z.2))
    (∫ y, f (y, b)) - (∫ y, f (y, a)) = ∫ t in a..b, ∫ y, g (y, t) := by
  intro χS W N Vcut f g
  let Φ (z : V × ℝ) := complexPacketRealVelocity (Ψ z)
  let Φ' (z : V × ℝ) := complexPacketRealVelocity (Ψ' z)
  have hΦ : ContinuousOn Φ (tsupport χ ×ˢ Icc a b) :=
    complexPacketRealVelocity.continuous.comp_continuousOn hΨ
  have hΦ' : ContinuousOn Φ' (tsupport χ ×ˢ Icc a b) :=
    complexPacketRealVelocity.continuous.comp_continuousOn hΨ'
  have hderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t := by
    intro y hy t ht
    exact complexPacketRealVelocity.hasFDerivAt.comp_hasDerivWithinAt t (hΨderiv y hy t ht)
  apply hu.periodicAffineLowCutoffMomentum_pressureFree_movingTest hν hM hab scale F center
    hclock hchart χ hχ hc Φ Φ' hΦ hΦ' hderiv
  intro t ht
  obtain ⟨v, hv⟩ := hsol t ht
  exact hu.integrable_and_integral_periodicCutoffPressure_complexAdjoint_zero
    scale center F (hclock ht) χ hχ hc (fun y => Ψ (y, t)) v hv

end NavierStokes
