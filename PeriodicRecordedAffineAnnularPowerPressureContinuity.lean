import PeriodicRecordedAffineAnnularPowerPressure
import PeriodicAffineOwnedPressureContinuity

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1300000 in
/-- The selected pressure correction for the power-restricted raw source
    is integrable on the same owned interval and against the same cutoff
    adjoint receiver. -/
theorem SolvesOn.integrableOn_owned_annularPowerPressure
    {K : Set V} (hK : IsCompact K) {T ν left right s t origin M R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (scale : ℝˣ) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right)
    (e : ℝ → Space ≃L[ℝ] Space) (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime (scale : ℝ) origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ) (O : Finset WaveVector) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime (scale : ℝ) origin τ))
    IntegrableOn (fun τ => (affineAnnularPowerPressure (scale : ℝ) M R O (e τ) (center τ) (θ τ) (c τ)).re)
      (Ioc s t) := by
  classical
  intro θ c
  let D := annularCutoffModes R
  let N := D.filter (fun n => M < frequencyMagnitude n)
  let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
  let b (τ : ℝ) (n : WaveVector) := if n ∈ D then c τ n else 0
  have hOwned := hu.integrableOn_owned_selectedPressure_cutoffProjectedAdjoint
    hK scale hs ht e he center hc hTime z hz Φ hΦ hrep hχ hcomp O N D
  apply hOwned.congr
  filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with τ hτ
  have hτ' : τ ∈ Icc left right := ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
  have hb : lowInputModes R (c τ) = b τ :=
    hu.lowInputModes_eq_annularCutoffVelocityModes hν hmean (hTime hτ') R
  have ha : lowInputModes R (fun n => if M < frequencyMagnitude n then c τ n else 0) = a τ := by
    funext n
    by_cases hn : M < frequencyMagnitude n
    · have h := congrFun hb n
      change (if frequencyMagnitude n ≤ R then c τ n else 0) = if n ∈ D then c τ n else 0 at h
      simp only [lowInputModes, a, N, Finset.mem_filter, hn, and_true, if_true, h]
    · simp [lowInputModes, a, N, hn]
  have hN : ∀ n ∉ N, a τ n = 0 := fun n hn => if_neg hn
  have hD : ∀ n ∉ D, a τ n = 0 := fun n hn => hN n
    (fun hn' => hn (Finset.filter_subset _ _ hn'))
  have hCoeff (q : WaveVector) :
      periodicSelectedPressureCoeff D (a τ) (b τ) q = periodicSelectedPressureCoeff N (a τ) (b τ) q := by
    rw [periodicSelectedPressureCoeff_eq_pressureMode D (a τ) (b τ) hD,
      periodicSelectedPressureCoeff_eq_pressureMode N (a τ) (b τ) hN]
  unfold affineAnnularPowerPressure
  simp only [show annularCutoffModes R = D from rfl, ha, hb, hCoeff]
  rfl

#print axioms SolvesOn.integrableOn_owned_annularPowerPressure

end NavierStokes
