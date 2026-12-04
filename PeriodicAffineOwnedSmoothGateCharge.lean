import PeriodicAffineOwnedSmoothGateWork
import PeriodicAffineDyadicOutputGate
import PeriodicAffineOwnedNearWorkCharge

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- After paying the two input tails, the selected pressure and the low
    output on the owned prefix, the exact smooth dyadic high work retains
    half of the original signed charge. -/
theorem SolvesOn.owned_smoothDyadicHigh_halfCharge
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R floor k charge inputDebit pressureDebit lowDebit : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 < M) (hfloor : floor ≤ M) (hk : 0 < k)
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → AffinePacketVectorL2) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource)
    (Jinput Jcover Jlow Jhigh : Finset ℤ) (E : Finset WaveVector)
    (hSplit : periodicDyadicOutputMultiplier Jcover - periodicDyadicOutputMultiplier Jlow =
      periodicDyadicOutputMultiplier Jhigh)
    (hPad : ∀ n ∉ E, periodicDyadicOutputMultiplier Jhigh n = 0) :
    let w (n : WaveVector) := (periodicDyadicOutputMultiplier Jinput n).re
    ∀ (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1),
    (∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) →
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ)
      (θ τ) {n | floor < frequencyMagnitude n} (g τ)) →
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → periodicDyadicOutputMultiplier Jcover (n + m) = 1) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) (q : WaveVector) := periodicDyadicOutputMultiplier Jinput q • velocityFourierCoeff
      (fun x => u (x, clock τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let lowWork (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jlow) (v τ))).re
    let highWork (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
      (fun q => periodicDyadicOutputMultiplier Jhigh q • lerayMode q (v τ q))).re
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let GRet (x : ℝ) := physicalSourceRealMultiplier
      (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (G x)
    let original := ∫ x in Ioc (clock s) (clock t), (⟪G x, F x⟫_ℂ).re
    let retained := ∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re
    MemLp GRet 2 (ownershipTimeMeasure (clock s) (clock t)) →
    IntegrableOn lowWork (Ioc s t) →
    k * charge ≤ |original| → ν * |original - retained| ≤ k * inputDebit →
    ν * |∫ τ in Ioc s t, (pressure τ).re| ≤ pressureDebit →
    ν * |∫ τ in Ioc s t, lowWork τ| ≤ lowDebit →
    inputDebit + pressureDebit + lowDebit ≤ ν * (charge / 2) →
    IntegrableOn highWork (Ioc s t) ∧ charge / 2 ≤ |∫ τ in Ioc s t, highWork τ| := by
  intro w hw hSupport θ hSource D hSum hCover clock c v lowWork highWork pressure F G GRet original retained
    hOwn hLow hCharge hInput hPressure hLowDebit hPay
  have hOutputEq (τ : ℝ) :
      affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jhigh) (v τ) =
        (fun q => periodicDyadicOutputMultiplier Jhigh q • lerayMode q (v τ q)) :=
    affineRetainedWeightedOutputReceiver_eq_smul_of_supported E _ _ hPad
  have hRead := hu.owned_smoothInput_smoothHighWork_eq hA scale hscale hM hfloor hk hs ht hst
    e he center hc hTime z hz Φ hΦ hrep hχ hcomp g w hw hSupport E
    (periodicDyadicOutputMultiplier Jcover) (periodicDyadicOutputMultiplier Jlow)
    hSource hSum hCover hOwn
  simp only [hSplit] at hRead
  obtain ⟨hHigh, hExact⟩ := hRead hLow
  let rawHigh (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ)
    (affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jhigh) (v τ))).re
  have hHighEq : rawHigh = highWork := by
    funext τ
    unfold rawHigh highWork
    rw [hOutputEq τ]
  change IntegrableOn rawHigh (Ioc s t) at hHigh
  change retained + k * ((∫ τ in Ioc s t, (pressure τ).re) + ∫ τ in Ioc s t, lowWork τ) =
    -(k * ∫ τ in Ioc s t, rawHigh τ) at hExact
  rw [hHighEq] at hHigh hExact
  exact ⟨hHigh, retained_smoothHigh_halfCharge_of_dissipation_debits hν hk hExact hCharge
    hInput hPressure hLowDebit hPay⟩

end NavierStokes
