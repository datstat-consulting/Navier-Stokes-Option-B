import PeriodicAffineSmoothInputOwnedWork
import PeriodicAffineSmoothOutputRecombination

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2200000 in
/-- The two smooth input gates and the smooth high output gate use the
    same owned prefix as the original source. The exact signed identity
    records the matching pressure and the paid low-output work. -/
theorem SolvesOn.owned_smoothInput_smoothHighWork_eq
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R floor k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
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
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (E : Finset WaveVector)
    (wCover wLow : WaveVector → ℂ) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ)
      (θ τ) {n | floor < frequencyMagnitude n} (g τ)) →
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → wCover (n + m) = 1) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) (q : WaveVector) := (w q : ℂ) • velocityFourierCoeff (fun x => u (x, clock τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let work (w₀ : WaveVector → ℂ) (τ : ℝ) :=
      (periodicConvectionWork E (c τ) (c τ) (affineRetainedWeightedOutputReceiver E w₀ (v τ))).re
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let GRet (x : ℝ) := physicalSourceRealMultiplier
      (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (G x)
    MemLp GRet 2 (ownershipTimeMeasure (clock s) (clock t)) →
    IntegrableOn (work wLow) (Ioc s t) →
    IntegrableOn (work (wCover - wLow)) (Ioc s t) ∧
    (∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re) +
      k * ((∫ τ in Ioc s t, (pressure τ).re) + ∫ τ in Ioc s t, work wLow τ) =
      -(k * ∫ τ in Ioc s t, work (wCover - wLow) τ) := by
  intro θ hG D hSum hCover clock c v work pressure F G GRet hOwn hLowInt
  obtain ⟨hInt, hSame⟩ := hu.owned_smoothInput_add_pressure_eq_integrated_work
    hA scale hscale hM hfloor hk hs ht hst e he center hc hTime z hz Φ hΦ hrep hχ hcomp g w hw hSupport E
    hG hSum hOwn
  have hGate (τ : ℝ) (n : WaveVector) (hn : n ∉ D) : c τ n = 0 := by
    have hw₀ : w n = 0 := by
      by_contra h
      exact hn ((mem_affineRetainedInputModes hM.le).mpr (hSupport n h))
    simp [c, hw₀]
  let full (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
  let projected (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (full τ)).re
  change IntegrableOn projected (Ioc s t) at hInt
  have hSplit (τ : ℝ) : projected τ - work wLow τ = work (wCover - wLow) τ :=
    congrArg Complex.re (periodicConvectionWork_sub_weightedLowOutput_eq_smoothHighOutput
      E D D (c τ) (c τ) (v τ) wCover wLow (hGate τ) (hGate τ) hCover)
  have hHigh : IntegrableOn (work (wCover - wLow)) (Ioc s t) := (hInt.sub hLowInt).congr (by
    exact Filter.Eventually.of_forall hSplit)
  have hIntegral : (∫ τ in Ioc s t, projected τ) - (∫ τ in Ioc s t, work wLow τ) =
      ∫ τ in Ioc s t, work (wCover - wLow) τ := by
    rw [← integral_sub hInt hLowInt]
    exact setIntegral_congr_fun measurableSet_Ioc fun τ _ => hSplit τ
  refine ⟨hHigh, ?_⟩
  change (∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re) +
    k * (∫ τ in Ioc s t, (pressure τ).re) = -(k * ∫ τ in Ioc s t, projected τ) at hSame
  rw [← hIntegral]
  linarith only [hSame]

end NavierStokes
