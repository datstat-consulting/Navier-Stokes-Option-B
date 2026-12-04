import PeriodicAffineSmoothOutputRecombination
import PeriodicAffineLowOutputDebitTime

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9500000 in
/-- The exact cutoff-adjoint source and its selected pressure use the
    same owned interval as the smooth high-output form. The low-output
    debit is bounded by dissipation on that physical interval. -/
theorem SolvesOn.exists_owned_cutoffAdjoint_smoothHigh_eq_integrated_analysisSum
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R P k B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : 0 < M) (hP : 1 ≤ P)
    (hk : 0 < k) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center corner : ℝ → Space) (hc : ContinuousOn center (Icc left right)) (cell : Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E)
    (wCover wLow : WaveVector → ℂ) (hw₁ : ∀ q, ‖wLow q‖ ≤ 1)
    (hw₀ : ∀ q, P < frequencyMagnitude q → wLow q = 0) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) →
    (∀ τ ∈ Icc s t, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ Icc s t, tsupport (θ τ) ⊆ affinePosition (scale : ℝ) (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)}) →
    (∀ τ ∈ Icc s t, Real.sqrt (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ B) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    (∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) →
    (∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → wCover (n + m) = 1) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let vHigh (τ : ℝ) := affineRetainedWeightedOutputReceiver E (wCover - wLow) (v τ)
    let high (τ : ℝ) : Fin 3 → WaveVector → ComplexVelocity := ![a τ, b τ, vHigh τ]
    let lowWork (τ : ℝ) := (periodicConvectionWork E (a τ) (b τ)
      (affineRetainedWeightedOutputReceiver E wLow (v τ))).re
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ n ∈ E, periodicSelectedPressureCoeff N (a τ) (b τ) n *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) n)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let G₁ (x : ℝ) := G x - cutoffL2 (measurableSet_physicalLargeInputSet R) (G x)
    let G₂ (x : ℝ) := G₁ x - cutoffL2 (measurableSet_physicalSmallInputSet M) (G₁ x)
    MemLp G₂ 2 (ownershipTimeMeasure (clock s) (clock t)) →
    ∃ J : Finset ℕ, PeriodicConvectionAnalysisExactOn E hE₀ J ∧
      let highWork (τ : ℝ) := (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (high τ r)) (fun _ _ _ _ => 1)).re
      IntegrableOn highWork (Ioc s t) ∧
      ν * |∫ τ in Ioc s t, lowWork τ| ≤
        (36 * P * Real.sqrt ((5 * P) ^ 3) * M⁻¹ ^ 2 * B * Real.sqrt (scale : ℝ)) *
          (dissipationMeasure T ν cell u (Ioc (clock s) (clock t))).toReal ∧
      (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) +
        k * ((∫ τ in Ioc s t, (pressure τ).re) + ∫ τ in Ioc s t, lowWork τ) =
      -(k * ∫ τ in Ioc s t, highWork τ) := by
  intro θ hG hdet hCell hCap K N hSum hwCover clock c a b v vHigh high lowWork pressure F G G₁ G₂ hOwn
  let I := Icc s t
  let strip : Set (ℝ × Space) := I ×ˢ univ
  have hI : I ⊆ Icc left right := fun _ h => ⟨hs.1.trans h.1, h.2.trans ht.2⟩
  have hθ (τ : ℝ) (hτ : τ ∈ Icc left right) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hA z hz Φ hΦ hrep hτ).of_le (by simp)),
      hcomp.smul_right⟩
  have hΦ' : ContinuousOn (fun p : ℝ × Space => Φ (chart.symm p.2, p.1)) strip :=
    hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun _ hp => ⟨mem_univ _, hI hp.1⟩)
  have hθC : ContinuousOn (fun p : ℝ × Space => θ p.1 p.2) strip :=
    (hχ.continuous.comp continuous_snd).continuousOn.smul
      (complexPacketRealVelocity.continuous.comp_continuousOn hΦ')
  have hθZero (τ : ℝ) (_ : τ ∈ I) (y : Space) (hy : y ∉ tsupport χ) : θ τ y = 0 := by
    simp only [θ, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  have hscalePos : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hInv (τ : ℝ) : normalizedTime scale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hPress : IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) :=
    hu.integrableOn_owned_selectedPressure_cutoffProjectedAdjoint hA scale hs ht e he center hc hTime
      z hz Φ hΦ hrep hχ hcomp E N K
  obtain ⟨J, hJ, hFull, hBalance⟩ := hu.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum_with_cover
    scale hscale hM.le hk hs ht hst e center θ S g hθ hTime hG E hE₀ hKE hSum hOwn hPress
  have hLow := hu.abs_integral_retained_affineWeightedLowOutput_le_dissipation
    (r := clock s) (s := clock t) (origin := origin) (B := B) hν hscalePos hM hP
    (hTime hs).1 (physicalTime_monotone _ _ hst) (hTime ht).2 e center corner cell θ
    (tsupport χ) hcomp S E hE₀ hKE wLow hw₁ hw₀
  simp only [hInv] at hLow
  obtain ⟨hLowI, hLowBound⟩ := hLow (he.mono hI) (hc.mono hI) hθC hθZero hdet hCell hCap
  have hSol (τ : ℝ) (hτ : τ ∈ Ioc s t) (n : WaveVector) : waveDot n (c τ n) = 0 :=
    velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice (hTime (hI ⟨hτ.1.le, hτ.2⟩))) n
  have hNE : N ⊆ E := (Finset.filter_subset _ _).trans hKE
  have haN (τ : ℝ) (_ : τ ∈ Ioc s t) (q : WaveVector) (hq : q ∉ N) : a τ q = 0 := if_neg hq
  have hbK (τ : ℝ) (_ : τ ∈ Ioc s t) (q : WaveVector) (hq : q ∉ K) : b τ q = 0 := if_neg hq
  have haE (τ : ℝ) (hτ : τ ∈ Ioc s t) (q : WaveVector) (hq : q ∉ E) : a τ q = 0 :=
    haN τ hτ q (fun h => hq (hNE h))
  have hbE (τ : ℝ) (hτ : τ ∈ Ioc s t) (q : WaveVector) (hq : q ∉ E) : b τ q = 0 :=
    hbK τ hτ q (fun h => hq (hKE h))
  have hSa (τ : ℝ) (hτ : τ ∈ Ioc s t) (q : WaveVector) : waveDot q (a τ q) = 0 := by
    by_cases hq : q ∈ N <;> simp [a, hq, hSol τ hτ q]
  have hSb (τ : ℝ) (hτ : τ ∈ Ioc s t) (q : WaveVector) : waveDot q (b τ q) = 0 := by
    by_cases hq : q ∈ K <;> simp [b, hq, hSol τ hτ q]
  obtain ⟨hHigh, hSigned⟩ := owned_retained_smoothHighOutput_eq_integrated_analysisSum
    clock (fun x => (⟪G₂ x, F x⟫_ℂ).re) pressure E N K hE₀ J hJ a b v wCover wLow
      haN hbK haE hbE hSa hSb hwCover hFull hLowI hBalance
  exact ⟨J, hJ, hHigh, hLowBound, hSigned⟩

#print axioms SolvesOn.exists_owned_cutoffAdjoint_smoothHigh_eq_integrated_analysisSum

end NavierStokes
