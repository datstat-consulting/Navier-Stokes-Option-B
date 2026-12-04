import PeriodicAffineOwnedRetainedPressureTime
import PeriodicAffineOwnedPressureContinuity

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

/-- The retained input modes and their nonzero pairwise sums form one finite
    section for every selector of the first input. -/
noncomputable def affineRetainedConvectionModes (M R : ℝ) : Finset WaveVector :=
  let K := affineRetainedInputModes M R
  K ∪ ((K.product K).image (fun pair => pair.1 + pair.2)).erase 0

theorem zero_notMem_affineRetainedConvectionModes {M R : ℝ} (hM : 0 ≤ M) :
    (0 : WaveVector) ∉ affineRetainedConvectionModes M R := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · have hpos := hM.trans_lt ((mem_affineRetainedInputModes hM).mp h).1
    rw [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hpos
    exact (lt_irrefl 0 hpos)
  · exact Finset.notMem_erase _ _ h

theorem affineRetainedInputModes_subset_convectionModes (M R : ℝ) :
    affineRetainedInputModes M R ⊆ affineRetainedConvectionModes M R :=
  fun _ h => Finset.mem_union.mpr (Or.inl h)

theorem add_mem_affineRetainedConvectionModes {M R : ℝ} {n m : WaveVector}
    (hn : n ∈ affineRetainedInputModes M R) (hm : m ∈ affineRetainedInputModes M R)
    (hne : n + m ≠ 0) : n + m ∈ affineRetainedConvectionModes M R :=
  Finset.mem_union.mpr (Or.inr (Finset.mem_erase.mpr
    ⟨hne, Finset.mem_image.mpr ⟨(n, m), Finset.mem_product.mpr ⟨hn, hm⟩, rfl⟩⟩))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The retained physical test for the actual cutoff projected adjoint,
    together with its selected pressure, has one signed three-packet
    representation throughout the owned interval. The finite section
    depends only on the two input cutoffs. -/
theorem SolvesOn.exists_owned_projectedAdjoint_add_pressure_eq_integrated_analysisSum_with_cover
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 ≤ M) (hk : 0 < k) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let E := affineRetainedConvectionModes M R
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let v (τ : ℝ) (q : WaveVector) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ) q
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let C (τ : ℝ) : Fin 3 → WaveVector → ComplexVelocity := ![a τ, b τ, vP τ]
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff N (a τ) (b τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let G₁ (x : ℝ) := G x - cutoffL2 (measurableSet_physicalLargeInputSet R) (G x)
    let G₂ (x : ℝ) := G₁ x - cutoffL2 (measurableSet_physicalSmallInputSet M) (G₁ x)
    MemLp G₂ 2 (ownershipTimeMeasure (clock s) (clock t)) →
    ∃ J : Finset ℕ, PeriodicConvectionAnalysisExactOn E (zero_notMem_affineRetainedConvectionModes hM) J ∧
      IntegrableOn (fun τ => (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E (zero_notMem_affineRetainedConvectionModes hM)
          (C τ r)) (fun _ _ _ _ => 1)).re) (Ioc s t) ∧
      (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) +
        k * ∫ τ in Ioc s t, (pressure τ).re =
      -(k * ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E (zero_notMem_affineRetainedConvectionModes hM)
          (C τ r)) (fun _ _ _ _ => 1)).re) := by
  intro θ hG K N E clock c a b v vP C pressure F G G₁ G₂ hOwn
  have hθ (τ : ℝ) (hτ : τ ∈ Icc left right) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hA z hz Φ hΦ hrep hτ).of_le (by simp)),
      hcomp.smul_right⟩
  have hSupport : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E :=
    fun _ hn _ hm hne => add_mem_affineRetainedConvectionModes (Finset.mem_filter.mp hn).1 hm hne
  have hPressure : IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) :=
    hu.integrableOn_owned_selectedPressure_cutoffProjectedAdjoint hA scale hs ht e he center hc
      hTime z hz Φ hΦ hrep hχ hcomp E N K
  exact hu.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum_with_cover scale hscale hM hk
    hs ht hst e center θ S g hθ hTime hG E (zero_notMem_affineRetainedConvectionModes hM)
    (affineRetainedInputModes_subset_convectionModes M R) hSupport hOwn hPressure

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6200000 in
/-- The actual cutoff projected adjoint has an integrated signed
    representation with the retained physical test and selected pressure. -/
theorem SolvesOn.exists_owned_projectedAdjoint_add_pressure_eq_integrated_analysisSum
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 ≤ M) (hk : 0 < k) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ)) →
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    let E := affineRetainedConvectionModes M R
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let v (τ : ℝ) (q : WaveVector) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ) q
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let C (τ : ℝ) : Fin 3 → WaveVector → ComplexVelocity := ![a τ, b τ, vP τ]
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff N (a τ) (b τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let G₁ (x : ℝ) := G x - cutoffL2 (measurableSet_physicalLargeInputSet R) (G x)
    let G₂ (x : ℝ) := G₁ x - cutoffL2 (measurableSet_physicalSmallInputSet M) (G₁ x)
    MemLp G₂ 2 (ownershipTimeMeasure (clock s) (clock t)) →
    ∃ J : Finset ℕ,
      (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) +
        k * ∫ τ in Ioc s t, (pressure τ).re =
      -(k * ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E (zero_notMem_affineRetainedConvectionModes hM)
          (C τ r)) (fun _ _ _ _ => 1)).re) := by
  intro θ hG K N E clock c a b v vP C pressure F G G₁ G₂ hOwn
  obtain ⟨J, _, _, hJ⟩ := hu.exists_owned_projectedAdjoint_add_pressure_eq_integrated_analysisSum_with_cover
    hA scale hscale hM hk hs ht hst e he center hc hTime z hz Φ hΦ hrep hχ hcomp S g hG hOwn
  exact ⟨J, hJ⟩

#print axioms SolvesOn.exists_owned_projectedAdjoint_add_pressure_eq_integrated_analysisSum_with_cover
#print axioms SolvesOn.exists_owned_projectedAdjoint_add_pressure_eq_integrated_analysisSum

end NavierStokes
