import PeriodicAffineSmoothInputReceiverWork
import PeriodicAffineSmoothInputPressureContinuity
import PeriodicAffineOwnedRetainedPressureTime

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9700000 in
/-- The smooth input source and its matching selected pressure use the
    same signed projected Fourier work on the owned prefix. -/
theorem SolvesOn.owned_smoothInput_add_pressure_eq_integrated_work
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R floor k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 < M) (hfloor : floor ≤ M) (hk : 0 < k)
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (E : Finset WaveVector) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ)
      (θ τ) {n | floor < frequencyMagnitude n} (g τ)) →
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) (q : WaveVector) :=
      (w q : ℂ) • velocityFourierCoeff (fun x => u (x, clock τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let GRet (x : ℝ) := physicalSourceRealMultiplier
      (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (G x)
    MemLp GRet 2 (ownershipTimeMeasure (clock s) (clock t)) →
    let projected (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (vP τ)).re
    IntegrableOn projected (Ioc s t) ∧
    (∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re) +
      k * ∫ τ in Ioc s t, (pressure τ).re =
    -(k * ∫ τ in Ioc s t, projected τ) := by
  intro θ hG D hSum clock c v vP pressure F G GRet hOwn projected
  have hθ (τ : ℝ) (hτ : τ ∈ Icc left right) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hA z hz Φ hΦ hrep hτ).of_le (by simp)),
      hcomp.smul_right⟩
  have hSub : Ioc s t ⊆ Icc left right := fun _ hτ => ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
  have hPressure : IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) := by
    have hCont : ContinuousOn pressure (Icc left right) :=
      hu.continuousOn_smoothInputPressure_cutoffProjectedAdjoint hA (M := M) (R := R)
        (hs.1.trans hs.2) e he center hc hTime z hz Φ hΦ hrep hχ hcomp E w
    exact ((Complex.continuous_re.comp_continuousOn hCont).integrableOn_compact isCompact_Icc).mono_set hSub
  let gRet (τ : ℝ) := physicalSourceRealMultiplier
    (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (g τ)
  let owning (x : ℝ) := (⟪GRet x, F x⟫_ℂ).re
  let raw (τ : ℝ) := (⟪gRet τ, F (clock τ)⟫_ℂ).re
  have hSigned (τ : ℝ) (hτ : τ ∈ Icc left right) : raw τ + (pressure τ).re = -projected τ := by
    have hSlice : ⟪gRet τ, F (clock τ)⟫_ℂ + pressure τ =
        -periodicConvectionWork E (c τ) (c τ) (vP τ) :=
      hu.inner_smoothInputGate_affineHighSource_add_pressure_eq_projectedWork (hTime hτ)
        (hθ τ hτ).1 (hθ τ hτ).2 (hG τ hτ) w hw hM hfloor hSupport E hSum
    exact congrArg Complex.re hSlice
  have hMask (x : ℝ) : GRet x = k • ((((scale : ℝ) : ℂ) ^ 2) • gRet (normalizedTime scale origin x)) := by
    simp only [GRet, G, gRet, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]
  have hScalePair (x : ℝ) :
      owning x = k * ((scale : ℝ) ^ 2 * (⟪gRet (normalizedTime scale origin x), F x⟫_ℂ).re) := by
    rw [show owning x = (⟪GRet x, F x⟫_ℂ).re from rfl, hMask, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (⟪(k : ℂ) • _, F x⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, ← Complex.ofReal_pow,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hInv (τ : ℝ) : normalizedTime scale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]; ring
  have hClockLe : clock s ≤ clock t := physicalTime_monotone _ _ hst
  let μ := ownershipTimeMeasure (clock s) (clock t)
  have hSource : MemLp F 2 μ := hu.memLp_physicalPeriodicSource (hTime hs).1 (hTime ht).2
  have hOwnInt : IntervalIntegrable owning volume (clock s) (clock t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hClockLe).mpr
    have hp : Integrable (fun x => ⟪GRet x, F x⟫_ℂ) μ := by
      refine (L2.integrable_inner (𝕜 := ℂ) (hOwn.toLp GRet) (hSource.toLp F)).congr ?_
      filter_upwards [hOwn.coeFn_toLp, hSource.coeFn_toLp] with x hg hf
      rw [hg, hf]
    exact hp.re
  have hPull : IntervalIntegrable (fun τ => owning (clock τ)) volume s t := by
    have h := (hOwnInt.comp_add_right origin).comp_mul_left (c := (scale : ℝ)⁻¹ ^ 2)
    have hn : IntervalIntegrable (fun τ => owning (clock τ)) volume
        (normalizedTime scale origin (clock s)) (normalizedTime scale origin (clock t)) := by
      simpa only [clock, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm ((scale : ℝ) ^ 2)] using h
    simpa only [hInv] using hn
  have hRead (τ : ℝ) : owning (clock τ) = (k * (scale : ℝ) ^ 2) * raw τ := by
    rw [hScalePair, hInv]
    exact (mul_assoc k ((scale : ℝ) ^ 2) (raw τ)).symm
  have hPos : 0 < k * (scale : ℝ) ^ 2 := mul_pos hk (sq_pos_of_pos (zero_lt_one.trans_le hscale))
  have hRawInt : IntervalIntegrable raw volume s t := by
    have h := hPull.const_mul ((k * (scale : ℝ) ^ 2)⁻¹)
    simpa only [hRead, ← mul_assoc, inv_mul_cancel₀ hPos.ne', one_mul] using h
  have hClockWork : (∫ x in Ioc (clock s) (clock t), owning x) = k * ∫ τ in Ioc s t, raw τ := by
    simp_rw [hScalePair]
    rw [integral_const_mul]
    have hh := integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst raw gRet F (fun τ _ => rfl)
    simp_rw [← Complex.ofReal_pow, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    exact congrArg (k * ·) hh
  have hRawOn := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hRawInt
  have hProjectedOn : IntegrableOn projected (Ioc s t) := (hRawOn.add hPressure).neg.congr (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with τ hτ
    change -(raw τ + (pressure τ).re) = projected τ
    rw [hSigned τ (hSub hτ), neg_neg])
  refine ⟨hProjectedOn, ?_⟩
  change (∫ x in Ioc (clock s) (clock t), owning x) + k * (∫ τ in Ioc s t, (pressure τ).re) = _
  rw [hClockWork, ← mul_add, ← integral_add hRawOn hPressure]
  have hSignedInt : (∫ τ in Ioc s t, raw τ + (pressure τ).re) = -∫ τ in Ioc s t, projected τ := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioc (fun τ hτ => hSigned τ (hSub hτ))
  rw [hSignedInt, mul_neg]


set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- The direct signed work also admits an exact analysis on one common
    finite dyadic shell list. -/
theorem SolvesOn.exists_owned_smoothInput_add_pressure_eq_integrated_analysisSum
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R floor k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 < M) (hfloor : floor ≤ M) (hk : 0 < k)
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space)
    (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ)
      (θ τ) {n | floor < frequencyMagnitude n} (g τ)) →
    let D := affineRetainedInputModes M (4 * R)
    D ⊆ E →
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) (q : WaveVector) :=
      (w q : ℂ) • velocityFourierCoeff (fun x => u (x, clock τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ E then lerayMode q (v τ q) else 0
    let C (τ : ℝ) : Fin 3 → WaveVector → ComplexVelocity := ![c τ, c τ, vP τ]
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin x))
    let GRet (x : ℝ) := physicalSourceRealMultiplier
      (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (G x)
    MemLp GRet 2 (ownershipTimeMeasure (clock s) (clock t)) →
    ∃ J : Finset ℕ, PeriodicConvectionAnalysisExactOn E hE₀ J ∧
      let projected (τ : ℝ) := (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re
      IntegrableOn projected (Ioc s t) ∧
      (∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re) +
        k * ∫ τ in Ioc s t, (pressure τ).re =
      -(k * ∫ τ in Ioc s t, projected τ) := by
  intro θ hG D hDE hSum clock c v vP C pressure F G GRet hOwn
  obtain ⟨hInt, hRead⟩ := hu.owned_smoothInput_add_pressure_eq_integrated_work
    hA scale hscale hM hfloor hk hs ht hst e he center hc hTime z hz Φ hΦ hrep hχ hcomp
    g w hw hSupport E hG hSum hOwn
  obtain ⟨J, hJ⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  let work (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (vP τ)).re
  let projected (τ : ℝ) := (periodicDyadicConvectionAnalysisSum J
    (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re
  have hPoint (τ : ℝ) (hτ : τ ∈ Ioc s t) : work τ = projected τ := by
    have hτT : clock τ ∈ Ico 0 T := hTime ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
    have hcOff (n : WaveVector) (hn : n ∉ E) : c τ n = 0 := by
      have hw₀ : w n = 0 := by
        by_contra h
        exact hn (hDE ((mem_affineRetainedInputModes hM.le).mpr (hSupport n h)))
      simp [c, hw₀]
    have hcSol (n : WaveVector) : waveDot n (c τ n) = 0 := by
      change waveDot n ((w n : ℂ) • velocityFourierCoeff (fun x => u (x, clock τ)) n) = 0
      rw [waveDot_smul, velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice hτT) n, mul_zero]
    have hC₀ (j : Fin 3) (n : WaveVector) (hn : n ∉ E) : C τ j n = 0 := by
      fin_cases j
      · exact hcOff n hn
      · exact hcOff n hn
      · exact if_neg hn
    have hCS (j : Fin 3) (n : WaveVector) : waveDot n (C τ j n) = 0 := by
      fin_cases j
      · exact hcSol n
      · exact hcSol n
      · change waveDot n (vP τ n) = 0
        by_cases hn : n ∈ E <;> simp [vP, hn]
    exact congrArg Complex.re (hJ (C τ) hC₀ hCS)
  have hProjected : IntegrableOn projected (Ioc s t) := hInt.congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hPoint τ hτ)
  refine ⟨J, hJ, hProjected, ?_⟩
  have hEq : (∫ τ in Ioc s t, work τ) = ∫ τ in Ioc s t, projected τ :=
    setIntegral_congr_fun measurableSet_Ioc hPoint
  rw [← hEq]
  exact hRead

#print axioms SolvesOn.owned_smoothInput_add_pressure_eq_integrated_work
#print axioms SolvesOn.exists_owned_smoothInput_add_pressure_eq_integrated_analysisSum

end NavierStokes
