import PeriodicRecordedAffineAnnularOwnedHighSource
import PeriodicAffineSmoothInputOwnedWork
import PeriodicAffineDyadicOutputGate
import PeriodicAffineSmoothOutputRecombination
import PeriodicAffineOwnedNearWorkCharge
import PeriodicRecurrentEnergy

open Filter MeasureTheory Set
open scoped Classical ContDiff ENNReal InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- For the projected high source, the retained input pair and its pressure
    test both read precisely the original annular output. -/
theorem SolvesOn.inner_annular_retainedInput_add_pressure_eq_projectedWork
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (O E : Finset WaveVector) (hOE : O ⊆ E) :
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let v := affineHighOutputReceiver scale e center θ
    let vP (q : WaveVector) := if q ∈ O then lerayMode q (v q) else 0
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    let pressure := (↑(scale⁻¹ ^ 2) : ℂ) * (∑ q ∈ O, periodicSelectedPressureCoeff D c c q *
      affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
        (fun y => (spatialDivergence θ y : ℂ)) q)
    ⟪physicalAnnularOutputProjection O gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ + pressure =
      -periodicConvectionWork O c c vP := by
  intro D hSum c v vP gRet pressure
  let b (q : WaveVector) : ℝ := if q ∈ O then 1 else 0
  have hb (q : WaveVector) : b q ∈ Icc (0 : ℝ) 1 := by by_cases hq : q ∈ O <;> simp [b, hq]
  have hProj : physicalSourceOutputRealMultiplier b hb = physicalAnnularOutputProjection O := rfl
  have hRaw := hu.inner_smoothInputGate_affineHighSource_eq_outputGated_rawWork
    ht hθ hθc hG w hw hM hfloor hSupport b hb E hSum
  change ⟪physicalSourceOutputRealMultiplier b hb gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
    -periodicRawConvectionWork E D c c (fun q => (b q : ℂ) • v q) at hRaw
  have hRestrict : periodicRawConvectionWork E D c c (fun q => (b q : ℂ) • v q) =
      periodicRawConvectionWork O D c c v := by
    unfold periodicRawConvectionWork
    refine (Finset.sum_subset hOE (fun q _ hq => ?_)).symm.trans ?_
    · simp only [b, if_neg hq, Complex.ofReal_zero, zero_smul, Pi.zero_apply, star_zero, zero_mul,
        Finset.sum_const_zero, mul_zero]
    · exact Finset.sum_congr rfl fun q hq => by simp only [b, if_pos hq, Complex.ofReal_one, one_smul]
  rw [hProj, hRestrict] at hRaw
  have hOff (n : WaveVector) (hn : n ∉ D) : c n = 0 := by
    have hzero : w n = 0 := by
      by_contra h
      exact hn ((mem_affineRetainedInputModes hM.le).mpr (hSupport n h))
    simp [c, hzero]
  let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
  have hSplit : periodicRawConvectionWork O D c c v =
      periodicConvectionWork O c c vP + periodicRawConvectionWork O D c c vL :=
    periodicRawConvectionWork_eq_projected_add_longitudinal O D c c v hOff
  have hPressure : -periodicRawConvectionWork O D c c vL = -pressure :=
    neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence O D c c scale e center hθ hθc
  rw [hRaw, hSplit, neg_add, hPressure, add_assoc, neg_add_cancel, add_zero]

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6600000 in
/-- Read the retained physical source on its owned time interval. The two
    selected inputs and the annular output agree in the pressure and Leray
    pairings. -/
theorem SolvesOn.owned_annular_retainedInput_add_pressure_eq_integrated_work
    {A : Set V} (hA : IsCompact A) {T ν left right origin s t M R floor k : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 < M) (hfloor : floor ≤ M) (hk : 0 < k)
    (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → AffinePacketVectorL2) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand A)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[(volume : Measure V)]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (g : ℝ → PhysicalPeriodicSource) (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (O E : Finset WaveVector) (hOE : O ⊆ E) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    (∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ)
      (θ τ) {n | floor < frequencyMagnitude n} (g τ)) →
    let D := affineRetainedInputModes M (4 * R)
    (∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → n + m ∈ E) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) (q : WaveVector) :=
      (w q : ℂ) • velocityFourierCoeff (fun x => u (x, clock τ)) q
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ O then lerayMode q (v τ q) else 0
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ O, periodicSelectedPressureCoeff D (c τ) (c τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let gRet (τ : ℝ) := physicalAnnularOutputProjection O
      (physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) (g τ))
    let GRet (x : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • gRet (normalizedTime scale origin x))
    MemLp GRet 2 (ownershipTimeMeasure (clock s) (clock t)) →
    IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) →
    let projected (τ : ℝ) := (periodicConvectionWork O (c τ) (c τ) (vP τ)).re
    IntegrableOn projected (Ioc s t) ∧
    (∫ x in Ioc (clock s) (clock t), (⟪GRet x, F x⟫_ℂ).re) +
      k * ∫ τ in Ioc s t, (pressure τ).re = -(k * ∫ τ in Ioc s t, projected τ) := by
  intro θ hG D hSum clock c v vP pressure F gRet GRet hOwn hPressure projected
  let owning (x : ℝ) := (⟪GRet x, F x⟫_ℂ).re
  let raw (τ : ℝ) := (⟪gRet τ, F (clock τ)⟫_ℂ).re
  have hθ (τ : ℝ) (hτ : τ ∈ Icc left right) : ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ) :=
    ⟨hχ.smul ((contDiff_projectedCutoffAdjointSlice hA z hz Φ hΦ hrep hτ).of_le (by simp)), hcomp.smul_right⟩
  have hSigned (τ : ℝ) (hτ : τ ∈ Icc left right) : raw τ + (pressure τ).re = -projected τ :=
    congrArg Complex.re (hu.inner_annular_retainedInput_add_pressure_eq_projectedWork (hTime hτ)
      (hθ τ hτ).1 (hθ τ hτ).2 (hG τ hτ) w hw hM hfloor hSupport O E hOE hSum)
  have hScalePair (x : ℝ) :
      owning x = k * ((scale : ℝ) ^ 2 * (⟪gRet (normalizedTime scale origin x), F x⟫_ℂ).re) := by
    change (⟪(k : ℂ) • _, F x⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, ← Complex.ofReal_pow,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hInv (τ : ℝ) : normalizedTime scale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    ring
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
    have hh := integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst raw gRet F (fun _ _ => rfl)
    simp_rw [← Complex.ofReal_pow, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    exact congrArg (k * ·) hh
  have hRawOn := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hRawInt
  have hSub : Ioc s t ⊆ Icc left right := fun _ h => ⟨hs.1.trans h.1.le, h.2.trans ht.2⟩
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

/-- When the smooth high output fits the annulus, its exact work is the
    annular Leray work less the low multiplier restricted to that annulus. -/
theorem periodicConvectionWork_annular_sub_low_eq_smoothHigh
    (O E D : Finset WaveVector) (hOE : O ⊆ E) (cover : Finset ℤ) (P : ℝ)
    (c v : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0)
    (hCover : ∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → periodicDyadicOutputMultiplier cover (n + m) = 1) :
    let Jlow := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let wLow (q : WaveVector) := if q ∈ O then periodicDyadicOutputMultiplier Jlow q else 0
    let wHigh := periodicDyadicOutputMultiplier (cover \ Jlow)
    let vP (q : WaveVector) := if q ∈ O then lerayMode q (v q) else 0
    (∀ n ∈ D, ∀ m ∈ D, wHigh (n + m) ≠ 0 → n + m ∈ O) →
    periodicConvectionWork O c c vP - periodicConvectionWork E c c (affineRetainedWeightedOutputReceiver E wLow v) =
      periodicConvectionWork E c c (fun q => wHigh q • lerayMode q (v q)) := by
  intro Jlow wLow wHigh vP hHigh
  let vO (q : WaveVector) := if q ∈ O then v q else 0
  have hFull : (fun q => if q ∈ E then lerayMode q (vO q) else 0) = vP := by
    funext q
    by_cases hq : q ∈ O
    · simp [vO, vP, hq, hOE hq]
    · by_cases he : q ∈ E <;> simp [vO, vP, hq, he]
  have hLow : affineRetainedWeightedOutputReceiver E (periodicDyadicOutputMultiplier Jlow) vO =
      affineRetainedWeightedOutputReceiver E wLow v := by
    funext q
    by_cases hq : q ∈ O
    · simp [affineRetainedWeightedOutputReceiver, vO, wLow, hq, hOE hq]
    · by_cases he : q ∈ E <;> simp [affineRetainedWeightedOutputReceiver, vO, wLow, hq, he]
  have hFullWork : periodicConvectionWork E c c vP = periodicConvectionWork O c c vP :=
    periodicConvectionWork_eq_on_test_support hOE c c vP (fun q hq => if_neg hq)
  let clipped := affineRetainedWeightedOutputReceiver E wHigh vO
  let high (q : WaveVector) := wHigh q • lerayMode q (v q)
  have hClippedSol (q : WaveVector) (hq : q ∈ E) : waveDot q (clipped q) = 0 := by
    simp [clipped, affineRetainedWeightedOutputReceiver, hq, waveDot_smul]
  have hHighSol (q : WaveVector) : waveDot q (high q) = 0 := by simp [high, waveDot_smul]
  have hHighEq : periodicConvectionWork E c c clipped = periodicConvectionWork E c c high := by
    unfold periodicConvectionWork
    rw [inner_periodicModeSynthesis_projectedConvection_eq_sum D E c c _ hc hClippedSol,
      inner_periodicModeSynthesis_projectedConvection_eq_sum D E c c _ hc (fun q _ => hHighSol q)]
    refine Finset.sum_congr rfl fun q hq => Finset.sum_congr rfl fun n hn => ?_
    by_cases ho : q ∈ O
    · simp [clipped, high, vO, affineRetainedWeightedOutputReceiver, hq, ho]
    · by_cases hw : wHigh q = 0
      · simp [clipped, high, affineRetainedWeightedOutputReceiver, hq, hw]
      · have hOff : q - n ∉ D := by
          intro hm
          have hsum : n + (q - n) = q := by abel
          exact ho (by simpa only [hsum] using hHigh n hn (q - n) hm (by rwa [hsum]))
        simp [hc (q - n) hOff]
  have h := periodicConvectionWork_sub_weightedLowOutput_eq_smoothHighOutput E D D c c vO
    (periodicDyadicOutputMultiplier cover) (periodicDyadicOutputMultiplier Jlow) hc hc hCover
  have hGate : periodicDyadicOutputMultiplier cover - periodicDyadicOutputMultiplier Jlow = wHigh :=
    (periodicDyadicOutputMultiplier_split_collar cover P).1
  dsimp only at h
  rw [hGate, hFull, hFullWork, hLow, show periodicConvectionWork E c c
    (affineRetainedWeightedOutputReceiver E wHigh vO) = periodicConvectionWork E c c high from hHighEq] at h
  exact h

/-- After the input, pressure and low-output debits, the original annular
    source charge bounds the exact smooth high work used for sampling. -/
theorem retained_annular_smoothHigh_halfCharge
    {ν s t k charge original retained pressure inputDebit pressureDebit lowDebit : ℝ}
    (hν : 0 < ν) (hk : 0 < k)
    (O E D : Finset WaveVector) (hOE : O ⊆ E) (cover : Finset ℤ) (P : ℝ)
    (c v : ℝ → WaveVector → ComplexVelocity) (hc : ∀ τ ∈ Ioc s t, ∀ n ∉ D, c τ n = 0)
    (hCover : ∀ n ∈ D, ∀ m ∈ D, n + m ≠ 0 → periodicDyadicOutputMultiplier cover (n + m) = 1) :
    let Jlow := cover.filter (fun j => 4 * periodicDyadicScale j ≤ P)
    let wLow (q : WaveVector) := if q ∈ O then periodicDyadicOutputMultiplier Jlow q else 0
    let wHigh := periodicDyadicOutputMultiplier (cover \ Jlow)
    let vP (τ : ℝ) (q : WaveVector) := if q ∈ O then lerayMode q (v τ q) else 0
    let full (τ : ℝ) := (periodicConvectionWork O (c τ) (c τ) (vP τ)).re
    let low (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (affineRetainedWeightedOutputReceiver E wLow (v τ))).re
    let high (τ : ℝ) := (periodicConvectionWork E (c τ) (c τ) (fun q => wHigh q • lerayMode q (v τ q))).re
    (∀ n ∈ D, ∀ m ∈ D, wHigh (n + m) ≠ 0 → n + m ∈ O) →
    IntegrableOn full (Ioc s t) → IntegrableOn low (Ioc s t) →
    retained + k * pressure = -(k * ∫ τ in Ioc s t, full τ) →
    k * charge ≤ |original| → ν * |original - retained| ≤ k * inputDebit →
    ν * |pressure| ≤ pressureDebit → ν * |∫ τ in Ioc s t, low τ| ≤ lowDebit →
    inputDebit + pressureDebit + lowDebit ≤ ν * (charge / 2) →
    IntegrableOn high (Ioc s t) ∧ charge / 2 ≤ |∫ τ in Ioc s t, high τ| := by
  intro Jlow wLow wHigh vP full low high hHigh hFull hLow hSigned hCharge hInput hPressure hLowDebit hBudget
  have hPoint (τ : ℝ) (hτ : τ ∈ Ioc s t) : full τ - low τ = high τ :=
    congrArg Complex.re (periodicConvectionWork_annular_sub_low_eq_smoothHigh O E D hOE cover P
      (c τ) (v τ) (hc τ hτ) hCover hHigh)
  have hHighInt : IntegrableOn high (Ioc s t) := (hFull.sub hLow).congr (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
    exact hPoint τ hτ)
  have hSplit : (∫ τ in Ioc s t, full τ) - (∫ τ in Ioc s t, low τ) = ∫ τ in Ioc s t, high τ := by
    rw [← integral_sub hFull hLow]
    exact setIntegral_congr_fun measurableSet_Ioc hPoint
  have hExact : retained + k * (pressure + ∫ τ in Ioc s t, low τ) = -(k * ∫ τ in Ioc s t, high τ) := by
    rw [← hSplit]
    linarith only [hSigned]
  exact ⟨hHighInt, retained_smoothHigh_halfCharge_of_dissipation_debits hν hk hExact hCharge
    hInput hPressure hLowDebit hBudget⟩

#print axioms SolvesOn.inner_annular_retainedInput_add_pressure_eq_projectedWork
#print axioms SolvesOn.owned_annular_retainedInput_add_pressure_eq_integrated_work
#print axioms periodicConvectionWork_annular_sub_low_eq_smoothHigh
#print axioms retained_annular_smoothHigh_halfCharge

end NavierStokes
