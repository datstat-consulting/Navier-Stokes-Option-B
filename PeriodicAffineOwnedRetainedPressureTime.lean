import PeriodicAffineFiniteRetainedTimeWork
import PeriodicAffineRetainedReceiverPressure

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace Topology

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

/-- The one shell list recovers the exact convection pairing for every
    solenoidal triple supported on the indicated Fourier section. -/
abbrev PeriodicConvectionAnalysisExactOn (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (J : Finset ℕ) : Prop :=
  ∀ c : Fin 3 → WaveVector → ComplexVelocity,
    (∀ i n, n ∉ E → c i n = 0) → (∀ i n, waveDot n (c i n) = 0) →
    periodicConvectionWork E (c 0) (c 1) (c 2) = periodicDyadicConvectionAnalysisSum J
      (fun i => periodicSolenoidalSectionSignal E hE₀ (c i)) (fun _ _ _ _ => 1)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9500000 in
/-- The retained physical source and its selected pressure have a single
    signed three-packet representation on the same owned time interval.
    The shell list works for every time slice of that interval. -/
theorem SolvesOn.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum_with_cover
    {T ν left right origin s t M R k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 ≤ M) (hk : 0 < k) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (θ : ℝ → Space → Space)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource)
    (hθ : ∀ τ ∈ Icc left right, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (hG : ∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ))
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    (∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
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
    IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) →
    ∃ J : Finset ℕ, PeriodicConvectionAnalysisExactOn E hE₀ J ∧
      IntegrableOn (fun τ => (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re) (Ioc s t) ∧
      (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) +
        k * ∫ τ in Ioc s t, (pressure τ).re =
      -(k * ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re) := by
  classical
  intro K N hSum clock c a b v vP C pressure F G G₁ G₂ hOwn hPressure
  let A := measurableSet_physicalLargeInputSet R
  let B := measurableSet_physicalSmallInputSet M
  let g₁ (τ : ℝ) := g τ - cutoffL2 A (g τ)
  let g₂ (τ : ℝ) := g₁ τ - cutoffL2 B (g₁ τ)
  let raw (τ : ℝ) := (⟪g₂ τ, F (clock τ)⟫_ℂ).re
  let owning (x : ℝ) := (⟪G₂ x, F x⟫_ℂ).re
  have hN (n : WaveVector) (hn : n ∈ N) : n ∈ S := (Finset.mem_filter.mp hn).2
  have hNE : N ⊆ E := (Finset.filter_subset _ _).trans hKE
  have hN₀ : (0 : WaveVector) ∉ N := fun hn => hE₀ (hNE hn)
  have hK₀ : (0 : WaveVector) ∉ K := fun hn => hE₀ (hKE hn)
  obtain ⟨J, hJ⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  let analysis (τ : ℝ) :=
    (periodicDyadicConvectionAnalysisSum J
      (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re
  have hSigned (τ : ℝ) (hτ : τ ∈ Icc left right) : raw τ + (pressure τ).re = -analysis τ := by
    have hzeroA (n : WaveVector) (hn : n ∉ N) : a τ n = 0 := if_neg hn
    have hzeroAE (n : WaveVector) (hn : n ∉ E) : a τ n = 0 := hzeroA n (fun hm => hn (hNE hm))
    have hzeroBE (n : WaveVector) (hn : n ∉ E) : b τ n = 0 := if_neg (fun hm => hn (hKE hm))
    have hsol (n : WaveVector) : waveDot n (c τ n) = 0 :=
      velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice (hTime hτ)) n
    have hsolA (n : WaveVector) : waveDot n (a τ n) = 0 := by
      by_cases hn : n ∈ N <;> simp [a, hn, hsol]
    have hsolB (n : WaveVector) : waveDot n (b τ n) = 0 := by
      by_cases hn : n ∈ K <;> simp [b, hn, hsol]
    have hFinite := (hG τ hτ).twoSidedInput_remainder_eq_finite hM (R := R)
    change g₂ τ = _ at hFinite
    have hrawComplex : ⟪g₂ τ, F (clock τ)⟫_ℂ = -periodicRawConvectionWork E N (a τ) (b τ) (v τ) := by
      rw [hFinite, sum_inner, Fintype.sum_prod_type]
      have hraw := hu.sum_inner_affineHighDerivativeKernel_eq_rawWork (hTime hτ) (scale : ℝ) (e τ) (center τ)
        (hθ τ hτ).1 (hθ τ hτ).2 S E N K hN hN₀ hK₀ hSum
      have htrunc : periodicRawConvectionWork E N (c τ) (b τ) (v τ) =
          periodicRawConvectionWork E N (a τ) (b τ) (v τ) := by
        unfold periodicRawConvectionWork
        refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n hn => ?_
        rw [show a τ n = c τ n from if_pos hn]
      exact hraw.trans (congrArg Neg.neg htrunc)
    have hCZero (i : Fin 3) (n : WaveVector) (hn : n ∉ E) : C τ i n = 0 := by
      fin_cases i
      · exact hzeroAE n hn
      · exact hzeroBE n hn
      · exact if_neg hn
    have hCSol (i : Fin 3) (n : WaveVector) : waveDot n (C τ i n) = 0 := by
      fin_cases i
      · exact hsolA n
      · exact hsolB n
      · change waveDot n (vP τ n) = 0
        by_cases hn : n ∈ E <;> simp [vP, hn]
    have hProjected := hJ (C τ) hCZero hCSol
    change periodicConvectionWork E (a τ) (b τ) (vP τ) = _ at hProjected
    let vL (q : WaveVector) := (waveDot q (v τ q) / (waveLengthSq q : ℂ)) • complexWave q
    have hLong : -periodicRawConvectionWork E N (a τ) (b τ) vL = -pressure τ :=
      neg_periodicRawConvectionWork_affineReceiver_longitudinal_eq_divergence E N (a τ) (b τ)
        (scale : ℝ) (e τ) (center τ) (hθ τ hτ).1 (hθ τ hτ).2
    have hRaw := periodicRawConvectionWork_eq_projected_add_longitudinal E N (a τ) (b τ) (v τ) hzeroA
    change periodicRawConvectionWork E N (a τ) (b τ) (v τ) =
      periodicConvectionWork E (a τ) (b τ) (vP τ) + periodicRawConvectionWork E N (a τ) (b τ) vL at hRaw
    have hslice : -periodicRawConvectionWork E N (a τ) (b τ) (v τ) + pressure τ =
        -periodicDyadicConvectionAnalysisSum J
          (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1) := by
      rw [hRaw, neg_add, hLong, add_assoc, neg_add_cancel, add_zero, hProjected]
    have hsliceReal := congrArg Complex.re hslice
    simpa only [raw, analysis, pressure, hrawComplex, Complex.add_re, Complex.neg_re] using hsliceReal
  have hMask (x : ℝ) :
      G₂ x = k • ((((scale : ℝ) : ℂ) ^ 2) • g₂ (normalizedTime scale origin x)) := by
    simp only [G₂, G₁, G, g₂, g₁, RCLike.real_smul_eq_coe_smul (K := ℂ),
      cutoffL2_smul_physicalSource, ← smul_sub]
  have hScalePair (x : ℝ) :
      owning x = k * ((scale : ℝ) ^ 2 * (⟪g₂ (normalizedTime scale origin x), F x⟫_ℂ).re) := by
    rw [show owning x = (⟪G₂ x, F x⟫_ℂ).re from rfl, hMask, RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change (⟪(k : ℂ) • _, F x⟫_ℂ).re = _
    rw [inner_smul_left, inner_smul_left, Complex.conj_ofReal, ← Complex.ofReal_pow,
      Complex.conj_ofReal, Complex.mul_re, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hInv (τ : ℝ) : normalizedTime scale origin (clock τ) = τ := by
    dsimp only [clock, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hClockLe : clock s ≤ clock t := physicalTime_monotone _ _ hst
  let μ := ownershipTimeMeasure (clock s) (clock t)
  have hSource : MemLp F 2 μ := hu.memLp_physicalPeriodicSource (hTime hs).1 (hTime ht).2
  have hOwnInt : IntervalIntegrable owning volume (clock s) (clock t) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hClockLe).mpr
    have hp : Integrable (fun x => ⟪G₂ x, F x⟫_ℂ) μ := by
      refine (L2.integrable_inner (𝕜 := ℂ) (hOwn.toLp G₂) (hSource.toLp F)).congr ?_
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
    have hh := integral_physicalTime_source_eq_work_on_interval scale hscale hs ht hst raw g₂ F (fun τ _ => rfl)
    simp_rw [← Complex.ofReal_pow, inner_smul_left, Complex.conj_ofReal, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hh
    exact congrArg (k * ·) hh
  have hRawOn : IntegrableOn raw (Ioc s t) := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp hRawInt
  have hAnalysisOn : IntegrableOn analysis (Ioc s t) := (hRawOn.add hPressure).neg.congr (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := s) (b := t))] with τ hτ
    change -(raw τ + (pressure τ).re) = analysis τ
    rw [hSigned τ ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩, neg_neg])
  refine ⟨J, hJ, hAnalysisOn, ?_⟩
  change (∫ x in Ioc (clock s) (clock t), owning x) + k * (∫ τ in Ioc s t, (pressure τ).re) =
    -(k * ∫ τ in Ioc s t, analysis τ)
  rw [hClockWork, ← mul_add, ← integral_add hRawOn hPressure]
  have hSignedInt : (∫ τ in Ioc s t, raw τ + (pressure τ).re) = -∫ τ in Ioc s t, analysis τ := by
    rw [← integral_neg]
    apply setIntegral_congr_fun measurableSet_Ioc
    intro τ hτ
    exact hSigned τ ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩
  rw [hSignedInt, mul_neg]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The retained physical source and its selected pressure on the same
    owned prefix have one signed three-packet representation. -/
theorem SolvesOn.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum
    {T ν left right origin s t M R k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (hM : 0 ≤ M) (hk : 0 < k) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right) (hst : s ≤ t)
    (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (θ : ℝ → Space → Space)
    (S : Set WaveVector) (g : ℝ → PhysicalPeriodicSource)
    (hθ : ∀ τ ∈ Icc left right, ContDiff ℝ 1 (θ τ) ∧ HasCompactSupport (θ τ))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (hG : ∀ τ ∈ Icc left right, AffineHighDerivativeSourceBundle (scale : ℝ) (e τ) (center τ) (θ τ) S (g τ))
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hKE : affineRetainedInputModes M R ⊆ E) :
    let K := affineRetainedInputModes M R
    let N := K.filter (fun n => n ∈ S)
    (∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) →
    let clock := physicalTime scale origin
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, clock τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (m : WaveVector) := if m ∈ K then c τ m else 0
    let v (τ : ℝ) := affineHighOutputReceiver (scale : ℝ) (e τ) (center τ) (θ τ)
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
    IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) →
    ∃ J : Finset ℕ,
      (∫ x in Ioc (clock s) (clock t), (⟪G₂ x, F x⟫_ℂ).re) +
        k * ∫ τ in Ioc s t, (pressure τ).re =
      -(k * ∫ τ in Ioc s t, (periodicDyadicConvectionAnalysisSum J
        (fun r => periodicSolenoidalSectionSignal E hE₀ (C τ r)) (fun _ _ _ _ => 1)).re) := by
  intro K N hSum clock c a b v vP C pressure F G G₁ G₂ hOwn hPressure
  obtain ⟨J, _, _, hJ⟩ :=
    hu.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum_with_cover
      scale hscale hM hk hs ht hst e center θ S g hθ hTime hG E hE₀ hKE hSum hOwn hPressure
  exact ⟨J, hJ⟩

#print axioms SolvesOn.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum_with_cover
#print axioms SolvesOn.exists_owned_twoSidedInput_add_pressure_eq_integrated_analysisSum

end NavierStokes
