import PeriodicIntermediateStrainPointDetector
import PeriodicAnnularReproducerSymbols
import RootSolenoidalGuardedSignedRead
import RootProjectedDetectorRetention

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem annular_norm_bounds_of_compact {K : Set V} (hK : IsCompact K) (hZero : (0 : V) ∉ K) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∀ ξ ∈ K, r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R := by
  by_cases hne : K.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hK.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨R₀, hR₀⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr (fun hz => hZero (hz ▸ hy))
    exact ⟨‖y‖, hr, max ‖y‖ R₀, le_max_left _ _, fun ξ hξ =>
      ⟨hmin hξ, (hR₀ ξ hξ).trans (le_max_right _ _)⟩⟩
  · exact ⟨1, zero_lt_one, 1, le_rfl, fun ξ hξ => (hne ⟨ξ, hξ⟩).elim⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6200000 in
/-- A failed intermediate strain comparator has a canonical earlier point
    hit. Either there is an earlier payment on the selected prefix, or its
    whole root cutoff has a fixed unit-bounded real solenoidal detector. -/
theorem SolvesOn.exists_wholeRootSignedDetector_or_paid_of_rootStrain
    {T ν reset κ upper : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hReset : reset ∈ Ico 0 T)
    (hκ : 0 < κ) (hUpper : 0 < upper) (base : Space)
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) (hχreal : ∀ y, χ y = (χ y).re)
    (hχabs : ∀ y, |(χ y).re| ≤ 1) (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1)
    (g : 𝓢(V, ℂ)) (hg : (∫⁻ y : V, ‖g y‖ₑ ^ (2 : ℕ)) = 1) :
    ∃ c > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ ρ > (0 : ℝ), ∃ R ≥ (4 : ℝ), ∃ δ > (0 : ℝ),
    ∃ K : Set V, IsCompact K ∧ (0 : V) ∉ K ∧
    ∃ p : V → ℝ, ∃ hp : Measurable p, ∃ hb : ∀ ξ, |p ξ| ≤ 1,
      (∀ ξ ∉ K, p ξ = 0) ∧ (∀ ξ ∈ K, p ξ = 1) ∧
    ∃ cap > (0 : ℝ), ∃ d > (0 : ℝ), ∃ n : ℕ,
    ∃ test : Fin 3 → Packet, ∃ testReal : Fin 3 → V → Space,
      (∀ i, test i ∈ annularEuclideanSolenoidalBand K ∧ ‖test i‖ ≤ 1 ∧
        (∀ᵐ y ∂vol, test i y = complexAffineVelocity (testReal i y)) ∧
        ‖cutoffL2 ((measurableSet_closedBall (x := (0 : V × V)) (ε := (n + 1 : ℝ))).compl)
          (rootVelocityPacketAnalysis p hp hb g hg (test i))‖ ≤ d / (2 * cap)) ∧
      ∀ root ≥ Λ, ∀ high : ℝ, let low := root ^ (5 / 9 : ℝ)
      low < high → high ≤ root → ∀ t ∈ Ico reset T, ∀ x : Space,
      κ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity high (fun y => u (y, t))) x‖ →
      ∃ j : ℤ, 0 ≤ j ∧ low / 2 ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ high ∧
        let a := periodicDyadicScale j
        let S := periodicIntermediateDyadicModes low high j
        let O := guardedAnnularModes ρ R j
        let v (q : ℝ) := periodicTerminalAnnularVelocity S (fun y => u (y, q))
        let ES (q : ℝ) := a * ∑ k ∈ S, velocityModeEnergy (fun y => u (y, q)) k
        ∃ q ∈ Ioo reset t, ∃ center ∈ periodicCell base,
          ‖v q center‖ = c * a ∧ (∀ y, ‖v q y‖ ≤ c * a) ∧
          (∀ τ ∈ Ico reset q, ∀ y, ‖v τ y‖ < c * a) ∧
          ∃ wPoint : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularPointPayment ν c),
            reset < wPoint.left ∧ wPoint.scale = a ∧ a ^ 2 * (wPoint.right - wPoint.left) ≤ Real.log 4 / ν ∧
            ((wPoint.right < q ∧ ES wPoint.right = (2 * (c / 100)) ^ 2) ∨
              (wPoint.right = q ∧ (∀ τ ∈ Icc reset q, ES τ ≤ (2 * (c / 100)) ^ 2) ∧
                ((∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T
                  (periodicCoreCrossingPayment ν ρ R upper 0 (Real.log 2 / (ν * ρ ^ 2))),
                  reset < w.left ∧ w.right ≤ q ∧ w.scale = a ∧
                  upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun y => u (y, w.right)) k ∧
                  a ^ 2 * (w.right - w.left) ≤ Real.log 2 / (ν * ρ ^ 2)) ∨
                (∃ b : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
                  reset < w.left ∧ w.right ≤ q ∧ (ρ / 4) * a ≤ w.scale ∧ w.scale ≤ R * a ∧
                  w.scale = periodicDyadicScale b ∧
                  δ ^ 2 = w.scale * ∑ k ∈ periodicDyadicBandModes b, velocityModeEnergy (fun y => u (y, w.right)) k ∧
                  w.scale ^ 2 * (w.right - w.left) ≤ Real.log 2 / ν) ∨
                ∃ U : Packet,
                  (∀ᵐ y ∂vol, U y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
                    (a⁻¹ • u (center + a⁻¹ • chart y, q)))) ∧
                  ‖rootFrequencyProjectedForce p hp hb U‖ ≤ cap ∧
                  (∀ τ ∈ Icc reset q,
                    a * ∑ k ∈ O, velocityModeEnergy (fun y => u (y, τ)) k ≤ upper ^ 2) ∧
                  (∀ τ ∈ Icc reset q, ∀ X : Packet,
                    (∀ᵐ y ∂vol, X y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
                      (a⁻¹ • u (center + a⁻¹ • chart y, τ)))) →
                    ‖rootFrequencyProjectedForce p hp hb X‖ ≤ cap) ∧
                  ∃ i, d ≤ |(⟪U, test i⟫_ℂ).re|))) := by
  classical
  let F := ContinuousLinearEquiv.refl ℝ Space
  let E := cellEnergy 0 u₀
  have hE : 0 ≤ E := cellEnergy_nonneg 0 u₀
  obtain ⟨c, hc, ΛPoint, hΛPoint, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPoint⟩ :=
    hu.exists_paid_intermediatePointDetector_of_rootStrain hmean hν hReset hκ base
  obtain ⟨p₀, η, K, hK, hKzero, hp₀, hpHerm, hη, hηzero, hη₁, hpSample⟩ :=
    exists_periodicAnnularReproducer_fourier_symbols
  obtain ⟨r, hr, R₀, hR₀, hAnn⟩ := annular_norm_bounds_of_compact hK hKzero
  let p : V → ℝ := K.indicator (fun _ => 1)
  have hp : Measurable p := measurable_const.indicator hK.isClosed.measurableSet
  have hb (ξ : V) : |p ξ| ≤ 1 := by by_cases hξ : ξ ∈ K <;> simp [p, hξ]
  have hpZero (ξ : V) (hξ : ξ ∉ K) : p ξ = 0 := indicator_of_notMem hξ _
  have hpOne (ξ : V) (hξ : ξ ∈ K) : p ξ = 1 := indicator_of_mem hξ _
  let M := 1 + ‖(affineEuclideanFrame F).toContinuousLinearMap‖
  let D := 1 + ‖(affineEuclideanFrame F).symm.toContinuousLinearMap‖
  obtain ⟨ρ, hρ, R, hρ₁, hR, hGap⟩ := exists_guardedAnnularModes_frequency_gap hr hR₀
    (show 0 < M by dsimp only [M]; positivity) (show 0 < D by dsimp only [D]; positivity)
  have hρR : ρ ≤ R := hρ₁.trans (by linarith)
  obtain ⟨φ, hφ, ΛSigned, _, δ, hδ, cap, hCap, hSigned⟩ :=
    hu.exists_rootSolenoidalGuardedSignedRead_or_payment hν hmean hReset hρ hρR hc hc hUpper hE (half_pos hr)
      base p₀ η hη hηzero hK hK hp₀ hη₁ hpHerm p hp hb hpZero hpOne χ hχ hχreal hχabs hχone g hg
  let B := 1 + ∑ i, ‖(φ i).toLp 2 vol‖
  have hB : 0 < B := by dsimp only [B]; positivity
  let test (i : Fin 3) : Packet := B⁻¹ • (φ i).toLp 2 vol
  let testReal (i : Fin 3) (y : V) : Space := B⁻¹ • complexPacketRealVelocity (φ i y)
  let d := (c / 4) / B
  have hd : 0 < d := div_pos (div_pos hc (by norm_num)) hB
  have hSol (i : Fin 3) : test i ∈ annularEuclideanSolenoidalBand K :=
    (annularEuclideanSolenoidalBand K).smul_mem _ (hφ i).1
  have hUnit (i : Fin 3) : ‖test i‖ ≤ 1 := by
    change ‖B⁻¹ • (φ i).toLp 2 vol‖ ≤ 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hB.le), ← div_eq_inv_mul]
    apply (div_le_one hB).mpr
    exact (Finset.single_le_sum (fun j _ => norm_nonneg ((φ j).toLp 2 vol)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hReal (i : Fin 3) : ∀ᵐ y ∂vol, test i y = complexAffineVelocity (testReal i y) := by
    filter_upwards [Lp.coeFn_smul (B⁻¹ : ℝ) ((φ i).toLp 2 vol), (φ i).coeFn_toLp 2 vol] with y h₁ h₂
    change test i y = B⁻¹ • ((φ i).toLp 2 vol : Packet) y at h₁
    rw [h₁, h₂]
    calc
      _ = B⁻¹ • complexAffineVelocity (complexPacketRealVelocity (φ i y)) := congrArg (B⁻¹ • ·) ((hφ i).2 y)
      _ = _ := (complexAffineVelocityCLM.map_smul B⁻¹ (complexPacketRealVelocity (φ i y))).symm
  have hScaleRead (U : Packet) (i : Fin 3) (hi : c / 4 ≤ |(⟪U, (φ i).toLp 2 vol⟫_ℂ).re|) :
      d ≤ |(⟪U, test i⟫_ℂ).re| := by
    change (c / 4) / B ≤ |(⟪U, B⁻¹ • (φ i).toLp 2 vol⟫_ℂ).re|
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right]
    change c / 4 / B ≤ |(Complex.ofReal (B⁻¹) * ⟪U, (φ i).toLp 2 vol⟫_ℂ).re|
    rw [Complex.re_ofReal_mul, abs_mul, abs_of_nonneg (inv_nonneg.mpr hB.le), ← div_eq_inv_mul]
    exact div_le_div_of_nonneg_right hi hB.le
  obtain ⟨n, hTail⟩ := exists_rootDetectorPhaseTail_cutoff_le_for_finiteDetectors p hp hb g hg hK test
    (fun i => (mem_annularEuclideanSolenoidalBand.mp (hSol i)).1) hUnit (div_pos hd (by positivity : 0 < 2 * cap))
  obtain ⟨ΛCell, _, hCell⟩ := exists_rootSqrtCutoff_fits_centered_cell χ hχ (norm_nonneg F.toContinuousLinearMap)
  let aMin := max ΛSigned ΛCell
  obtain ⟨ΛRate, hRate⟩ := eventually_atTop.mp (tendsto_atTop.1
    (tendsto_rpow_atTop (show (0 : ℝ) < 5 / 9 by norm_num)) (2 * aMin))
  let Λ := max ΛPoint ΛRate
  refine ⟨c, hc, Λ, hΛPoint.trans (le_max_left _ _), ρ, hρ, R, hR, δ, hδ,
    K, hK, hKzero, p, hp, hb, hpZero, hpOne, cap, hCap, d, hd, n, test, testReal,
    fun i => ⟨hSol i, hUnit i, hReal i, hTail i⟩, ?_⟩
  intro root hRoot high low hLow hHigh t ht x hStrain
  obtain ⟨j, hj, hjlo, hjhi, q, hq, center, hCenter, hCross, hCapPoint, hEarlier, W, wPoint,
      hW, hNormW, hWread, hLeft, hScale, hWidth, hCase⟩ :=
    hPoint root ((le_max_left _ _).trans hRoot) high hLow hHigh t ht x hStrain
  refine ⟨j, hj, hjlo, hjhi, q, hq, center, hCenter, hCross, hCapPoint, hEarlier,
    wPoint, hLeft, hScale, hWidth, ?_⟩
  rcases hCase with ⟨hSame, hSbounds⟩ | hPrior
  · right
    refine ⟨hSame, hSbounds, ?_⟩
    let a := periodicDyadicScale j
    let S := periodicIntermediateDyadicModes low high j
    let O := guardedAnnularModes ρ R j
    have ha := periodicDyadicScale_pos j
    have hamin : aMin ≤ a := ((le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((mul_comm aMin 2).le.trans (hRate root ((le_max_right _ _).trans hRoot)))).trans hjlo
    have hSignedScale : ΛSigned ≤ a := (le_max_left _ _).trans hamin
    have hCellScale : ΛCell ≤ a := (le_max_right _ _).trans hamin
    have hqt : q < T := hq.2.trans ht.2
    have hqreg : q ∈ Ico 0 T := ⟨hReset.1.trans hq.1.le, hqt⟩
    let w (y : Space) := u (y, q)
    have hw := hu.smoothPeriodicSolenoidal_slice hqreg
    let corner (i : Fin 3) := center i - 1 / 2
    have hCellFit := hCell a hCellScale F center le_rfl
    have hInit : cellEnergy corner u₀ = E :=
      (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 corner).unique
        (velocityModeEnergy_hasSum hu₀.1.continuous hu₀.2.1 0)
    have hEnergy (τ : ℝ) (hτ : τ ∈ Icc reset q) : cellEnergy corner (fun x => u (x, τ)) ≤ E :=
      (cellEnergy_le_initial hu hν.le ⟨hReset.1.trans hτ.1, hτ.2.trans_lt hqt⟩ corner).trans_eq hInit
    have hCellE : cellEnergy corner w ≤ E := hEnergy q ⟨hq.1.le, le_rfl⟩
    have hGapLive (ξ : V) (hξ : ξ ∈ K) (k : WaveVector) (hk : k ∉ O) :
        r / 2 ≤ ‖ξ - (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)‖ := by
      have hUnitScale : periodicDyadicScale j / periodicDyadicScale j = 1 := div_self ha.ne'
      have h := hGap ha F (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_left zero_le_one) j ξ
        (by simpa only [hUnitScale, mul_one] using (hAnn ξ hξ).1)
        (by simpa only [hUnitScale, mul_one] using (hAnn ξ hξ).2) k hk
      simpa only [hUnitScale, mul_one] using h
    have hOzero : (0 : WaveVector) ∉ O := fun hz => (mem_guardedAnnularModes.mp hz).1 rfl
    have hModes (k : WaveVector) (hk : k ∈ O) : ρ * a ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R * a :=
      (mem_guardedAnnularModes.mp hk).2
    have hSLo (k : WaveVector) (hk : k ∈ S) : a ≤ frequencyMagnitude k :=
      (mem_periodicIntermediateDyadicModes.mp hk).2.2.1
    have hSHi (k : WaveVector) (hk : k ∈ S) : frequencyMagnitude k ≤ 2 * a :=
      (mem_periodicIntermediateDyadicModes.mp hk).2.2.2.le
    have hSO : S ⊆ O := by
      intro k hk
      have hk₀ : k ≠ 0 := by
        intro hz
        have h := hSLo k hk
        rw [hz, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at h
        exact ha.not_ge h
      exact mem_guardedAnnularModes.mpr ⟨hk₀, (mul_le_of_le_one_left ha.le hρ₁).trans (hSLo k hk),
        (hSHi k hk).trans (mul_le_mul_of_nonneg_right (by linarith) ha.le)⟩
    have hSample (k : WaveVector) (hk : k ∈ S) : p₀ (a⁻¹ • euclideanWaveVector k) = 1 :=
      hpSample ha k (hSLo k hk) ((hSHi k hk).trans (mul_le_mul_of_nonneg_right (by norm_num) ha.le))
    obtain ⟨U, hU⟩ := exists_periodicRootExpandingCutoff_packet χ hχ ha center w hw.1.continuous
    obtain ⟨UO, hUO⟩ := exists_periodicRootExpandingCutoff_packet χ hχ ha center
      (periodicTerminalAnnularVelocity O w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
    obtain ⟨US, hUS⟩ := exists_periodicRootExpandingCutoff_packet χ hχ ha center
      (periodicTerminalAnnularVelocity S w) (smooth_periodicTerminalAnnularVelocity _ _).continuous
    rcases hSigned hSignedScale hq.1.le hqt hSO (neg_mem_periodicIntermediateDyadicModes low high j)
      (neg_mem_guardedAnnularModes ρ R j) hOzero hModes hSample center corner hCellFit hGapLive hCellE
      hCapPoint hCross.ge U UO US hU hUO hUS with hPaid | hTailBranch
    · exact Or.inl hPaid
    · rcases hTailBranch with hPaid | ⟨hCapU, hGuard, hPrefix, i, hi⟩
      · exact Or.inr (Or.inl hPaid)
      · exact Or.inr (Or.inr ⟨U, hU, hCapU, hGuard, fun τ hτ => hPrefix τ hτ (hEnergy τ hτ),
          i, hScaleRead U i hi⟩)
  · exact Or.inl hPrior

#print axioms SolvesOn.exists_wholeRootSignedDetector_or_paid_of_rootStrain

end NavierStokes
