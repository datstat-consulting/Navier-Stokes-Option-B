import PeriodicRecordedAffineAnnularSolenoidalProjection
import PeriodicRecordedAffineAnnularHighSource
import PeriodicAffineHighReceiverCell
import OwnershipVelocityParent

open MeasureTheory Set
open scoped Classical ContDiff

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3700000 in
private theorem norm_periodicBandPairing_fullConvection_low
    (D H E : Finset WaveVector) (a c r : WaveVector → ComplexVelocity)
    {R : ℝ} (hR : 0 ≤ R) (hD : ∀ q ∈ D, frequencyMagnitude q ≤ R)
    (ha : ∀ l ∉ H, a l = 0) (hc : ∀ q ∈ D, ∀ l ∈ H, q - l ∉ E → c (q - l) = 0) :
    ‖periodicBandPairing D r (fullConvection a c)‖ ≤
      (3 * R * ∑ l ∈ H, ‖a l‖) *
        (Real.sqrt (∑ q ∈ D, ∑ i : Fin 3, ‖r q i‖ ^ 2) *
          Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, ‖c n i‖ ^ 2)) := by
  let S := D.product (Finset.univ : Finset (Fin 3))
  let X (l : WaveVector) (z : WaveVector × Fin 3) :=
    (starRingEnd ℂ) (r z.1 z.2) * ((frequencyUnit * waveDot z.1 (a l)) * c (z.1 - l) z.2)
  have hFinite (q : WaveVector) (i : Fin 3) :
      fullConvection a c q i = ∑ l ∈ H, (frequencyUnit * waveDot q (a l)) * c (q - l) i := by
    unfold fullConvection
    rw [tsum_eq_sum (s := H) (fun l hl => by simp [convectionSummand, ha l hl]),
      Finset.smul_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun l _ => by
      simp only [Pi.smul_apply, smul_eq_mul, convectionSummand, mul_assoc]
  have hEq : periodicBandPairing D r (fullConvection a c) = ∑ l ∈ H, ∑ z ∈ S, X l z := by
    unfold periodicBandPairing
    simp_rw [hFinite, Finset.mul_sum]
    change (∑ q ∈ D, ∑ i : Fin 3, ∑ l ∈ H, X l (q, i)) = _
    have hExpand (l : WaveVector) : (∑ z ∈ S, X l z) = ∑ q ∈ D, ∑ i : Fin 3, X l (q, i) :=
      Finset.sum_product D Finset.univ (X l)
    simp_rw [hExpand]
    calc
      _ = ∑ q ∈ D, ∑ l ∈ H, ∑ i : Fin 3, X l (q, i) :=
        Finset.sum_congr rfl fun q _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hShift (l : WaveVector) (hl : l ∈ H) :
      ∑ z ∈ S, ‖c (z.1 - l) z.2‖ ^ 2 ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖c n i‖ ^ 2 := by
    let s : WaveVector ≃ WaveVector := Equiv.subRight l
    let A (n : WaveVector) := ∑ i : Fin 3, ‖c n i‖ ^ 2
    rw [show (∑ z ∈ S, ‖c (z.1 - l) z.2‖ ^ 2) = ∑ q ∈ D, ∑ i : Fin 3, ‖c (q - l) i‖ ^ 2 from
      Finset.sum_product D Finset.univ _]
    change (∑ q ∈ D, A (s q)) ≤ ∑ n ∈ E, A n
    rw [← Finset.sum_image s.injective.injOn]
    calc
      _ = ∑ n ∈ (D.image s).filter (· ∈ E), A n := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun n hn => ?_
        by_cases hnE : n ∈ E
        · simp [hnE]
        · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hn
          have hqE : q - l ∉ E := hnE
          simp [A, s, hc q hq l hl hqE]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
  have hPoint (l : WaveVector) (z : WaveVector × Fin 3) (hz : z ∈ S) :
      ‖X l z‖ ≤ (3 * R * ‖a l‖) * (‖r z.1 z.2‖ * ‖c (z.1 - l) z.2‖) := by
    have hh := norm_waveDot_le z.1 (a l)
    have hzR := hD z.1 (Finset.mem_product.mp hz).1
    have hn : ‖frequencyUnit * waveDot z.1 (a l)‖ ≤ 3 * R * ‖a l‖ := by
      rw [norm_mul, norm_frequencyUnit]
      refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
      rw [show 2 * Real.pi * (3 * Real.sqrt (waveLengthSq z.1) * ‖a l‖) =
         3 * frequencyMagnitude z.1 * ‖a l‖ by rw [frequencyMagnitude]; ring]
      gcongr
    rw [show ‖X l z‖ = ‖frequencyUnit * waveDot z.1 (a l)‖ *
      (‖r z.1 z.2‖ * ‖c (z.1 - l) z.2‖) by simp only [X, norm_mul, Complex.norm_conj]; ring]
    exact mul_le_mul_of_nonneg_right hn (by positivity)
  have hRow (l : WaveVector) (hl : l ∈ H) :
      ‖∑ z ∈ S, X l z‖ ≤ (3 * R * ‖a l‖) *
        (Real.sqrt (∑ q ∈ D, ∑ i : Fin 3, ‖r q i‖ ^ 2) *
          Real.sqrt (∑ n ∈ E, ∑ i : Fin 3, ‖c n i‖ ^ 2)) := by
    calc
      _ ≤ ∑ z ∈ S, (3 * R * ‖a l‖) * (‖r z.1 z.2‖ * ‖c (z.1 - l) z.2‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (hPoint l))
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine (Real.sum_mul_le_sqrt_mul_sqrt S
          (fun z => ‖r z.1 z.2‖) (fun z => ‖c (z.1 - l) z.2‖)).trans ?_
        rw [show (∑ z ∈ S, ‖r z.1 z.2‖ ^ 2) = ∑ q ∈ D, ∑ i : Fin 3, ‖r q i‖ ^ 2 from
          Finset.sum_product D Finset.univ _]
        exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hShift l hl)) (Real.sqrt_nonneg _)
  rw [hEq]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hRow).trans_eq ?_)
  rw [← Finset.sum_mul, ← Finset.mul_sum]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3300000 in
private theorem terminalAnnular_lowTransport_eq_sectionRead
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O D : Finset WaveVector)
    (hO : ∀ q, -q ∈ O ↔ q ∈ O) (M : ℝ)
    (hPad : ∀ q l, l ∈ annularCutoffModes M → q - l ∈ O → q ∈ D) (x : Space) :
    let low := periodicLowFrequencyVelocity M w
    let V := periodicTerminalAnnularVelocity O w
    let a := velocityFourierCoeff low
    let cO (q : WaveVector) := if q ∈ O then velocityFourierCoeff w q else 0
    fderiv ℝ V x (low x) = periodicTerminalSectionRead D (fullConvection a cO) x := by
  intro low V a cO
  have hLow : SmoothPeriodicSolenoidal low :=
    smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw (annularCutoffModes M)
  have hV : SmoothPeriodicSolenoidal V := smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O
  have hcO : velocityFourierCoeff V = cO := funext
    (velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO)
  have hLowZero (l : WaveVector) (hl : l ∉ annularCutoffModes M) : a l = 0 := by
    simpa only [if_neg hl] using velocityFourierCoeff_periodicLowFrequencyVelocity hw M l
  have hZero (q : WaveVector) (hq : q ∉ D) : fullConvection a cO q = 0 := by
    have hTerm (l : WaveVector) : convectionSummand q a cO l = 0 := by
      by_cases hl : l ∈ annularCutoffModes M
      · have hql : q - l ∉ O := fun ho => hq (hPad q l hl ho)
        simp [convectionSummand, cO, hql]
      · simp [convectionSummand, hLowZero l hl]
    simp only [fullConvection, hTerm, tsum_zero, smul_zero]
  rw [← transportVelocity_eq_fderiv_terminal hV.1]
  funext i
  have hLowSeries (y : Space) (j : Fin 3) : velocityFourierSeries a y j = (low y j : ℂ) :=
    congrFun (velocityFourierSeries_initial hLow y) j
  have hVSeries (y : Space) : velocityFourierSeries cO y = complexifyVelocity (V y) := by
    rw [← hcO, velocityFourierSeries_initial hV]
  have hJet (j : Fin 3) :
      complexSpatialDerivative j (fun y => velocityFourierSeries cO y i) x =
        (coordinateDerivative j (fun y => V y i) x : ℂ) := by
    simp_rw [hVSeries, complexifyVelocity_apply]
    have h := Complex.ofRealCLM.hasFDerivAt.comp x
      (((smooth_velocity_component hV.1 i).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun A : Space →L[ℝ] ℂ => A (basis j)) h.fderiv
  have hRec := fullConvection_synthesis_advection
    (a := a) (b := cO) (summable_weighted_velocityFourierCoeff hLow)
    (by rw [← hcO]; exact summable_weighted_velocityFourierCoeff hV)
    (velocityFourierCoeff_solenoidal hLow) x i
  simp_rw [hJet, hLowSeries, ← Complex.ofReal_mul, ← Complex.ofReal_sum] at hRec
  unfold scalarFourierSeries at hRec
  rw [tsum_eq_sum (s := D) (fun q hq => by simp [hZero q hq])] at hRec
  exact (congrArg Complex.re hRec).symm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- The signed physical low-transport commutator, tested against the
    actual affine cutoff adjoint, is paid by velocity energy in the
    annulus enlarged by the low cutoff. The low cutoff in this estimate
    is independent of any input floor used to register the high work. -/
theorem SolvesOn.abs_integral_periodicTerminalAnnularLowCommutator_le
    {T ν t scale M ρ R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T)
    (hscale : 0 < scale) (hM : 1 ≤ M) (hρ : M < ρ) (hR : 0 ≤ R)
    (O : Finset WaveVector) (hO : ∀ q, -q ∈ O ↔ q ∈ O)
    (hBand : ∀ q ∈ O, ρ ≤ frequencyMagnitude q ∧ frequencyMagnitude q ≤ R)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {θ : Space → Space} (hθ : Continuous θ) (hθc : HasCompactSupport θ)
    (hcore : tsupport θ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) :
    let D := (annularCutoffModes (R + M)).filter (fun q => ρ - M ≤ frequencyMagnitude q)
    let w (x : Space) := u (x, t)
    let B := scale⁻¹ • e.toContinuousLinearMap
    let E (x : Space) := periodicTerminalAnnularLowCommutator O (periodicLowFrequencyVelocity M w) w x
    |∫ y, dotVelocity (θ y) (spatialTranspose B (scale⁻¹ ^ 2 • E (B y + center)))| ≤
      6 * (R + M) * Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) *
        Real.sqrt (scale⁻¹ ^ 3 * (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2)) *
        Real.sqrt (∑ n ∈ D, velocityModeEnergy w n) := by
  intro D w B E
  let H := annularCutoffModes M
  let low := periodicLowFrequencyVelocity M w
  let a := velocityFourierCoeff low
  let c := velocityFourierCoeff w
  let cO (q : WaveVector) := if q ∈ O then c q else 0
  let r := affineHighOutputReceiver scale e center θ
  let K := 3 * (R + M) * ∑ l ∈ H, ‖a l‖
  let P := Real.sqrt (scale⁻¹ ^ 3 * (∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2))
  let C := Real.sqrt (∑ n ∈ D, velocityModeEnergy w n)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hR₀ : 0 ≤ R + M := add_nonneg hR hM₀
  have hDmem (q : WaveVector) (h : ρ - M ≤ frequencyMagnitude q)
      (h' : frequencyMagnitude q ≤ R + M) : q ∈ D := by
    apply Finset.mem_filter.mpr
    refine ⟨mem_annularCutoffModes.mpr ⟨?_, h'⟩, h⟩
    intro hz
    simp only [hz, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at h
    linarith only [h, hρ]
  have hD (q : WaveVector) (hq : q ∈ D) : frequencyMagnitude q ≤ R + M :=
    (mem_annularCutoffModes.mp (Finset.mem_filter.mp hq).1).2
  have hOD : O ⊆ D := fun q hq =>
    hDmem q (by linarith only [(hBand q hq).1, hM₀]) (by linarith only [(hBand q hq).2, hM₀])
  have hPadOut (q l : WaveVector) (hl : l ∈ H) (hq : q - l ∈ O) : q ∈ D := by
    have hℓ := (mem_annularCutoffModes.mp hl).2
    have h₁ : frequencyMagnitude (q - l) ≤ frequencyMagnitude q + frequencyMagnitude l :=
      frequencyMagnitude_sub_le q l
    have h₂ : frequencyMagnitude q ≤ frequencyMagnitude (q - l) + frequencyMagnitude l := by
      simpa only [sub_add_cancel] using frequencyMagnitude_add_le (q - l) l
    exact hDmem q (by linarith only [(hBand _ hq).1, h₁, hℓ]) (by linarith only [(hBand _ hq).2, h₂, hℓ])
  have hPadIn (q : WaveVector) (hq : q ∈ O) (l : WaveVector) (hl : l ∈ H) : q - l ∈ D := by
    have hℓ := (mem_annularCutoffModes.mp hl).2
    have h₁ := frequencyMagnitude_sub_le q l
    have h₂ : frequencyMagnitude q ≤ frequencyMagnitude (q - l) + frequencyMagnitude l := by
      simpa only [sub_add_cancel] using frequencyMagnitude_add_le (q - l) l
    exact hDmem (q - l) (by linarith only [(hBand _ hq).1, h₂, hℓ]) (by linarith only [(hBand _ hq).2, h₁, hℓ])
  have ha (l : WaveVector) (hl : l ∉ H) : a l = 0 := by
    rw [show a l = if l ∈ H then c l else 0 from velocityFourierCoeff_periodicLowFrequencyVelocity hw M l,
      if_neg hl]
  have hMass : (∑ l ∈ H, ‖a l‖) ≤ Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) := by
    have hA (l : WaveVector) (hl : l ∈ H) : a l = c l := by
      rw [show a l = if l ∈ H then c l else 0 from velocityFourierCoeff_periodicLowFrequencyVelocity hw M l,
        if_pos hl]
    have hMassC : (∑ l ∈ H, ‖a l‖) = ∑ l ∈ H, ‖c l‖ :=
      Finset.sum_congr rfl fun l hl => congrArg norm (hA l hl)
    rw [hMassC]
    apply Real.le_sqrt_of_sq_le
    refine (fourierMass_finset_sq_le_card_mul_modeEnergy w H).trans ?_
    have hs := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
    have hE₀ := (hs.summable.sum_le_tsum H (fun k _ => velocityModeEnergy_nonneg w k)).trans
      (hs.tsum_eq.trans_le (cellEnergy_le_initial hu hν ht 0))
    exact mul_le_mul (annularCutoffModes_card_le hM) hE₀
      (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k) (by positivity)
  have hRx (A : Finset WaveVector) : Real.sqrt (∑ q ∈ A, ∑ i : Fin 3, ‖r q i‖ ^ 2) ≤ P := by
    apply Real.sqrt_le_sqrt
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ =>
      sum_sq_norm_affineHighOutputReceiver_apply_le hscale e hdet center corner hθ hcore A i
  have hCx : Real.sqrt (∑ n ∈ D, ∑ i : Fin 3, ‖cO n i‖ ^ 2) ≤ C := by
    apply Real.sqrt_le_sqrt
    refine Finset.sum_le_sum fun n _ => ?_
    by_cases hn : n ∈ O
    · simp only [cO, if_pos hn, velocityModeEnergy, c, le_rfl]
    · simp only [cO, if_neg hn, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero]
      exact velocityModeEnergy_nonneg w n
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hBoundD : ‖periodicBandPairing D r (fullConvection a cO)‖ ≤ K * (P * C) := by
    refine (norm_periodicBandPairing_fullConvection_low D H D a cO r hR₀ hD ha
      (fun q _ l _ hq => if_neg fun hn => hq (hOD hn))).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul (hRx D) hCx (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hK
  have hBoundO : ‖periodicBandPairing O r (fullConvection a c)‖ ≤ K * (P * C) := by
    refine (norm_periodicBandPairing_fullConvection_low O H D a c r hR₀
      (fun q hq => hD q (hOD hq)) ha (fun q hq l hl hn => False.elim (hn (hPadIn q hq l hl)))).trans ?_
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hRx O) (Real.sqrt_nonneg _)) hK
  let σ : ℝ := scale⁻¹ ^ 2
  let f (A : Finset WaveVector) (d : WaveVector → ComplexVelocity) (y : Space) :=
    dotVelocity (θ y) (spatialTranspose B (σ • periodicTerminalSectionRead A d (B y + center)))
  have hInt (A : Finset WaveVector) (d : WaveVector → ComplexVelocity) : Integrable (f A d) := by
    let U (y : Space) := spatialTranspose B (σ • periodicTerminalSectionRead A d (B y + center))
    have hU : Continuous U := (spatialTranspose B).continuous.comp
      (continuous_const.smul ((smooth_periodicTerminalSectionRead A d).continuous.comp (B.continuous.add continuous_const)))
    exact integrable_dotVelocity_of_hasCompactSupport_left hθ hU hθc
  have hWork : (∫ y, dotVelocity (θ y) (spatialTranspose B (σ • E (B y + center)))) =
      (periodicBandPairing D r (fullConvection a cO)).re - (periodicBandPairing O r (fullConvection a c)).re := by
    calc
      _ = ∫ y, f D (fullConvection a cO) y - f O (fullConvection a c) y := by
        apply integral_congr_ae
        refine Filter.Eventually.of_forall fun y => ?_
        have hSplit : E (B y + center) = periodicTerminalSectionRead D (fullConvection a cO) (B y + center) -
            periodicTerminalSectionRead O (fullConvection a c) (B y + center) := by
          change fderiv ℝ (periodicTerminalAnnularVelocity O w) (B y + center) (low (B y + center)) -
            periodicTerminalSectionRead O (fullConvection a c) (B y + center) = _
          rw [terminalAnnular_lowTransport_eq_sectionRead hw O D hO M hPadOut]
        change dotVelocity (θ y) (spatialTranspose B (σ • E (B y + center))) =
          f D (fullConvection a cO) y - f O (fullConvection a c) y
        rw [hSplit, smul_sub, map_sub]
        simp only [f, dotVelocity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      _ = _ := by
        rw [integral_sub (hInt _ _) (hInt _ _)]
        exact congrArg₂ (· - ·)
          (integral_dotVelocity_periodicTerminalSectionRead_eq_bandPairing D (fullConvection a cO)
            scale e center hθ hθc)
          (integral_dotVelocity_periodicTerminalSectionRead_eq_bandPairing O (fullConvection a c)
            scale e center hθ hθc)
  rw [hWork]
  calc
    _ ≤ 2 * (K * (P * C)) := by
      rw [two_mul]
      exact (abs_sub _ _).trans (add_le_add ((Complex.abs_re_le_norm _).trans hBoundD)
        ((Complex.abs_re_le_norm _).trans hBoundO))
    _ ≤ _ := by
      change 2 * (K * (P * C)) ≤ 6 * (R + M) * Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) * P * C
      dsimp only [K]
      calc
        _ ≤ 2 * ((3 * (R + M) * Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀)) * (P * C)) := by
          gcongr
        _ = _ := by ring

#print axioms SolvesOn.abs_integral_periodicTerminalAnnularLowCommutator_le

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- On the owned normalized interval, a cap for the enlarged physical
    annulus bounds the exact low projection commutator at the chart
    exponent used for the low cutoff. -/
theorem SolvesOn.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap_power
    {T ν a b origin scale ρ R₀ Q A γ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hab : a ≤ b) (hscale : 1 ≤ scale)
    (hγ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (hρ : scale ^ γ < ρ) (hR : 0 ≤ R₀) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (O : Finset WaveVector) (hO : ∀ q, -q ∈ O ↔ q ∈ O)
    (hBand : ∀ q ∈ O, ρ ≤ frequencyMagnitude q ∧ frequencyMagnitude q ≤ R₀ * scale)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (θ : ℝ → Space → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1)
    (hθ : ∀ τ ∈ Icc a b, Continuous (θ τ))
    (hθc : ∀ τ ∈ Icc a b, HasCompactSupport (θ τ))
    (hCell : ∀ τ ∈ Icc a b, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (hReceiver : ∀ τ ∈ Icc a b, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ Q ^ 2) :
    let M := scale ^ γ
    let D := (annularCutoffModes (R₀ * scale + M)).filter (fun q => ρ - M ≤ frequencyMagnitude q)
    let w (τ : ℝ) (x : Space) := u (x, physicalTime scale origin τ)
    (∀ τ ∈ Icc a b, scale * ∑ n ∈ D, velocityModeEnergy (w τ) n ≤ A ^ 2) →
    let B (τ : ℝ) := scale⁻¹ • (e τ).toContinuousLinearMap
    let lowError (τ : ℝ) := periodicTerminalAnnularLowCommutator O (periodicLowFrequencyVelocity M (w τ)) (w τ)
    |∫ τ in a..b, ∫ y, dotVelocity (θ τ y)
      (spatialTranspose (B τ) (scale⁻¹ ^ 2 • lowError τ (B τ y + center τ)))| ≤
      (6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q * A) *
        scale ^ (γ * (3 / 2) - 1) * (b - a) := by
  intro M D w hCap B lowError
  let error (τ : ℝ) := ∫ y, dotVelocity (θ τ y)
    (spatialTranspose (B τ) (scale⁻¹ ^ 2 • lowError τ (B τ y + center τ)))
  let C := 6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q * A
  have hScalePos : 0 < scale := zero_lt_one.trans_le hscale
  have hM : 1 ≤ M := Real.one_le_rpow hscale hγ
  have hMscale : M ≤ scale := Real.rpow_le_self_of_one_le hscale hγ₁
  have hRadius : R₀ * scale + M ≤ (R₀ + 1) * scale := by linarith only [hMscale]
  have hMass : Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) =
      Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * M ^ (3 / 2 : ℝ) := by
    rw [show (5 * M) ^ 3 * cellEnergy 0 u₀ = ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * M ^ 3 by ring,
      Real.sqrt_mul (mul_nonneg (by norm_num : 0 ≤ (5 : ℝ) ^ 3) (cellEnergy_nonneg 0 u₀))]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ M)]
    norm_num
  have hInv : Real.sqrt (scale⁻¹ ^ 3) * Real.sqrt scale⁻¹ = scale⁻¹ ^ 2 := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ scale⁻¹ ^ 3),
      show scale⁻¹ ^ 3 * scale⁻¹ = (scale⁻¹ ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have hPow : scale * (Real.sqrt (scale⁻¹ ^ 3) * Real.sqrt scale⁻¹) * M ^ (3 / 2 : ℝ) =
      scale ^ (γ * (3 / 2) - 1) := by
    have hNeg : scale⁻¹ = scale ^ (-(1 : ℝ)) := by
      rw [Real.rpow_neg hScalePos.le, Real.rpow_one]
    rw [hInv, show scale * scale⁻¹ ^ 2 = scale⁻¹ by field_simp [hScalePos.ne']]
    change scale⁻¹ * (scale ^ γ) ^ (3 / 2 : ℝ) = scale ^ (γ * (3 / 2) - 1)
    rw [← Real.rpow_mul hScalePos.le, hNeg, ← Real.rpow_add hScalePos]
    congr 1
    ring
  have hPoint (τ : ℝ) (hτ : τ ∈ Icc a b) : |error τ| ≤ C * scale ^ (γ * (3 / 2) - 1) := by
    have hBase := hu.abs_integral_periodicTerminalAnnularLowCommutator_le hν (hTime hτ)
      hScalePos hM hρ (mul_nonneg hR hScalePos.le) O hO hBand (e τ) (hdet τ hτ) (center τ) (corner τ)
      (hθ τ hτ) (hθc τ hτ) (hCell τ hτ)
    have hRecv : Real.sqrt (scale⁻¹ ^ 3 * (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2)) ≤
        Real.sqrt (scale⁻¹ ^ 3) * Q := by
      exact (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hReceiver τ hτ) (by positivity))).trans_eq
        (by rw [Real.sqrt_mul (by positivity : 0 ≤ scale⁻¹ ^ 3), Real.sqrt_sq hQ])
    have hBandEnergy : Real.sqrt (∑ n ∈ D, velocityModeEnergy (w τ) n) ≤ Real.sqrt scale⁻¹ * A := by
      have hh := (le_inv_mul_iff₀ hScalePos).mpr (hCap τ hτ)
      exact (Real.sqrt_le_sqrt hh).trans_eq (by rw [Real.sqrt_mul (by positivity : 0 ≤ scale⁻¹), Real.sqrt_sq hA])
    change |error τ| ≤ 6 * (R₀ * scale + M) * Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) *
      Real.sqrt (scale⁻¹ ^ 3 * (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2)) *
      Real.sqrt (∑ n ∈ D, velocityModeEnergy (w τ) n) at hBase
    calc
      _ ≤ _ := hBase
      _ ≤ 6 * ((R₀ + 1) * scale) * Real.sqrt ((5 * M) ^ 3 * cellEnergy 0 u₀) *
          (Real.sqrt (scale⁻¹ ^ 3) * Q) * (Real.sqrt scale⁻¹ * A) := by
        gcongr
      _ = C * (scale * (Real.sqrt (scale⁻¹ ^ 3) * Real.sqrt scale⁻¹) * M ^ (3 / 2 : ℝ)) := by
        rw [hMass]
        dsimp only [C]
        ring
      _ = _ := by rw [hPow]
  change |∫ τ in a..b, error τ| ≤ C * scale ^ (γ * (3 / 2) - 1) * (b - a)
  simpa only [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using
    (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (f := error)
      (C := C * scale ^ (γ * (3 / 2) - 1)) fun τ hτ => by
        rw [uIoc_of_le hab] at hτ
        rw [Real.norm_eq_abs]
        exact hPoint τ (Ioc_subset_Icc_self hτ))

/-- On the owned normalized interval, a cap for the enlarged physical
    annulus absorbs the exact low projection commutator with the common
    chart and saturation exponent three fifths. -/
theorem SolvesOn.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap
    {T ν a b origin scale ρ R₀ Q A : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hab : a ≤ b) (hscale : 1 ≤ scale)
    (hρ : scale ^ (3 / 5 : ℝ) < ρ) (hR : 0 ≤ R₀) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    (O : Finset WaveVector) (hO : ∀ q, -q ∈ O ↔ q ∈ O)
    (hBand : ∀ q ∈ O, ρ ≤ frequencyMagnitude q ∧ frequencyMagnitude q ≤ R₀ * scale)
    (e : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space) (θ : ℝ → Space → Space)
    (hTime : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hdet : ∀ τ ∈ Icc a b, LinearMap.det (e τ).toLinearEquiv.toLinearMap = 1)
    (hθ : ∀ τ ∈ Icc a b, Continuous (θ τ))
    (hθc : ∀ τ ∈ Icc a b, HasCompactSupport (θ τ))
    (hCell : ∀ τ ∈ Icc a b, tsupport (θ τ) ⊆ affinePosition scale (center τ) (e τ) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner τ i) (corner τ i + 1)})
    (hReceiver : ∀ τ ∈ Icc a b, (∑ i : Fin 3, ∫ y, |e τ (θ τ y) i| ^ 2) ≤ Q ^ 2) :
    let M := scale ^ (3 / 5 : ℝ)
    let D := (annularCutoffModes (R₀ * scale + M)).filter (fun q => ρ - M ≤ frequencyMagnitude q)
    let w (τ : ℝ) (x : Space) := u (x, physicalTime scale origin τ)
    (∀ τ ∈ Icc a b, scale * ∑ n ∈ D, velocityModeEnergy (w τ) n ≤ A ^ 2) →
    let B (τ : ℝ) := scale⁻¹ • (e τ).toContinuousLinearMap
    let lowError (τ : ℝ) := periodicTerminalAnnularLowCommutator O (periodicLowFrequencyVelocity M (w τ)) (w τ)
    |∫ τ in a..b, ∫ y, dotVelocity (θ τ y)
      (spatialTranspose (B τ) (scale⁻¹ ^ 2 • lowError τ (B τ y + center τ)))| ≤
      (6 * (R₀ + 1) * Real.sqrt ((5 : ℝ) ^ 3 * cellEnergy 0 u₀) * Q * A) *
        scale ^ (-(1 / 10) : ℝ) * (b - a) := by
  rw [show (-(1 / 10) : ℝ) = (3 / 5) * (3 / 2) - 1 by norm_num]
  exact hu.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap_power
    hν hab hscale (by norm_num) (by norm_num) hρ hR hQ hA O hO hBand e center corner θ
    hTime hdet hθ hθc hCell hReceiver

#print axioms SolvesOn.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap_power
#print axioms SolvesOn.abs_intervalIntegral_periodicTerminalAnnularLowCommutator_le_of_energyCap

end NavierStokes

