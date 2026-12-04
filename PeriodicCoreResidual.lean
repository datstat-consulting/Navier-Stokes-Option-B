import PeriodicCoreSource
import SourcePayment

/-!
# Dissipation from linear periodic core residuals

The moving filter and its commutator with viscosity act on the original
annular section. The lower band edge controls its kinetic energy by the
physical gradient energy. A detected linear residual therefore pays on
the same interval as its adjoint pairing.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

/-- Express a section operator in the Fourier component energy norm. -/
noncomputable def periodicCoreEnergyMap (O : Finset WaveVector) (P : ModeState O →L[ℝ] ModeState O) :
    PeriodicCoreEnergySpace O →L[ℝ] PeriodicCoreEnergySpace O :=
  let E := periodicCoreEnergyEquiv O
  E.toContinuousLinearMap.comp (P.comp E.symm.toContinuousLinearMap)

theorem periodicCoreEnergyMap_transport (O : Finset WaveVector) (scale : ℝ)
    (P : ModeState O →L[ℝ] ModeState O) (x : ModeState O) :
    periodicCoreEnergyMap O P (periodicCoreEnergyTransport O scale x) =
      periodicCoreEnergyTransport O scale (P x) := by
  simp only [periodicCoreEnergyMap, periodicCoreEnergyTransport, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe, map_smul,
    ContinuousLinearEquiv.symm_apply_apply]
  rfl

private theorem periodicCoreEnergyViscosity_transport (O : Finset WaveVector) (ν scale : ℝ) (x : ModeState O) :
    periodicCoreEnergyViscosity O ν scale (periodicCoreEnergyTransport O scale x) =
      periodicCoreEnergyTransport O scale (scale⁻¹ ^ 2 • sectionViscousModes ν x) := by
  simp only [periodicCoreEnergyTransport, ContinuousLinearMap.smul_apply, ContinuousLinearEquiv.coe_coe,
    map_smul, periodicCoreEnergyViscosity_eq_modes]
  exact smul_comm _ _ _

private theorem sum_periodicCoreSection (O : Finset WaveVector) (g : WaveVector → ℝ) :
    (∑ k : {n // n ∈ O}, g k.1) = ∑ k ∈ O, g k := by
  classical
  rw [show (Finset.univ : Finset {n // n ∈ O}) = O.attach by ext k; simp, Finset.sum_attach]

/-- Section synthesis, coefficient restriction, and the output Leray
    projection preserve the norm bound of a real signal filter. -/
theorem norm_periodicCoreEnergyMap_modeFilter_le (O : Finset WaveVector)
    (G : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) :
    ‖periodicCoreEnergyMap O (periodicCoreModeFilter O G)‖ ≤ ‖G‖ := by
  classical
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  let E := periodicCoreEnergyEquiv O
  let x := E.symm z
  let y := periodicCoreModeFilter O G x
  let f (i : Fin 3) := periodicModeSynthesis O (fun k => modeValue O x k i)
  have hf : (∑ i : Fin 3, ‖f i‖ ^ 2) = ‖z‖ ^ 2 := by
    rw [← E.apply_symm_apply z, norm_sq_periodicCoreEnergyEquiv, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    change ‖periodicModeSynthesis O (fun k => modeValue O x k i)‖ ^ 2 = _
    rw [norm_sq_periodicModeSynthesis, ← sum_periodicCoreSection O (fun k => ‖modeValue O x k i‖ ^ 2)]
    exact Finset.sum_congr rfl fun k _ => congrArg (fun b : ComplexVelocity => ‖b i‖ ^ 2) (modeValue_of_mem x k.2)
  change ‖E y‖ ≤ ‖G‖ * ‖z‖
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, norm_sq_periodicCoreEnergyEquiv]
  calc
    _ ≤ ∑ k : {n // n ∈ O}, ∑ i : Fin 3, ‖periodicModeFunctional k.1 (G (f i))‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k _
      change (∑ i : Fin 3, ‖periodicCoreModeFilter O G x k i‖ ^ 2) ≤ _
      rw [periodicCoreModeFilter_apply]
      exact sum_sq_norm_lerayMode_le k.1 _
    _ ≤ ∑ i : Fin 3, ‖G (f i)‖ ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro i _
      rw [sum_periodicCoreSection O (fun k => ‖periodicModeFunctional k (G (f i))‖ ^ 2)]
      exact sum_norm_sq_periodicModeFunctional_le O _
    _ ≤ ∑ i : Fin 3, (‖G‖ * ‖f i‖) ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (G.le_opNorm (f i)) 2
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, hf]

/-- The derivative budget is the sum of the four differentiated stages
    when the undifferentiated stages are contractions. -/
theorem periodicCoreEnergyMap_filter_and_derivative_bounds (O : Finset WaveVector)
    (p₀ p₂ p'₀ p'₂ : WaveVector → ℝ) (Q C Q' C' : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    {D₀ D₂ DQ DC : ℝ} (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂)
    (hp₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (hp₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (hp'₀ : ∀ k ∈ O, |p'₀ k| ≤ D₀) (hp'₂ : ∀ k ∈ O, |p'₂ k| ≤ D₂)
    (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hQ' : ‖Q'‖ ≤ DQ) (hC' : ‖C'‖ ≤ DC) :
    let G := periodicCoreSignalFilter O p₀ p₂ Q C
    let G' := periodicCoreSignalFilter O p₀ p'₂ Q C + periodicCoreSignalFilter O p₀ p₂ Q' C +
      periodicCoreSignalFilter O p₀ p₂ Q C' + periodicCoreSignalFilter O p'₀ p₂ Q C
    ‖periodicCoreEnergyMap O (periodicCoreModeFilter O G)‖ ≤ 1 ∧
      ‖periodicCoreEnergyMap O (periodicCoreModeFilter O G')‖ ≤ D₀ + D₂ + DQ + DC := by
  intro G G'
  have hstage (p q : WaveVector → ℝ) (F H : PeriodicSignalL2 →L[ℝ] PeriodicSignalL2) {Bp Bq BF BH : ℝ}
      (hBp : 0 ≤ Bp) (hBq : 0 ≤ Bq) (hp : ∀ k ∈ O, |p k| ≤ Bp) (hq : ∀ k ∈ O, |q k| ≤ Bq)
      (hF : ‖F‖ ≤ BF) (hH : ‖H‖ ≤ BH) : ‖periodicCoreSignalFilter O p q F H‖ ≤ Bq * (BF * (BH * Bp)) := by
    have hBF : 0 ≤ BF := (norm_nonneg F).trans hF
    have hBH : 0 ≤ BH := (norm_nonneg H).trans hH
    exact (norm_periodicCoreSignalFilter_le O p q F H hBp hBq hp hq).trans (by gcongr)
  have hG : ‖G‖ ≤ 1 := by
    simpa only [G, mul_one] using hstage p₀ p₂ Q C zero_le_one zero_le_one hp₀ hp₂ hQ hC
  refine ⟨(norm_periodicCoreEnergyMap_modeFilter_le O G).trans hG,
    (norm_periodicCoreEnergyMap_modeFilter_le O G').trans ?_⟩
  let g₂ := periodicCoreSignalFilter O p₀ p'₂ Q C
  let gQ := periodicCoreSignalFilter O p₀ p₂ Q' C
  let gC := periodicCoreSignalFilter O p₀ p₂ Q C'
  let g₀ := periodicCoreSignalFilter O p'₀ p₂ Q C
  have h₂ : ‖g₂‖ ≤ D₂ := by
    simpa only [g₂, mul_one] using hstage p₀ p'₂ Q C zero_le_one hD₂ hp₀ hp'₂ hQ hC
  have hQb : ‖gQ‖ ≤ DQ := by
    simpa only [gQ, one_mul, mul_one] using hstage p₀ p₂ Q' C zero_le_one zero_le_one hp₀ hp₂ hQ' hC
  have hCb : ‖gC‖ ≤ DC := by
    simpa only [gC, one_mul, mul_one] using hstage p₀ p₂ Q C' zero_le_one zero_le_one hp₀ hp₂ hQ hC'
  have h₀ : ‖g₀‖ ≤ D₀ := by
    simpa only [g₀, one_mul] using hstage p'₀ p₂ Q C hD₀ zero_le_one hp'₀ hp₂ hQ hC
  change ‖g₂ + gQ + gC + g₀‖ ≤ _
  have h₂Q : ‖g₂ + gQ‖ ≤ D₂ + DQ := (norm_add_le _ _).trans (add_le_add h₂ hQb)
  have h₂QC : ‖g₂ + gQ + gC‖ ≤ D₂ + DQ + DC := (norm_add_le _ _).trans (add_le_add h₂Q hCb)
  exact (norm_add_le _ _).trans ((add_le_add h₂QC h₀).trans_eq (by ring))

theorem norm_periodicCoreEnergyViscosity_le {ν scale R : ℝ} (hν : 0 ≤ ν) (hscale : 0 < scale)
    (O : Finset WaveVector) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) :
    ‖periodicCoreEnergyViscosity O ν scale‖ ≤ ν * R ^ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  rintro ⟨k, i⟩ _
  have hrate : scale⁻¹ ^ 2 * viscousRate ν k = scale⁻¹ ^ 2 * (ν * frequencyMagnitude k ^ 2) := by
    simp only [viscousRate, frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg _)]
  have hrate₀ : 0 ≤ scale⁻¹ ^ 2 * viscousRate ν k := by rw [hrate]; positivity
  have hrate₁ : scale⁻¹ ^ 2 * viscousRate ν k ≤ ν * R ^ 2 := by
    rw [hrate]
    calc
      _ ≤ scale⁻¹ ^ 2 * (ν * (R * scale) ^ 2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi k k.2) 2) hν) (sq_nonneg _)
      _ = _ := by field_simp [hscale.ne']
  rw [periodicCoreEnergyViscosity_apply, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hrate₀, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrate₀ hrate₁ 2) (sq_nonneg _)

private theorem norm_periodicCoreEnergyLinearResidual_le {ν scale R M : ℝ}
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hM : 0 ≤ M)
    (O : Finset WaveVector) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ModeState O →L[ℝ] ModeState O) (hP : ‖periodicCoreEnergyMap O P‖ ≤ 1)
    (hP' : ‖periodicCoreEnergyMap O P'‖ ≤ M) (c : WaveVector → ComplexVelocity)
    (j : Fin 8) (hj : j.val < 2) :
    let E := periodicCoreEnergyTransport O scale
    ‖E (periodicCoreResidualModes ν scale P P' c j)‖ ≤ (M + 2 * (ν * R ^ 2)) * ‖E (fun k => c k)‖ := by
  intro E
  let x : ModeState O := fun k => c k
  let A := periodicCoreEnergyViscosity O ν scale
  let V := periodicCoreEnergyMap O P
  have hA : ‖A‖ ≤ ν * R ^ 2 := norm_periodicCoreEnergyViscosity_le hν hscale O hhi
  have hj' : j = 0 ∨ j = 1 := by
    rw [← Fin.val_inj, ← Fin.val_inj]
    norm_num
    omega
  rcases hj' with rfl | rfl
  · change ‖E (P' x)‖ ≤ _
    rw [← periodicCoreEnergyMap_transport O scale P' x]
    exact ((periodicCoreEnergyMap O P').le_opNorm (E x)).trans
      (mul_le_mul_of_nonneg_right (hP'.trans (le_add_of_nonneg_right (by positivity))) (norm_nonneg _))
  · change ‖E (scale⁻¹ ^ 2 • (sectionViscousModes ν (P x) - P (sectionViscousModes ν x)))‖ ≤ _
    have htransfer : E (scale⁻¹ ^ 2 • (sectionViscousModes ν (P x) - P (sectionViscousModes ν x))) =
        A (V (E x)) - V (A (E x)) := by
      have hmode : (scale⁻¹ ^ 2 : ℝ) • (sectionViscousModes ν (P x) - P (sectionViscousModes ν x)) =
          scale⁻¹ ^ 2 • sectionViscousModes ν (P x) - P (scale⁻¹ ^ 2 • sectionViscousModes ν x) := by
        exact (smul_sub (scale⁻¹ ^ 2 : ℝ) (sectionViscousModes ν (P x)) (P (sectionViscousModes ν x))).trans
          (congrArg (fun v => scale⁻¹ ^ 2 • sectionViscousModes ν (P x) - v)
            (P.map_smul (scale⁻¹ ^ 2 : ℝ) (sectionViscousModes ν x)).symm)
      rw [hmode, map_sub]
      congr 1
      · exact ((periodicCoreEnergyViscosity_transport O ν scale (P x)).symm.trans
          (congrArg A (periodicCoreEnergyMap_transport O scale P x).symm))
      · exact ((periodicCoreEnergyMap_transport O scale P (scale⁻¹ ^ 2 • sectionViscousModes ν x)).symm.trans
          (congrArg V (periodicCoreEnergyViscosity_transport O ν scale x).symm))
    have hV (z : PeriodicCoreEnergySpace O) : ‖V z‖ ≤ ‖z‖ :=
      (V.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
    have hAz (z : PeriodicCoreEnergySpace O) : ‖A z‖ ≤ (ν * R ^ 2) * ‖z‖ :=
      (A.le_opNorm z).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
    rw [htransfer]
    calc
      _ ≤ ‖A (V (E x))‖ + ‖V (A (E x))‖ := norm_sub_le _ _
      _ ≤ (ν * R ^ 2) * ‖E x‖ + (ν * R ^ 2) * ‖E x‖ := add_le_add
        ((hAz _).trans (mul_le_mul_of_nonneg_left (hV _) (by positivity))) ((hV _).trans (hAz _))
      _ = (2 * (ν * R ^ 2)) * ‖E x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hM) (norm_nonneg _)

theorem periodicCoreBandEnergy_le_gradient {w : Space → Space} (hw : ContDiff ℝ ∞ w)
    (hper : PeriodicField w) {scale ρ : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (a : Space)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) :
    ρ ^ 2 * ‖periodicCoreEnergyTransport O scale (fun k => velocityFourierCoeff w k)‖ ^ 2 ≤
      scale⁻¹ * cellIntegral a (gradientSquared w) := by
  classical
  let c := velocityFourierCoeff w
  have hpower : (ρ * scale) ^ 2 * (∑ k ∈ O, ∑ i : Fin 3, ‖c k i‖ ^ 2) ≤ cellIntegral a (gradientSquared w) := by
    have hgrad := gradientAmplitude_hasSum_sq hw hper a
    calc
      _ ≤ ∑ k ∈ O, ∑ i : Fin 3, ‖gradientAmplitude w (k, i)‖ ^ 2 := by
        simp only [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro k hk
        apply Finset.sum_le_sum
        intro i _
        rw [gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_of_nonneg (frequencyMagnitude_nonneg _)]
        change (ρ * scale) ^ 2 * ‖c k i‖ ^ 2 ≤ (frequencyMagnitude k * ‖c k i‖) ^ 2
        rw [mul_pow (frequencyMagnitude k)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (hlo k hk) 2) (sq_nonneg _)
      _ ≤ _ := by
        calc
          _ = ∑ z ∈ O ×ˢ (Finset.univ : Finset (Fin 3)), ‖gradientAmplitude w z‖ ^ 2 :=
            (Finset.sum_product O Finset.univ (fun z => ‖gradientAmplitude w z‖ ^ 2)).symm
          _ ≤ _ := (hgrad.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans_eq hgrad.tsum_eq
  rw [norm_sq_periodicCoreEnergyTransport hscale.le]
  change ρ ^ 2 * (scale * ∑ k : {k // k ∈ O}, ∑ i : Fin 3, ‖c k i‖ ^ 2) ≤ _
  rw [sum_periodicCoreSection O (fun k => ∑ i : Fin 3, ‖c k i‖ ^ 2)]
  calc
    _ = scale⁻¹ * ((ρ * scale) ^ 2 * (∑ k ∈ O, ∑ i : Fin 3, ‖c k i‖ ^ 2)) := by
      field_simp [hscale.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hpower (inv_nonneg.mpr hscale.le)

/-- A charge in either of the two linear residuals pays on its own
    physical interval, with constants independent of the finite section. -/
theorem SolvesOn.root_payment_of_periodicCoreLinearResidual_charge {T ν scale origin r s ρ R M d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 ≤ M) (hd : 0 < d)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (a : Space)
    (j : Fin 8) (hj : j.val < 2) :
    let A := normalizedTime scale origin r
    let B := normalizedTime scale origin s
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let W (t : ℝ) := ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j), z t⟫_ℝ
    let K := (M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2
    (∀ t ∈ Icc A B, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ Icc A B, ‖z t‖ ≤ 1) → IntervalIntegrable W volume A B → d ≤ |∫ t in A..B, W t| →
    (ν * d ^ 2 / ((B - A) * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A B c W K hP hz hW hcharge
  let E := periodicCoreEnergyTransport O scale
  let C := M + 2 * (ν * R ^ 2)
  let D := normalizedGradientIntegral scale origin a (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hC : 0 < C := add_pos_of_nonneg_of_pos hM (by positivity)
  have hK : 0 < K := by dsimp only [K]; exact div_pos (sq_pos_of_pos hC) (sq_pos_of_pos hρ)
  have hAB : A < B := mul_lt_mul_of_pos_left (sub_lt_sub_right hrs origin) (sq_pos_of_pos hscale)
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs.le hs a (fun _ => 0)
  have hbound : ∀ᵐ t ∂volume.restrict (Ioc A B), ‖W t‖ ^ 2 ≤ K * D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' := Ioc_subset_Icc_self ht
    have hphysical := physicalTime_mem_Ico hscale.ne' hr hs ht'
    have hw := hu.smoothPeriodicSolenoidal_slice hphysical
    have hband : ρ ^ 2 * ‖E (fun k => c t k)‖ ^ 2 ≤ D t := by
      have hscaleD := affineGradientIntegral_refl hw.1 hscale 0 a
      change D t = _ at hscaleD
      rw [hscaleD]
      exact periodicCoreBandEnergy_le_gradient hw.1 hw.2.1 hscale hρ a O hlo
    have hres := norm_periodicCoreEnergyLinearResidual_le hν.le hscale hM O hhi
      (P t) (P' t) (hP t ht').1 (hP t ht').2 (c t) j hj
    have hpair : ‖W t‖ ≤ C * ‖E (fun k => c t k)‖ := by
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (hz t ht')).trans hres)
    calc
      _ ≤ C ^ 2 * ‖E (fun k => c t k)‖ ^ 2 := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) hpair 2
      _ = K * (ρ ^ 2 * ‖E (fun k => c t k)‖ ^ 2) := by dsimp only [K, C]; field_simp [hρ.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hband hK.le
  have hmass : d ≤ ‖∫ t in Ioc A B, W t‖ := by
    simpa only [intervalIntegral.integral_of_le hAB.le, Real.norm_eq_abs] using hcharge
  exact root_payment_of_square_work_charge hν hscale hAB hK hd
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAB.le).mp hW) hD hbound hmass
    (normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs.le hs a (fun _ => 0))

/-- Apply the linear residual estimate on the window from the backward
    half-frontier crossing to the terminal hit. A normalized width bound
    gives a payment independent of where that window lies in the chart. -/
theorem SolvesOn.root_payment_of_periodicCoreLinearResidual_at_crossing {T ν scale origin r s q ρ R M d S : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hρ : 0 < ρ) (hR : 0 < R)
    (hM : 0 ≤ M) (hd : 0 < d) (O : Finset WaveVector)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (base : Space)
    (j : Fin 8) (hj : j.val < 2) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let res (t : ℝ) := periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let K := (M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2
    q ∈ Ioo a b → b - q ≤ S → ContinuousOn P J → ContinuousOn P' J → ContinuousOn z J →
    (∀ t ∈ J, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-(ν * ρ ^ 2) * (b - t))) → d ≤ |∫ t in q..b, ⟪res t, z t⟫_ℝ| →
    (ν * d ^ 2 / (S * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal := by
  intro a b J c res K hq hwidth hP hP' hz hbound hdec hcharge
  let r' := physicalTime scale origin q
  have hr' : 0 ≤ r' := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hrs' : r' < s := by
    have h : r' < physicalTime scale origin b := by
      simpa only [r', physicalTime, add_comm origin] using
        add_lt_add_right (mul_lt_mul_of_pos_left hq.2 (sq_pos_of_pos (inv_pos.mpr hscale))) origin
    exact h.trans_eq (physicalTime_normalizedTime hscale.ne' origin s)
  have htime : normalizedTime scale origin r' = q := by
    dsimp only [r', normalizedTime, physicalTime]
    field_simp [hscale.ne']
    ring
  have hsub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hres : ContinuousOn res J := (hu.continuousOn_periodicCoreSources (origin := origin) hscale hr hs O P P' hP hP').2 j
  have hpair : ContinuousOn (fun t => ⟪res t, z t⟫_ℝ) (Icc q b) := (hres.inner hz).mono hsub
  have hintegrable : IntervalIntegrable (fun t => ⟪res t, z t⟫_ℝ) volume q b :=
    hpair.intervalIntegrable_of_Icc hq.2.le
  have hpay := hu.root_payment_of_periodicCoreLinearResidual_charge (origin := origin) hν hscale hr' hrs' hs
    hρ hR hM hd O hlo hhi P P' z base j hj
  simp only [htime] at hpay
  have hunit (t : ℝ) (ht : t ∈ Icc q b) : ‖z t‖ ≤ 1 :=
    (hdec t (hsub ht)).trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hν.le (sq_nonneg ρ))) (sub_nonneg.mpr ht.2)))
  have hK : 0 < K := by dsimp only [K]; positivity
  refine (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity : 0 ≤ ν * d ^ 2)
    (mul_pos (sub_pos.mpr hq.2) hK) (mul_le_mul_of_nonneg_right hwidth hK.le)) (inv_nonneg.mpr hscale.le)).trans ?_
  exact hpay (fun t ht => hbound t (hsub ht)) hunit hintegrable hcharge

/-- Resolve the linear cases in the residual outcome of the backward
    crossing. Any remaining charged index is one of the quadratic terms. -/
theorem SolvesOn.periodicCoreResidual_payment_or_quadratic_charge_at_crossing {T ν scale origin r s q ρ R M d S : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T) (hρ : 0 < ρ) (hR : 0 < R)
    (hM : 0 ≤ M) (hd : 0 < d) (O : Finset WaveVector)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let res (j : Fin 8) (t : ℝ) := periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let charge (j : Fin 8) := d ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|
    let K := (M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2
    q ∈ Ioo a b → b - q ≤ S → ContinuousOn P J → ContinuousOn P' J → ContinuousOn z J →
    (∀ t ∈ J, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-(ν * ρ ^ 2) * (b - t))) → (∃ j, charge j) →
    (ν * d ^ 2 / (S * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal ∨
      ∃ j, 2 ≤ j.val ∧ charge j := by
  intro a b J c res charge K hq hwidth hP hP' hz hbound hdec
  rintro ⟨j, hjcharge⟩
  by_cases hj : j.val < 2
  · exact Or.inl (hu.root_payment_of_periodicCoreLinearResidual_at_crossing hν hscale hr hs hρ hR hM hd
      O hlo hhi P P' z base j hj hq hwidth hP hP' hz hbound hdec hjcharge)
  · exact Or.inr ⟨j, Nat.le_of_not_gt hj, hjcharge⟩

end NavierStokes
