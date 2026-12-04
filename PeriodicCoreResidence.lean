import PeriodicCoreDetector

/-!
# Forward residence of a periodic core detector

The useful cap is the kinetic energy of the selected physical band in the
parabolic chart. Together with the bounds on the core's differentiated
profile it gives a uniform bound on the linear term over a short trial.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The normalized trial stays within half the terminal gap and spends at
    most one eighth of the parent frontier on the linear term. -/
noncomputable def periodicCoreResidenceWidth (gap b Λ : ℝ) : ℝ :=
  min (gap / 2) (min (b / (8 * (1 + Λ))) 1)

theorem periodicCoreResidenceWidth_bounds {gap b Λ : ℝ} (hgap : 0 < gap) (hb : 0 < b) (hΛ : 0 ≤ Λ) :
    let width := periodicCoreResidenceWidth gap b Λ
    0 < width ∧ width ≤ gap / 2 ∧ Λ * width ≤ b / 8 := by
  intro width
  have hwidth : 0 < width := lt_min (by positivity) (lt_min (by positivity) zero_lt_one)
  refine ⟨hwidth, min_le_left _ _, ?_⟩
  have hw := (min_le_right (gap / 2) (min (b / (8 * (1 + Λ))) 1)).trans (min_le_left _ _)
  have hΛ₁ : 0 < 1 + Λ := by positivity
  calc
    _ ≤ (1 + Λ) * width := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hwidth.le
    _ ≤ (1 + Λ) * (b / (8 * (1 + Λ))) := mul_le_mul_of_nonneg_left hw hΛ₁.le
    _ = _ := by field_simp [hΛ₁.ne']

/-- A parent with the specified normalized gap before the current bundle
    terminal has an admissible forward trial of the invariant width. -/
theorem exists_periodic_core_residence_trial {scale origin r s gap b Λ : ℝ}
    (hscale : 0 < scale) (hgap : 0 < gap) (hb : 0 < b) (hΛ : 0 ≤ Λ)
    (hfit : gap ≤ normalizedTime scale origin s - normalizedTime scale origin r) :
    ∃ t ∈ Ioc r s, normalizedTime scale origin t - normalizedTime scale origin r =
      periodicCoreResidenceWidth gap b Λ := by
  let width := periodicCoreResidenceWidth gap b Λ
  let t := r + width / scale ^ 2
  have hw := periodicCoreResidenceWidth_bounds hgap hb hΛ
  have hscale₂ : 0 < scale ^ 2 := sq_pos_of_pos hscale
  have hfit' : width ≤ (s - r) * scale ^ 2 := by
    have hle := hw.2.1.trans ((half_le_self hgap.le).trans hfit)
    exact hle.trans_eq (by unfold normalizedTime; ring)
  refine ⟨t, ⟨lt_add_of_pos_right r (div_pos hw.1 hscale₂), ?_⟩, ?_⟩
  · have h := (div_le_iff₀ hscale₂).mpr hfit'
    dsimp only [t]
    linarith only [h]
  · unfold normalizedTime
    dsimp only [t]
    field_simp [hscale.ne']
    ring

/-- A fixed unit rotation of the core test makes its initial coefficient
    real and nonnegative and preserves every component norm of the test. -/
theorem exists_periodic_core_norming_phase (O : Finset WaveVector) (p₀ p₂ : WaveVector → ℝ)
    (Q C : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (φ : Fin 3 → PeriodicSignalL2)
    (c : WaveVector → ComplexVelocity) :
    let f (i : Fin 3) := periodicCoreOperator O p₀ p₂ Q C (periodicModeSynthesis O (fun k => c k i))
    ∃ ω : ℂ, ‖ω‖ = 1 ∧ (∀ i, ‖ω • φ i‖ = ‖φ i‖) ∧
      (∑ i : Fin 3, ⟪ω • φ i, f i⟫_ℂ).re = ‖∑ i : Fin 3, ⟪φ i, f i⟫_ℂ‖ := by
  intro f
  let z := ∑ i : Fin 3, ⟪φ i, f i⟫_ℂ
  have hsum (ω : ℂ) : (∑ i : Fin 3, ⟪ω • φ i, f i⟫_ℂ) = (starRingEnd ℂ) ω * z := by
    simp only [inner_smul_left, Finset.mul_sum, z]
  by_cases hz : z = 0
  · refine ⟨1, norm_one, fun i => by rw [one_smul], ?_⟩
    change (∑ i : Fin 3, ⟪(1 : ℂ) • φ i, f i⟫_ℂ).re = ‖z‖
    rw [hsum, hz, mul_zero]
    simp
  let ω : ℂ := ((‖z‖ : ℝ) : ℂ)⁻¹ * z
  have hzp := norm_pos_iff.mpr hz
  have hω : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hzp, inv_mul_cancel₀ hzp.ne']
  refine ⟨ω, hω, fun i => by rw [norm_smul, hω, one_mul], ?_⟩
  rw [hsum]
  change ((starRingEnd ℂ) ω * z).re = ‖z‖
  have hpos : ((‖z‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hzp.ne'
  have hphase : (starRingEnd ℂ) ω * z = (‖z‖ : ℂ) := by
    dsimp only [ω]
    rw [map_mul, map_inv₀, Complex.conj_ofReal, mul_assoc, mul_comm ((starRingEnd ℂ) z) z,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    field_simp [hpos]
  rw [hphase, Complex.ofReal_re]

private theorem norm_scaled_periodicBandPairing_le_of_power {scale P E : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (v c : WaveVector → ComplexVelocity)
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ P) (hc : scale * (∑ k ∈ O, ‖c k‖ ^ 2) ≤ E)
    (hP : 0 ≤ P) :
    ‖(scale : ℂ) ^ 2 * periodicBandPairing O v c‖ ≤ Real.sqrt (9 * P * E) := by
  have hE : 0 ≤ E := (mul_nonneg hscale.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans hc
  apply (Real.le_sqrt (norm_nonneg _) (by positivity : 0 ≤ 9 * P * E)).mpr
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale, mul_pow]
  calc
    _ ≤ (scale ^ 2) ^ 2 * (9 * (∑ k ∈ O, ‖v k‖ ^ 2) * (∑ k ∈ O, ‖c k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_sq_periodicBandPairing_le O v c) (sq_nonneg _)
    _ = 9 * ((scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) * (scale * ∑ k ∈ O, ‖c k‖ ^ 2)) := by ring
    _ ≤ 9 * (P * E) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul hv hc (by positivity) hP) (by norm_num)
    _ = 9 * P * E := (mul_assoc _ _ _).symm

/-- The core detector's linear term is uniformly bounded by the band
    kinetic energy and the differentiated cutoff, frame, and profile caps. -/
theorem norm_periodic_core_linear_term_le {ν scale R V M M' B B' D₀ D₂ DQ DC E : ℝ}
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hR : 0 ≤ R) (hV : 0 ≤ V) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hDQ : 0 ≤ DQ) (hDC : 0 ≤ DC)
    (F F' : Space →L[ℝ] Space) (center center' : Space) (O : Finset WaveVector)
    (p₀ p'₀ p₂ p'₂ : WaveVector → ℝ) (Q Q' C C' : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ φ' : Fin 3 → PeriodicSignalL2) (c : WaveVector → ComplexVelocity)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (hcenter : ‖center'‖ ≤ V / scale)
    (hF : ∀ i j, |F (basis j) i| ≤ M) (hF' : ∀ i j, |F' (basis j) i| ≤ M')
    (hp₀ : ∀ k ∈ O, |p₀ k| ≤ 1) (hp₂ : ∀ k ∈ O, |p₂ k| ≤ 1)
    (hp'₀ : ∀ k ∈ O, |p'₀ k| ≤ D₀) (hp'₂ : ∀ k ∈ O, |p'₂ k| ≤ D₂)
    (hQ : ‖Q‖ ≤ 1) (hC : ‖C‖ ≤ 1) (hQ' : ‖Q'‖ ≤ DQ) (hC' : ‖C'‖ ≤ DC)
    (hφ : scale ^ 3 * (∑ i : Fin 3, ‖φ i‖ ^ 2) ≤ B ^ 2)
    (hφ' : scale ^ 3 * (∑ i : Fin 3, ‖φ' i‖ ^ 2) ≤ B' ^ 2)
    (hc : scale * (∑ k ∈ O, ‖c k‖ ^ 2) ≤ E) :
    let v := periodicCoreAdjointProfile O p₀ p₂ Q C φ
    let v' := periodicCoreAdjointProfileDerivative O p₀ p'₀ p₂ p'₂ Q Q' C C' φ φ'
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    let P' := 2 * ((D₀ + DC + DQ + D₂) ^ 2 * B ^ 2 + B' ^ 2)
    ‖(scale : ℂ) ^ 2 * periodicBandPairing O (affineBandLinearProfile ν scale F F' center center' v v') c‖ ≤
      Real.sqrt (2592 * (U ^ 2 * B ^ 2 + M ^ 2 * P') * E) := by
  intro v v' U P'
  have hv := periodicCoreAdjointProfile_norm_bound hscale O p₀ p₂ Q C φ hp₀ hp₂ hQ hC hφ
  have hv' := periodicCoreAdjointProfileDerivative_norm_bound hscale hD₀ hD₂ hDQ hDC
    O p₀ p'₀ p₂ p'₂ Q Q' C C' φ φ' hp₀ hp₂ hp'₀ hp'₂ hQ hC hQ' hC' hφ hφ'
  have hP' : 0 ≤ P' := by dsimp only [P']; positivity
  have hv'₁ : scale ^ 3 * (∑ k ∈ O, ‖v' k‖ ^ 2) ≤ Real.sqrt P' ^ 2 := by
    rw [Real.sq_sqrt hP']
    exact hv'
  let P := 288 * (U ^ 2 * B ^ 2 + M ^ 2 * P')
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hLinear : scale ^ 3 * (∑ k ∈ O, ‖affineBandLinearProfile ν scale F F' center center' v v' k‖ ^ 2) ≤ P := by
    simpa only [P, U, Real.sq_sqrt hP'] using
      norm_sq_affineBandLinearProfile_le hν hscale hR hV hM hM' F F' center center' O v v' hhi hcenter hF hF' hv hv'₁
  refine (norm_scaled_periodicBandPairing_le_of_power hscale O _ c hLinear hc hP).trans_eq ?_
  congr 1
  dsimp only [P]
  ring

set_option maxHeartbeats 1500000 in
/-- A phase-aligned hit of the moving periodic core either persists on the
    short trial and pays physical dissipation or loses half its size and
    produces a calibrated interaction bundle at a first source crossing. -/
theorem SolvesOn.periodic_core_residence_or_charged_bundle
    {T ν scale origin r s ρ R V M M' B B' D₀ D₂ DQ DC E b cal : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (a : Space) (hρ : 0 < ρ) (hR : 0 < R)
    (hV : 0 ≤ V) (hM : 0 < M) (hM' : 0 ≤ M') (hB : 0 < B) (hb : 0 < b) (hcal : 0 < cal)
    (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hDQ : 0 ≤ DQ) (hDC : 0 ≤ DC)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space) (center center' : ℝ → Space)
    (p₀ p'₀ p₂ p'₂ : ℝ → WaveVector → ℝ) (Q Q' C C' : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ φ' : ℝ → Fin 3 → PeriodicSignalL2) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let J := Icc A Z
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let v (τ : ℝ) := periodicCoreAdjointProfile O (p₀ τ) (p₂ τ) (Q τ) (C τ) (φ τ)
    let v' (τ : ℝ) := periodicCoreAdjointProfileDerivative O (p₀ τ) (p'₀ τ) (p₂ τ) (p'₂ τ)
      (Q τ) (Q' τ) (C τ) (C' τ) (φ τ) (φ' τ)
    let L (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing O
      (affineBandLinearProfile ν scale (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ)
    let run (τ : ℝ) := (∫ t in A..τ, periodicBandPairing O (affineBandTest (F t).toContinuousLinearMap (center t) (v t))
      (fullProjectedConvection (c t) (c t))).re
    let Y (τ : ℝ) := ∑ i : Fin 3, ⟪φ τ i, periodicCoreOperator O (p₀ τ) (p₂ τ) (Q τ) (C τ)
      (periodicModeSynthesis O (fun k => affineBandModeIntegral scale (center τ) (F τ)
        (fun x => u (x, physicalTime scale origin τ)) k i))⟫_ℂ
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    let P' := 2 * ((D₀ + DC + DQ + D₂) ^ 2 * B ^ 2 + B' ^ 2)
    let Λ := Real.sqrt (2592 * (U ^ 2 * B ^ 2 + M ^ 2 * P') * E)
    let d := (cal / Real.sqrt ν) * (3 * b / 8) / (Real.sqrt (Z - A) * Real.sqrt (360 * R * (12 * M * B) ^ 2))
    (∀ τ ∈ J, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ ∧
      HasDerivAt center (center' τ) τ) →
    (∀ τ ∈ J, (∀ k ∈ O, HasDerivAt (fun t => p₀ t k) (p'₀ τ k) τ ∧
      HasDerivAt (fun t => p₂ t k) (p'₂ τ k) τ) ∧
      HasDerivAt (fun t => (Q t).adjoint.restrictScalars ℝ) ((Q' τ).adjoint.restrictScalars ℝ) τ ∧
      HasDerivAt (fun t => (C t).adjoint.restrictScalars ℝ) ((C' τ).adjoint.restrictScalars ℝ) τ ∧
      ∀ i, HasDerivAt (fun t => φ t i) (φ' τ i) τ) →
    (∀ τ ∈ J, ‖center' τ‖ ≤ V / scale ∧ (∀ i j, |F τ (basis j) i| ≤ M) ∧ (∀ i j, |F' τ (basis j) i| ≤ M')) →
    (∀ τ ∈ J, (∀ k ∈ O, |p₀ τ k| ≤ 1 ∧ |p₂ τ k| ≤ 1 ∧ |p'₀ τ k| ≤ D₀ ∧ |p'₂ τ k| ≤ D₂) ∧
      ‖Q τ‖ ≤ 1 ∧ ‖C τ‖ ≤ 1 ∧ ‖Q' τ‖ ≤ DQ ∧ ‖C' τ‖ ≤ DC) →
    (∀ τ ∈ J, scale ^ 3 * (∑ i : Fin 3, ‖φ τ i‖ ^ 2) ≤ B ^ 2 ∧
      scale ^ 3 * (∑ i : Fin 3, ‖φ' τ i‖ ^ 2) ≤ B' ^ 2 ∧ scale * (∑ k ∈ O, ‖c τ k‖ ^ 2) ≤ E) →
    IntervalIntegrable L volume A Z → Λ * (Z - A) ≤ b / 8 → b ≤ (Y A).re →
    ((∀ τ ∈ J, b / 2 ≤ (Y τ).re) ∧
      (ν * (Z - A) / (9 * (12 * M * B) ^ 2 / (ρ ^ 2 * (b / 2) ^ 2))) * scale⁻¹ ≤
        (dissipationMeasure T ν a u (Ioc r s)).toReal) ∨
    ∃ t ∈ Ioc r s, (Y (normalizedTime scale origin t)).re = b / 2 ∧
      (∀ τ ∈ Ico A (normalizedTime scale origin t), b / 2 < (Y τ).re) ∧
      ∃ t₁ ∈ Ioc r t, run (normalizedTime scale origin t₁) = 3 * b / 8 ∧
        (∀ τ ∈ Ico A (normalizedTime scale origin t₁), run τ < 3 * b / 8) ∧
        (ν * (3 * b / 8) / Real.sqrt (360 * R * (12 * M * B) ^ 2)) * scale⁻¹ ≤
          (dissipationMeasure T ν a u (Ioc r t₁)).toReal ∧
        ∃ G : Lp PhysicalPeriodicSource 2 (volume.restrict (Ioc r t₁)),
          let f (x : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 x
          ‖G‖ = cal / Real.sqrt ν ∧ IntegrableOn (fun x => ⟪G x, f x⟫_ℂ) (Ioc r t₁) ∧
          d ≤ ‖∫ x in Ioc r t₁, ⟪G x, f x⟫_ℂ‖ ∧
          ∃ K : Finset OwnershipInteractionPacketIndex, d ^ 2 / 2 ≤
            ∑ z ∈ K, ‖∫ x in Ioc r t₁,
              ⟪(((cal / Real.sqrt ν : ℝ) : ℂ) • ownershipInteractionPacketAtom (r := r) (s := t₁) z) x, f x⟫_ℂ‖ ^ 2 := by
  intro A Z J c v v' L run Y U P' Λ d hdet hchart hderiv hframe hstage henergy hL htrial hhit
  have hAZ : A < Z := mul_lt_mul_of_pos_left (sub_lt_sub_right hrs origin) (sq_pos_of_pos hscale)
  have hO : (0 : WaveVector) ∉ O := by
    intro h
    have hbad := hlo 0 h
    simp [frequencyMagnitude] at hbad
    exact (mul_pos hρ hscale).not_ge hbad
  have hv (τ : ℝ) (hτ : τ ∈ J) (k : WaveVector) : HasDerivAt (fun t => v t k) (v' τ k) τ := by
    obtain ⟨hp, hQ, hC, hφ⟩ := hderiv τ hτ
    exact hasDerivAt_periodicCoreAdjointProfile O (fun k hk => (hp k hk).1)
      (fun k hk => (hp k hk).2) hQ hC hφ k
  have hY (τ : ℝ) : Y τ = periodicBandPairing O (v τ) (affineBandModeIntegral scale (center τ) (F τ)
      (fun x => u (x, physicalTime scale origin τ))) :=
    (periodicBandPairing_coreAdjointProfile O (p₀ τ) (p₂ τ) (Q τ) (C τ) (φ τ) _).symm
  have hL₀ : (fun τ => (scale : ℂ) ^ 2 * periodicBandPairing O
      (affineBandTestDerivative (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ) -
      periodicBandPairing O (affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ))
        (fun k => (viscousRate ν k : ℂ) • c τ k)) = L :=
    funext fun _ => (scaled_periodicBandPairing_affineBandLinearProfile hscale ν _ _ _ _ O _ _ _).symm
  have hprofile (τ : ℝ) (hτ : τ ∈ J) : (∀ i j, |F τ (basis j) i| ≤ M) ∧
      scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2 := by
    obtain ⟨hp, hQ, hC, _⟩ := hstage τ hτ
    exact ⟨(hframe τ hτ).2.1, periodicCoreAdjointProfile_norm_bound hscale O _ _ _ _ _
      (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2.1) hQ hC (henergy τ hτ).1⟩
  have hpoint (τ : ℝ) (hτ : τ ∈ J) : ‖L τ‖ ≤ Λ := by
    obtain ⟨hcenter, hF, hF'⟩ := hframe τ hτ
    obtain ⟨hp, hQ, hC, hQ', hC'⟩ := hstage τ hτ
    obtain ⟨hφ, hφ', hc⟩ := henergy τ hτ
    exact norm_periodic_core_linear_term_le hν.le hscale hR.le hV hM.le hM' hD₀ hD₂ hDQ hDC
      _ _ _ _ O _ _ _ _ _ _ _ _ _ _ _ hhi hcenter hF hF'
      (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2.1) (fun k hk => (hp k hk).2.2.1)
      (fun k hk => (hp k hk).2.2.2) hQ hC hQ' hC' hφ hφ' hc
  have hallow (τ : ℝ) (hτ : τ ∈ J) : |(∫ t in A..τ, L t).re| ≤ b / 8 := by
    refine (Complex.abs_re_le_norm _).trans
      ((intervalIntegral.norm_integral_le_of_norm_le_const (C := Λ) ?_).trans ?_)
    · intro t ht
      rw [uIoc_of_le hτ.1] at ht
      exact hpoint t ⟨ht.1.le, ht.2.trans hτ.2⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr hτ.1)]
      exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hτ.2 A) (Real.sqrt_nonneg _)).trans htrial
  have h := hu.affineBand_residence_or_firstDrop_payment (origin := origin) hν hmean hscale hr hrs.le hs a
    hρ hR hM hB hb O hO hlo hhi F center v F' center' v'
  dsimp only at h
  rcases h hdet (fun τ hτ => (hchart τ hτ).1) (fun τ hτ => (hchart τ hτ).2) hv hprofile
    (by rw [hL₀]; exact hL) (fun τ hτ => by rw [hL₀]; exact hallow τ hτ)
    (by simpa only [hY] using hhit) with ⟨hres, hpay⟩ | ⟨t, ht, hdrop, hearly, t₁, ht₁, hcharge, hfirst, hpay, hbundle⟩
  · exact Or.inl ⟨fun τ hτ => by simpa only [hY] using hres τ hτ, hpay⟩
  have ht₁pos : 0 < normalizedTime scale origin t₁ - A :=
    sub_pos.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right ht₁.1 origin) (sq_pos_of_pos hscale))
  have ht₁le : normalizedTime scale origin t₁ - A ≤ Z - A :=
    sub_le_sub_right (normalizedTime_monotone scale origin (ht₁.2.trans ht.2)) _
  obtain ⟨G, hG, hInt, hsize, K, hK⟩ := hbundle cal hcal
  have hd : d ≤ (cal / Real.sqrt ν) * (3 * b / 8) /
      (Real.sqrt (normalizedTime scale origin t₁ - A) * Real.sqrt (360 * R * (12 * M * B) ^ 2)) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht₁le) (Real.sqrt_nonneg _))
  have hdn : 0 ≤ d := by dsimp only [d]; positivity
  exact Or.inr ⟨t, ht, by simpa only [hY] using hdrop, fun τ hτ => by simpa only [hY] using hearly τ hτ,
    t₁, ht₁, hcharge, hfirst, hpay, G, hG, hInt, hd.trans hsize, K,
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hdn hd 2) (by norm_num)).trans hK⟩

/-- The three payment constants come from residence, convection, and the
    integrated linear term. Their minimum is a positive payment at a fixed
    normalized trial length. -/
noncomputable def affineBandHitPayment (ν ρ R M B b length K : ℝ) : ℝ :=
  min (ν * length / (9 * (12 * M * B) ^ 2 / (ρ ^ 2 * (b / 2) ^ 2)))
    (min (ν * (3 * b / 8) / Real.sqrt (360 * R * (12 * M * B) ^ 2)) (ν * (b / 8) ^ 2 / (length * K)))

theorem affineBandHitPayment_pos {ν ρ R M B b length K : ℝ}
    (hν : 0 < ν) (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 < M) (hB : 0 < B)
    (hb : 0 < b) (hlength : 0 < length) (hK : 0 < K) :
    0 < affineBandHitPayment ν ρ R M B b length K := by
  unfold affineBandHitPayment
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

set_option maxHeartbeats 1200000 in
/-- A hit of a moving annular test pays on a fixed forward trial. If the
    linear work crosses one eighth of the frontier, its first crossing pays
    directly. Otherwise the residence or convection estimate pays. -/
theorem SolvesOn.affineBand_initial_hit_payment {T ν scale origin r s ρ R V M M' B B' b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (a : Space) (hρ : 0 < ρ) (hR : 0 < R)
    (hV : 0 ≤ V) (hM : 0 < M) (hM' : 0 ≤ M') (hB : 0 < B) (hb : 0 < b)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space) (center center' : ℝ → Space)
    (v v' : ℝ → WaveVector → ComplexVelocity) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let J := Icc A Z
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let L (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing O
      (affineBandLinearProfile ν scale (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ)
    let Y (τ : ℝ) := periodicBandPairing O (v τ) (affineBandModeIntegral scale (center τ) (F τ)
      (fun x => u (x, physicalTime scale origin τ)))
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    let K := 1 + 2592 * (U ^ 2 * B ^ 2 + M ^ 2 * B' ^ 2) / ρ ^ 2
    (∀ τ ∈ J, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ ∧
      HasDerivAt center (center' τ) τ ∧ ∀ k, HasDerivAt (fun t => v t k) (v' τ k) τ) →
    (∀ τ ∈ J, ‖center' τ‖ ≤ V / scale ∧ (∀ i j, |F τ (basis j) i| ≤ M) ∧
      (∀ i j, |F' τ (basis j) i| ≤ M') ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2 ∧
      scale ^ 3 * (∑ k ∈ O, ‖v' τ k‖ ^ 2) ≤ B' ^ 2) →
    IntervalIntegrable L volume A Z → b ≤ (Y A).re →
    affineBandHitPayment ν ρ R M B b (Z - A) K * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A Z J c L Y U K hdet hchart hbounds hL hhit
  have hAZ : A < Z := mul_lt_mul_of_pos_left (sub_lt_sub_right hrs origin) (sq_pos_of_pos hscale)
  have hK : 0 < K := by dsimp only [K]; positivity
  have hO : (0 : WaveVector) ∉ O := by
    intro h
    have hbad := hlo 0 h
    simp [frequencyMagnitude] at hbad
    exact (mul_pos hρ hscale).not_ge hbad
  let μ := dissipationMeasure T ν a u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le a
  have hmono (t : ℝ) (ht : t ≤ s) : (μ (Ioc r t)).toReal ≤ (μ (Ioc r s)).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono (Ioc_subset_Ioc_right ht))
  let run (τ : ℝ) := |(∫ t in A..τ, L t).re|
  let P := affineBandHitPayment ν ρ R M B b (Z - A) K
  have hscale' : 0 ≤ scale⁻¹ := inv_nonneg.mpr hscale.le
  by_cases hallow : ∀ τ ∈ J, run τ ≤ b / 8
  · have hL₀ : (fun τ => (scale : ℂ) ^ 2 * periodicBandPairing O
        (affineBandTestDerivative (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ) -
        periodicBandPairing O (affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ))
          (fun k => (viscousRate ν k : ℂ) • c τ k)) = L :=
      funext fun _ => (scaled_periodicBandPairing_affineBandLinearProfile hscale ν _ _ _ _ O _ _ _).symm
    have h := hu.affineBand_residence_or_firstDrop_payment (origin := origin) hν hmean hscale hr hrs.le hs a
      hρ hR hM hB hb O hO hlo hhi F center v F' center' v'
    dsimp only at h
    rcases h hdet (fun τ hτ => (hchart τ hτ).1) (fun τ hτ => (hchart τ hτ).2.1)
      (fun τ hτ => (hchart τ hτ).2.2)
      (fun τ hτ => ⟨(hbounds τ hτ).2.1, (hbounds τ hτ).2.2.2.1⟩)
      (by rw [hL₀]; exact hL) (fun τ hτ => by rw [hL₀]; exact hallow τ hτ) hhit with hres | hdrop
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hscale').trans hres.2
    · obtain ⟨t, ht, _, _, t₁, ht₁, _, _, hp, _⟩ := hdrop
      have hP : P ≤ ν * (3 * b / 8) / Real.sqrt (360 * R * (12 * M * B) ^ 2) :=
        (min_le_right _ _).trans (min_le_left _ _)
      exact ((mul_le_mul_of_nonneg_right hP hscale').trans hp).trans (hmono t₁ (ht₁.2.trans ht.2))
  push Not at hallow
  obtain ⟨z, hz, hzrun⟩ := hallow
  have hcont : ContinuousOn run J := by
    have hprimitive := intervalIntegral.continuousOn_primitive_interval' hL (left_mem_uIcc : A ∈ uIcc A Z)
    rw [uIcc_of_le hAZ.le] at hprimitive
    exact (Complex.continuous_re.comp_continuousOn hprimitive).abs
  have hstart : run A < b / 8 := by
    dsimp only [run]
    rw [intervalIntegral.integral_same, Complex.zero_re, abs_zero]
    positivity
  obtain ⟨q, hq, hcharge, _⟩ := exists_first_crossing hz.1 (hcont.mono (Icc_subset_Icc_right hz.2)) hstart hzrun.le
  have hqZ : q ≤ Z := hq.2.trans hz.2
  let t := physicalTime scale origin q
  have hqt : normalizedTime scale origin t = q := by
    dsimp only [t, normalizedTime, physicalTime]
    field_simp [hscale.ne']
    ring
  have hrt : r < t := by
    by_contra! h
    exact hq.1.not_ge (hqt.symm.trans_le (normalizedTime_monotone scale origin h))
  have hts : t ≤ s := (physicalTime_monotone scale origin hqZ).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)
  have hLin : IntegrableOn L (Ioc A q) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hAZ.le).mp hL).mono_set (Ioc_subset_Ioc_right hqZ)
  have hnorm : b / 8 ≤ ‖∫ τ in Ioc A q, L τ‖ := by
    rw [← intervalIntegral.integral_of_le hq.1.le, ← hcharge]
    exact Complex.abs_re_le_norm _
  have hp := hu.root_payment_of_affineBand_linear_charge (origin := origin) (B := B) (B' := B')
    hν hscale hr hrt (hts.trans_lt hs) a hρ hR.le hV hM.le hM' (show 0 < b / 8 by positivity)
    O hlo hhi F F' center center' v v'
  dsimp only at hp
  rw [hqt] at hp
  have hpay := hp (by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := A) (b := q))] with τ hτ
    exact hbounds τ ⟨hτ.1.le, hτ.2.trans hqZ⟩) hLin hnorm
  have hP : P ≤ ν * (b / 8) ^ 2 / ((q - A) * K) := by
    refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.mpr hq.1) hK)
      (mul_le_mul_of_nonneg_right (sub_le_sub_right hqZ A) hK.le)
  exact ((mul_le_mul_of_nonneg_right hP hscale').trans hpay).trans (hmono t hts)

set_option maxHeartbeats 1300000 in
/-- A moving periodic core hit pays a positive reciprocal-scale amount
    on a forward trial using only the bounds on its test profiles. The
    linear-work case uses the physical dissipation on the trial itself. -/
theorem SolvesOn.periodic_core_initial_hit_payment
    {T ν scale origin r s ρ R V M M' B B' D₀ D₂ DQ DC b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (a : Space) (hρ : 0 < ρ) (hR : 0 < R)
    (hV : 0 ≤ V) (hM : 0 < M) (hM' : 0 ≤ M') (hB : 0 < B) (hb : 0 < b)
    (hD₀ : 0 ≤ D₀) (hD₂ : 0 ≤ D₂) (hDQ : 0 ≤ DQ) (hDC : 0 ≤ DC)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space) (center center' : ℝ → Space)
    (p₀ p'₀ p₂ p'₂ : ℝ → WaveVector → ℝ) (Q Q' C C' : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2)
    (φ φ' : ℝ → Fin 3 → PeriodicSignalL2) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let J := Icc A Z
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let v (τ : ℝ) := periodicCoreAdjointProfile O (p₀ τ) (p₂ τ) (Q τ) (C τ) (φ τ)
    let v' (τ : ℝ) := periodicCoreAdjointProfileDerivative O (p₀ τ) (p'₀ τ) (p₂ τ) (p'₂ τ)
      (Q τ) (Q' τ) (C τ) (C' τ) (φ τ) (φ' τ)
    let L (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing O
      (affineBandLinearProfile ν scale (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ)
    let Y (τ : ℝ) := ∑ i : Fin 3, ⟪φ τ i, periodicCoreOperator O (p₀ τ) (p₂ τ) (Q τ) (C τ)
      (periodicModeSynthesis O (fun k => affineBandModeIntegral scale (center τ) (F τ)
        (fun x => u (x, physicalTime scale origin τ)) k i))⟫_ℂ
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    let P' := 2 * ((D₀ + DC + DQ + D₂) ^ 2 * B ^ 2 + B' ^ 2)
    let K := 1 + 2592 * (U ^ 2 * B ^ 2 + M ^ 2 * P') / ρ ^ 2
    (∀ τ ∈ J, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ ∧ HasDerivAt center (center' τ) τ) →
    (∀ τ ∈ J, (∀ k ∈ O, HasDerivAt (fun t => p₀ t k) (p'₀ τ k) τ ∧
      HasDerivAt (fun t => p₂ t k) (p'₂ τ k) τ) ∧
      HasDerivAt (fun t => (Q t).adjoint.restrictScalars ℝ) ((Q' τ).adjoint.restrictScalars ℝ) τ ∧
      HasDerivAt (fun t => (C t).adjoint.restrictScalars ℝ) ((C' τ).adjoint.restrictScalars ℝ) τ ∧
      ∀ i, HasDerivAt (fun t => φ t i) (φ' τ i) τ) →
    (∀ τ ∈ J, ‖center' τ‖ ≤ V / scale ∧ (∀ i j, |F τ (basis j) i| ≤ M) ∧ (∀ i j, |F' τ (basis j) i| ≤ M')) →
    (∀ τ ∈ J, (∀ k ∈ O, |p₀ τ k| ≤ 1 ∧ |p₂ τ k| ≤ 1 ∧ |p'₀ τ k| ≤ D₀ ∧ |p'₂ τ k| ≤ D₂) ∧
      ‖Q τ‖ ≤ 1 ∧ ‖C τ‖ ≤ 1 ∧ ‖Q' τ‖ ≤ DQ ∧ ‖C' τ‖ ≤ DC) →
    (∀ τ ∈ J, scale ^ 3 * (∑ i : Fin 3, ‖φ τ i‖ ^ 2) ≤ B ^ 2 ∧
      scale ^ 3 * (∑ i : Fin 3, ‖φ' τ i‖ ^ 2) ≤ B' ^ 2) →
    IntervalIntegrable L volume A Z → b ≤ (Y A).re →
    affineBandHitPayment ν ρ R M B b (Z - A) K * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A Z J c v v' L Y U P' K hdet hchart hderiv hframe hstage henergy hL hhit
  have hP' : 0 ≤ P' := by dsimp only [P']; positivity
  have hdata (τ : ℝ) (hτ : τ ∈ J) : HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ ∧
      HasDerivAt center (center' τ) τ ∧ ∀ k, HasDerivAt (fun t => v t k) (v' τ k) τ := by
    obtain ⟨hp, hQ, hC, hφ⟩ := hderiv τ hτ
    exact ⟨(hchart τ hτ).1, (hchart τ hτ).2, fun k =>
      hasDerivAt_periodicCoreAdjointProfile O (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2) hQ hC hφ k⟩
  have hbounds (τ : ℝ) (hτ : τ ∈ J) : ‖center' τ‖ ≤ V / scale ∧ (∀ i j, |F τ (basis j) i| ≤ M) ∧
      (∀ i j, |F' τ (basis j) i| ≤ M') ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2 ∧
      scale ^ 3 * (∑ k ∈ O, ‖v' τ k‖ ^ 2) ≤ Real.sqrt P' ^ 2 := by
    obtain ⟨hcenter, hF, hF'⟩ := hframe τ hτ
    obtain ⟨hp, hQ, hC, hQ', hC'⟩ := hstage τ hτ
    obtain ⟨hφ, hφ'⟩ := henergy τ hτ
    refine ⟨hcenter, hF, hF', periodicCoreAdjointProfile_norm_bound hscale O _ _ _ _ _
      (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2.1) hQ hC hφ, ?_⟩
    rw [Real.sq_sqrt hP']
    exact periodicCoreAdjointProfileDerivative_norm_bound hscale hD₀ hD₂ hDQ hDC O _ _ _ _ _ _ _ _ _ _
      (fun k hk => (hp k hk).1) (fun k hk => (hp k hk).2.1) (fun k hk => (hp k hk).2.2.1)
      (fun k hk => (hp k hk).2.2.2) hQ hC hQ' hC' hφ hφ'
  have hY : Y A = periodicBandPairing O (v A) (affineBandModeIntegral scale (center A) (F A)
      (fun x => u (x, physicalTime scale origin A))) :=
    (periodicBandPairing_coreAdjointProfile O (p₀ A) (p₂ A) (Q A) (C A) (φ A) _).symm
  have hp := hu.affineBand_initial_hit_payment hν hmean hscale hr hrs hs a hρ hR hV hM hM' hB hb O hlo hhi
    F F' center center' v v' hdet hdata hbounds hL (by
      change b ≤ (periodicBandPairing O (v A) (affineBandModeIntegral scale (center A) (F A)
        (fun x => u (x, physicalTime scale origin A)))).re
      rwa [← hY])
  change affineBandHitPayment ν ρ R M B b (Z - A) (1 + 2592 * (U ^ 2 * B ^ 2 + M ^ 2 * Real.sqrt P' ^ 2) / ρ ^ 2) *
    scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal at hp
  simpa only [Real.sq_sqrt hP'] using hp

end NavierStokes
