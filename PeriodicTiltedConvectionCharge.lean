import PeriodicTiltedFirstCrossing
import HighRatioPayment
import AnnularRecurrentRegistry

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace NavierStokes

/-- The signed Fourier work at a shell, with exactly the actual Leray
    convection and the original physical velocity as the receiver. -/
theorem fourierEnergyWork_eq_signed_convection_sub_viscosity
    (ν : ℝ) (w : Space → Space) (S : Finset WaveVector) :
    let c := velocityFourierCoeff w
    (∑ k ∈ S, ∑ i : Fin 3, 2 * (conj (c k i) * fourierRhs ν c k i).re) =
      2 * (-(fourierOutputPairing S (fullProjectedConvection c c) c).re -
        ν * ∑ k ∈ S, frequencyMagnitude k ^ 2 * velocityModeEnergy w k) := by
  intro c
  have hVisc (k : WaveVector) : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
    rw [frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
    rfl
  have hTerm (k : WaveVector) (i : Fin 3) :
      2 * (conj (c k i) * fourierRhs ν c k i).re =
        2 * (-((fullProjectedConvection c c k i) * conj (c k i)).re -
          ν * (frequencyMagnitude k ^ 2 * ‖c k i‖ ^ 2)) := by
    let z := c k i
    let f := fullProjectedConvection c c k i
    let V := viscousRate ν k
    have hRhs : fourierRhs ν c k i = -f - (V : ℂ) * z := rfl
    have hD : (conj z * ((V : ℂ) * z)).re = V * ‖z‖ ^ 2 := by
      calc
        _ = ((V : ℂ) * (z * conj z)).re := by ring_nf
        _ = _ := by rw [Complex.mul_conj, Complex.sq_norm, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hRhs, mul_sub, mul_neg, Complex.sub_re, Complex.neg_re, hD, mul_comm (conj z) f]
    simp only [V, hVisc, mul_assoc]
    rfl
  simp only [hTerm, Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum,
    fourierOutputPairing, Complex.re_sum, velocityModeEnergy]
  rfl

/-- At the actual tilted first crossing, the signed projected nonlinear
    work is at least the viscous debit of the complete winning section. -/
theorem SolvesOn.signed_projectedConvection_ge_of_tiltedCrossing
    {T ν r t θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ioo 0 T) (hrt : r < t)
    (K j : ℤ) (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hBefore : ∀ q ∈ Ico r t, periodicTiltedH3BandEnergy u θ K j q < b) :
    let w (x : Space) := u (x, t)
    let c := velocityFourierCoeff w
    let O := periodicDyadicBandModes j
    ν * periodicDyadicScale j ^ 2 * (∑ k ∈ O, velocityModeEnergy w k) ≤
      -(fourierOutputPairing O (fullProjectedConvection c c) c).re := by
  intro w c O
  obtain ⟨_, hDeriv⟩ := hu.periodicH3BandEnergy_hasDerivAt_nonneg_of_tiltedCrossing hν ht hrt K j hHit hBefore
  change 0 ≤ periodicDyadicScale j ^ (6 : ℕ) *
    (∑ k ∈ O, ∑ i : Fin 3, 2 * (conj (c k i) * fourierRhs ν c k i).re) at hDeriv
  rw [fourierEnergyWork_eq_signed_convection_sub_viscosity ν w O] at hDeriv
  have hNet := nonneg_of_mul_nonneg_right hDeriv (pow_pos (periodicDyadicScale_pos j) 6)
  have hWork : ν * (∑ k ∈ O, frequencyMagnitude k ^ 2 * velocityModeEnergy w k) ≤
      -(fourierOutputPairing O (fullProjectedConvection c c) c).re := by linarith only [hNet]
  refine le_trans ?_ hWork
  rw [mul_assoc, Finset.mul_sum]
  apply mul_le_mul_of_nonneg_left _ hν.le
  exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (periodicDyadicScale_pos j).le (mem_periodicDyadicBandModes.mp hk).1.le 2)
    (velocityModeEnergy_nonneg w k)

private noncomputable def aboveFrequencyModes (R : ℝ) (c : WaveVector → ComplexVelocity) :
    WaveVector → ComplexVelocity := fun k => if R < frequencyMagnitude k then c k else 0

private theorem highInputConvection_eq_aboveFrequencyModes
    (c : WaveVector → ComplexVelocity) {a : ℝ} (ha : 0 ≤ a) {k : WaveVector}
    (hk : frequencyMagnitude k ≤ 4 * a) :
    highInputConvection (8 * a) c k = highInputConvection (8 * a) (aboveFrequencyModes (4 * a) c) k := by
  apply congrArg (fun f : WaveVector → ComplexVelocity => lerayMode k (frequencyUnit • ∑' l, f l))
  funext l
  by_cases h : 8 * a < frequencyMagnitude l ∨ 8 * a < frequencyMagnitude (k - l)
  · have h₁ := frequencyMagnitude_sub_le k l
    have h₂ := frequencyMagnitude_sub_le k (k - l)
    rw [sub_sub_cancel] at h₂
    have hleft : 4 * a < frequencyMagnitude l := by rcases h with h | h <;> linarith
    have hright : 4 * a < frequencyMagnitude (k - l) := by rcases h with h | h <;> linarith
    simp only [highInputSummand, if_pos h, convectionSummand, aboveFrequencyModes, if_pos hleft, if_pos hright]
  · simp only [highInputSummand, if_neg h]

private theorem exists_higher_band_of_wave {a : ℤ} {k : WaveVector}
    (hk : 4 * periodicDyadicScale a < frequencyMagnitude k) :
    ∃ n : ℕ, k ∈ periodicDyadicBandModes (a + n) := by
  have hk₀ : 0 < frequencyMagnitude k := (mul_pos (by norm_num : 0 < (4 : ℝ)) (periodicDyadicScale_pos a)).trans hk
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow hk₀ (by norm_num : (1 : ℝ) < 2)
  change periodicDyadicScale j ≤ frequencyMagnitude k ∧ frequencyMagnitude k < periodicDyadicScale (j + 1) at hj
  have hstep (i : ℤ) : periodicDyadicScale (i + 1) = 2 * periodicDyadicScale i := by
    simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have he := hstep (j - 1)
  rw [sub_add_cancel] at he
  have hlo : periodicDyadicScale (j - 1) < frequencyMagnitude k := by
    linarith only [periodicDyadicScale_pos (j - 1), he, hj.1]
  have hhi : frequencyMagnitude k < 4 * periodicDyadicScale (j - 1) := by
    rw [hstep j, he] at hj
    linarith only [hj.2]
  have ha : a ≤ j - 1 := le_of_not_gt fun h =>
    (hk.trans hhi).not_ge (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono h.le) (by norm_num))
  refine ⟨(j - 1 - a).toNat, ?_⟩
  rw [Int.toNat_of_nonneg (sub_nonneg.mpr ha), show a + (j - 1 - a) = j - 1 by omega]
  exact mem_periodicDyadicBandModes.mpr ⟨hlo, hhi⟩

private theorem sum_higher_band_gradient_le {w : Space → Space} {j : ℤ} {E : ℝ} (hE : 0 ≤ E)
    (hBand : ∀ n : ℕ, periodicDyadicScale (j + n) ^ (6 : ℕ) * (∑ k ∈ periodicDyadicBandModes (j + n),
      velocityModeEnergy w k) ≤ E) (hgrad : Summable (modeGradientPower (velocityFourierCoeff w))) :
    let a := periodicDyadicScale j
    let c := aboveFrequencyModes (4 * a) (velocityFourierCoeff w)
    (∑' k, modeGradientPower c k) ≤ 32 * E / a ^ (4 : ℕ) := by
  classical
  intro a c
  let g := modeGradientPower (velocityFourierCoeff w)
  have ha : 0 < a := periodicDyadicScale_pos j
  have hsq (k : WaveVector) : 0 ≤ g k := sq_nonneg _
  have hRestrict (k : WaveVector) : modeGradientPower c k = if 4 * a < frequencyMagnitude k then g k else 0 := by
    by_cases h : 4 * a < frequencyMagnitude k <;> simp [g, c, aboveFrequencyModes, modeGradientPower, h]
  have hsum : Summable (modeGradientPower c) := hgrad.of_nonneg_of_le (fun k => sq_nonneg _) (fun k => by
    rw [hRestrict]
    split
    · exact le_rfl
    · exact hsq k)
  have hTerm (n : ℕ) :
      (∑ k ∈ periodicDyadicBandModes (j + n), g k) ≤ (16 * E / a ^ (4 : ℕ)) * (1 / 16 : ℝ) ^ n := by
    let R := periodicDyadicScale (j + n)
    have hR : 0 < R := periodicDyadicScale_pos _
    have hScale : R = a * (2 : ℝ) ^ n := by
      simp only [R, a, periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
    have hPow : R ^ (4 : ℕ) = a ^ (4 : ℕ) * (16 : ℝ) ^ n := by
      rw [hScale, mul_pow, ← pow_mul, Nat.mul_comm n 4, pow_mul]
      norm_num
    calc
      _ ≤ ∑ k ∈ periodicDyadicBandModes (j + n), (4 * R) ^ (2 : ℕ) * velocityModeEnergy w k := by
        apply Finset.sum_le_sum
        intro k hk
        change (frequencyMagnitude k * ‖velocityFourierCoeff w k‖) ^ 2 ≤ _
        rw [mul_pow]
        exact mul_le_mul
          (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) (mem_periodicDyadicBandModes.mp hk).2.le 2)
          (norm_velocityFourierCoeff_sq_le_modeEnergy w k) (sq_nonneg _) (sq_nonneg _)
      _ = (16 * (R ^ (6 : ℕ) * ∑ k ∈ periodicDyadicBandModes (j + n), velocityModeEnergy w k)) / R ^ (4 : ℕ) := by
        rw [← Finset.mul_sum]
        field_simp [hR.ne']
        ring
      _ ≤ 16 * E / R ^ (4 : ℕ) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hBand n) (by norm_num)) (pow_nonneg hR.le _)
      _ = _ := by
        rw [hPow, ← div_div, div_eq_mul_inv (16 * E / a ^ (4 : ℕ))]
        simp only [one_div, inv_pow]
  apply hsum.tsum_le_of_sum_le
  intro Q
  let P := Q.filter fun k => 4 * a < frequencyMagnitude k
  have hCover (k : WaveVector) (hk : k ∈ P) := exists_higher_band_of_wave (a := j) (Finset.mem_filter.mp hk).2
  let mark (k : WaveVector) : ℕ := if hk : k ∈ P then (hCover k hk).choose else 0
  let J := P.image mark
  have hMark (k : WaveVector) (hk : k ∈ P) : k ∈ periodicDyadicBandModes (j + mark k) := by
    simpa only [mark, dif_pos hk] using (hCover k hk).choose_spec
  have hAssign : ∀ k ∈ P, mark k ∈ J := fun k hk => Finset.mem_image_of_mem mark hk
  have hSplit := Finset.sum_fiberwise_of_maps_to hAssign g
  have hGeom := summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 16) (by norm_num : (1 / 16 : ℝ) < 1)
  calc
    _ = ∑ k ∈ P, g k := by
      simp_rw [hRestrict]
      rw [Finset.sum_filter]
    _ = ∑ n ∈ J, ∑ k ∈ P.filter (fun k => mark k = n), g k := hSplit.symm
    _ ≤ ∑ n ∈ J, (16 * E / a ^ (4 : ℕ)) * (1 / 16 : ℝ) ^ n := by
      apply Finset.sum_le_sum
      intro n _
      refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => hsq k)).trans (hTerm n)
      intro k hk
      obtain ⟨hkP, he⟩ := Finset.mem_filter.mp hk
      exact he ▸ hMark k hkP
    _ ≤ (16 * E / a ^ (4 : ℕ)) * ∑' n, (1 / 16 : ℝ) ^ n := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (hGeom.sum_le_tsum J (fun n _ => by positivity)) (by positivity)
    _ = (16 * E / a ^ (4 : ℕ)) * (16 / 15) := by
      rw [tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1 / 16 : ℝ)) (by norm_num)]
      norm_num
    _ ≤ 32 * E / a ^ (4 : ℕ) := by
      have he : 0 ≤ E / a ^ (4 : ℕ) := by positivity
      rw [mul_div_assoc, mul_div_assoc]
      nlinarith only [he]

/-- The lattice-count constant in the far-input energy debit. -/
noncomputable def periodicTiltedFarInputConstant : ℝ :=
  288 * Real.sqrt ((8 / (2 * Real.pi) + 3) ^ (3 : ℕ))

private theorem norm_farInputPairing_le_of_tiltedCap {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    {j : ℤ} (hj : 0 ≤ j) :
    let a := periodicDyadicScale j
    let O := periodicDyadicBandModes j
    let e := ∑ k ∈ O, velocityModeEnergy w k
    let c := velocityFourierCoeff w
    (∀ n : ℕ, periodicDyadicScale (j + n) ^ (6 : ℕ) * (∑ k ∈ periodicDyadicBandModes (j + n),
      velocityModeEnergy w k) ≤ a ^ (6 : ℕ) * e) →
    ‖fourierOutputPairing O (highInputConvection (8 * a) c) c‖ ≤
      (periodicTiltedFarInputConstant * Real.sqrt (a ^ (6 : ℕ) * e)) * (a ^ (2 : ℕ) * e) := by
  intro a O e c hCap
  have ha : 0 < a := periodicDyadicScale_pos j
  have haOne : 1 ≤ a := by
    simpa only [a, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hj
  have he : 0 ≤ e := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  let high := aboveFrequencyModes (4 * a) c
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hGrad := (modeGradientPower_of_velocity hw.1 hw.2.1 0).1
  have hCoeff (k : WaveVector) : ‖high k‖ ≤ ‖c k‖ := by
    by_cases h : 4 * a < frequencyMagnitude k <;> simp [high, aboveFrequencyModes, h]
  have hHigh : Summable (fun k => ‖high k‖) := hc.of_nonneg_of_le (fun _ => norm_nonneg _) hCoeff
  have hGradHigh : Summable (modeGradientPower high) := hGrad.of_nonneg_of_le (fun _ => sq_nonneg _) fun k =>
    pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg k) (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hCoeff k) (frequencyMagnitude_nonneg k)) 2
  have hTail : (∑' k, modeGradientPower high k) ≤ 32 * (a ^ 2 * e) := by
    refine (sum_higher_band_gradient_le (mul_nonneg (pow_nonneg ha.le _) he) hCap hGrad).trans_eq ?_
    change 32 * (a ^ (6 : ℕ) * e) / a ^ (4 : ℕ) = 32 * (a ^ (2 : ℕ) * e)
    field_simp [ha.ne']
  have hOutput (k : WaveVector) (hk : k ∈ O) : ‖highInputConvection (8 * a) c k‖ ≤ 96 * a * e := by
    have hUpper : frequencyMagnitude k ≤ 4 * a := (mem_periodicDyadicBandModes.mp hk).2.le
    rw [highInputConvection_eq_aboveFrequencyModes c ha.le hUpper]
    change ‖highInputConvection (8 * a) high k‖ ≤ _
    calc
      _ ≤ (48 * frequencyMagnitude k / (8 * a) ^ 2) * ∑' l, modeGradientPower high l :=
        norm_highInputConvection_le hHigh hGradHigh (by positivity) (by linarith only [hUpper])
      _ ≤ (48 * (4 * a) / (8 * a) ^ 2) * (32 * (a ^ 2 * e)) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUpper (by norm_num)) (sq_nonneg _))
          hTail (tsum_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = _ := by field_simp [ha.ne']; ring
  let B := (8 / (2 * Real.pi) + 3) ^ (3 : ℕ)
  let C := Real.sqrt B
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hPow : a ^ (3 : ℕ) ≤ a ^ (4 : ℕ) := calc
    _ ≤ a ^ (3 : ℕ) * a := le_mul_of_one_le_right (pow_nonneg ha.le _) haOne
    _ = _ := (pow_succ a 3).symm
  have hCard : (O.card : ℝ) ≤ B * a ^ (4 : ℕ) :=
    (card_periodicDyadicBandModes_le haOne).trans (mul_le_mul_of_nonneg_left hPow hB)
  have hMass : (∑ k ∈ O, ‖c k‖) ≤ C * a ^ (2 : ℕ) * Real.sqrt e := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun k _ => norm_nonneg _) (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt he, show C ^ 2 = B from Real.sq_sqrt hB, ← pow_mul]
    exact (fourierMass_finset_sq_le_card_mul_modeEnergy w O).trans (mul_le_mul_of_nonneg_right hCard he)
  have hAmp : a * Real.sqrt e ≤ Real.sqrt (a ^ (6 : ℕ) * e) := by
    calc
      _ = Real.sqrt (a ^ 2 * e) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
      _ ≤ _ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by
          rw [show a ^ (6 : ℕ) = a ^ 2 * a ^ 4 by ring]
          exact le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ haOne)) he)
  calc
    _ ≤ ∑ k ∈ O, 3 * (‖highInputConvection (8 * a) c k‖ * ‖c k‖) := norm_fourierOutputPairing_le_sum _ _
    _ ≤ ∑ k ∈ O, (288 * a * e) * ‖c k‖ := Finset.sum_le_sum fun k hk => by
      rw [show (288 : ℝ) * a * e = 3 * (96 * a * e) by ring, mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hOutput k hk) (norm_nonneg _)) (by norm_num)
    _ ≤ (288 * a * e) * (C * a ^ (2 : ℕ) * Real.sqrt e) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hMass (by positivity)
    _ = (periodicTiltedFarInputConstant * (a * Real.sqrt e)) * (a ^ (2 : ℕ) * e) := by
      change _ = (288 * C * (a * Real.sqrt e)) * (a ^ (2 : ℕ) * e)
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAmp (by
      unfold periodicTiltedFarInputConstant
      positivity)) (by positivity)

/-- A small tilted barrier pays the far-input part of the actual winner's
    convection. The signed charge then lies on the original physical input
    modes at or below eight times the winning scale. -/
theorem SolvesOn.signed_finiteInputConvection_ge_of_tiltedCrossing
    {T ν r t θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht : t ∈ Ioo 0 T) (hrt : r < t) (hθ : 0 ≤ θ) {K j : ℤ} (hK : 0 ≤ K) (hj : K ≤ j)
    (hb : b ≤ (ν / (2 * (periodicTiltedFarInputConstant + 1))) ^ 2)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hBefore : ∀ q ∈ Ico r t, periodicTiltedH3BandEnergy u θ K j q < b) :
    let w (x : Space) := u (x, t)
    let c := velocityFourierCoeff w
    let O := periodicDyadicBandModes j
    let a := periodicDyadicScale j
    let e := ∑ k ∈ O, velocityModeEnergy w k
    let finite := annularCutoffVelocityModes (8 * a) u t
    (ν / 2) * (a ^ 2 * e) ≤ -(fourierOutputPairing O (fullProjectedConvection finite finite) c).re := by
  intro w c O a e finite
  have ha : 0 < a := periodicDyadicScale_pos j
  have he : 0 ≤ e := Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg w k
  have hwhole := hu.signed_projectedConvection_ge_of_tiltedCrossing hν ht hrt K j hHit hBefore
  have hBand (n : ℕ) : periodicH3BandEnergy u (j + n) t ≤ periodicH3BandEnergy u j t := by
    have hcast : j ≤ j + (n : ℤ) := le_add_of_nonneg_right (Int.natCast_nonneg n)
    have hweight : 1 ≤ (periodicDyadicScale (j + n) / a) ^ θ :=
      Real.one_le_rpow ((one_le_div ha).mpr (periodicDyadicScale_mono hcast)) hθ
    have hpos : 0 ≤ periodicH3BandEnergy u (j + n) t := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg _ k)
    exact (le_mul_of_one_le_left hpos hweight).trans
      (periodicH3BandEnergy_relative_tilt_of_hit hHit hCap (j + n) (hj.trans hcast))
  have hSmall : a ^ (6 : ℕ) * e ≤ b := by
    have hweight : 1 ≤ (a / periodicDyadicScale K) ^ θ :=
      Real.one_le_rpow ((one_le_div (periodicDyadicScale_pos K)).mpr (periodicDyadicScale_mono hj)) hθ
    exact (le_mul_of_one_le_left (mul_nonneg (pow_nonneg ha.le _) he) hweight).trans_eq hHit
  let C := periodicTiltedFarInputConstant
  have hC : 0 ≤ C := by dsimp only [C, periodicTiltedFarInputConstant]; positivity
  have hRatio : 0 < ν / (2 * (C + 1)) := by positivity
  have hAbsorb : C * Real.sqrt (a ^ (6 : ℕ) * e) ≤ ν / 2 := by
    calc
      _ ≤ C * Real.sqrt ((ν / (2 * (C + 1))) ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hSmall.trans hb)) hC
      _ ≤ (C + 1) * (ν / (2 * (C + 1))) := by
        rw [Real.sqrt_sq hRatio.le]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hRatio.le
      _ = _ := by field_simp
  have hreg : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hFar : ‖fourierOutputPairing O (highInputConvection (8 * a) c) c‖ ≤ (ν / 2) * (a ^ 2 * e) :=
    (norm_farInputPairing_le_of_tiltedCap (hu.smoothPeriodicSolenoidal_slice hreg) (hK.trans hj) hBand).trans
      (mul_le_mul_of_nonneg_right hAbsorb (mul_nonneg (sq_nonneg _) he))
  have hc : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice hreg) 0
  have hEq : fullProjectedConvection c c = fullProjectedConvection finite finite + highInputConvection (8 * a) c := by
    rw [show finite = lowInputModes (8 * a) c from (hu.lowInputModes_eq_annularCutoffVelocityModes hν hmean hreg _).symm]
    exact funext (fullProjectedConvection_eq_low_add_high hc (8 * a))
  change ν * a ^ 2 * e ≤ -(fourierOutputPairing O (fullProjectedConvection c c) c).re at hwhole
  rw [hEq, fourierOutputPairing_add, Complex.add_re] at hwhole
  have hFarLower := (neg_le_abs (fourierOutputPairing O (highInputConvection (8 * a) c) c).re).trans
    ((Complex.abs_re_le_norm _).trans hFar)
  linarith only [hwhole, hFarLower]

/-- The retained finite convection charge is the pairing of a concrete
    physical source test, with the original velocity in all three legs. -/
theorem SolvesOn.tiltedCrossing_finiteSource_charge
    {T ν r t θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht : t ∈ Ioo 0 T) (hrt : r < t) (hθ : 0 ≤ θ) {K j : ℤ} (hK : 0 ≤ K) (hj : K ≤ j)
    (hb : b ≤ (ν / (2 * (periodicTiltedFarInputConstant + 1))) ^ 2)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hBefore : ∀ q ∈ Ico r t, periodicTiltedH3BandEnergy u θ K j q < b) :
    let w (x : Space) := u (x, t)
    let c := velocityFourierCoeff w
    let O := periodicDyadicBandModes j
    let a := periodicDyadicScale j
    let e := ∑ k ∈ O, velocityModeEnergy w k
    let G := -periodicConvectionSourceTest a (annularCutoffModes (8 * a)) O c
    ‖G‖ ^ 2 ≤ 1440 * a ^ (3 : ℕ) * e ∧
      (ν / 2) * (a ^ 2 * e) ≤ (⟪G, normalizedFourierSourceAt hu (periodicDyadicScale_pos j) t 0⟫_ℂ).re := by
  intro w c O a e G
  let D := annularCutoffModes (8 * a)
  have ha : 0 < a := periodicDyadicScale_pos j
  have hD : 0 ∉ D := zero_notMem_annularCutoffModes _
  have hO : 0 ∉ O := periodicDyadicBandModes_zero_notMem _
  have ht' : t ∈ Ico 0 T := ⟨ht.1.le, ht.2⟩
  have hw := hu.smoothPeriodicSolenoidal_slice ht'
  refine ⟨?_, ?_⟩
  · change ‖-periodicConvectionSourceTest a D O c‖ ^ 2 ≤ _
    rw [norm_neg]
    refine (norm_sq_periodicConvectionSourceTest_le ha D O hD hO c).trans ?_
    have hsum : (∑ k ∈ O, frequencyMagnitude k * ‖c k‖ ^ 2) ≤ 4 * a * e := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k hk => mul_le_mul (mem_periodicDyadicBandModes.mp hk).2.le
        (norm_velocityFourierCoeff_sq_le_modeEnergy w k) (sq_nonneg _) (by positivity)
    exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 360 * a ^ 2)).trans_eq (by ring)
  · have hCharge := hu.signed_finiteInputConvection_ge_of_tiltedCrossing hν hmean ht hrt hθ hK hj hb hHit hCap hBefore
    have htime : physicalTime a t 0 ∈ Ico 0 T := by simpa [physicalTime] using ht'
    have hPair := inner_periodicConvectionSourceTest_normalizedFourierSource
      hw.1 hw.2.1 ha D O hD c (fun k _ => velocityFourierCoeff_solenoidal hw k)
    let finite := annularCutoffVelocityModes (8 * a) u t
    have hPair' : ⟪periodicConvectionSourceTest a D O c,
        normalizedFourierSourceAt hu ha t 0⟫_ℂ = fourierOutputPairing O (fullProjectedConvection finite finite) c := by
      rw [normalizedFourierSourceAt, dif_pos htime]
      have hSource : normalizedFourierSource (hu.smoothPeriodicSolenoidal_slice htime).1
          (hu.smoothPeriodicSolenoidal_slice htime).2.1 ha = normalizedFourierSource hw.1 hw.2.1 ha := by
        have htimeEq : physicalTime a t 0 = t := by simp [physicalTime]
        simp only [htimeEq]
      rw [hSource, hPair]
      simp only [inner_periodicModeSynthesis_eq_modePairing, fourierOutputPairing]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      change conj (c k i) * fullProjectedConvection finite finite k i = _
      exact mul_comm _ _
    change _ ≤ (⟪-periodicConvectionSourceTest a D O c, normalizedFourierSourceAt hu ha t 0⟫_ℂ).re
    rw [inner_neg_left, hPair', Complex.neg_re]
    exact hCharge

#print axioms fourierEnergyWork_eq_signed_convection_sub_viscosity
#print axioms SolvesOn.signed_projectedConvection_ge_of_tiltedCrossing
#print axioms SolvesOn.signed_finiteInputConvection_ge_of_tiltedCrossing
#print axioms SolvesOn.tiltedCrossing_finiteSource_charge

end NavierStokes
