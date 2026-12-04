import PeriodicCoreResidual
import FourierLattice

/-!
# Dissipation bounds for quadratic periodic core residuals

The lattice convolution estimate places one gradient on each input. Its
sum over output frequencies is controlled by the two full gradient energies,
including when one input lies outside the core section.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

private theorem frequencyMagnitude_pos_of_ne_zero {k : WaveVector} (hk : k ≠ 0) : 0 < frequencyMagnitude k :=
  mul_pos (by positivity) (Real.sqrt_pos.mpr (waveLengthSq_pos hk))

private theorem summable_modeGradientProduct {a b : WaveVector → ComplexVelocity}
    (ha : Summable (modeGradientPower a)) (hb : Summable (modeGradientPower b)) (k : WaveVector) :
    Summable (fun l => modeGradientPower a l * modeGradientPower b (k - l)) :=
  (ha.mul_right (∑' n, modeGradientPower b n)).of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun l => mul_le_mul_of_nonneg_left (hb.le_tsum (k - l) (fun _ _ => sq_nonneg _)) (sq_nonneg _))

private theorem norm_sq_fullProjectedConvection_le_gradientProduct {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hga : Summable (modeGradientPower a)) (hgb : Summable (modeGradientPower b)) {k : WaveVector} (hk : k ≠ 0) :
    ‖fullProjectedConvection a b k‖ ^ 2 ≤ (5760 * frequencyMagnitude k) *
      ∑' l, modeGradientPower a l * modeGradientPower b (k - l) := by
  let x (l : WaveVector) := (frequencyMagnitude l)⁻¹ * (frequencyMagnitude (k - l))⁻¹
  let y (l : WaveVector) := (frequencyMagnitude l * ‖a l‖) * (frequencyMagnitude (k - l) * ‖b (k - l)‖)
  let M := ∑' l, modeGradientPower a l * modeGradientPower b (k - l)
  have hM : 0 ≤ M := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hfreq := frequencyMagnitude_pos_of_ne_zero hk
  have hconv : Summable (fun l => ‖a l‖ * ‖b (k - l)‖) :=
    (ha.mul_right (fourierMass b)).of_nonneg_of_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun l => mul_le_mul_of_nonneg_left (norm_le_fourierMass hb (k - l)) (norm_nonneg _))
  have hxy (l : WaveVector) : ‖a l‖ * ‖b (k - l)‖ = x l * y l := by
    by_cases hl : l = 0
    · simp [x, y, hl, ha0]
    by_cases hn : k - l = 0
    · simp [x, y, hn, hb0]
    dsimp only [x, y]
    field_simp [(frequencyMagnitude_pos_of_ne_zero hl).ne', (frequencyMagnitude_pos_of_ne_zero hn).ne']
  have hx (S : Finset WaveVector) : (∑ l ∈ S, x l ^ 2) ≤ 40 / frequencyMagnitude k := by
    simpa only [x, mul_pow, inv_pow] using sum_inv_frequency_sq_convolution_le S hk
  have hy (S : Finset WaveVector) : (∑ l ∈ S, y l ^ 2) ≤ M := by
    simpa only [y, M, mul_pow, modeGradientPower] using
      (summable_modeGradientProduct hga hgb k).sum_le_tsum S (fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hCS : (∑' l, ‖a l‖ * ‖b (k - l)‖) ≤ Real.sqrt (40 / frequencyMagnitude k) * Real.sqrt M := by
    apply hconv.tsum_le_of_sum_le
    intro S
    simp only [hxy]
    exact (Real.sum_mul_le_sqrt_mul_sqrt S x y).trans
      (mul_le_mul (Real.sqrt_le_sqrt (hx S)) (Real.sqrt_le_sqrt (hy S)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hbnd := (norm_fullProjectedConvection_le_absolute_sum ha hb k).trans
    (mul_le_mul_of_nonneg_left hCS (by positivity))
  calc
    _ ≤ ((12 * frequencyMagnitude k) * (Real.sqrt (40 / frequencyMagnitude k) * Real.sqrt M)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hbnd 2
    _ = _ := by
      rw [mul_pow, mul_pow (Real.sqrt _), Real.sq_sqrt (by positivity), Real.sq_sqrt hM]
      field_simp [hfreq.ne']
      ring

private theorem sum_modeGradientProduct_le {a b : WaveVector → ComplexVelocity}
    (ha : Summable (modeGradientPower a)) (hb : Summable (modeGradientPower b)) (O : Finset WaveVector) :
    (∑ k ∈ O, ∑' l, modeGradientPower a l * modeGradientPower b (k - l)) ≤
      (∑' l, modeGradientPower a l) * ∑' n, modeGradientPower b n := by
  let f (k l : WaveVector) := modeGradientPower a l * modeGradientPower b (k - l)
  let B := ∑' n, modeGradientPower b n
  have hrow (l : WaveVector) : (∑ k ∈ O, f k l) ≤ modeGradientPower a l * B := by
    have hshift : Summable (fun k => modeGradientPower b (k - l)) := (Equiv.subRight l).summable_iff.mpr hb
    have hshiftSum : (∑' k, modeGradientPower b (k - l)) = B := (Equiv.subRight l).tsum_eq (modeGradientPower b)
    have hsum := (hshift.sum_le_tsum O (fun _ _ => sq_nonneg _)).trans_eq hshiftSum
    simp only [f, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
  have hdom := ha.mul_right B
  have hsum : Summable (fun l => ∑ k ∈ O, f k l) := hdom.of_nonneg_of_le
    (fun _ => Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) hrow
  change (∑ k ∈ O, ∑' l, f k l) ≤ _
  rw [← Summable.tsum_finsetSum (s := O) (f := f) (fun k _ => summable_modeGradientProduct ha hb k)]
  exact (hsum.tsum_le_tsum hrow hdom).trans_eq (ha.tsum_mul_right B)

/-- The squared physical `H⁻¹ᐟ²` cost on a Fourier section with a spectral mask. -/
noncomputable def periodicSectionForcingCost (O : Finset WaveVector) (weight : WaveVector → ℝ)
    (force : WaveVector → ComplexVelocity) : ℝ :=
  ∑ k ∈ O, (weight k / Real.sqrt (1 + frequencyMagnitude k ^ 2)) * ∑ i : Fin 3, ‖force k i‖ ^ 2

/-- The negative half-derivative weight cancels the output frequency in the
    convolution bound. The remaining product involves only input gradient
    energies. -/
theorem periodicSectionForcingCost_convection_le (O : Finset WaveVector) (hO : 0 ∉ O)
    {weight : WaveVector → ℝ} (hweight : ∀ k ∈ O, 0 ≤ weight k ∧ weight k ≤ 1)
    {a b : WaveVector → ComplexVelocity} (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖))
    (ha0 : a 0 = 0) (hb0 : b 0 = 0) (hga : Summable (modeGradientPower a)) (hgb : Summable (modeGradientPower b)) :
    periodicSectionForcingCost O weight (fullProjectedConvection a b) ≤
      17280 * ((∑' l, modeGradientPower a l) * ∑' l, modeGradientPower b l) := by
  let P (k : WaveVector) := ∑' l, modeGradientPower a l * modeGradientPower b (k - l)
  have hP (k : WaveVector) : 0 ≤ P k := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _ ≤ ∑ k ∈ O, 17280 * P k := by
      apply Finset.sum_le_sum
      intro k hk
      let m := frequencyMagnitude k
      let w := weight k / Real.sqrt (1 + m ^ 2)
      have hm : 0 ≤ m := frequencyMagnitude_nonneg k
      have hs : 0 < Real.sqrt (1 + m ^ 2) := Real.sqrt_pos.2 (by positivity)
      have hw : 0 ≤ w := div_nonneg (hweight k hk).1 hs.le
      have hms : m ≤ Real.sqrt (1 + m ^ 2) := (Real.le_sqrt hm (by positivity)).2 (by linarith)
      have hwm : w * m ≤ 1 := by
        dsimp only [w]
        rw [div_mul_eq_mul_div]
        exact (div_le_iff₀ hs).2 (by simpa only [one_mul] using
          (mul_le_of_le_one_left hm (hweight k hk).2).trans hms)
      change w * (∑ i : Fin 3, ‖fullProjectedConvection a b k i‖ ^ 2) ≤ _
      calc
        _ ≤ w * ∑ _ : Fin 3, (5760 * m) * P k := by
          apply mul_le_mul_of_nonneg_left _ hw
          apply Finset.sum_le_sum
          intro i _
          have hi := (pi_norm_le_iff_of_nonneg (norm_nonneg (fullProjectedConvection a b k))).mp le_rfl i
          exact (pow_le_pow_left₀ (norm_nonneg _) hi 2).trans
            (norm_sq_fullProjectedConvection_le_gradientProduct ha hb ha0 hb0 hga hgb (fun h => hO (h ▸ hk)))
        _ = (w * m) * (17280 * P k) := by simp only [Fin.sum_univ_three]; ring
        _ ≤ _ := mul_le_of_le_one_left (mul_nonneg (by norm_num) (hP k)) hwm
    _ = 17280 * ∑ k ∈ O, P k := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_modeGradientProduct_le hga hgb O) (by norm_num)

/-- The normalized convection norm on an output band is bounded by the two
    input gradient energies. The input modes can range over the full lattice. -/
theorem norm_sq_periodicCoreSectionConvection_le_gradients {scale R : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) {a b : WaveVector → ComplexVelocity}
    (ha : Summable (fun l => ‖a l‖)) (hb : Summable (fun l => ‖b l‖)) (ha0 : a 0 = 0) (hb0 : b 0 = 0)
    (hga : Summable (modeGradientPower a)) (hgb : Summable (modeGradientPower b)) :
    ‖periodicCoreEnergyTransport O scale ((scale⁻¹ ^ 2 : ℝ) • sectionProjectedConvection O a b)‖ ^ 2 ≤
      (17280 * R) * ((scale⁻¹ * ∑' l, modeGradientPower a l) * (scale⁻¹ * ∑' l, modeGradientPower b l)) := by
  classical
  let B := sectionProjectedConvection O a b
  let E := periodicCoreEnergyTransport O scale
  let M (k : WaveVector) := ∑' l, modeGradientPower a l * modeGradientPower b (k - l)
  have hM (k : WaveVector) : 0 ≤ M k := tsum_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have hpoint (k : {k // k ∈ O}) (i : Fin 3) : ‖B k i‖ ^ 2 ≤ (5760 * (R * scale)) * M k := by
    have h := (pi_norm_le_iff_of_nonneg (norm_nonneg (B k))).mp le_rfl i
    exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
      ((norm_sq_fullProjectedConvection_le_gradientProduct ha hb ha0 hb0 hga hgb (fun h => hO (h ▸ k.2))).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hhi k k.2) (by norm_num)) (hM k)))
  have hsum : (∑ k : {k // k ∈ O}, ∑ i : Fin 3, ‖B k i‖ ^ 2) ≤
      (17280 * (R * scale)) * ((∑' l, modeGradientPower a l) * ∑' l, modeGradientPower b l) := by
    calc
      _ ≤ ∑ k : {k // k ∈ O}, ∑ _ : Fin 3, (5760 * (R * scale)) * M k :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun i _ => hpoint k i
      _ = (17280 * (R * scale)) * (∑ k ∈ O, M k) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
        rw [← Finset.mul_sum, show (Finset.univ : Finset {k // k ∈ O}) = O.attach by ext k; simp]
        rw [Finset.sum_attach O M]
        congr 1
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_modeGradientProduct_le hga hgb O) (by positivity)
  change ‖E ((scale⁻¹ ^ 2 : ℝ) • B)‖ ^ 2 ≤ _
  have hsmul : E ((scale⁻¹ ^ 2 : ℝ) • B) = (scale⁻¹ ^ 2 : ℝ) • E B :=
    E.map_smul (scale⁻¹ ^ 2 : ℝ) B
  have hcomplex : (scale⁻¹ ^ 2 : ℝ) • E B = ((scale⁻¹ ^ 2 : ℝ) : ℂ) • E B := by
    simpa only [Complex.real_smul, mul_one, one_smul] using (smul_assoc (scale⁻¹ ^ 2 : ℝ) (1 : ℂ) (E B)).symm
  rw [hsmul, hcomplex, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg scale⁻¹), mul_pow,
    norm_sq_periodicCoreEnergyTransport hscale.le]
  calc
    _ ≤ (scale⁻¹ ^ 2) ^ 2 * (scale * ((17280 * (R * scale)) * ((∑' l, modeGradientPower a l) *
        ∑' l, modeGradientPower b l))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum hscale.le) (sq_nonneg _)
    _ = _ := by field_simp [hscale.ne']

private structure ModeGradientBound (scale : ℝ) (a : WaveVector → ComplexVelocity) (D : ℝ) : Prop where
  summable_norm : Summable (fun k => ‖a k‖)
  zero_mode : a 0 = 0
  summable_power : Summable (modeGradientPower a)
  power_le : scale⁻¹ * (∑' k, modeGradientPower a k) ≤ D

private theorem modeValue_gradientBound {scale R D : ℝ} (hscale : 0 < scale)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (x : ModeState O) (hx : R ^ 2 * ‖periodicCoreEnergyTransport O scale x‖ ^ 2 ≤ D) :
    ModeGradientBound scale (modeValue O x) D := by
  classical
  let v := modeValue O x
  have hzero (k : WaveVector) (hk : k ∉ O) : modeGradientPower v k = 0 := by
    simp [modeGradientPower, v, modeValue_of_notMem x hk]
  refine ⟨summable_of_ne_finset_zero (s := O) (fun k hk => by rw [modeValue_of_notMem x hk, norm_zero]),
    modeValue_of_notMem x hO, summable_of_ne_finset_zero (s := O) hzero, ?_⟩
  have hnorm (k : {k // k ∈ O}) : ‖v k‖ ^ 2 ≤ ∑ i : Fin 3, ‖x k i‖ ^ 2 := by
    rw [show v k = x k from modeValue_of_mem x k.2]
    have hnonneg : 0 ≤ ∑ i : Fin 3, ‖x k i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hle : ‖x k‖ ≤ Real.sqrt (∑ i : Fin 3, ‖x k i‖ ^ 2) :=
      (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
        (Real.le_sqrt (norm_nonneg _) hnonneg).mpr (Finset.single_le_sum (fun j _ => sq_nonneg ‖x k j‖) (Finset.mem_univ i))
    simpa only [Real.sq_sqrt hnonneg] using pow_le_pow_left₀ (norm_nonneg _) hle 2
  have hsum : (∑ k ∈ O, ‖v k‖ ^ 2) ≤ ∑ k : {k // k ∈ O}, ∑ i : Fin 3, ‖x k i‖ ^ 2 := by
    have hattach : (∑ k : {k // k ∈ O}, ‖v k‖ ^ 2) = ∑ k ∈ O, ‖v k‖ ^ 2 := by
      rw [show (Finset.univ : Finset {k // k ∈ O}) = O.attach by ext; simp]
      exact Finset.sum_attach O (fun k => ‖v k‖ ^ 2)
    rw [← hattach]
    exact Finset.sum_le_sum fun k _ => hnorm k
  refine le_trans ?_ hx
  rw [tsum_eq_sum hzero, norm_sq_periodicCoreEnergyTransport hscale.le]
  have hterm (k : WaveVector) (hk : k ∈ O) : modeGradientPower v k ≤ (R * scale) ^ 2 * ‖v k‖ ^ 2 := by
    rw [modeGradientPower, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hhi k hk) 2) (sq_nonneg _)
  calc
    _ ≤ scale⁻¹ * ((R * scale) ^ 2 * ∑ k ∈ O, ‖v k‖ ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hscale.le)
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm
    _ ≤ scale⁻¹ * ((R * scale) ^ 2 * ∑ k : {k // k ∈ O}, ∑ i : Fin 3, ‖x k i‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)) (inv_nonneg.mpr hscale.le)
    _ = _ := by field_simp [hscale.ne']

/-- All six quadratic defects are bounded by the physical gradient
    energy. The two exterior interactions use the full Fourier inputs. -/
theorem norm_periodicCoreQuadraticResidual_le_gradient {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (hmean : velocityFourierCoeff w 0 = 0) {ν scale ρ R : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 ≤ R)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (a : Space)
    (P P' : ModeState O →L[ℝ] ModeState O) (hP : ‖periodicCoreEnergyMap O P‖ ≤ 1) (j : Fin 8) (hj : 2 ≤ j.val) :
    ‖periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' (velocityFourierCoeff w) j)‖ ≤
      (2 * (Real.sqrt (17280 * R) * (1 + 4 * (R / ρ) ^ 2))) * (scale⁻¹ * cellIntegral a (gradientSquared w)) := by
  let c := velocityFourierCoeff w
  let x : ModeState O := fun k => c k
  let u := modeValue O x
  let v := modeValue O (P x)
  let d := u - v
  let e := c - u
  let σ := scale⁻¹ ^ 2
  let E := periodicCoreEnergyTransport O scale
  let V := periodicCoreEnergyMap O P
  let D := scale⁻¹ * cellIntegral a (gradientSquared w)
  let L := 1 + 4 * (R / ρ) ^ 2
  let K := Real.sqrt (17280 * R) * L
  have hD : 0 ≤ D := mul_nonneg (inv_nonneg.mpr hscale.le) (integral_nonneg (gradientSquared_nonneg w))
  have hLD : D ≤ L * D := le_mul_of_one_le_left hD (le_add_of_nonneg_right (by positivity))
  have hK : 0 ≤ K := by dsimp only [K, L]; positivity
  have hV (z : PeriodicCoreEnergySpace O) : ‖V z‖ ≤ ‖z‖ :=
    (V.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hP)
  have hband : ρ ^ 2 * ‖E x‖ ^ 2 ≤ D := periodicCoreBandEnergy_le_gradient hw.1 hw.2.1 hscale hρ a O hlo
  have hPx : ‖E (P x)‖ ≤ ‖E x‖ := (congrArg norm (periodicCoreEnergyMap_transport O scale P x).symm).le.trans (hV (E x))
  have hcap {y : ModeState O} (hy : ‖E y‖ ≤ 2 * ‖E x‖) : R ^ 2 * ‖E y‖ ^ 2 ≤ L * D := by
    have hx : ‖E x‖ ^ 2 ≤ D / ρ ^ 2 := (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (by simpa only [mul_comm] using hband)
    have hy₂ := pow_le_pow_left₀ (norm_nonneg _) hy 2
    rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hy₂
    calc
      _ ≤ R ^ 2 * (4 * (D / ρ ^ 2)) := mul_le_mul_of_nonneg_left
        (hy₂.trans (mul_le_mul_of_nonneg_left hx (by norm_num))) (sq_nonneg _)
      _ = (4 * (R / ρ) ^ 2) * D := by rw [div_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hD
  have hx₂ : ‖E x‖ ≤ 2 * ‖E x‖ := le_mul_of_one_le_left (norm_nonneg _) (by norm_num)
  have hu : ModeGradientBound scale u (L * D) := modeValue_gradientBound hscale O hO hhi x (hcap hx₂)
  have hv : ModeGradientBound scale v (L * D) := modeValue_gradientBound hscale O hO hhi (P x) (hcap (hPx.trans hx₂))
  have hd : ModeGradientBound scale d (L * D) := by
    have heq : d = modeValue O (x - P x) := by
      funext k
      by_cases hk : k ∈ O <;> simp [d, u, v, modeValue, hk]
    rw [heq]
    apply modeValue_gradientBound hscale O hO hhi
    apply hcap
    rw [map_sub]
    exact (norm_sub_le _ _).trans ((add_le_add le_rfl hPx).trans_eq (by ring))
  have hcn : Summable (fun k => ‖c k‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  obtain ⟨hcg, hcg_le⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 a
  have hc : ModeGradientBound scale c (L * D) :=
    ⟨hcn, hmean, hcg, (mul_le_mul_of_nonneg_left hcg_le (inv_nonneg.mpr hscale.le)).trans hLD⟩
  have he : ModeGradientBound scale e (L * D) := by
    have hen (k : WaveVector) : ‖e k‖ ≤ ‖c k‖ := by
      by_cases hk : k ∈ O <;> simp [e, u, x, modeValue, hk]
    have heg (k : WaveVector) : modeGradientPower e k ≤ modeGradientPower c k := by
      unfold modeGradientPower
      exact pow_le_pow_left₀ (mul_nonneg (frequencyMagnitude_nonneg _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_left (hen k) (frequencyMagnitude_nonneg k)) 2
    have heSum := hcg.of_nonneg_of_le (fun _ => sq_nonneg _) heg
    have he0 : e 0 = 0 := by simpa only [e, u, Pi.sub_apply, modeValue_of_notMem x hO, sub_zero] using hmean
    exact ⟨hcn.of_nonneg_of_le (fun _ => norm_nonneg _) hen, he0,
      heSum, (mul_le_mul_of_nonneg_left (heSum.tsum_le_tsum heg hcg) (inv_nonneg.mpr hscale.le)).trans hc.power_le⟩
  let B := sectionProjectedConvection O
  have hB {m n : WaveVector → ComplexVelocity} (hm : ModeGradientBound scale m (L * D))
      (hn : ModeGradientBound scale n (L * D)) : ‖E (σ • B m n)‖ ≤ K * D := by
    have hLD₀ : 0 ≤ L * D := hD.trans hLD
    have Hm : 0 ≤ scale⁻¹ * ∑' k, modeGradientPower m k :=
      mul_nonneg (inv_nonneg.mpr hscale.le) (tsum_nonneg fun _ => sq_nonneg _)
    have Hn : 0 ≤ scale⁻¹ * ∑' k, modeGradientPower n k :=
      mul_nonneg (inv_nonneg.mpr hscale.le) (tsum_nonneg fun _ => sq_nonneg _)
    apply le_of_sq_le_sq _ (mul_nonneg hK hD)
    calc
      _ ≤ _ := norm_sq_periodicCoreSectionConvection_le_gradients hscale hR O hO hhi hm.summable_norm hn.summable_norm
        hm.zero_mode hn.zero_mode hm.summable_power hn.summable_power
      _ ≤ (17280 * R) * ((L * D) * (L * D)) := mul_le_mul_of_nonneg_left
        (mul_le_mul hm.power_le hn.power_le Hn hLD₀) (by positivity)
      _ = _ := by
        dsimp only [K]
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        ring
  have hproj (f : ModeState O) : ‖E (σ • P f)‖ ≤ ‖E (σ • f)‖ := by
    have heq : E (σ • P f) = V (E (σ • f)) :=
      (congrArg E (P.map_smul σ f).symm).trans (periodicCoreEnergyMap_transport O scale P (σ • f)).symm
    rw [heq]
    exact hV _
  have hfiltered {m n : WaveVector → ComplexVelocity} (hm : ModeGradientBound scale m (L * D))
      (hn : ModeGradientBound scale n (L * D)) : ‖E (-(σ • P (B m n)))‖ ≤ (2 * K) * D := by
    rw [map_neg, norm_neg]
    exact ((hproj _).trans (hB hm hn)).trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hK (by norm_num)) hD)
  change ‖E (periodicCoreResidualModes ν scale P P' c j)‖ ≤ (2 * K) * D
  fin_cases j
  · norm_num at hj
  · norm_num at hj
  · change ‖E (σ • (B v v - P (B v v)))‖ ≤ _
    have heq : E (σ • (B v v - P (B v v))) = E (σ • B v v) - E (σ • P (B v v)) :=
      (congrArg E (smul_sub σ (B v v) (P (B v v)))).trans (E.map_sub _ _)
    rw [heq]
    exact (norm_sub_le _ _).trans ((add_le_add (hB hv hv) ((hproj _).trans (hB hv hv))).trans_eq (by ring))
  · exact hfiltered hd hv
  · exact hfiltered hv hd
  · exact hfiltered hd hd
  · exact hfiltered he hc
  · exact hfiltered hu he

/-- The quadratic residual detected by the backward crossing pays on the
    interval from that crossing to the terminal hit. -/
theorem SolvesOn.root_payment_of_periodicCoreQuadraticResidual_at_crossing {T ν scale origin r s q ρ R d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (base : Space)
    (j : Fin 8) (hj : 2 ≤ j.val) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let res (t : ℝ) := periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let K := 2 * (Real.sqrt (17280 * R) * (1 + 4 * (R / ρ) ^ 2))
    q ∈ Ioo a b → ContinuousOn P J → ContinuousOn P' J → ContinuousOn z J →
    (∀ t ∈ J, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1) → (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-(ν * ρ ^ 2) * (b - t))) →
    d ≤ |∫ t in q..b, ⟪res t, z t⟫_ℝ| →
    (ν * d / K) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal := by
  intro a b J c res K hq hP hP' hz hbound hdec hcharge
  let r' := physicalTime scale origin q
  let I := Ioc q b
  let W (t : ℝ) := ⟪res t, z t⟫_ℝ
  let D := normalizedGradientIntegral scale origin base (fun _ => 0) (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hK : 0 < K := by dsimp only [K]; positivity
  have hr' : 0 ≤ r' := hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
    (physicalTime_monotone scale origin hq.1.le))
  have hrs' : r' ≤ s := (physicalTime_monotone scale origin hq.2.le).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)
  have htime : normalizedTime scale origin r' = q := by
    dsimp only [r', normalizedTime, physicalTime]
    field_simp [hscale.ne']
    ring
  have hsub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hres : ContinuousOn res J := (hu.continuousOn_periodicCoreSources (origin := origin) hscale hr hs O P P' hP hP').2 j
  have hW : IntegrableOn W I := (((hres.inner hz).mono hsub) : ContinuousOn W (Icc q b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hD : IntegrableOn D I := by
    simpa only [htime] using normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr' hrs' hs base (fun _ => 0)
  have hpoint : ∀ᵐ t ∂volume.restrict I, ‖W t‖ ≤ K * D t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have ht' : t ∈ J := hsub (Ioc_subset_Icc_self ht)
    have htphys := physicalTime_mem_Ico hscale.ne' hr hs ht'
    have hw := hu.smoothPeriodicSolenoidal_slice htphys
    have hmean' : c t 0 = 0 := (hu.velocityFourierCoeff_zero_eq_initial hν htphys).trans hmean
    have hunit := (hdec t ht').trans (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hν.le (sq_nonneg ρ))) (sub_nonneg.mpr ht.2)))
    have hD_eq := affineGradientIntegral_refl hw.1 hscale 0 base
    change D t = _ at hD_eq
    have hnorm : ‖res t‖ ≤ K * D t := by
      rw [hD_eq]
      exact norm_periodicCoreQuadraticResidual_le_gradient hw hmean' hscale hρ hR.le O hO hlo hhi base
        (P t) (P' t) (hbound t ht') j hj
    rw [Real.norm_eq_abs]
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hunit).trans hnorm)
  have hmass : d ≤ ‖∫ t in I, W t‖ := by
    simpa only [intervalIntegral.integral_of_le hq.2.le, Real.norm_eq_abs] using hcharge
  have hscaling : (∫ t in I, D t) = scale * ((dissipationMeasure T ν base u (Ioc r' s)).toReal / ν) := by
    simpa only [htime] using normalizedDissipation_integral_eq_refl (origin := origin) hu.velocitySmooth hν hscale hr' hrs' hs base (fun _ => 0)
  simpa only [one_mul] using root_payment_of_work_charge hν hK zero_lt_one hscale hW hD hpoint hmass (by rw [one_mul, hscaling])

/-- Every charged residual of the periodic core equation supplies a payment
    on the selected physical interval. The two linear terms use the width
    bound and the quadratic terms use the full gradient energy. -/
theorem SolvesOn.root_payment_of_periodicCoreResidual_at_crossing {T ν scale origin r s q ρ R M d S : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hM : 0 ≤ M) (hd : 0 < d) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (P P' : ℝ → ModeState O →L[ℝ] ModeState O) (z : ℝ → PeriodicCoreEnergySpace O) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let res (j : Fin 8) (t : ℝ) := periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale (P t) (P' t) (c t) j)
    let Klinear := (M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2
    let Kquadratic := 2 * (Real.sqrt (17280 * R) * (1 + 4 * (R / ρ) ^ 2))
    q ∈ Ioo a b → b - q ≤ S → ContinuousOn P J → ContinuousOn P' J → ContinuousOn z J →
    (∀ t ∈ J, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-(ν * ρ ^ 2) * (b - t))) → (∃ j, d ≤ |∫ t in q..b, ⟪res j t, z t⟫_ℝ|) →
    min (ν * d ^ 2 / (S * Klinear)) (ν * d / Kquadratic) * scale⁻¹ ≤
      (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal := by
  intro a b J c res Klinear Kquadratic hq hwidth hP hP' hz hbound hdec hcharge
  have hs₀ := inv_nonneg.mpr hscale.le
  rcases hu.periodicCoreResidual_payment_or_quadratic_charge_at_crossing hν hscale hr hs hρ hR hM hd O hlo hhi
      P P' z base hq hwidth hP hP' hz hbound hdec hcharge with hpay | ⟨j, hj, hjcharge⟩
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs₀).trans hpay
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs₀).trans
      (hu.root_payment_of_periodicCoreQuadraticResidual_at_crossing hmean hν hscale hr hs hρ hR O hO hlo hhi
        P P' z base j hj hq hP hP' hz (fun t ht => (hbound t ht).1) hdec hjcharge)

attribute [local instance] periodicSignalL2_isScalarTower

/-- A uniform payment sufficient for either a convection or a residual
    charge at the last half-frontier crossing. -/
noncomputable def periodicCoreCrossingPayment (ν ρ R frontier M S : ℝ) : ℝ :=
  let Kinternal := Real.sqrt ((R / ρ) ^ 4 * (360 * R))
  let Klinear := (M + 2 * (ν * R ^ 2)) ^ 2 / ρ ^ 2
  let Kquadratic := 2 * (Real.sqrt (17280 * R) * (1 + 4 * (R / ρ) ^ 2))
  min (ν * (frontier / 4) / Kinternal)
    (min (ν * (frontier / 32) ^ 2 / (S * Klinear)) (ν * (frontier / 32) / Kquadratic))

theorem periodicCoreCrossingPayment_pos {ν ρ R frontier M S : ℝ} (hν : 0 < ν) (hρ : 0 < ρ)
    (hR : 0 < R) (hfrontier : 0 < frontier) (hM : 0 ≤ M) (hS : 0 < S) :
    0 < periodicCoreCrossingPayment ν ρ R frontier M S := by
  unfold periodicCoreCrossingPayment
  exact lt_min (by positivity) (lt_min (by positivity) (by positivity))

set_option maxHeartbeats 2000000 in
/-- A terminal hit of the periodic core either finds a reset hit or pays on
    the interval selected by the last half-frontier crossing. The lower
    bound combines the internal convection payment and all eight residuals. -/
theorem SolvesOn.exists_periodic_core_backward_crossing_reset_or_payment {T ν scale origin r s ρ R frontier cap M S : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hmean : velocityFourierCoeff u₀ 0 = 0) (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (hρ : 0 < ρ) (hR : 0 < R) (hfrontier : 0 < frontier) (hcap : 0 < cap) (hM : 0 ≤ M) (hS : 0 < S)
    (hwindow : Real.log (2 * cap / frontier) / (ν * ρ ^ 2) ≤ S)
    (O : Finset WaveVector) (hO : 0 ∉ O)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (p₀ p₂ p'₀ p'₂ : ℝ → WaveVector → ℝ)
    (Q C : ℝ → PeriodicSignalL2 →L[ℂ] PeriodicSignalL2) (Q' C' : ℝ → PeriodicSignalL2 →L[ℝ] PeriodicSignalL2)
    (φ : PeriodicCoreEnergySpace O) (hφ : ‖φ‖ = 1) (base : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let Qℝ (t : ℝ) := (Q t).restrictScalars ℝ
    let Cℝ (t : ℝ) := (C t).restrictScalars ℝ
    let G (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let G' (t : ℝ) := periodicCoreSignalFilter O (p₀ t) (p'₂ t) (Qℝ t) (Cℝ t) +
      periodicCoreSignalFilter O (p₀ t) (p₂ t) (Q' t) (Cℝ t) + periodicCoreSignalFilter O (p₀ t) (p₂ t) (Qℝ t) (C' t) +
      periodicCoreSignalFilter O (p'₀ t) (p₂ t) (Qℝ t) (Cℝ t)
    let P (t : ℝ) := periodicCoreModeFilter O (G t)
    let P' (t : ℝ) := periodicCoreModeFilter O (G' t)
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    let E := periodicCoreEnergyTransport O scale
    let y (t : ℝ) := E (P t (fun k => c t k))
    let A := periodicCoreEnergyViscosity O ν scale
    let κ := ν * ρ ^ 2
    let pay := periodicCoreCrossingPayment ν ρ R frontier M S
    (∀ t ∈ J, ∀ k ∈ O, HasDerivWithinAt (fun q => p₀ q k) (p'₀ t k) J t ∧
      HasDerivWithinAt (fun q => p₂ q k) (p'₂ t k) J t) →
    (∀ t ∈ J, HasDerivWithinAt Qℝ (Q' t) J t ∧ HasDerivWithinAt Cℝ (C' t) J t) →
    ContinuousOn P' J →
    (∀ t ∈ J, ‖periodicCoreEnergyMap O (P t)‖ ≤ 1 ∧ ‖periodicCoreEnergyMap O (P' t)‖ ≤ M) →
    (∀ t ∈ J, ‖y t‖ ≤ cap) → frontier ≤ |⟪y b, φ⟫_ℝ| →
    ∃ z : ℝ → PeriodicCoreEnergySpace O, z b = φ ∧
      (∀ t ∈ J, HasDerivWithinAt z (A.adjoint (z t)) J t) ∧
      (∀ t ∈ J, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ S ∧ 0 < pay ∧
        pay * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc (physicalTime scale origin q) s)).toReal) := by
  intro a b J Qℝ Cℝ G G' P P' c E y A κ pay hp hQC hP' hbound hsize hhit
  have hfilter (t : ℝ) (ht : t ∈ J) : ‖periodicCoreComplexFilter O (p₀ t) (p₂ t) (Q t) (C t)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul, periodicCoreComplexFilter_apply]
    change ‖periodicCoreEnergyMap O (P t) x‖ ≤ ‖x‖
    exact ((periodicCoreEnergyMap O (P t)).le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) (hbound t ht).1)
  obtain ⟨z, hterm, hder, hdec, hsq, hcross⟩ := hu.exists_periodic_core_backward_crossing_with_payment hν hscale hr hrs hs
    hρ hR hfrontier hcap O hO hlo hhi p₀ p₂ p'₀ p'₂ Q C Q' C' φ hφ base hp hQC hP' hfilter hsize hhit
  have hP : ContinuousOn P J := by
    intro t ht
    exact (hasDerivWithinAt_periodicCoreModeFilter O (hasDerivWithinAt_periodicCoreSignalFilter O
      (fun k hk => (hp t ht k hk).1) (fun k hk => (hp t ht k hk).2) (hQC t ht).1 (hQC t ht).2)).continuousWithinAt
  have hz : ContinuousOn z J := fun t ht => (hder t ht).continuousWithinAt
  have hpaypos : 0 < pay := periodicCoreCrossingPayment_pos hν hρ hR hfrontier hM hS
  refine ⟨z, hterm, hder, hdec, hsq, hcross.imp_right ?_⟩
  rintro ⟨q, hq, hhalf, hafter, hlength, hcharge⟩
  have hwidth : b - q ≤ S := hlength.trans hwindow
  refine ⟨q, hq, hhalf, hafter, hwidth, hpaypos, ?_⟩
  have hs₀ := inv_nonneg.mpr hscale.le
  rcases hcharge with ⟨_, hpay⟩ | hres
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) hs₀).trans hpay
  · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hs₀).trans
      (hu.root_payment_of_periodicCoreResidual_at_crossing hmean hν hscale hr hs hρ hR hM (by positivity)
        O hO hlo hhi P P' z base hq hwidth hP hP' hz hbound hdec hres)

end NavierStokes
