import PeriodicAnnularInverse
import SoftUnionMask

/-!
# Weighted annular ellipticity in periodic packet coordinates

On a phase ball the square-root mask can pass through the inverse-gradient
kernel. Outside the ball the unweighted Schur tail controls the error.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

private abbrev Phase := PacketTorus × WaveVector

private theorem measurable_phaseDistance (R : ℝ) :
    Measurable (Function.uncurry (periodicPacketDistance R)) := by
  have hspace : Measurable (fun zw : Phase × Phase => ‖zw.1.1 - zw.2.1‖) :=
    (measurable_fst.fst.sub measurable_snd.fst).norm
  have hfreq : Measurable (fun zw : Phase × Phase => frequencyMagnitude (zw.1.2 - zw.2.2)) :=
    (measurable_of_countable frequencyMagnitude).comp (measurable_fst.snd.sub measurable_snd.snd)
  exact (measurable_const.mul hspace).add (hfreq.div_const R)

private theorem measurable_enorm_periodicAnnularInverseKernel (i : Fin 3) (k : ℤ) :
    Measurable (fun zw : Phase × Phase => ‖periodicAnnularInverseKernel i k zw.1 zw.2‖ₑ) :=
  continuous_enorm.measurable.comp (measurable_periodicPacketKernel _ _ _ _ _ _)

private theorem enorm_centeredPacket_eq (g : C(PacketTorus, ℂ)) (f : PeriodicSignalL2) (z : Phase) :
    ‖centeredPeriodicPacketTransform g f z‖ₑ = ‖periodicPacketTransform g f z‖ₑ := by
  simp only [← ofReal_norm, norm_centeredPeriodicPacketTransform]

private theorem enorm_periodicPacketTransform_annularInverse_le (i : Fin 3) (k : ℤ)
    (f : PeriodicSignalL2) (z : Phase) :
    let g := periodicGaussianWindow (periodicDyadicScale k)
    ‖periodicPacketTransform g (periodicAnnularInverse i k f) z‖ₑ ≤
      ∫⁻ w, ‖periodicAnnularInverseKernel i k z w‖ₑ * ‖periodicPacketTransform g f w‖ₑ ∂periodicPacketMeasure := by
  intro g
  have h := (centeredPeriodicPacketTransform_annularInverse_eq_integral i k f z).2
  rw [← enorm_centeredPacket_eq, h, enorm_mul, enorm_neg,
    show ‖Complex.I‖ₑ = 1 by rw [← ofReal_norm, Complex.norm_I, ENNReal.ofReal_one], one_mul]
  simpa only [enorm_mul, enorm_centeredPacket_eq] using
    enorm_integral_le_lintegral_enorm (μ := periodicPacketMeasure)
      (fun w => periodicAnnularInverseKernel i k z w * centeredPeriodicPacketTransform g f w)

private theorem ennreal_add_sq_le (x y : ℝ≥0∞) :
    (x + y) ^ (2 : ℕ) ≤ 4 * (x ^ (2 : ℕ) + y ^ (2 : ℕ)) := by
  calc
    _ ≤ (max x y + max x y) ^ (2 : ℕ) := pow_le_pow_left' (add_le_add (le_max_left _ _) (le_max_right _ _)) _
    _ = 4 * (max x y) ^ (2 : ℕ) := by rw [← two_mul, mul_pow]; norm_num
    _ ≤ _ := by
      apply mul_le_mul_right
      rcases le_total x y with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left bot_le
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right bot_le

/-- The weighted inverse estimate separates the full kernel bound and the
    tail. The factor `D` compares the square roots of the mask within distance
    `L` in one shell. -/
theorem lintegral_weighted_periodicAnnularInverse_le :
    ∃ A ≥ (0 : ℝ), ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ (i : Fin 3) {k : ℤ}, 0 ≤ k → ∀ {L : ℝ}, 0 < L →
      ∀ (D : ℝ) (b : Phase → ℝ≥0∞), Measurable b → (∀ z, b z ≤ 1) →
      (∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L → b z ≤ ENNReal.ofReal D * b w) →
      ∀ f : PeriodicSignalL2,
      let g := periodicGaussianWindow (periodicDyadicScale k)
      (∫⁻ z, (b z * ‖periodicPacketTransform g (periodicAnnularInverse i k f) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure) ≤
        4 * ((ENNReal.ofReal D * ENNReal.ofReal A) ^ (2 : ℕ) *
          (∫⁻ z, (b z * ‖periodicPacketTransform g f z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure) +
          ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) *
          (∫⁻ z, ‖periodicPacketTransform g f z‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure)) := by
  obtain ⟨A, hA, hfull⟩ := lintegral_periodicAnnularInverseKernel_le 0
  refine ⟨A, hA, fun m => ?_⟩
  obtain ⟨C, hC, htail⟩ := lintegral_periodicAnnularInverseKernel_le m
  refine ⟨C, hC, ?_⟩
  intro i k hk L hL D b hb hb₁ hnear f g
  let μ := periodicPacketMeasure
  let d := ENNReal.ofReal D
  let K (zw : Phase × Phase) := ‖periodicAnnularInverseKernel i k zw.1 zw.2‖ₑ
  let J := {zw : Phase × Phase | L ≤ periodicPacketDistance (periodicDyadicScale k) zw.1 zw.2}.indicator K
  let U (z : Phase) := ‖periodicPacketTransform g f z‖ₑ
  let S (z : Phase) := b z * U z
  let G (z : Phase) := ∫⁻ w, K (z, w) * S w ∂μ
  let H (z : Phase) := ∫⁻ w, J (z, w) * U w ∂μ
  have hK : Measurable K := measurable_enorm_periodicAnnularInverseKernel i k
  have hJ : Measurable J := hK.indicator (measurableSet_le measurable_const (measurable_phaseDistance _))
  have hU : Measurable U := continuous_enorm.measurable.comp (measurable_periodicPacketTransform g f)
  have hS : Measurable S := hb.mul hU
  have hKG : Measurable (fun zw : Phase × Phase => K zw * S zw.2) := hK.mul (hS.comp measurable_snd)
  have hJH : Measurable (fun zw : Phase × Phase => J zw * U zw.2) := hJ.mul (hU.comp measurable_snd)
  have hG : Measurable G := hKG.lintegral_prod_right'
  have hH : Measurable H := hJH.lintegral_prod_right'
  have hJrow (z : Phase) : (∫⁻ w, J (z, w) ∂μ) ≤ ENNReal.ofReal (C / L ^ m) := by
    change (∫⁻ w, {w | L ≤ periodicPacketDistance (periodicDyadicScale k) z w}.indicator (fun w => K (z, w)) w ∂μ) ≤ _
    rw [lintegral_indicator (measurableSet_le measurable_const (measurable_periodicPacketDistance_right _ _))]
    exact ((htail i hk z).2.2 hL).1
  have hJcol (z : Phase) : (∫⁻ w, J (w, z) ∂μ) ≤ ENNReal.ofReal (C / L ^ m) := by
    have he : (fun w => J (w, z)) =
        {w | L ≤ periodicPacketDistance (periodicDyadicScale k) z w}.indicator (fun w => K (w, z)) := by
      funext w
      simp only [J, Set.indicator_apply, Set.mem_setOf_eq, periodicPacketDistance_comm (periodicDyadicScale k) w z]
    rw [he, lintegral_indicator (measurableSet_le measurable_const (measurable_periodicPacketDistance_right _ _))]
    exact ((htail i hk z).2.2 hL).2
  have hGS : (∫⁻ z, G z ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal A * ENNReal.ofReal A * ∫⁻ w, S w ^ (2 : ℕ) ∂μ :=
    lintegral_kernel_schur hK hS (Eventually.of_forall fun z => (hfull i hk z).1)
      (Eventually.of_forall fun z => (hfull i hk z).2.1)
  have hHS : (∫⁻ z, H z ^ (2 : ℕ) ∂μ) ≤
      ENNReal.ofReal (C / L ^ m) * ENNReal.ofReal (C / L ^ m) * ∫⁻ w, U w ^ (2 : ℕ) ∂μ :=
    lintegral_kernel_schur hJ hU (Eventually.of_forall hJrow) (Eventually.of_forall hJcol)
  have hpoint (z : Phase) :
      b z * ‖periodicPacketTransform g (periodicAnnularInverse i k f) z‖ₑ ≤ d * G z + H z := by
    calc
      _ ≤ b z * ∫⁻ w, K (z, w) * U w ∂μ :=
        mul_le_mul_right (enorm_periodicPacketTransform_annularInverse_le i k f z) _
      _ = ∫⁻ w, b z * (K (z, w) * U w) ∂μ :=
        (lintegral_const_mul _ ((hK.comp (measurable_const.prodMk measurable_id)).mul hU)).symm
      _ ≤ ∫⁻ w, d * (K (z, w) * S w) + J (z, w) * U w ∂μ := by
        apply lintegral_mono
        intro w
        change b z * (K (z, w) * U w) ≤ d * (K (z, w) * S w) + J (z, w) * U w
        by_cases hw : periodicPacketDistance (periodicDyadicScale k) z w < L
        · calc
            _ ≤ (d * b w) * (K (z, w) * U w) := mul_le_mul_left (hnear z w hw) _
            _ = d * (K (z, w) * S w) := by dsimp only [S]; ac_rfl
            _ ≤ _ := le_self_add
        · have hj : J (z, w) = K (z, w) := Set.indicator_of_mem
            (show (z, w) ∈ {zw : Phase × Phase | L ≤ periodicPacketDistance (periodicDyadicScale k) zw.1 zw.2}
              from le_of_not_gt hw) K
          rw [hj]
          have hbU : b z * (K (z, w) * U w) ≤ K (z, w) * U w :=
            by simpa only [one_mul] using mul_le_mul_left (hb₁ z) (K (z, w) * U w)
          exact hbU.trans le_add_self
      _ = _ := by
        have hKGz : Measurable (fun w : Phase => K (z, w) * S w) :=
          hKG.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_add_left (measurable_const.mul hKGz) (fun w => J (z, w) * U w),
          lintegral_const_mul _ hKGz]
  change (∫⁻ z, (b z * ‖periodicPacketTransform g (periodicAnnularInverse i k f) z‖ₑ) ^ (2 : ℕ) ∂μ) ≤
    4 * ((d * ENNReal.ofReal A) ^ (2 : ℕ) * (∫⁻ z, S z ^ (2 : ℕ) ∂μ) +
      ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) * (∫⁻ z, U z ^ (2 : ℕ) ∂μ))
  calc
    _ ≤ ∫⁻ z, 4 * ((d * G z) ^ (2 : ℕ) + H z ^ (2 : ℕ)) ∂μ := by
      apply lintegral_mono
      intro z
      exact (pow_le_pow_left' (hpoint z) _).trans (ennreal_add_sq_le _ _)
    _ = 4 * (d ^ (2 : ℕ) * (∫⁻ z, G z ^ (2 : ℕ) ∂μ) + ∫⁻ z, H z ^ (2 : ℕ) ∂μ) := by
      simp only [mul_pow]
      rw [lintegral_const_mul _ ((measurable_const.mul (hG.pow_const _)).add (hH.pow_const _)),
        lintegral_add_left (measurable_const.mul (hG.pow_const _)) (fun z => H z ^ (2 : ℕ)),
        lintegral_const_mul _ (hG.pow_const _)]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply add_le_add
      · calc
          _ ≤ d ^ (2 : ℕ) * (ENNReal.ofReal A * ENNReal.ofReal A * ∫⁻ w, S w ^ (2 : ℕ) ∂μ) :=
            mul_le_mul_right hGS _
          _ = _ := by simp only [mul_pow, pow_two (ENNReal.ofReal A), mul_assoc]
      · simpa only [pow_two (ENNReal.ofReal (C / L ^ m))] using hHS

/-- Squared packet amplitude on one dyadic band with a square-root mask. -/
noncomputable def periodicDyadicWeightedShellPower (b : Phase → ℝ≥0∞) (k : ℤ) (f : PeriodicSignalL2) : ℝ≥0∞ :=
  ∫⁻ z, (b z * ‖periodicMultiscaleTransform (fun l => periodicGaussianWindow (periodicDyadicScale l))
    periodicDyadicBandModes periodicDyadicBand f (k, z)‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure

theorem periodicDyadicWeightedShellPower_sqrt_eq (a : Phase → ℝ) (ha : ∀ z, 0 ≤ a z)
    (k : ℤ) (f : PeriodicSignalL2) :
    periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a z))) k f =
      ∫⁻ z, ENNReal.ofReal (a z) * ‖periodicMultiscaleTransform (fun l => periodicGaussianWindow (periodicDyadicScale l))
        periodicDyadicBandModes periodicDyadicBand f (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure := by
  apply lintegral_congr
  intro z
  change (ENNReal.ofReal (Real.sqrt (a z)) * _) ^ (2 : ℕ) = _
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (ha z)]

private theorem ennreal_sum_fin_three_sq_le (f : Fin 3 → ℝ≥0∞) :
    (∑ i, f i) ^ (2 : ℕ) ≤ 9 * ∑ i, f i ^ (2 : ℕ) := by
  obtain ⟨i, hi, hm⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  have hsum : (∑ j, f j) ≤ 3 * f i := by
    simpa only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] using
      (Finset.sum_le_card_nsmul Finset.univ f (f i) hm)
  calc
    _ ≤ (3 * f i) ^ (2 : ℕ) := pow_le_pow_left' hsum _
    _ = 9 * f i ^ (2 : ℕ) := by rw [mul_pow]; norm_num
    _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun j => f j ^ (2 : ℕ)) (fun _ _ => bot_le) hi) _

private theorem lintegral_weighted_packet_sum_sq_le (g : C(PacketTorus, ℂ))
    (f : Fin 3 → PeriodicSignalL2) {b : Phase → ℝ≥0∞} (hb : Measurable b) :
    (∫⁻ z, (b z * ‖periodicPacketTransform g (∑ i, f i) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure) ≤
      9 * ∑ i, ∫⁻ z, (b z * ‖periodicPacketTransform g (f i) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure := by
  have meas (i : Fin 3) : Measurable (fun z => (b z * ‖periodicPacketTransform g (f i) z‖ₑ) ^ (2 : ℕ)) :=
    (hb.mul (continuous_enorm.measurable.comp (measurable_periodicPacketTransform g (f i)))).pow_const _
  calc
    _ ≤ ∫⁻ z, 9 * ∑ i, (b z * ‖periodicPacketTransform g (f i) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure := by
      apply lintegral_mono
      intro z
      have hnorm : ‖periodicPacketTransform g (∑ i, f i) z‖ₑ ≤ ∑ i, ‖periodicPacketTransform g (f i) z‖ₑ := by
        simp only [← enorm_centeredPacket_eq, centeredPeriodicPacketTransform_eq_inner_atom, inner_sum]
        exact enorm_sum_le _ _
      have hbnd := mul_le_mul_right hnorm (b z)
      rw [Finset.mul_sum] at hbnd
      exact (pow_le_pow_left' hbnd _).trans (ennreal_sum_fin_three_sq_le _)
    _ = _ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_finset_sum _ (fun i _ => meas i)]

private theorem periodicDyadicWeightedShellPower_one_sum_le (K : Finset ℤ)
    (f : PeriodicSignalL2) (hf : UnitAddTorus.mFourierCoeff f 0 = 0) :
    (∑ k ∈ K, periodicDyadicWeightedShellPower (fun _ => 1) k f) ≤
      ∫⁻ y : PacketTorus, ‖f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let V := periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand f
  have hV : Measurable V := measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketTransform (g k) (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f)
  have hM := lintegral_sq_periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) f hf
  change (∫⁻ z, ‖V z‖ₑ ^ (2 : ℕ) ∂periodicMultiscaleMeasure) = _ at hM
  have hm : AEMeasurable (fun z => ‖V z‖ₑ ^ (2 : ℕ)) periodicMultiscaleMeasure :=
    ((continuous_enorm.measurable.comp hV).pow_const _).aemeasurable
  rw [periodicMultiscaleMeasure, lintegral_prod _ hm, lintegral_count] at hM
  simp only [periodicDyadicWeightedShellPower, one_mul]
  exact (ENNReal.sum_le_tsum (f := fun k => ∫⁻ z, ‖V (k, z)‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) K).trans_eq hM

/-- Weighted annular ellipticity on any finite collection of shells and any
    Fourier section containing those shells. The first constant is independent
    of the tail order, and both constants are independent of the shell count. -/
theorem periodic_weighted_annular_ellipticity :
    ∃ A ≥ (0 : ℝ), ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L →
      ∀ (D : ℝ) (K : Finset ℤ) (E : Finset WaveVector) (b : ℤ → Phase → ℝ≥0∞),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ k ∈ K, Measurable (b k)) → (∀ k ∈ K, ∀ z, b k z ≤ 1) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        b k z ≤ ENNReal.ofReal D * b k w) →
      ∀ f : PeriodicSignalL2,
      (∑ k ∈ K, ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) * periodicDyadicWeightedShellPower (b k) k f) ≤
        36 * ((ENNReal.ofReal D * ENNReal.ofReal A) ^ (2 : ℕ) *
          (∑ i : Fin 3, ∑ k ∈ K, periodicDyadicWeightedShellPower (b k) k (periodicSpectralDerivative E i f)) +
          ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) *
          (∑ i : Fin 3, ∫⁻ y : PacketTorus, ‖periodicSpectralDerivative E i f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)) := by
  obtain ⟨A, hA, hInv⟩ := lintegral_weighted_periodicAnnularInverse_le
  refine ⟨A, hA, fun m => ?_⟩
  obtain ⟨C, hC, hInv⟩ := hInv m
  refine ⟨C, hC, ?_⟩
  intro L hL D K E b hE hb hb₁ hnear f
  let a := (ENNReal.ofReal D * ENNReal.ofReal A) ^ (2 : ℕ)
  let t := ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ)
  let df (i : Fin 3) := periodicSpectralDerivative E i f
  let P (k : ℤ) := periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k)
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let B (k : ℤ) (i : Fin 3) := periodicDyadicWeightedShellPower (b k) k (df i)
  let U (k : ℤ) (i : Fin 3) := periodicDyadicWeightedShellPower (fun _ => 1) k (df i)
  have hrow (k : ℤ) (hk : k ∈ K) :
      ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) * periodicDyadicWeightedShellPower (b k) k f ≤
        36 * (a * ∑ i, B k i + t * ∑ i, U k i) := by
    by_cases hk₀ : 0 ≤ k
    · let s (i : Fin 3) := periodicAnnularInverse i k (P k (df i))
      have hrecon : (periodicDyadicScale k : ℂ) • P k f = ∑ i, s i :=
        periodicDyadicBand_eq_sum_annularInverse k E (hE k hk) f
      have hpoint (z : Phase) : ‖periodicPacketTransform (g k) (∑ i, s i) z‖ₑ =
          ENNReal.ofReal (periodicDyadicScale k) * ‖periodicPacketTransform (g k) (P k f) z‖ₑ := by
        rw [← hrecon, ← enorm_centeredPacket_eq, centeredPeriodicPacketTransform_eq_inner_atom, inner_smul_right,
          ← centeredPeriodicPacketTransform_eq_inner_atom, enorm_mul, enorm_centeredPacket_eq,
          show ‖(periodicDyadicScale k : ℂ)‖ₑ = ENNReal.ofReal (periodicDyadicScale k) by
            rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (periodicDyadicScale_pos k)]]
      have hsrc : (∫⁻ z, (b k z * ‖periodicPacketTransform (g k) (∑ i, s i) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure) =
          ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) * periodicDyadicWeightedShellPower (b k) k f := by
        simp only [hpoint]
        rw [show (fun z => (b k z * (ENNReal.ofReal (periodicDyadicScale k) * ‖periodicPacketTransform (g k) (P k f) z‖ₑ)) ^ (2 : ℕ)) =
          fun z => ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) *
            (b k z * ‖periodicPacketTransform (g k) (P k f) z‖ₑ) ^ (2 : ℕ) by
          funext z
          rw [mul_left_comm, mul_pow]]
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
        rfl
      rw [← hsrc]
      calc
        _ ≤ 9 * ∑ i, ∫⁻ z, (b k z * ‖periodicPacketTransform (g k) (s i) z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure :=
          lintegral_weighted_packet_sum_sq_le _ s (hb k hk)
        _ ≤ 9 * ∑ i : Fin 3, 4 * (a * B k i + t * U k i) := by
          apply mul_le_mul_right
          apply Finset.sum_le_sum
          intro i _
          simpa only [B, U, periodicDyadicWeightedShellPower, periodicMultiscaleTransform, one_mul] using
            hInv i hk₀ hL D (b k) (hb k hk) (hb₁ k hk) (hnear k hk) (P k (df i))
        _ = _ := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_assoc]
          norm_num
    · have hzero : periodicDyadicWeightedShellPower (b k) k f = 0 := by
        have he : periodicDyadicBandModes k = ∅ := periodicDyadicBandModes_eq_empty_of_nonpos (le_of_not_ge hk₀)
        have hg₀ (z : Phase) : periodicPacketTransform (g k) 0 z = 0 := by
          apply norm_eq_zero.mp
          rw [← norm_centeredPeriodicPacketTransform, centeredPeriodicPacketTransform_eq_inner_atom, inner_zero_right, norm_zero]
        simp only [periodicDyadicWeightedShellPower, periodicMultiscaleTransform, he, periodicFourierBand,
          periodicModeSynthesis, Finset.sum_empty]
        change (∫⁻ z, (b k z * ‖periodicPacketTransform (g k) 0 z‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure) = 0
        simp only [hg₀, enorm_zero, mul_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), lintegral_zero]
      rw [hzero, mul_zero]
      exact bot_le
  have hdf₀ (i : Fin 3) : UnitAddTorus.mFourierCoeff (df i) 0 = 0 := by
    simp only [df, periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis]
    split_ifs <;> simp
  calc
    _ ≤ ∑ k ∈ K, 36 * (a * ∑ i, B k i + t * ∑ i, U k i) := Finset.sum_le_sum hrow
    _ = 36 * (a * (∑ i, ∑ k ∈ K, B k i) + t * (∑ i, ∑ k ∈ K, U k i)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_comm (s := K), Finset.sum_comm (s := K)]
    _ ≤ _ := by
      apply mul_le_mul_right
      apply add_le_add le_rfl
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun i _ => periodicDyadicWeightedShellPower_one_sum_le K (df i) (hdf₀ i)

/-- The ellipticity estimate for the finite soft-union mask. `B` bounds the
    variation of every active profile on a phase ball of radius `L`. -/
theorem periodic_weighted_annular_ellipticity_softUnion {ι : Type*} :
    ∃ A ≥ (0 : ℝ), ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L →
      ∀ {B amplitude : ℝ}, 0 ≤ B → 0 ≤ amplitude →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (H : ℤ → Finset ι) (ρ : ℤ → ι → Phase → ℝ),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      (∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ i ∈ H k, ρ k i w - ρ k i z ≤ B * L) →
      ∀ f : PeriodicSignalL2,
      let a (k : ℤ) := softUnionMask (H k) (fun i z => amplitude * Real.exp (-(ρ k i z / L)))
      let b (k : ℤ) (z : Phase) := ENNReal.ofReal (Real.sqrt (a k z))
      (∑ k ∈ K, ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) * periodicDyadicWeightedShellPower (b k) k f) ≤
        36 * ((ENNReal.ofReal (Real.sqrt (Real.exp B)) * ENNReal.ofReal A) ^ (2 : ℕ) *
          (∑ i : Fin 3, ∑ k ∈ K, periodicDyadicWeightedShellPower (b k) k (periodicSpectralDerivative E i f)) +
          ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) *
          (∑ i : Fin 3, ∫⁻ y : PacketTorus, ‖periodicSpectralDerivative E i f y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)) := by
  obtain ⟨A, hA, hEll⟩ := periodic_weighted_annular_ellipticity
  refine ⟨A, hA, fun m => ?_⟩
  obtain ⟨C, hC, hEll⟩ := hEll m
  refine ⟨C, hC, ?_⟩
  intro L hL B amplitude hB hAmp K E H ρ hE hρ hvar f a b
  refine hEll hL (Real.sqrt (Real.exp B)) K E b hE ?_ ?_ ?_ f
  · intro k hk
    refine ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
      (measurable_softUnionMask _ _ (fun i hi => ?_)))
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (((hρ k hk i hi).div_const L).neg))
  · intro k _ z
    have ha : a k z ≤ 1 := (softUnionMask_bounds (H k)
      (fun i z => amplitude * Real.exp (-(ρ k i z / L))) z (fun _ _ => mul_nonneg hAmp (Real.exp_nonneg _))).2
    exact ENNReal.ofReal_le_one.mpr ((Real.sqrt_le_sqrt ha).trans_eq Real.sqrt_one)
  · intro k hk z w hzw
    have h := sqrt_softUnionMask_le_of_profile_variation (H k) (ρ k) z w hAmp hL hB (hvar k hk z w hzw)
    exact (ENNReal.ofReal_le_ofReal h).trans_eq (ENNReal.ofReal_mul (Real.sqrt_nonneg _))

/-- Ambient anti-Wick operator for the concrete dyadic Gaussian frame. -/
noncomputable def periodicDyadicAmbientAntiWick (a : PeriodicFramePhase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) : PeriodicSignalL2 →L[ℂ] PeriodicSignalL2 :=
  periodicAmbientAntiWick (fun k => periodicGaussianWindow (periodicDyadicScale k))
    periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) a ha ha₁

/-- The sum of the masked shell powers is the quadratic form of the actual
    ambient anti-Wick operator. -/
theorem sum_periodicDyadicWeightedShellPower_eq_antiWick (K : Finset ℤ)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1)
    (hvanish : ∀ k ∉ K, ∀ z, a (k, z) = 0) (f : PeriodicMeanZeroL2) :
    (∑ k ∈ K, periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a (k, z)))) k f) =
      ENNReal.ofReal (⟪periodicDyadicAmbientAntiWick a ha ha₁ f, (f : PeriodicSignalL2)⟫_ℂ).re := by
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  let V := periodicMultiscaleTransform g periodicDyadicBandModes periodicDyadicBand f
  let U (z : PeriodicFramePhase) := ENNReal.ofReal (a z) * ‖V z‖ₑ ^ (2 : ℕ)
  have hV : Measurable V := measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketTransform (g k) (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f)
  have hU : Measurable U := (ENNReal.measurable_ofReal.comp ha).mul ((continuous_enorm.measurable.comp hV).pow_const _)
  have hform := periodicAmbientAntiWick_quadratic_lintegral g periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) a ha ha₁ ha₀ f
  have hsum : (∫⁻ z, U z ∂periodicMultiscaleMeasure) = ∑ k ∈ K, ∫⁻ z, U (k, z) ∂periodicPacketMeasure := by
    rw [periodicMultiscaleMeasure, lintegral_prod _ hU.aemeasurable, lintegral_count]
    apply tsum_eq_sum
    intro k hk
    simp [U, hvanish k hk]
  calc
    _ = ∑ k ∈ K, ∫⁻ z, U (k, z) ∂periodicPacketMeasure := by
      apply Finset.sum_congr rfl
      intro k _
      exact periodicDyadicWeightedShellPower_sqrt_eq (fun z => a (k, z)) (fun z => ha₀ (k, z)) k f
    _ = ∫⁻ z, U z ∂periodicMultiscaleMeasure := hsum.symm
    _ = _ := hform.symm

/-- Weighted annular ellipticity with the dissipation from the periodic
    anti-Wick energy equation on its right-hand side. -/
theorem periodic_weighted_annular_ellipticity_antiWick :
    ∃ A ≥ (0 : ℝ), ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L →
      ∀ (D : ℝ) (K : Finset ℤ) (E : Finset WaveVector) (a : PeriodicFramePhase → ℝ)
        (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1), (∀ z, 0 ≤ a z) →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ k ∉ K, ∀ z, a (k, z) = 0) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ D * Real.sqrt (a (k, w))) →
      ∀ f : PeriodicSignalL2,
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let df (i : Fin 3) := periodicSpectralDerivative E i f
      let b (k : ℤ) (z : Phase) := ENNReal.ofReal (Real.sqrt (a (k, z)))
      (∑ k ∈ K, ENNReal.ofReal (periodicDyadicScale k) ^ (2 : ℕ) * periodicDyadicWeightedShellPower (b k) k f) ≤
        36 * ((ENNReal.ofReal D * ENNReal.ofReal A) ^ (2 : ℕ) *
          (∑ i : Fin 3, ENNReal.ofReal (⟪Q (df i), df i⟫_ℂ).re) +
          ENNReal.ofReal (C / L ^ m) ^ (2 : ℕ) * (∑ i : Fin 3, ∫⁻ y : PacketTorus, ‖df i y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure)) := by
  obtain ⟨A, hA, hEll⟩ := periodic_weighted_annular_ellipticity
  refine ⟨A, hA, fun m => ?_⟩
  obtain ⟨C, hC, hEll⟩ := hEll m
  refine ⟨C, hC, ?_⟩
  intro L hL D K E a ha ha₁ ha₀ hE hvanish hnear f Q df b
  have hb (k : ℤ) : Measurable (b k) := ENNReal.measurable_ofReal.comp (Real.continuous_sqrt.measurable.comp
    (ha.comp (measurable_const.prodMk measurable_id)))
  have hb₁ (k : ℤ) (z : Phase) : b k z ≤ 1 := ENNReal.ofReal_le_one.mpr
    ((Real.sqrt_le_sqrt ((le_abs_self _).trans (ha₁ (k, z)))).trans_eq Real.sqrt_one)
  have hbnear (k : ℤ) (hk : k ∈ K) (z w : Phase)
      (hzw : periodicPacketDistance (periodicDyadicScale k) z w < L) : b k z ≤ ENNReal.ofReal D * b k w := by
    by_cases hD : 0 ≤ D
    · exact (ENNReal.ofReal_le_ofReal (hnear k hk z w hzw)).trans_eq (ENNReal.ofReal_mul hD)
    · have hzero : Real.sqrt (a (k, z)) ≤ 0 := (hnear k hk z w hzw).trans
        (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hD) (Real.sqrt_nonneg _))
      exact (ENNReal.ofReal_le_ofReal hzero).trans (by simp)
  have hform (i : Fin 3) :
      (∑ k ∈ K, periodicDyadicWeightedShellPower (b k) k (df i)) = ENNReal.ofReal (⟪Q (df i), df i⟫_ℂ).re := by
    have hzero : UnitAddTorus.mFourierCoeff (df i) 0 = 0 := by
      simp only [df, periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis]
      split_ifs <;> simp
    exact sum_periodicDyadicWeightedShellPower_eq_antiWick K a ha ha₀ ha₁ hvanish
      ⟨df i, (mem_periodicMeanZero _).mpr hzero⟩
  have hsum : (∑ i : Fin 3, ∑ k ∈ K, periodicDyadicWeightedShellPower (b k) k (df i)) =
      ∑ i : Fin 3, ENNReal.ofReal (⟪Q (df i), df i⟫_ℂ).re :=
    Finset.sum_congr rfl fun i _ => hform i
  rw [← hsum]
  exact hEll hL D K E b hE (fun k _ => hb k) (fun k _ => hb₁ k) hbnear f

/-- Finite active scales give the square integrability required by the
    diffusion commutator and identify the real integral with the shell sum. -/
theorem integral_sq_periodicDyadicWeightedTransform (K : Finset ℤ)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, a z ≤ 1)
    (hvanish : ∀ k ∉ K, ∀ z, a (k, z) = 0) (f : PeriodicMeanZeroL2)
    (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) :
    let V := periodicMultiscaleTransform (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand f
    let u (z : PeriodicFramePhase) := w z.1 * Real.sqrt (a z) * ‖V z‖
    MemLp u 2 periodicMultiscaleMeasure ∧
      ENNReal.ofReal (∫ z, u z ^ 2 ∂periodicMultiscaleMeasure) =
        ∑ k ∈ K, ENNReal.ofReal (w k) ^ (2 : ℕ) *
          periodicDyadicWeightedShellPower (fun z => ENNReal.ofReal (Real.sqrt (a (k, z)))) k f := by
  intro V u
  let g (k : ℤ) := periodicGaussianWindow (periodicDyadicScale k)
  have hVmeas : Measurable V := measurable_from_prod_countable_right fun k =>
    measurable_periodicPacketTransform (g k) (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f)
  have hVae : (periodicDyadicGaussianIsometry f : PeriodicFramePhase → ℂ) =ᶠ[ae periodicMultiscaleMeasure] V :=
    coeFn_periodicMultiscaleIsometry g periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) f
  have hV : MemLp V 2 periodicMultiscaleMeasure := MemLp.ae_eq hVae (Lp.memLp (periodicDyadicGaussianIsometry f))
  have humeas : Measurable u := ((measurable_of_countable w).comp measurable_fst).mul
    (Real.continuous_sqrt.measurable.comp ha) |>.mul hVmeas.norm
  have hu₀ (z : PeriodicFramePhase) : 0 ≤ u z := mul_nonneg (mul_nonneg (hw _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  let W := ∑ k ∈ K, w k
  have hW : 0 ≤ W := Finset.sum_nonneg fun i _ => hw i
  have hu : MemLp u 2 periodicMultiscaleMeasure := by
    apply (hV.norm.const_mul W).mono' humeas.aestronglyMeasurable
    refine Eventually.of_forall fun z => ?_
    change ‖u z‖ ≤ W * ‖V z‖
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀ z)]
    by_cases hk : z.1 ∈ K
    · have hws : w z.1 ≤ W := Finset.single_le_sum (fun i _ => hw i) hk
      have hsq : Real.sqrt (a z) ≤ 1 := (Real.sqrt_le_sqrt (ha₁ z)).trans_eq Real.sqrt_one
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (hw _) hsq).trans hws) (norm_nonneg _)
    · obtain ⟨k, z⟩ := z
      change w k * Real.sqrt (a (k, z)) * ‖V (k, z)‖ ≤ W * ‖V (k, z)‖
      rw [hvanish k hk z, Real.sqrt_zero, mul_zero, zero_mul]
      exact mul_nonneg hW (norm_nonneg _)
  refine ⟨hu, ?_⟩
  have hint : Integrable (fun z => u z ^ 2) periodicMultiscaleMeasure := by
    simpa only [Pi.mul_apply, pow_two] using hu.integrable_mul hu
  have huen : Measurable (fun z : PeriodicFramePhase => ENNReal.ofReal (u z ^ 2)) :=
    ENNReal.measurable_ofReal.comp (humeas.pow_const 2)
  rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun z => sq_nonneg (u z)),
    periodicMultiscaleMeasure, lintegral_prod _ huen.aemeasurable, lintegral_count]
  have hsupport (k : ℤ) (hk : k ∉ K) : (∫⁻ z, ENNReal.ofReal (u (k, z) ^ 2) ∂periodicPacketMeasure) = 0 := by
    have hzero (z : Phase) : u (k, z) = 0 := by
      change w k * Real.sqrt (a (k, z)) * ‖V (k, z)‖ = 0
      rw [hvanish k hk z, Real.sqrt_zero, mul_zero, zero_mul]
    simp [hzero]
  rw [tsum_eq_sum hsupport]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = ∫⁻ z, ENNReal.ofReal (w k) ^ (2 : ℕ) *
        (ENNReal.ofReal (Real.sqrt (a (k, z))) * ‖V (k, z)‖ₑ) ^ (2 : ℕ) ∂periodicPacketMeasure := by
      apply lintegral_congr
      intro z
      change ENNReal.ofReal ((w k * Real.sqrt (a (k, z)) * ‖V (k, z)‖) ^ 2) = _
      rw [ENNReal.ofReal_pow (hu₀ (k, z)), show u (k, z) = w k * Real.sqrt (a (k, z)) * ‖V (k, z)‖ from rfl,
        mul_assoc, ENNReal.ofReal_mul (hw k),
        ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm, mul_pow]
    _ = _ := lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)

end NavierStokes
