import PeriodicDyadicDiffusion
import FourierPacket
import FourierRecovery

/-!
# Internal convection for the periodic localization

The finite Fourier section of a real solenoidal field obeys the exact
transport cancellation. The coefficient pairing with the Leray-projected
convection is the same as the physical transport pairing.
-/

open MeasureTheory
open scoped ContDiff InnerProductSpace Pointwise

namespace NavierStokes

private theorem sum_conj_mul_lerayMode (n : WaveVector) (v w : ComplexVelocity) (hw : waveDot n w = 0) :
    (∑ i : Fin 3, (starRingEnd ℂ) (w i) * lerayMode n v i) = ∑ i : Fin 3, (starRingEnd ℂ) (w i) * v i := by
  simp only [lerayMode, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
  have h : (∑ i : Fin 3, (starRingEnd ℂ) (w i) * (waveDot n v / (waveLengthSq n : ℂ) * complexWave n i)) =
      (waveDot n v / (waveLengthSq n : ℂ)) * waveDot n (conjugateVelocity w) := by
    rw [show waveDot n (conjugateVelocity w) = (∑ i : Fin 3, (n i : ℂ) * conjugateVelocity w i) from rfl,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    change (starRingEnd ℂ) (w i) * (waveDot n v / (waveLengthSq n : ℂ) * (n i : ℂ)) =
      waveDot n v / (waveLengthSq n : ℂ) * ((n i : ℂ) * (starRingEnd ℂ) (w i))
    ring
  rw [h, waveDot_conjugateVelocity, hw, map_zero, mul_zero, sub_zero]

private theorem inner_periodicModeSynthesis_eq_sum (E : Finset WaveVector) (a b : WaveVector → ℂ) :
    ⟪periodicModeSynthesis E a, periodicModeSynthesis E b⟫_ℂ = ∑ n ∈ E, (starRingEnd ℂ) (a n) * b n := by
  calc
    _ = ∑ n ∈ E, (starRingEnd ℂ) (a n) * UnitAddTorus.mFourierCoeff (periodicModeSynthesis E b) n := by
      change ⟪∑ n ∈ E, a n • UnitAddTorus.mFourierBasis n, periodicModeSynthesis E b⟫_ℂ = _
      simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
    _ = _ := Finset.sum_congr rfl fun n hn => by rw [mFourierCoeff_periodicModeSynthesis, if_pos hn]

/-- A solenoidal mode in the first slot removes the projection in the second. -/
theorem sum_conj_mul_lerayMode_eq_of_solenoidal (n : WaveVector) (v w : ComplexVelocity) (hw : waveDot n w = 0) :
    (∑ i : Fin 3, (starRingEnd ℂ) (w i) * lerayMode n v i) = ∑ i : Fin 3, (starRingEnd ℂ) (w i) * v i :=
  sum_conj_mul_lerayMode n v w hw

/-- The inner product of two sections is their coefficient pairing on the same modes. -/
theorem inner_periodicModeSynthesis_eq_modePairing (E : Finset WaveVector) (a b : WaveVector → ℂ) :
    ⟪periodicModeSynthesis E a, periodicModeSynthesis E b⟫_ℂ = ∑ n ∈ E, (starRingEnd ℂ) (a n) * b n :=
  inner_periodicModeSynthesis_eq_sum E a b

/-- The convection pairing on finite Fourier sections is the sum over the
    exact frequency relation, with the derivative on the output frequency.
    A solenoidal output removes the Leray projection from the pairing. -/
theorem inner_periodicModeSynthesis_projectedConvection_eq_sum (E₁ E₃ : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) (ha : ∀ m ∉ E₁, a m = 0)
    (hc : ∀ n ∈ E₃, waveDot n (c n) = 0) :
    (∑ i : Fin 3, ⟪periodicModeSynthesis E₃ (fun n => c n i),
      periodicModeSynthesis E₃ (fun n => fullProjectedConvection a b n i)⟫_ℂ) =
    ∑ n ∈ E₃, ∑ m ∈ E₁, (frequencyUnit * waveDot n (a m)) *
      (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i) := by
  simp only [inner_periodicModeSynthesis_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n hn
  rw [fullProjectedConvection_eq_leray, sum_conj_mul_lerayMode n (fullConvection a b n) (c n) (hc n hn)]
  have hs : (∑' m, convectionSummand n a b m) = ∑ m ∈ E₁, convectionSummand n a b m :=
    tsum_eq_sum fun m hm => by simp [convectionSummand, ha m hm]
  rw [fullConvection, hs]
  simp only [convectionSummand, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  calc
    _ = ∑ i : Fin 3, ∑ m ∈ E₁, (frequencyUnit * waveDot n (a m)) *
          ((starRingEnd ℂ) (c n i) * b (n - m) i) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]

/-- A banded synthesis atom with one vector polarization and the Leray
    projection on its physical Fourier modes. -/
noncomputable def periodicSolenoidalPacketModes (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (z : PacketTorus × WaveVector) (e : ComplexVelocity) (n : WaveVector) : ComplexVelocity :=
  UnitAddTorus.mFourierCoeff (periodicBandedPacketAtom g S p z) n • lerayMode n e

theorem periodicSolenoidalPacketModes_eq (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (z : PacketTorus × WaveVector) (e : ComplexVelocity) (n : WaveVector) :
    periodicSolenoidalPacketModes g S p z e n = if n ∈ S then
      ((p n : ℂ) * UnitAddTorus.mFourier (-n) z.1 * UnitAddTorus.mFourierCoeff g (n - z.2)) • lerayMode n e else 0 := by
  rw [periodicSolenoidalPacketModes, periodicBandedPacketAtom, mFourierCoeff_periodicFourierBand]
  split_ifs
  · rw [periodicContinuousSignal, UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_centeredPeriodicPacketAtom, mul_assoc]
  · exact zero_smul ℂ _

/-- The trilinear kernel for three periodic solenoidal packet atoms is a
    finite lattice sum on the exact convection frequency relation. -/
theorem inner_periodicSolenoidalPacket_convection_eq_sum (g₁ g₂ g₃ : C(PacketTorus, ℂ))
    (S₁ S₂ S₃ : Finset WaveVector) (p₁ p₂ p₃ : WaveVector → ℝ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    let a := periodicSolenoidalPacketModes g₁ S₁ p₁ z₁ e₁
    let b := periodicSolenoidalPacketModes g₂ S₂ p₂ z₂ e₂
    let c := periodicSolenoidalPacketModes g₃ S₃ p₃ z₃ e₃
    (∑ i : Fin 3, ⟪periodicModeSynthesis S₃ (fun n => c n i),
      periodicModeSynthesis S₃ (fun n => fullProjectedConvection a b n i)⟫_ℂ) =
    ∑ n ∈ S₃, ∑ m ∈ S₁.filter (fun m => n - m ∈ S₂), (frequencyUnit * waveDot n (a m)) *
      (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i) := by
  intro a b c
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum S₁ S₃ a b c]
  · apply Finset.sum_congr rfl
    intro n _
    symm
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro m _
    split_ifs with hm
    · rfl
    · simp [b, periodicSolenoidalPacketModes_eq, hm]
  · intro m hm
    simp [a, periodicSolenoidalPacketModes_eq, hm]
  · intro n _
    simp [c, periodicSolenoidalPacketModes]

private theorem velocityFourierSeries_eq_realFourierPacket (E : Finset WaveVector)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ E, c n = 0)
    (hreal : ∀ n, c (-n) = conjugateVelocity (c n)) (x : Space) (i : Fin 3) :
    velocityFourierSeries c x i = (realFourierPacket E (fun n => conjugateVelocity (c n)) x i : ℂ) := by
  have hcn : Summable (fun n => ‖c n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by rw [hc n hn, norm_zero]
  have hseries : velocityFourierSeries c x i = ∑ n ∈ E, c n i * modeCharacter n x := by
    change (∑' n, c n i * modeCharacter n x) = _
    apply tsum_eq_sum
    intro n hn
    simp [hc n hn]
  have hwr : realFourierPacket E (fun n => conjugateVelocity (c n)) x i = (velocityFourierSeries c x i).re := by
    rw [hseries]
    have h : (∑ n ∈ E, conjugateVelocity (c n) i * modeCharacter (-n) x) =
        (starRingEnd ℂ) (∑ n ∈ E, c n i * modeCharacter n x) := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [map_mul, modeCharacter_eq_mFourier, modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
      rfl
    change (∑ n ∈ E, conjugateVelocity (c n) i * modeCharacter (-n) x).re = _
    rw [h, Complex.conj_re]
  exact Complex.ext (by rw [Complex.ofReal_re, hwr]) (by
    rw [Complex.ofReal_im, velocityFourierSeries_im_zero hcn hreal])

/-- A real solenoidal advecting field cancels in the real energy pairing
    with the advected field on a finite Fourier section. -/
theorem re_inner_periodicModeSynthesis_projectedTransport_eq_zero (E : Finset WaveVector)
    (a c : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0) (hc : ∀ n ∉ E, c n = 0)
    (haReal : ∀ n, a (-n) = conjugateVelocity (a n)) (hcReal : ∀ n, c (-n) = conjugateVelocity (c n))
    (haDiv : ∀ n, waveDot n (a n) = 0) (hcDiv : ∀ n, waveDot n (c n) = 0) :
    (∑ i : Fin 3, (⟪periodicModeSynthesis E (fun n => c n i),
      periodicModeSynthesis E (fun n => fullProjectedConvection a c n i)⟫_ℂ).re) = 0 := by
  let v := realFourierPacket E (fun n => conjugateVelocity (a n))
  let w := realFourierPacket E (fun n => conjugateVelocity (c n))
  have hv : ContDiff ℝ ∞ v := smooth_realFourierPacket _ _
  have hw : ContDiff ℝ ∞ w := smooth_realFourierPacket _ _
  have hvp : PeriodicField v := periodic_realFourierPacket _ _
  have hwp : PeriodicField w := periodic_realFourierPacket _ _
  have hvd : ∀ x, spatialDivergence v x = 0 :=
    solenoidal_realFourierPacket (fun n _ => by rw [waveDot_conjugateVelocity, haDiv, map_zero])
  have has (p : ℕ) : Summable (fun n => waveWeight p n * ‖a n‖) :=
    summable_of_ne_finset_zero (s := E) fun n hn => by rw [ha n hn, norm_zero, mul_zero]
  have hcs (p : ℕ) : Summable (fun n => waveWeight p n * ‖c n‖) :=
    summable_of_ne_finset_zero (s := E) fun n hn => by rw [hc n hn, norm_zero, mul_zero]
  have haComplex (x : Space) (i : Fin 3) : velocityFourierSeries a x i = (v x i : ℂ) :=
    velocityFourierSeries_eq_realFourierPacket E a ha haReal x i
  have hcComplex (x : Space) (i : Fin 3) : velocityFourierSeries c x i = (w x i : ℂ) :=
    velocityFourierSeries_eq_realFourierPacket E c hc hcReal x i
  have hpartial (x : Space) (j i : Fin 3) :
      complexSpatialDerivative j (fun y => velocityFourierSeries c y i) x =
        (coordinateDerivative j (fun y => w y i) x : ℂ) := by
    rw [show (fun y => velocityFourierSeries c y i) = fun y => (w y i : ℂ) from funext fun y => hcComplex y i]
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x (((smooth_velocity_component hw i).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : Space →L[ℝ] ℂ => L (basis j)) hd.fderiv
  let A := fullConvection a c
  have hAs : Summable (fun n => ‖A n‖) := by
    apply summable_of_ne_finset_zero (s := E + E)
    intro n hn
    have h (l : WaveVector) : convectionSummand n a c l = 0 := by
      by_cases hl : l ∈ E
      · have hnl : n - l ∉ E := fun hnl => hn (Finset.mem_add.mpr ⟨l, hl, n - l, hnl, by abel⟩)
        simp [convectionSummand, hc _ hnl]
      · simp [convectionSummand, ha _ hl]
    simp [A, fullConvection, h]
  let adv := transportVelocity v w
  have hadv (x : Space) : velocityFourierSeries A x = complexifyVelocity (adv x) := by
    funext i
    change scalarFourierSeries (fun n => fullConvection a c n i) x = (adv x i : ℂ)
    rw [fullConvection_synthesis_advection has hcs haDiv]
    simp_rw [hpartial, haComplex]
    simp only [adv, transportVelocity, Complex.ofReal_sum, Complex.ofReal_mul]
  have hcoeff (n : WaveVector) : velocityFourierCoeff adv n = A n := by
    change periodicFourierCoeff (fun x => complexifyVelocity (adv x)) n = _
    rw [← show velocityFourierSeries A = (fun x => complexifyVelocity (adv x)) from funext hadv]
    exact periodicFourierCoeff_velocityFourierSeries hAs n
  have havp : PeriodicField adv := by
    intro x k
    funext i
    change (∑ j : Fin 3, v (x + basis k) j * coordinateDerivative j (fun y => w y i) (x + basis k)) = _
    exact Finset.sum_congr rfl fun j _ => by
      rw [hvp x k, periodic_coordinateDerivative ((smooth_velocity_component hw i).differentiable (by simp))
        (fun y l => congrFun (hwp y l) i) j x k]
  have hphys := cellIntegral_realFourierPacket_pair (continuous_transportVelocity hv hw) havp E
    (fun n => conjugateVelocity (c n))
  rw [show cellIntegral 0 (fun x => dotVelocity (w x) (adv x)) = 0 from
      cellIntegral_transport_work_zero hv hvp hvd hw hwp 0] at hphys
  calc
    _ = (∑ i : Fin 3, ∑ n ∈ E, (starRingEnd ℂ) (c n i) * fullProjectedConvection a c n i).re := by
      simp only [inner_periodicModeSynthesis_eq_sum, Complex.re_sum]
    _ = (∑ n ∈ E, ∑ i : Fin 3, (starRingEnd ℂ) (c n i) * lerayMode n (A n) i).re := by
      rw [Finset.sum_comm]
      rfl
    _ = (∑ n ∈ E, ∑ i : Fin 3, (starRingEnd ℂ) (c n i) * A n i).re := by
      congr 1
      exact Finset.sum_congr rfl fun n _ => sum_conj_mul_lerayMode n (A n) (c n) (hcDiv n)
    _ = ∑ i : Fin 3, (∑ n ∈ E, conjugateVelocity (c n) i * velocityFourierCoeff adv n i).re := by
      rw [Finset.sum_comm, Complex.re_sum]
      simp only [hcoeff, conjugateVelocity]
    _ = _ := hphys.symm

/-- Internal convection cancels in the real energy pairing for any finite
    Fourier section with Hermitian and solenoidal coefficients. -/
theorem re_inner_periodicModeSynthesis_projectedConvection_self_eq_zero (E : Finset WaveVector)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ E, c n = 0)
    (hreal : ∀ n, c (-n) = conjugateVelocity (c n)) (hdiv : ∀ n, waveDot n (c n) = 0) :
    (∑ i : Fin 3, (⟪periodicModeSynthesis E (fun n => c n i),
      periodicModeSynthesis E (fun n => fullProjectedConvection c c n i)⟫_ℂ).re) = 0 :=
  re_inner_periodicModeSynthesis_projectedTransport_eq_zero E c c hc hc hreal hreal hdiv hdiv

private theorem mem_periodicDyadicBandModes_neg (k : ℤ) (n : WaveVector) :
    -n ∈ periodicDyadicBandModes k ↔ n ∈ periodicDyadicBandModes k := by
  simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]

/-- Fourier coefficients of the operator with a Leray projection on each
    side of the real scalar anti-Wick localization. -/
noncomputable def periodicDyadicLerayLocalizedModes (E : Finset WaveVector)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : WaveVector → ComplexVelocity) (n : WaveVector) : ComplexVelocity :=
  if n ∈ E then lerayMode n (fun i => UnitAddTorus.mFourierCoeff
    (periodicDyadicAmbientAntiWick a ha ha₁ (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) n) else 0

theorem periodicDyadicLerayLocalizedModes_eq_full (K : Finset ℤ) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0) (c : WaveVector → ComplexVelocity) (n : WaveVector) :
    periodicDyadicLerayLocalizedModes E a ha ha₁ c n = lerayMode n (fun i => UnitAddTorus.mFourierCoeff
      (periodicDyadicAmbientAntiWick a ha ha₁ (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) n) := by
  unfold periodicDyadicLerayLocalizedModes
  split_ifs with hn
  · rfl
  · have hzero : (fun i => UnitAddTorus.mFourierCoeff
        (periodicDyadicAmbientAntiWick a ha ha₁ (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) n) = 0 := by
      funext i
      let f := periodicModeSynthesis E (fun m => lerayMode m (c m) i)
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      have h : Q f = periodicModeSynthesis E (fun m => UnitAddTorus.mFourierCoeff (Q f) m) :=
        periodicAmbientAntiWick_eq_finite_synthesis (fun k => periodicGaussianWindow (periodicDyadicScale k))
          periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
          (fun _ hm => tsum_periodicDyadicBandWeight_eq_one hm) a ha ha₁ (↑K : Set ℤ) haK E hE f
      change UnitAddTorus.mFourierCoeff (Q f) n = 0
      conv_lhs => rw [h]
      rw [mFourierCoeff_periodicModeSynthesis, if_neg hn]
    rw [hzero, lerayMode_zero]

theorem periodicDyadicLerayLocalizedModes_reflect (E : Finset WaveVector)
    (hE : ∀ n, -n ∈ E ↔ n ∈ E) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q)))
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, c (-n) = conjugateVelocity (c n)) (n : WaveVector) :
    periodicDyadicLerayLocalizedModes E a ha ha₁ c (-n) =
      conjugateVelocity (periodicDyadicLerayLocalizedModes E a ha ha₁ c n) := by
  unfold periodicDyadicLerayLocalizedModes
  simp only [hE n]
  by_cases hn : n ∈ E
  · rw [if_pos hn, if_pos hn, lerayMode_neg_mode, ← lerayMode_conjugate]
    congr 1
    funext i
    change UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁
      (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) (-n) =
        (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (periodicDyadicAmbientAntiWick a ha ha₁
          (periodicModeSynthesis E (fun m => lerayMode m (c m) i))) n)
    exact mFourierCoeff_periodicAmbientAntiWick_synthesis_reflect (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hm => tsum_periodicDyadicBandWeight_eq_one hm) (fun k m => by
        simp only [mFourierCoeff_periodicGaussianWindow (periodicDyadicScale_pos k), periodicGaussianCoeff,
          periodicGaussianProfile, frequencyMagnitude_neg, Complex.conj_ofReal])
      mem_periodicDyadicBandModes_neg (fun k m => by simp only [periodicDyadicBand, frequencyMagnitude_neg])
      a ha ha₁ haR E hE hE₀ (fun m => lerayMode m (c m) i)
      (fun m => congrFun (by rw [hc m, lerayMode_neg_mode, lerayMode_conjugate] :
        lerayMode (-m) (c (-m)) = conjugateVelocity (lerayMode m (c m))) i) (ne_of_mem_of_not_mem hn hE₀)
  · simp [hn]

/-- Internal nonlinear cancellation for the actual finite-section periodic
    Gaussian anti-Wick operator, with the Leray projection on both sides. -/
theorem re_inner_periodicDyadicLeray_internalConvection_eq_zero (E : Finset WaveVector)
    (hE : ∀ n, -n ∈ E ↔ n ∈ E) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q)))
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, c (-n) = conjugateVelocity (c n)) :
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ c
    (∑ i : Fin 3, (⟪periodicModeSynthesis E (fun n => v n i),
      periodicModeSynthesis E (fun n => fullProjectedConvection v v n i)⟫_ℂ).re) = 0 := by
  intro v
  refine re_inner_periodicModeSynthesis_projectedConvection_self_eq_zero E v ?_
    (periodicDyadicLerayLocalizedModes_reflect E hE hE₀ a ha ha₁ haR c hc) ?_
  · intro n hn
    simp [v, periodicDyadicLerayLocalizedModes, hn]
  · intro n
    simp only [v, periodicDyadicLerayLocalizedModes]
    split_ifs <;> simp

/-- After the internal term cancels, the signed nonlinear work is the sum
    of the two mixed pairings with the localization difference in an input
    slot. -/
theorem re_inner_periodicDyadicLeray_convection_eq_mixed (E : Finset WaveVector)
    (hE : ∀ n, -n ∈ E ↔ n ∈ E) (hE₀ : (0 : WaveVector) ∉ E)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q)))
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, c (-n) = conjugateVelocity (c n))
    (hcSum : Summable (fun n => ‖c n‖)) :
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ c
    let work (f g : WaveVector → ComplexVelocity) := ∑ i : Fin 3,
      (⟪periodicModeSynthesis E (fun n => v n i),
        periodicModeSynthesis E (fun n => fullProjectedConvection f g n i)⟫_ℂ).re
    work c c = work (c - v) c + work v (c - v) := by
  intro v work
  have hvSum : Summable (fun n => ‖v n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by
    simp [v, periodicDyadicLerayLocalizedModes, hn]
  have hsplit (n : WaveVector) : fullProjectedConvection c c n =
      fullProjectedConvection v v n +
      (fullProjectedConvection (c - v) c n + fullProjectedConvection v (c - v) n) := by
    rw [← fullProjectedConvection_diag_sub hcSum hvSum n]
    abel
  have hzero : work v v = 0 := re_inner_periodicDyadicLeray_internalConvection_eq_zero E hE hE₀ a ha ha₁ haR c hc
  have hwork : work c c = work v v + (work (c - v) c + work v (c - v)) := by
    simp only [work, inner_periodicModeSynthesis_eq_sum, hsplit, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, Complex.add_re]
  rw [hwork, hzero, zero_add]

/-- Pair each shoulder with its reflection in the frequency variable. -/
noncomputable def periodicPairedSoftUnionMask {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) (A L : ℝ) : PeriodicFramePhase → ℝ :=
  periodicSoftUnionMask K (fun k => (H k).product (Finset.univ : Finset Bool))
    (fun k i z => ρ k i.1 (z.1, if i.2 then -z.2 else z.2)) A L

theorem periodicPairedSoftUnionMask_reflect {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) (A L : ℝ) (k : ℤ) (x : PacketTorus) (q : WaveVector) :
    periodicPairedSoftUnionMask K H ρ A L (k, (x, -q)) = periodicPairedSoftUnionMask K H ρ A L (k, (x, q)) := by
  simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask]
  split_ifs
  · let reflect : ι × Bool ≃ ι × Bool :=
      { toFun := fun i => (i.1, !i.2)
        invFun := fun i => (i.1, !i.2)
        left_inv := by rintro ⟨i, b⟩; cases b <;> rfl
        right_inv := by rintro ⟨i, b⟩; cases b <;> rfl }
    have hsum : (∑ i ∈ (H k).product (Finset.univ : Finset Bool), A * Real.exp
        (-(ρ k i.1 (x, if i.2 then -(-q) else -q) / L))) =
        ∑ i ∈ (H k).product (Finset.univ : Finset Bool), A * Real.exp
          (-(ρ k i.1 (x, if i.2 then -q else q) / L)) := by
      apply Finset.sum_equiv reflect
      · intro i
        simp [Finset.mem_product, reflect]
      · rintro ⟨i, b⟩ _
        cases b <;> simp [reflect]
    simp only [softUnionMask, hsum]
  · rfl

theorem periodicPairedSoftUnionMask_measurable {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) (A L : ℝ)
    (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) : Measurable (periodicPairedSoftUnionMask K H ρ A L) := by
  apply measurable_from_prod_countable_right
  intro k
  by_cases hk : k ∈ K
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk]
    apply measurable_softUnionMask
    intro i hi
    have h := hρ k hk i.1 (Finset.mem_product.mp hi).1
    have hmap : Measurable (fun z : PacketTorus × WaveVector => (z.1, if i.2 then -z.2 else z.2)) :=
      measurable_fst.prodMk ((measurable_of_countable (fun q : WaveVector => if i.2 then -q else q)).comp measurable_snd)
    exact measurable_const.mul (Real.continuous_exp.measurable.comp (((h.comp hmap).div_const L).neg))
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
    exact measurable_const

theorem periodicPairedSoftUnionMask_bounds {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L : ℝ} (hA : 0 ≤ A) (z : PeriodicFramePhase) :
    0 ≤ periodicPairedSoftUnionMask K H ρ A L z ∧ periodicPairedSoftUnionMask K H ρ A L z ≤ 1 := by
  by_cases hk : z.1 ∈ K
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk]
    exact softUnionMask_bounds ((H z.1).product (Finset.univ : Finset Bool))
      (fun i (y : PacketTorus × WaveVector) => A * Real.exp (-(ρ z.1 i.1 (y.1, if i.2 then -y.2 else y.2) / L)))
      z.2 (fun _ _ => mul_nonneg hA (Real.exp_nonneg _))
  · simp [periodicPairedSoftUnionMask, periodicSoftUnionMask, hk]

theorem periodicPairedSoftUnionMask_abs_le_one {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L : ℝ} (hA : 0 ≤ A) (z : PeriodicFramePhase) :
    |periodicPairedSoftUnionMask K H ρ A L z| ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := periodicPairedSoftUnionMask_bounds K H ρ (L := L) hA z
  rwa [abs_of_nonneg h₀]

/-- A single retained reflected label bounds the deficit on its core. -/
theorem one_sub_periodicPairedSoftUnionMask_le_core {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L cIn : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (z : PeriodicFramePhase) (hk : z.1 ∈ K) {i : ι} (hi : i ∈ H z.1) (b : Bool)
    (hρ : ρ z.1 i (z.2.1, if b then -z.2.2 else z.2.2) ≤ cIn * L) :
    1 - periodicPairedSoftUnionMask K H ρ A L z ≤ Real.exp (-(A * Real.exp (-cIn))) := by
  simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk]
  exact one_sub_softUnionMask_le_core ((H z.1).product (Finset.univ : Finset Bool))
    (fun j (w : PacketTorus × WaveVector) => ρ z.1 j.1 (w.1, if j.2 then -w.2 else w.2))
    z.2 hA hL (h := (i, b)) (Finset.mem_product.mpr ⟨hi, Finset.mem_univ b⟩) hρ

/-- The exterior profile bound pays for the complete reflected list. -/
theorem periodicPairedSoftUnionMask_le_exterior {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L cOut : ℝ} {N : ℕ} (hA : 0 ≤ A) (z : PeriodicFramePhase)
    (hcount : z.1 ∈ K → ((H z.1).product (Finset.univ : Finset Bool)).card ≤ N)
    (hρ : z.1 ∈ K → ∀ i ∈ H z.1, ∀ b : Bool,
      cOut * A + Real.log (2 + A * (N : ℝ)) ≤ ρ z.1 i (z.2.1, if b then -z.2.2 else z.2.2) / L) :
    periodicPairedSoftUnionMask K H ρ A L z ≤ Real.exp (-(cOut * A)) := by
  by_cases hk : z.1 ∈ K
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk]
    simpa only [neg_mul] using softUnionMask_le_exterior ((H z.1).product (Finset.univ : Finset Bool))
      (fun j (w : PacketTorus × WaveVector) => ρ z.1 j.1 (w.1, if j.2 then -w.2 else w.2))
      z.2 hA (hcount hk) (fun j hj => hρ hk j.1 (Finset.mem_product.mp hj).1 j.2)
  · simpa only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk] using Real.exp_nonneg (-(cOut * A))

private theorem periodicPacketDistance_frequency_reflect (R : ℝ) (z w : PacketTorus × WaveVector) :
    periodicPacketDistance R (z.1, -z.2) (w.1, -w.2) = periodicPacketDistance R z w := by
  simp only [periodicPacketDistance, show -z.2 - -w.2 = -(z.2 - w.2) by abel, frequencyMagnitude_neg]

/-- The conjugate pairing keeps the relative derivative and collar comparison
    constants that enter the diffusion estimate. -/
theorem periodicPairedSoftUnionMask_diffusion_data {ι : Type*} (K : Finset ℤ) (H : ℤ → Finset ι)
    (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L B J : ℝ} (hA : 0 ≤ A) (hL : 0 < L)
    (hB : 0 ≤ B) (hJ : 0 ≤ J)
    (hρ : ∀ k ∈ K, ∀ i ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k i (torusPoint x, q)))
    (hgrad : ∀ k ∈ K, ∀ i ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
      |fderiv ℝ (fun y : Space => ρ k i (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k)
    (hvar : ∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
      ∀ i ∈ H k, ρ k i w - ρ k i z ≤ J * L) :
    let a := periodicPairedSoftUnionMask K H ρ A L
    Measurable a ∧ (∀ z, 0 ≤ a z ∧ a z ≤ 1) ∧ (∀ k ∉ K, ∀ z, a (k, z) = 0) ∧
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        Real.sqrt (a (k, z)) ≤ Real.sqrt (Real.exp J) * Real.sqrt (a (k, w))) ∧
      ∃ M : ℝ, ∃ b : Fin 3 → PeriodicFramePhase → ℝ,
        (∀ j, Measurable (b j)) ∧ (∀ j z, |b j z| ≤ 1) ∧
        (∀ j, PeriodicMaskDerivative a (b j) j M) ∧ (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) ∧
        (∀ j z, |M * b j z| ≤ B / L * periodicDyadicScale z.1 * a z) := by
  apply periodicSoftUnionMask_diffusion_data K (fun k => (H k).product (Finset.univ : Finset Bool))
    (fun k i z => ρ k i.1 (z.1, if i.2 then -z.2 else z.2)) hA hL hB hJ
  · intro k hk i hi q
    exact hρ k hk i.1 (Finset.mem_product.mp hi).1 (if i.2 then -q else q)
  · intro k hk i hi j q x
    exact hgrad k hk i.1 (Finset.mem_product.mp hi).1 j (if i.2 then -q else q) x
  · intro k hk z w hzw i hi
    rcases i with ⟨i, b⟩
    have hi' := (Finset.mem_product.mp hi).1
    have hreflect : periodicPacketDistance (periodicDyadicScale k) (z.1, -z.2) (w.1, -w.2) < L := by
      simpa only [periodicPacketDistance_frequency_reflect] using hzw
    cases b
    · simpa using hvar k hk z w hzw i hi'
    · exact hvar k hk (z.1, -z.2) (w.1, -w.2) hreflect i hi'

/-- The conjugate-paired soft union satisfies the reality condition in the
    nonlinear cancellation, with the same componentwise packet localization. -/
theorem re_inner_periodicPairedSoftUnion_internalConvection_eq_zero {ι : Type*} (K : Finset ℤ)
    (E : Finset WaveVector) (hE : ∀ n, -n ∈ E ↔ n ∈ E) (hE₀ : (0 : WaveVector) ∉ E)
    (H : ℤ → Finset ι) (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ) {A L : ℝ} (hA : 0 ≤ A)
    (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i))
    (c : WaveVector → ComplexVelocity) (hc : ∀ n, c (-n) = conjugateVelocity (c n)) :
    let a := periodicPairedSoftUnionMask K H ρ A L
    let v := periodicDyadicLerayLocalizedModes E a (periodicPairedSoftUnionMask_measurable K H ρ A L hρ)
      (periodicPairedSoftUnionMask_abs_le_one K H ρ hA) c
    (∑ i : Fin 3, (⟪periodicModeSynthesis E (fun n => v n i),
      periodicModeSynthesis E (fun n => fullProjectedConvection v v n i)⟫_ℂ).re) = 0 :=
  re_inner_periodicDyadicLeray_internalConvection_eq_zero E hE hE₀ _ _ _
    (periodicPairedSoftUnionMask_reflect K H ρ A L) c hc

end NavierStokes
