import PeriodicRecurrentBlockPayment
import PeriodicRecurrentFloorWork

/-!
# Recurrent block with a spectral exit

Only input events wholly covered by the recurrent shell range enter the
static trace hull. A charged event that needs another shell leaves the
queue with its reset or earlier crossing certificate.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Register" => Finset FloorTaylorEvent

/-- Padding the retained test leaves the static mask energy unchanged. -/
theorem PeriodicRetainedTransitionTest.maskEnergy_pad
    {K : Finset ℤ} {N : ℕ} {E E' : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (hEE' : E ⊆ E') (hE'₀ : (0 : WaveVector) ∉ E')
    (u : Velocity) (t : ℝ) :
    (test.pad hEE' hE'₀).maskEnergy u t = test.maskEnergy u t := by
  simp only [PeriodicRetainedTransitionTest.maskEnergy, PeriodicRetainedTransitionTest.pad]
  exact Finset.sum_congr rfl fun i _ => congrArg Complex.re
    (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding K E E' hEE' test.zeroNotMem hE'₀
      test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported _).symm

/-- Padding also preserves the viscous form of the fixed mask. -/
theorem PeriodicRetainedTransitionTest.maskDissipation_pad
    {K : Finset ℤ} {N : ℕ} {E E' : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (hEE' : E ⊆ E') (hE'₀ : (0 : WaveVector) ∉ E')
    (u : Velocity) (r q : ℝ) :
    (test.pad hEE' hE'₀).maskDissipation u r q = test.maskDissipation u r q := by
  simp only [PeriodicRetainedTransitionTest.maskDissipation, PeriodicRetainedTransitionTest.pad,
    periodicSpectralDerivative_synthesis]
  apply intervalIntegral.integral_congr
  intro t _
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg Complex.re
    (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding K E E' hEE' test.zeroNotMem hE'₀
      test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported _).symm

/-- The actual retained input cutoff leaves the mask energy unchanged
    if it contains the bands used by that mask. -/
theorem SolvesOn.retainedTransition_cutEnergy_eq
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L)
    (hKD : ∀ k ∈ K, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N E) :
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let f := periodicSolenoidalSectionSignal E test.zeroNotMem d
    let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
    (∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re) = test.maskEnergy u t := by
  classical
  intro D d f Q
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hD₀ : (0 : WaveVector) ∉ D := fun h => test.zeroNotMem (hDE h)
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have hF (i : Fin 3) : (f i : PeriodicSignalL2) =
      periodicModeSynthesis D (fun n => velocityFourierCoeff (fun x => u (x, t)) n i) := by
    dsimp only [f]
    rw [periodicSolenoidalSectionSignal_eq_on_support hD₀ test.zeroNotMem hDE d
      (fun n hn => if_neg hn) i]
    change periodicModeSynthesis D (fun n => lerayMode n (d n) i) = _
    unfold periodicModeSynthesis
    exact Finset.sum_congr rfl fun n hn => by
      simp only [d, if_pos hn, lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hw n)]
  unfold PeriodicRetainedTransitionTest.maskEnergy
  apply Finset.sum_congr rfl
  intro i _
  rw [hF]
  exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding K D E hDE hD₀ test.zeroNotMem
    hKD test.mask test.maskMeasurable test.maskBound test.maskSupported _)

/-- The recorded input cluster consists of packets that each need a band
    below the floor or above the upper scale of the recurrent hull. -/
def EarlierOutsideRootBandInputEvent (labels : Finset OwnershipInputPacketIndex) (records : Register)
    (power : Finset OwnershipInputPacketIndex → ℝ) (inputModes : Finset WaveVector)
    (r frontier floor upper q : ℝ) : Prop :=
  ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, (ownershipInputPacketModes j ∩ inputModes).Nonempty) ∧
    (frontier ≤ power P ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) ∧
    ∀ j ∈ P, ∃ n ∈ inputModes ∩ ownershipInputPacketModes j,
      ∃ k : ℤ, n ∈ periodicDyadicBandModes k ∧ (periodicDyadicScale k < floor ∨ upper < 4 * periodicDyadicScale k)

private theorem ownershipInputPacketModes_one_side_of_outside_band
    {floor upper : ℝ} {j : OwnershipInputPacketIndex} {n : WaveVector} {k : ℤ}
    (hn : n ∈ ownershipInputPacketModes j) (hk : n ∈ periodicDyadicBandModes k)
    (hout : periodicDyadicScale k < floor ∨ upper < 4 * periodicDyadicScale k) :
    (∀ m ∈ ownershipInputPacketModes j, frequencyMagnitude m < 8 * floor) ∨
    (∀ m ∈ ownershipInputPacketModes j, upper < 8 * frequencyMagnitude m) := by
  obtain ⟨z | d, i⟩ := j
  · have hz : n = 0 := by simpa [ownershipInputPacketModes] using hn
    exact (periodicDyadicBandModes_zero_notMem k (hz ▸ hk)).elim
  change n ∈ periodicDyadicBandModes d.1 at hn
  change (∀ m ∈ periodicDyadicBandModes d.1, frequencyMagnitude m < 8 * floor) ∨
    (∀ m ∈ periodicDyadicBandModes d.1, upper < 8 * frequencyMagnitude m)
  have hd : (d.1 : ℤ) ≤ k + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (d.1 : ℤ) by omega)) hk hn
  have hd' : k ≤ (d.1 : ℤ) + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (d.1 : ℤ) + 2 ≤ k by omega)) hn hk
  have hdouble (l : ℤ) : periodicDyadicScale (l + 1) = 2 * periodicDyadicScale l := by
    simp [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  rcases hout with hlow | hhigh
  · left
    intro m hm
    have hscale := periodicDyadicScale_mono hd
    rw [hdouble] at hscale
    linarith only [hscale, hlow, (mem_periodicDyadicBandModes.mp hm).2]
  · right
    intro m hm
    have hscale := periodicDyadicScale_mono hd'
    rw [hdouble] at hscale
    linarith only [hscale, hhigh, (mem_periodicDyadicBandModes.mp hm).1]

/-- At least half the exit frontier lies in a cluster on one side of the
    shell range, allowing for overlap of adjacent dyadic bands. The cluster
    charges the reset or reaches its own first crossing before the exit. -/
theorem SolvesOn.exists_oneSided_input_cluster_of_band_exit
    {T ν r q frontier floor upper : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r < q) (hq : q < T)
    (hfrontier : 0 < frontier) {labels : Finset OwnershipInputPacketIndex} {records : Register}
    {inputModes : Finset WaveVector}
    (hrecords : ∀ e ∈ records, hu.ownershipInputClusterPower e.1 e.2 = frontier)
    (hexit : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P r)
      inputModes r frontier floor upper q) :
    ∃ P ⊆ labels, P.Nonempty ∧ (∀ j ∈ P, (ownershipInputPacketModes j ∩ inputModes).Nonempty) ∧
      ((∀ j ∈ P, ∀ n ∈ ownershipInputPacketModes j, frequencyMagnitude n < 8 * floor) ∨
        (∀ j ∈ P, ∀ n ∈ ownershipInputPacketModes j, upper < 8 * frequencyMagnitude n)) ∧
      (frontier / 2 ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q,
        hu.ownershipInputClusterPower P t = frontier / 2 ∧
        ∀ s ∈ Ico r t, hu.ownershipInputClusterPower P s < frontier / 2) := by
  classical
  obtain ⟨P, hP, _, hcontact, htime, hout⟩ := hexit
  obtain ⟨t, ht, hpow⟩ : ∃ t ∈ Ico r q, frontier ≤ hu.ownershipInputClusterPower P t := by
    rcases htime with hreset | ⟨t, ht, he⟩
    · exact ⟨r, ⟨le_rfl, hrq⟩, hreset⟩
    · exact ⟨t, ⟨ht.1.le, ht.2⟩, (hrecords (P, t) he).ge⟩
  let low := P.filter fun j => ∀ n ∈ ownershipInputPacketModes j, frequencyMagnitude n < 8 * floor
  let high := P \ low
  have hlow : low ⊆ P := Finset.filter_subset _ _
  have hhigh : high ⊆ P := Finset.sdiff_subset
  have hsum : hu.ownershipInputClusterPower high t + hu.ownershipInputClusterPower low t =
      hu.ownershipInputClusterPower P t := by
    unfold SolvesOn.ownershipInputClusterPower
    exact Finset.sum_sdiff hlow
  obtain ⟨S, hS, hside, hmass⟩ : ∃ S ⊆ P,
      ((∀ j ∈ S, ∀ n ∈ ownershipInputPacketModes j, frequencyMagnitude n < 8 * floor) ∨
        (∀ j ∈ S, ∀ n ∈ ownershipInputPacketModes j, upper < 8 * frequencyMagnitude n)) ∧
      frontier / 2 ≤ hu.ownershipInputClusterPower S t := by
    by_cases h : frontier / 2 ≤ hu.ownershipInputClusterPower low t
    · exact ⟨low, hlow, Or.inl (fun j hj => (Finset.mem_filter.mp hj).2), h⟩
    refine ⟨high, hhigh, Or.inr ?_, by linarith only [hsum, hpow, lt_of_not_ge h]⟩
    intro j hj
    obtain ⟨hjP, hjLow⟩ := Finset.mem_sdiff.mp hj
    obtain ⟨n, hn, k, hk, hband⟩ := hout j hjP
    exact (ownershipInputPacketModes_one_side_of_outside_band (Finset.mem_inter.mp hn).2 hk hband).resolve_left
      (fun hall => hjLow (Finset.mem_filter.mpr ⟨hjP, hall⟩))
  have hne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hmass
    linarith only [hfrontier, hmass]
  refine ⟨S, hS.trans hP, hne, fun j hj => hcontact j (hS hj), hside, ?_⟩
  by_cases hreset : frontier / 2 ≤ hu.ownershipInputClusterPower S r
  · exact Or.inl hreset
  have hcont := (hu.continuousOn_ownershipInputClusterPower hq S).mono (Icc_subset_Icc hr ht.2.le)
  obtain ⟨s, hs, hhit, hearly⟩ := exists_first_crossing ht.1 hcont (lt_of_not_ge hreset) hmass
  exact Or.inr ⟨s, ⟨hs.1, hs.2.trans_lt ht.2⟩, hhit, hearly⟩

/-- A Fourier detector supported on the complete bands of a cluster on
    one side of the recurrent shell range. -/
def OneSidedInputVelocityTest (labels : Finset OwnershipInputPacketIndex) (u : Velocity)
    (r q frontier floor upper cutoff : ℝ) (lower : ℝ := 0) : Prop :=
  ∃ P ⊆ labels, P.Nonempty ∧ ∃ t ∈ Ico r q, ∃ R > (0 : ℝ),
    let D := ownershipInputClusterModes P
    ((R = 8 * floor ∧ ∀ n ∈ D, frequencyMagnitude n < R) ∨
      (R = 4 * cutoff ∧ ∀ n ∈ D, upper < 8 * frequencyMagnitude n ∧ frequencyMagnitude n ≤ R)) ∧
    (∀ n ∈ D, lower ≤ frequencyMagnitude n) ∧
    frontier / 2 ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n ∧
    let c (s : ℝ) := velocityFourierCoeff (fun x => u (x, s))
    ∃ v : WaveVector → ComplexVelocity,
      (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧ (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) = 1 ∧
      Real.sqrt (frontier / 2) / R ≤ (periodicBandPairing D v (c t)).re ∧
      ∀ s ∈ Ico r t, ‖periodicBandPairing D v (c s)‖ < (periodicBandPairing D v (c t)).re

/-- On a fixed regular prefix, the gradient energy in a finite high-frequency
    set decays at any prescribed inverse power of its lower edge. -/
theorem SolvesOn.exists_high_bandGradient_decay_on_prefix {T ν b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hb : b < T) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ {R : ℝ}, 0 < R → ∀ D : Finset WaveVector,
      (∀ n ∈ D, R ≤ frequencyMagnitude n) →
      R ^ (2 * m) * (∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n) ≤ C := by
  obtain ⟨A, hA, hcoeff⟩ := (uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth
    hu.velocityPeriodic hb).uniform_moment (m + 1)
  let K := (4 * Real.pi) ^ (m + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨3 * K ^ 2 * A ^ 2, by positivity, ?_⟩
  intro t ht R hR D hD
  obtain ⟨hsum, hAcoeff⟩ := hcoeff t ht
  let c := velocityFourierCoeff (fun x => u (x, t))
  let a (n : WaveVector) := waveWeight (m + 1) n * ‖c n‖
  have ha (n : WaveVector) : 0 ≤ a n := mul_nonneg (waveWeight_nonneg _ _) (norm_nonneg _)
  have hsumA : ∑ n ∈ D, a n ≤ A := (hsum.sum_le_tsum D fun n _ => ha n).trans hAcoeff
  have hfreq (n : WaveVector) : frequencyMagnitude n ^ (m + 1) ≤ K * waveWeight (m + 1) n := by
    have hroot : Real.sqrt (waveLengthSq n) ≤ 2 * (1 + waveSize n) := by
      rw [← Real.sqrt_sq (show 0 ≤ 2 * (1 + waveSize n) by linarith [waveSize_nonneg n])]
      apply Real.sqrt_le_sqrt
      nlinarith [waveLengthSq_le_waveSize_sq n, waveSize_nonneg n, sq_nonneg (waveSize n)]
    have hmag : frequencyMagnitude n ≤ (4 * Real.pi) * (1 + waveSize n) := by
      unfold frequencyMagnitude
      linarith only [mul_le_mul_of_nonneg_left hroot (show 0 ≤ 2 * Real.pi by positivity)]
    unfold K waveWeight
    rw [← mul_pow]
    exact pow_le_pow_left₀ (frequencyMagnitude_nonneg n) hmag _
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ n ∈ D, 3 * K ^ 2 * (A * a n) := by
      apply Finset.sum_le_sum
      intro n hn
      have hanA := (Finset.single_le_sum (fun j _ => ha j) hn).trans hsumA
      have hmode (i : Fin 3) : R ^ m * frequencyMagnitude n * ‖c n i‖ ≤ K * a n := by
        have hcomponent : ‖c n i‖ ≤ ‖c n‖ :=
          (pi_norm_le_iff_of_nonneg (norm_nonneg (c n))).mp le_rfl i
        calc
          _ ≤ frequencyMagnitude n ^ m * frequencyMagnitude n * ‖c n‖ :=
            mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le (hD n hn) m)
              (frequencyMagnitude_nonneg n)) hcomponent (norm_nonneg _)
              (mul_nonneg (pow_nonneg (frequencyMagnitude_nonneg n) _) (frequencyMagnitude_nonneg n))
          _ ≤ K * a n := by
            rw [← pow_succ]
            exact (mul_le_mul_of_nonneg_right (hfreq n) (norm_nonneg _)).trans_eq (by dsimp only [a]; ring)
      unfold velocityModeEnergy
      simp only [Finset.mul_sum]
      calc
        _ ≤ ∑ _ : Fin 3, K ^ 2 * (A * a n) := by
          apply Finset.sum_le_sum
          intro i _
          change R ^ (2 * m) * (frequencyMagnitude n ^ 2 * ‖c n i‖ ^ 2) ≤ _
          rw [show 2 * m = m * 2 by omega, pow_mul, show
            (R ^ m) ^ 2 * (frequencyMagnitude n ^ 2 * ‖c n i‖ ^ 2) =
              (R ^ m * frequencyMagnitude n * ‖c n i‖) ^ 2 by ring]
          have hnonneg : 0 ≤ R ^ m * frequencyMagnitude n * ‖c n i‖ :=
            mul_nonneg (mul_nonneg (pow_nonneg hR.le _) (frequencyMagnitude_nonneg n)) (norm_nonneg _)
          exact (pow_le_pow_left₀ hnonneg (hmode i) 2).trans (by
            rw [mul_pow, pow_two (a n)]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hanA (ha n)) (sq_nonneg K))
        _ = 3 * K ^ 2 * (A * a n) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
    _ = 3 * K ^ 2 * (A * (∑ n ∈ D, a n)) := by simp only [Finset.mul_sum]
    _ ≤ _ := by
      rw [pow_two A]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsumA hA) (by positivity)

set_option maxHeartbeats 1600000 in
/-- A detector whose minimum frequency grows at least as the square
    root of the root scale eventually leaves any fixed regular prefix. -/
theorem SolvesOn.exists_scale_bandGradient_after_prefix_with_loss {T ν r b B charge testConstant ρ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T) (hcharge : 0 < charge) (htest : 0 < testConstant) (hρ : 0 < ρ)
    (loss : ℕ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale frontier t : ℝ}, r < s → s < T → Λ ≤ scale → r ≤ t →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      frontier = recurrentInputRegistryFrontier u r s (charge / 4 / scale)
        (testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 →
      ∀ D : Finset WaveVector, (∀ n ∈ D, ρ * Real.sqrt scale ≤ frequencyMagnitude n) →
      (frontier / 2) / scale ^ loss ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n →
      b < t := by
  let m : ℕ := 24 + loss
  obtain ⟨E, hE, hdecay⟩ := hu.exists_high_bandGradient_decay_on_prefix hb m
  let radiusFactor := 16 * max 1 B
  let normFactor := testConstant * radiusFactor ^ 5
  let μ := dissipationMeasure T ν 0 u
  let pay := (μ (Ioo r T)).toReal
  let budget := charge / 4 + pay / ν
  let lowerFactor := charge ^ 2 / (512 * normFactor ^ 2 * (T - r) * budget)
  let tailFactor := E / ρ ^ (2 * m)
  have hlenEnd : 0 < T - r := sub_pos.mpr hr.2
  have hpay₀ : 0 ≤ pay := ENNReal.toReal_nonneg
  have hnormFactor : 0 < normFactor := mul_pos htest (pow_pos (mul_pos (by norm_num) (lt_of_lt_of_le zero_lt_one (le_max_left _ _))) 5)
  have hbudget : 0 < budget := add_pos_of_pos_of_nonneg (by positivity) (div_nonneg hpay₀ hν.le)
  have hlowerFactor : 0 < lowerFactor := by dsimp only [lowerFactor]; positivity
  refine ⟨max 1 (tailFactor / lowerFactor + 1), le_max_left _ _, ?_⟩
  intro s scale frontier t hrs hs hscale hrt cut hcut hfront D hD hgrad
  by_contra! ht
  have hscale₁ : 1 ≤ scale := (le_max_left _ _).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale₁
  have hsqrt : Real.sqrt scale ≤ scale := by
    rw [Real.sqrt_le_left hscale₀.le]
    nlinarith only [mul_nonneg hscale₀.le (sub_nonneg.mpr hscale₁)]
  let M := testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5
  let minimum := charge / 4 / scale
  have hM : 0 < M := mul_pos htest (pow_pos (periodicDyadicScale_pos _) 5)
  have hmin : 0 < minimum := by dsimp only [minimum]; positivity
  have hminle : minimum ≤ charge / 4 := div_le_self (by positivity) hscale₁
  have hlen : 0 < s - r := sub_pos.mpr hrs
  have hlenT : s - r ≤ T - r := sub_le_sub_right hs.le r
  have hcap : periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ radiusFactor * scale ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hscale₀.le)
      (show 0 ≤ 64 * max 1 B by positivity)
    dsimp only [radiusFactor]
    nlinarith only [hcut.trans h]
  have hMcap : M ≤ normFactor * scale ^ 10 := calc
    _ ≤ testConstant * (radiusFactor * scale ^ 2) ^ 5 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (periodicDyadicScale_pos _).le hcap 5) htest.le
    _ = _ := by dsimp only [normFactor]; ring
  haveI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have hpay : (μ (Ioc r s)).toReal ≤ pay := by
    exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ ht => ⟨ht.1, ht.2.trans_lt hs⟩)
  have hfrontBound := hu.le_recurrentInputRegistryFrontier_of_dissipation_le hν hr.1 hrs.le hs hmin M hpay
  change frontier = recurrentInputRegistryFrontier u r s minimum M / 2 at hfront
  have hnum :
      (minimum / (2 * M * Real.sqrt (s - r))) ^ 2 / (2 * (minimum + pay / ν)) / 4 =
        charge ^ 2 / (512 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + pay / ν)) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hlen.le]
    have hW : 0 < minimum + pay / ν := add_pos_of_pos_of_nonneg hmin (div_nonneg hpay₀ hν.le)
    dsimp only [minimum]
    field_simp; ring
  have hden : 512 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + pay / ν) ≤
      512 * normFactor ^ 2 * (T - r) * budget * scale ^ 22 := calc
    _ ≤ 512 * scale ^ 2 * (normFactor * scale ^ 10) ^ 2 * (T - r) * budget := by
      have hWle : minimum + pay / ν ≤ budget := add_le_add hminle le_rfl
      gcongr
    _ = _ := by ring
  have hchargeScale : lowerFactor / scale ^ 22 ≤ frontier / 2 := by
    have h := div_le_div_of_nonneg_right hfrontBound (by norm_num : 0 ≤ (4 : ℝ))
    rw [hnum] at h
    calc
      _ = charge ^ 2 / (512 * normFactor ^ 2 * (T - r) * budget * scale ^ 22) := by dsimp only [lowerFactor]; rw [div_div]
      _ ≤ charge ^ 2 / (512 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + pay / ν)) :=
        div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
      _ ≤ frontier / 2 := h.trans_eq (by rw [hfront]; ring)
  let grad := ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n
  have htail := hdecay t ⟨hr.1.trans hrt, ht⟩ (R := ρ * Real.sqrt scale)
    (mul_pos hρ (Real.sqrt_pos.mpr hscale₀)) D hD
  have htail' : scale ^ m * grad ≤ tailFactor := by
    apply (le_div_iff₀ (pow_pos hρ (2 * m))).mpr
    have hpow : Real.sqrt scale ^ (2 * m) = scale ^ m := by
      rw [pow_mul, Real.sq_sqrt hscale₀.le]
    simpa only [grad, mul_pow, hpow, mul_assoc, mul_comm, mul_left_comm] using htail
  have hlarge : tailFactor < lowerFactor * scale ^ 2 := by
    have hstarter : tailFactor / lowerFactor < scale :=
      (lt_add_one _).trans_le ((le_max_right _ _).trans hscale)
    have hscaleSq : scale ≤ scale ^ 2 := by
      nlinarith only [mul_nonneg hscale₀.le (sub_nonneg.mpr hscale₁)]
    calc
      _ < scale * lowerFactor := (div_lt_iff₀ hlowerFactor).mp hstarter
      _ = lowerFactor * scale := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hscaleSq hlowerFactor.le
  have hscaled := (div_le_div_of_nonneg_right hchargeScale (pow_nonneg hscale₀.le loss)).trans hgrad
  rw [div_div, ← pow_add] at hscaled
  have hlow := (div_le_iff₀ (pow_pos hscale₀ (22 + loss))).mp hscaled
  have hcontr : lowerFactor * scale ^ 2 ≤ scale ^ m * grad := by
    calc
      _ ≤ (grad * scale ^ (22 + loss)) * scale ^ 2 := mul_le_mul_of_nonneg_right hlow (by positivity)
      _ = _ := by
        rw [show m = (22 + loss) + 2 by dsimp only [m]; omega, pow_add]
        ring
  exact hlarge.not_ge (hcontr.trans htail')

theorem SolvesOn.exists_scale_bandGradient_after_prefix {T ν r b B charge testConstant ρ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T) (hcharge : 0 < charge) (htest : 0 < testConstant) (hρ : 0 < ρ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale frontier t : ℝ}, r < s → s < T → Λ ≤ scale → r ≤ t →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      frontier = recurrentInputRegistryFrontier u r s (charge / 4 / scale)
        (testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 →
      ∀ D : Finset WaveVector, (∀ n ∈ D, ρ * Real.sqrt scale ≤ frequencyMagnitude n) →
      frontier / 2 ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n →
      b < t := by
  simpa only [pow_zero, div_one] using hu.exists_scale_bandGradient_after_prefix_with_loss
    (B := B) hν hr hb hcharge htest hρ 0

/-- The high side of the original band exit has a cutoff proportional
    to the root scale, so the same prefix estimate applies. -/
theorem SolvesOn.exists_scale_highBandExit_after_prefix {T ν r b B charge testConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T) (hB : 0 < B) (hcharge : 0 < charge) (htest : 0 < testConstant) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale frontier t : ℝ}, r < s → s < T → Λ ≤ scale → r ≤ t →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      frontier = recurrentInputRegistryFrontier u r s (charge / 4 / scale)
        (testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 →
      ∀ D : Finset WaveVector, (∀ n ∈ D, B * scale < 8 * frequencyMagnitude n) →
      frontier / 2 ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n →
      b < t := by
  obtain ⟨Λ, hΛ, hlate⟩ := hu.exists_scale_bandGradient_after_prefix (B := B) (ρ := B / 8)
    hν hr hb hcharge htest (div_pos hB (by norm_num))
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale frontier t hrs hs hscale hrt cut hcut hfront D hD hgrad
  have hscale₁ := hΛ.trans hscale
  have hscale₀ := zero_le_one.trans hscale₁
  have hsqrt : Real.sqrt scale ≤ scale := by
    rw [Real.sqrt_le_left hscale₀]
    nlinarith only [mul_nonneg hscale₀ (sub_nonneg.mpr hscale₁)]
  refine hlate hrs hs hscale hrt cut hcut hfront D (fun n hn => ?_) hgrad
  exact (mul_le_mul_of_nonneg_left hsqrt (by positivity)).trans (by linarith only [hD n hn])

/-- A transport detector at the registry frontier eventually lies outside
    every fixed regular prefix. -/
theorem SolvesOn.exists_scale_floorTransportGradient_after_prefix_with_loss {T ν r b B charge ρ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T) (hcharge : 0 < charge) (hρ : 0 < ρ) (loss : ℕ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale t : ℝ}, r < s → s < T → Λ ≤ scale → r ≤ t →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      ∀ registry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cut + 3),
      ∀ D : Finset WaveVector, (∀ n ∈ D, ρ * Real.sqrt scale ≤ frequencyMagnitude n) →
      (registry.frontier / 2) / scale ^ loss ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n →
      b < t := by
  let C := hu.floorTransportTestConstant
  have hC : 0 < C := hu.floorTransportTestConstant_pos hν.le
  obtain ⟨Λ, hΛ, hlate⟩ := hu.exists_scale_bandGradient_after_prefix_with_loss
    (B := B) (charge := charge / 8) (testConstant := 2 * C) hν hr hb (by positivity) (by positivity) hρ loss
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale t hrs hs hscale hrt cut hcut registry D hD hgrad
  let chargeMin := (charge / 8) / 4 / scale
  let bound := registry.bound
  let frontier := recurrentInputRegistryFrontier u r s chargeMin (2 * bound) / 2
  have hchargeMin : chargeMin = (charge / 16 / scale) / 2 := by dsimp only [chargeMin]; ring
  have hfrontier : frontier = recurrentInputRegistryFrontier u r s (charge / 16 / scale / 2) bound / 8 := by
    dsimp only [frontier]
    rw [hchargeMin, recurrentInputRegistryFrontier, recurrentInputRegistryFrontier]
    simp only [div_eq_mul_inv, mul_inv_rev, mul_pow]
    ring
  have hcompare : frontier / 2 ≤ registry.frontier / 2 := by
    rw [hfrontier, show recurrentInputRegistryFrontier u r s (charge / 16 / scale / 2) bound =
        3 * registry.frontier by rw [registry.frontier_eq]; dsimp only [bound]; ring]
    linarith only [registry.frontier_pos]
  have hscale₀ := zero_le_one.trans (hΛ.trans hscale)
  have hgrad' := (div_le_div_of_nonneg_right hcompare (pow_nonneg hscale₀ loss)).trans hgrad
  refine hlate hrs hs hscale hrt cut hcut ?_ D hD hgrad'
  dsimp only [frontier, chargeMin, bound]
  rw [registry.bound_eq, mul_assoc]

theorem SolvesOn.exists_scale_floorTransportGradient_after_prefix {T ν r b B charge ρ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T) (hcharge : 0 < charge) (hρ : 0 < ρ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale t : ℝ}, r < s → s < T → Λ ≤ scale → r ≤ t →
      ∀ cut : ℕ, 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      ∀ registry : RetainedFloorTransportRegistry hu r s (charge / 16 / scale) (cut + 3),
      ∀ D : Finset WaveVector, (∀ n ∈ D, ρ * Real.sqrt scale ≤ frequencyMagnitude n) →
      registry.frontier / 2 ≤ ∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n →
      b < t := by
  simpa only [pow_zero, div_one] using
    hu.exists_scale_floorTransportGradient_after_prefix_with_loss (B := B) hν hr hb hcharge hρ 0

/-- A cluster from the spectral exit yields a normalized solenoidal velocity
    test. Below the floor the frequency cost is eight times the floor.
    Above the shell range it is four times the retained input cutoff. -/
theorem SolvesOn.exists_oneSided_velocity_test_of_band_exit_with_lower
    {T ν r q frontier floor upper cutoff lower : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r < q) (hq : q < T)
    (hfrontier : 0 < frontier) (hcutoff : 0 < cutoff)
    {labels : Finset OwnershipInputPacketIndex} {records : Register} {inputModes : Finset WaveVector}
    (hcut : inputModes ⊆ annularCutoffModes cutoff)
    (hlower : ∀ j : OwnershipInputPacketIndex, (ownershipInputPacketModes j ∩ inputModes).Nonempty →
      ∀ n ∈ ownershipInputPacketModes j, lower ≤ frequencyMagnitude n)
    (hrecords : ∀ e ∈ records, hu.ownershipInputClusterPower e.1 e.2 = frontier)
    (hexit : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P r)
      inputModes r frontier floor upper q) :
    OneSidedInputVelocityTest labels u r q frontier floor upper cutoff lower := by
  classical
  obtain ⟨P, hP, hne, hcontact, hside, htime⟩ :=
    hu.exists_oneSided_input_cluster_of_band_exit hr hrq hq hfrontier hrecords hexit
  let D := ownershipInputClusterModes P
  obtain ⟨t, ht, htPower, hprior⟩ : ∃ t ∈ Ico r q, frontier / 2 ≤ hu.ownershipInputClusterPower P t ∧
      ∀ s ∈ Ico r t, hu.ownershipInputClusterPower P s < hu.ownershipInputClusterPower P t := by
    rcases htime with hreset | ⟨t, ht, hhit, hearly⟩
    · exact ⟨r, ⟨le_rfl, hrq⟩, hreset, fun _ hs => (hs.1.not_gt hs.2).elim⟩
    · exact ⟨t, ⟨ht.1.le, ht.2⟩, hhit.ge, fun s hs => (hearly s hs).trans_eq hhit.symm⟩
  obtain ⟨R, hR, hsupport, hbound⟩ : ∃ R > (0 : ℝ),
      ((R = 8 * floor ∧ ∀ n ∈ D, frequencyMagnitude n < R) ∨
        (R = 4 * cutoff ∧ ∀ n ∈ D, upper < 8 * frequencyMagnitude n ∧ frequencyMagnitude n ≤ R)) ∧
      ∀ n ∈ D, frequencyMagnitude n ≤ R := by
    rcases hside with hlow | hhigh
    · obtain ⟨j, hj⟩ := hne
      obtain ⟨n, hn⟩ := hcontact j hj
      have hR₀ := (frequencyMagnitude_nonneg n).trans_lt (hlow j hj n (Finset.mem_inter.mp hn).1)
      have hDlow (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n < 8 * floor := by
        obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
        exact hlow j hj n hn
      exact ⟨8 * floor, hR₀, Or.inl ⟨rfl, hDlow⟩, fun n hn => (hDlow n hn).le⟩
    have hDhigh (n : WaveVector) (hn : n ∈ D) :
        upper < 8 * frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * cutoff := by
      obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
      have hoverlap : (ownershipInputPacketModes j ∩ annularCutoffModes cutoff).Nonempty := by
        obtain ⟨m, hm⟩ := hcontact j hj
        exact ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, hcut (Finset.mem_inter.mp hm).2⟩⟩
      exact ⟨hhigh j hj n hn, ownershipInputPacket_frequency_le_of_cutoff_overlap hoverlap hn⟩
    exact ⟨4 * cutoff, by positivity, Or.inr ⟨rfl, hDhigh⟩, fun n hn => (hDhigh n hn).2⟩
  have hpower₀ := (half_pos hfrontier).trans_le htPower
  obtain ⟨v, hvSupport, hvSolenoidal, hvUnit, hvHit, hvPrior⟩ :=
    hu.exists_velocity_test_at_input_cluster_first_crossing hr ht.1 (ht.2.trans hq) hpower₀ hR P hbound rfl hprior
  have hgrad := htPower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans ht.1, ht.2.trans hq⟩ P)
  have hDlower (n : WaveVector) (hn : n ∈ D) : lower ≤ frequencyMagnitude n := by
    obtain ⟨j, hj, hn⟩ := Finset.mem_biUnion.mp hn
    exact hlower j (hcontact j hj) n hn
  refine ⟨P, hP, hne, t, ht, R, hR, hsupport, hDlower, hgrad, v, hvSupport, hvSolenoidal, hvUnit, ?_, hvPrior⟩
  exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt htPower) hR.le).trans hvHit

theorem SolvesOn.exists_oneSided_velocity_test_of_band_exit
    {T ν r q frontier floor upper cutoff : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrq : r < q) (hq : q < T)
    (hfrontier : 0 < frontier) (hcutoff : 0 < cutoff)
    {labels : Finset OwnershipInputPacketIndex} {records : Register} {inputModes : Finset WaveVector}
    (hcut : inputModes ⊆ annularCutoffModes cutoff)
    (hrecords : ∀ e ∈ records, hu.ownershipInputClusterPower e.1 e.2 = frontier)
    (hexit : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P r)
      inputModes r frontier floor upper q) :
    OneSidedInputVelocityTest labels u r q frontier floor upper cutoff :=
  hu.exists_oneSided_velocity_test_of_band_exit_with_lower hr hrq hq hfrontier hcutoff hcut
    (fun _ _ n _ => frequencyMagnitude_nonneg n) hrecords hexit

/-- Retain the labels whose input cut is supported on the chosen shells. -/
noncomputable def bandAdmittedLabels (labels : Finset OwnershipInputPacketIndex) (K : Finset ℤ)
    (inputModes : Finset WaveVector) : Finset OwnershipInputPacketIndex := by
  classical
  exact labels.filter fun j => ∀ n ∈ inputModes ∩ ownershipInputPacketModes j,
    ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K

/-- An unadmitted packet in the finite cut needs a band outside the
    fixed shell range. Its actual input crossing is preserved. -/
theorem EarlierUnadmittedInputEvent.outside_root_band
    {labels : Finset OwnershipInputPacketIndex} {records : Register} {K : Finset ℤ}
    {D : Finset WaveVector} {power : Finset OwnershipInputPacketIndex → ℝ} {r frontier floor upper q : ℝ}
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (h : EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels K D) records power D r frontier q) :
    EarlierOutsideRootBandInputEvent labels records power D r frontier floor upper q := by
  classical
  obtain ⟨P, hP, hne, hcontact, hrecord, hout⟩ := h
  refine ⟨P, hP, hne, hcontact, hrecord, ?_⟩
  intro j hj
  have hbad : ∃ n ∈ D ∩ ownershipInputPacketModes j, ∃ k : ℤ, n ∈ periodicDyadicBandModes k ∧ k ∉ K := by
    by_contra! h
    exact hout j hj (Finset.mem_filter.mpr ⟨hP hj, h⟩)
  obtain ⟨n, hn, k, hk, hkK⟩ := hbad
  have hk₀ : 0 < k := lt_of_not_ge fun h => by
    rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hk
    exact Finset.notMem_empty _ hk
  refine ⟨n, hn, k, hk, ?_⟩
  by_contra! h
  exact hkK ((hK k).mpr ⟨hk₀, h⟩)

/-- First-hit and reset records whose above-floor packet profiles fit
    the fixed shell range of the hull. -/
noncomputable def RetainedAboveFloorRegistry.admittedEvents
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    (K : Finset ℤ) (E : Finset WaveVector) : Finset FloorTaylorEvent :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let admitted := bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K D
  floorTaylorQueueEvents admitted (admittedQueueRecords registry.records admitted) r registry.frontier
    (fun P => hu.ownershipInputClusterPower P r)

open scoped Classical in
set_option maxHeartbeats 2400000 in
/-- A recovered cluster carrying twice the frontier yields either a fresh
    admitted record or a crossing of a cluster made of excluded packets. -/
theorem split_recovered_input_cluster
    {T ν r s frontier v t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (labels P : Finset OwnershipInputPacketIndex)
    (records active : Register) (K : Finset ℤ) (D : Finset WaveVector)
    (hfrontier : 0 < frontier) (hrv : r ≤ v) (hvt : v < t) (hts : t ≤ s)
    (hrecordOf : ∀ R ⊆ labels, ∀ z ∈ Ioc r s,
      hu.ownershipInputClusterPower R r < frontier → frontier ≤ hu.ownershipInputClusterPower R z →
      ∃ w ∈ Ioc r z, (R, w) ∈ records)
    (hP : P ⊆ labels) (hpower : 2 * frontier ≤ hu.ownershipInputClusterPower P v) :
    let admitted := bandAdmittedLabels labels K D
    (∀ j ∈ P, j ∉ floorTaylorQueueMarks active ∩ admitted ∧ (ownershipInputPacketModes j ∩ D).Nonempty) →
    (∃ e ∈ floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier
        (fun R => hu.ownershipInputClusterPower R r), e.1.Nonempty ∧
      (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
      (e.2 = r ∨ e.2 ∈ Ioc r v) ∧ active.card < (insert e active).card) ∨
    EarlierUnadmittedInputEvent labels admitted records (fun R => hu.ownershipInputClusterPower R r) D r frontier t := by
  classical
  intro admitted hcontact
  have hevent (R : Finset OwnershipInputPacketIndex) (hR : R ⊆ P)
      (hlevel : frontier ≤ hu.ownershipInputClusterPower R v) :
      R.Nonempty ∧ (frontier ≤ hu.ownershipInputClusterPower R r ∨
        ∃ w ∈ Ioc r v, (R, w) ∈ records) := by
    constructor
    · by_contra! hz
      rw [hz, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hlevel
      exact hfrontier.not_ge hlevel
    · by_cases hreset : frontier ≤ hu.ownershipInputClusterPower R r
      · exact Or.inl hreset
      · have hrv' : r < v := hrv.lt_of_ne fun h => hreset (by simpa only [h] using hlevel)
        exact Or.inr (hrecordOf R (hR.trans hP) v ⟨hrv', hvt.le.trans hts⟩ (lt_of_not_ge hreset) hlevel)
  let inside := P ∩ admitted
  let outside := P \ admitted
  have hInsideP : inside ⊆ P := Finset.inter_subset_left
  have hInsideA : inside ⊆ admitted := Finset.inter_subset_right
  have hOutsideP : outside ⊆ P := Finset.sdiff_subset
  by_cases hins : frontier ≤ hu.ownershipInputClusterPower inside v
  · left
    obtain ⟨hne, hwhen⟩ := hevent inside hInsideP hins
    have hnew (j : OwnershipInputPacketIndex) (hj : j ∈ inside) :
        j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ D).Nonempty := by
      obtain ⟨hmark, hmode⟩ := hcontact j (hInsideP hj)
      exact ⟨fun h => hmark (Finset.mem_inter.mpr ⟨h, hInsideA hj⟩), hmode⟩
    have hselect : ∃ w : ℝ, (inside, w) ∈ floorTaylorQueueEvents admitted
        (admittedQueueRecords records admitted) r frontier (fun R => hu.ownershipInputClusterPower R r) ∧
        (w = r ∨ w ∈ Ioc r v) := by
      rcases hwhen with hreset | ⟨w, hw, hrecord⟩
      · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨inside, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hInsideA, hreset⟩, rfl⟩), Or.inl rfl⟩
      · exact ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hrecord, hInsideA⟩), Or.inr hw⟩
    obtain ⟨w, hw, htime⟩ := hselect
    have hfresh : (inside, w) ∉ active := by
      intro ha
      obtain ⟨j, hj⟩ := hne
      exact (hnew j hj).1 (Finset.mem_biUnion.mpr ⟨(inside, w), ha, hj⟩)
    exact ⟨(inside, w), hw, hne, hnew, htime,
      by rw [Finset.card_insert_of_notMem hfresh]; exact Nat.lt_succ_self _⟩
  · right
    have heq : P \ inside = outside := by
      ext j
      simp only [inside, outside, Finset.mem_sdiff, Finset.mem_inter]
      tauto
    have hsplit : hu.ownershipInputClusterPower outside v + hu.ownershipInputClusterPower inside v =
        hu.ownershipInputClusterPower P v := by
      unfold SolvesOn.ownershipInputClusterPower
      rw [← heq, Finset.sum_sdiff hInsideP]
    have hout : frontier ≤ hu.ownershipInputClusterPower outside v :=
      by linarith only [hpower, hsplit, lt_of_not_ge hins]
    obtain ⟨hne, hwhen⟩ := hevent outside hOutsideP hout
    refine ⟨outside, hOutsideP.trans hP, hne, fun j hj => (hcontact j (hOutsideP hj)).2, ?_,
      fun j hj => (Finset.mem_sdiff.mp hj).2⟩
    exact hwhen.imp id (fun ⟨w, hw, hrecord⟩ =>
      ⟨w, ⟨hw.1, hw.2.trans_lt hvt⟩, hrecord⟩)

open scoped Classical in
/-- An above-floor crossing either inserts a fresh admissible record or
    gives an earlier input cluster from outside the admitted labels. -/
theorem RetainedAboveFloorRegistry.crossing_inserts_or_exits
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (active : Finset FloorTaylorEvent)
    (hretain : test.RetainsAboveFloorInputs M registry.deficit
      (floorTaylorQueueMarks active ∩ bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K
        ((retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n))))
    {q : ℝ} (hq : q ∈ Ioc r s) (hbad : charge < |test.highInputWork hu M r q|) :
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let labels := ownershipRegistryInputLabels registry.packets
    let admitted := bandAdmittedLabels labels K D
    ∃ t ∈ Ioo r q, |test.highInputWork hu M r t| = charge ∧
      (∀ v ∈ Ico r t, |test.highInputWork hu M r v| < charge) ∧
      ((∃ e ∈ registry.admittedEvents K E, e.1.Nonempty ∧
          (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
          (e.2 = r ∨ e.2 ∈ Ioc r (t - registry.input_gap)) ∧ active.card < (insert e active).card) ∨
        EarlierUnadmittedInputEvent labels admitted registry.records (fun P => hu.ownershipInputClusterPower P r)
          D r registry.frontier t) := by
  classical
  intro D labels admitted
  obtain ⟨t, ht, hhit, hfirst, _, _, _, P, hP, _, hcontact, ⟨v, hv, hpower⟩, _⟩ :=
    registry.first_unmarked_crossing test (floorTaylorQueueMarks active ∩ admitted) hretain hq hbad
  have hvt := hv.2.trans_lt (sub_lt_self _ registry.input_gap_pos)
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  rcases split_recovered_input_cluster labels P registry.records active K D registry.frontier_pos hv.1.le
    hvt (ht.2.le.trans hq.2) registry.record_of hP hpower hcontact with ⟨e, he, hne, hfresh, htime, hcard⟩ | hout
  · refine Or.inl ⟨e, he, hne, hfresh, htime.imp id ?_, hcard⟩
    exact fun h => ⟨h.1, h.2.trans hv.2⟩
  · exact Or.inr hout

theorem quarter_floor_le_frequencyMagnitude_of_high_packet {M : ℝ}
    {j : OwnershipInputPacketIndex} {n : WaveVector} (hM : 0 ≤ M)
    (hhigh : ∃ k ∈ ownershipInputPacketModes j, M < frequencyMagnitude k)
    (hn : n ∈ ownershipInputPacketModes j) :
    M / 4 ≤ frequencyMagnitude n := by
  obtain ⟨k, hkPacket, habove⟩ := hhigh
  obtain ⟨z | d, i⟩ := j
  · have hk₀ : k = 0 := by simpa [ownershipInputPacketModes] using hkPacket
    rw [hk₀, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at habove
    exact (hM.not_gt habove).elim
  · change k ∈ periodicDyadicBandModes (d.1 : ℤ) at hkPacket
    change n ∈ periodicDyadicBandModes (d.1 : ℤ) at hn
    linarith only [habove, (mem_periodicDyadicBandModes.mp hkPacket).2, (mem_periodicDyadicBandModes.mp hn).1]

private theorem oneSided_velocity_test_of_high_input_exit
    {T ν r M q floor upper frontier : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (labels : Finset OwnershipInputPacketIndex) (records : Register)
    {K : Finset ℤ} {E : Finset WaveVector} (hE₀ : (0 : WaveVector) ∉ E) (hM : 0 ≤ M)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) (hfrontier : 0 < frontier)
    (hrecords : ∀ e ∈ records, hu.ownershipInputClusterPower e.1 e.2 = frontier) :
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels K D) records (fun P => hu.ownershipInputClusterPower P r)
      D r frontier q →
    OneSidedInputVelocityTest labels u r q frontier floor upper (4 * periodicDyadicScale (N : ℤ)) (M / 4) := by
  intro D h
  refine hu.exists_oneSided_velocity_test_of_band_exit_with_lower hr hrq hq hfrontier
    (mul_pos (by norm_num) (periodicDyadicScale_pos _))
    ((Finset.filter_subset _ _).trans (retainedRegistryInputModes_subset_cutoff N E hE₀)) ?_
    hrecords (h.outside_root_band hK)
  intro j hj n hn
  obtain ⟨k, hk⟩ := hj
  obtain ⟨hkPacket, hkD⟩ := Finset.mem_inter.mp hk
  exact quarter_floor_le_frequencyMagnitude_of_high_packet hM ⟨k, hkPacket, (Finset.mem_filter.mp hkD).2⟩ hn

private noncomputable def floorTransportAdmittedEvents
    {T ν : ℝ} (K : Finset ℤ) (N : ℕ) (E : Finset WaveVector)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M r frontier : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (records : Register) : Register := by
  classical
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let admitted := bandAdmittedLabels (ownershipRegistryInputLabels packets) K D
  exact (floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier
    (fun P => hu.ownershipInputClusterPower P r)).filter
    (fun e => ∀ j ∈ e.1, (ownershipInputPacketModes j ∩ D).Nonempty)

/-- The transport records that can enter the current shell range. -/
noncomputable def RetainedFloorTransportRegistry.admittedEvents
    {T ν r s charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    (K : Finset ℤ) (E : Finset WaveVector) (M : ℝ) : Register :=
  floorTransportAdmittedEvents K N E hu M r registry.frontier registry.packets registry.records

theorem RetainedFloorTransportRegistry.admittedEvent_time_and_power
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {e : FloorTaylorEvent}
    (hrs : r ≤ s) (hM : 0 ≤ M) (he : e ∈ registry.admittedEvents K E M) :
    e.2 ∈ Icc r s ∧ registry.frontier ≤ hu.ownershipInputClusterPower e.1 e.2 ∧
      ∀ n ∈ ownershipInputClusterModes e.1, M / 4 ≤ frequencyMagnitude n := by
  classical
  obtain ⟨he, hcontact⟩ := Finset.mem_filter.mp he
  have hmin (n : WaveVector) (hn : n ∈ ownershipInputClusterModes e.1) : M / 4 ≤ frequencyMagnitude n := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨k, hk⟩ := hcontact j hj
    obtain ⟨hpacket, hhigh⟩ := Finset.mem_inter.mp hk
    exact quarter_floor_le_frequencyMagnitude_of_high_packet hM ⟨k, hpacket, (Finset.mem_filter.mp hhigh).2⟩ hnj
  rcases Finset.mem_union.mp he with hrecord | hreset
  · obtain ⟨_, ht, hpower, _⟩ := registry.records_first e (Finset.mem_filter.mp hrecord).1
    exact ⟨⟨ht.1.le, ht.2⟩, hpower.ge, hmin⟩
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hreset
    exact ⟨⟨le_rfl, hrs⟩, (Finset.mem_filter.mp hP).2, hmin⟩

/-- At a transport hit the recorded high inputs either fit the shell range
    or give a one-sided velocity test before the hit. An admissible event
    adds new labels or consists of labels already represented in the hull. -/
def PeriodicRetainedTransitionTest.FloorTransportAdmission
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ} (_test : PeriodicRetainedTransitionTest K N E L)
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (M floor upper r t gap frontier : ℝ) (packets : Finset OwnershipSpatialSourceIndex) (records active : Register) : Prop :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let events := floorTransportAdmittedEvents K N E hu M r frontier packets records
  (∃ e ∈ events, e.1.Nonempty ∧ (∀ j ∈ e.1, (ownershipInputPacketModes j ∩ D).Nonempty) ∧
    (e.2 = r ∨ e.2 ∈ Ioc r (t - gap)) ∧ frontier ≤ hu.ownershipInputClusterPower e.1 e.2 ∧
    (((∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active) ∧ active.card < (insert e active).card) ∨
      e.1 ⊆ floorTaylorQueueMarks active) ∧
    (∀ {γ : Type} (width : ℝ) (base : ℤ → Finset γ) (allEvents : Register),
      events ⊆ allEvents → active ⊆ allEvents →
      let H := floorTaylorCanonicalHull (K.image Int.toNat) width base floorTaylorEventPacketSeed allEvents (insert e active)
      ∀ j ∈ e.1, ∀ n ∈ D ∩ ownershipInputPacketModes j,
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H k).Nonempty)) ∨
  OneSidedInputVelocityTest (ownershipRegistryInputLabels packets) u r (t - gap / 2) frontier floor upper
    (4 * periodicDyadicScale (N : ℤ)) (M / 4)

set_option maxHeartbeats 2000000 in
/-- Split the recovered transport power among marked, new admissible, and
    unadmitted inputs. The same first hit and registry work for every
    active set, and inserting an admissible record covers its input bands. -/
theorem PeriodicRetainedTransitionTest.FloorTransportCrossing.admission
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν M floor upper r s q charge bound gap frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {test : PeriodicRetainedTransitionTest K N E L} {packets : Finset OwnershipSpatialSourceIndex} {records : Register}
    (hcross : test.FloorTransportCrossing hu M r q charge bound gap frontier packets records)
    (hM : 0 ≤ M) (hr : 0 ≤ r) (hqs : q ≤ s) (hs : s < T) (hgap : 0 < gap) (hfrontier : 0 < frontier)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (hrecords : ∀ e ∈ records, hu.ownershipInputClusterPower e.1 e.2 = frontier)
    (hrecordOf : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ v ∈ Ioc r s,
      hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P v →
      ∃ w ∈ Ioc r v, (P, w) ∈ records) :
    ∃ t ∈ Ioo r q, |test.floorTransportResidualWork M u r t| = charge ∧
      (∀ v ∈ Ico r t, |test.floorTransportResidualWork M u r v| < charge) ∧
      ∀ active : Register, test.FloorTransportAdmission hu M floor upper r t gap frontier packets records active := by
  classical
  obtain ⟨t, ht, hhit', hfirst', _, _, _, _, P, hP, _, hcontact', ⟨v, hv, hpower⟩, _⟩ := hcross
  have hhit : |test.floorTransportResidualWork M u r t| = charge := by
    simpa only [test.floorTransportUnmarkedWork_empty] using hhit'
  have hfirst : ∀ v ∈ Ico r t, |test.floorTransportResidualWork M u r v| < charge := by
    simpa only [test.floorTransportUnmarkedWork_empty] using hfirst'
  refine ⟨t, ht, hhit, hfirst, fun active => ?_⟩
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let labels := ownershipRegistryInputLabels packets
  let admitted := bandAdmittedLabels labels K D
  have hcontact (j : OwnershipInputPacketIndex) (hj : j ∈ P) : (ownershipInputPacketModes j ∩ D).Nonempty :=
    (hcontact' j hj).1
  let events := floorTransportAdmittedEvents K N E hu M r frontier packets records
  let queueEvents := floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier
    (fun P => hu.ownershipInputClusterPower P r)
  let already := P ∩ (floorTaylorQueueMarks active ∩ admitted)
  let unused := P \ already
  let before := t - gap / 2
  have hvBefore : v < before := hv.2.trans_lt (by dsimp only [before]; linarith only [hgap])
  have hbBefore : before < t := by dsimp only [before]; linarith only [hgap]
  have htS : t ≤ s := ht.2.le.trans hqs
  have hbeforeS : before ≤ s := hbBefore.le.trans htS
  have hA (e : FloorTaylorEvent) (he : e ∈ queueEvents) : e.1 ⊆ admitted ∧ frontier ≤ hu.ownershipInputClusterPower e.1 e.2 := by
    rcases Finset.mem_union.mp he with hrecord | hreset
    · have hdata := Finset.mem_filter.mp hrecord
      exact ⟨hdata.2, (hrecords e hdata.1).ge⟩
    · obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hreset
      obtain ⟨hsub, hpower⟩ := Finset.mem_filter.mp hR
      exact ⟨Finset.mem_powerset.mp hsub, hpower⟩
  have hAdmit (e : FloorTaylorEvent) (he : e ∈ queueEvents) (hne : e.1.Nonempty)
      (heP : ∀ j ∈ e.1, (ownershipInputPacketModes j ∩ D).Nonempty)
      (hearly : e.2 = r ∨ e.2 ∈ Ioc r (t - gap))
      (hmark : ((∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active) ∧ active.card < (insert e active).card) ∨
        e.1 ⊆ floorTaylorQueueMarks active) : test.FloorTransportAdmission hu M floor upper r t gap frontier packets records active := by
    obtain ⟨heA, hePower⟩ := hA e he
    have hevent : e ∈ events := Finset.mem_filter.mpr ⟨he, heP⟩
    refine Or.inl ⟨e, hevent, hne, heP, hearly, hePower, hmark, ?_⟩
    intro γ width base allEvents hEvents hActive
    have hinsert : insert e active ⊆ allEvents := Finset.insert_subset_iff.mpr ⟨hEvents hevent, hActive⟩
    have hmarks : e.1 ⊆ floorTaylorQueueMarks (insert e active) :=
      fun j hj => Finset.mem_biUnion.mpr ⟨e, Finset.mem_insert_self _ _, hj⟩
    have hD₀ : (0 : WaveVector) ∉ D := fun hz => test.zeroNotMem
      (Finset.filter_subset _ _ (Finset.filter_subset _ _ hz))
    exact floorTaylorCanonicalHull_covers_selected_input_bands K width base allEvents _ hinsert D hD₀ e.1 hmarks
      (fun j hj => (Finset.mem_filter.mp (heA hj)).2)
  by_cases hAlready : frontier ≤ hu.ownershipInputClusterPower already v
  · have hne : already.Nonempty := by
      by_contra! hz
      rw [hz, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hAlready
      exact hfrontier.not_ge hAlready
    have hAlreadyP : already ⊆ P := Finset.inter_subset_left
    have hAlreadyA : already ⊆ admitted := Finset.inter_subset_right.trans Finset.inter_subset_right
    have hAlreadyMarked : already ⊆ floorTaylorQueueMarks active := Finset.inter_subset_right.trans Finset.inter_subset_left
    obtain ⟨w, hwEvents, hw⟩ : ∃ w : ℝ, (already, w) ∈ queueEvents ∧ (w = r ∨ w ∈ Ioc r v) := by
      by_cases hReset : frontier ≤ hu.ownershipInputClusterPower already r
      · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨already, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAlreadyA, hReset⟩, rfl⟩), Or.inl rfl⟩
      · obtain ⟨w, hw, hwr⟩ := hrecordOf already (hAlreadyP.trans hP) v ⟨hv.1, hvBefore.le.trans hbeforeS⟩
          (lt_of_not_ge hReset) hAlready
        exact ⟨w, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hwr, hAlreadyA⟩), Or.inr hw⟩
    exact hAdmit (already, w) hwEvents hne (fun j hj => hcontact j (hAlreadyP hj))
      (hw.imp id (fun h => ⟨h.1, h.2.trans hv.2⟩)) (Or.inr hAlreadyMarked)
  · have hAlreadyP : already ⊆ P := Finset.inter_subset_left
    have hUnusedP : unused ⊆ P := Finset.sdiff_subset
    have hsplit : hu.ownershipInputClusterPower unused v + hu.ownershipInputClusterPower already v =
        hu.ownershipInputClusterPower P v := Finset.sum_sdiff hAlreadyP
    have hUnused : 2 * frontier ≤ hu.ownershipInputClusterPower unused v := by linarith only [hsplit, hpower, lt_of_not_ge hAlready]
    have hFresh (j : OwnershipInputPacketIndex) (hj : j ∈ unused) :
        j ∉ floorTaylorQueueMarks active ∩ admitted ∧ (ownershipInputPacketModes j ∩ D).Nonempty :=
      ⟨fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨hUnusedP hj, h⟩), hcontact j (hUnusedP hj)⟩
    rcases split_recovered_input_cluster labels unused records active K D hfrontier hv.1.le hvBefore hbeforeS hrecordOf
      (hUnusedP.trans hP) hUnused hFresh with ⟨e, he, hne, hnew, hwhen, hcard⟩ | hout
    · exact hAdmit e he hne (fun j hj => (hnew j hj).2)
        (hwhen.imp id (fun h => ⟨h.1, h.2.trans hv.2⟩)) (Or.inl ⟨fun j hj => (hnew j hj).1, hcard⟩)
    · exact Or.inr (oneSided_velocity_test_of_high_input_exit labels records test.zeroNotMem hM hK hr
        (hv.1.trans hvBefore) (hbBefore.trans (htS.trans_lt hs)) hfrontier hrecords hout)

/-- The transport check can keep a test when every prefix fits the tolerance,
    or when a first hit has an already represented cluster or an outside-shell detector. -/
def RetainedFloorTransportRegistry.WorkWithinToleranceOrExit
    {T ν r s charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M floor upper q : ℝ) (active : Register) : Prop :=
  (∀ t ∈ Icc r q, |test.floorTransportResidualWork M u r t| ≤ charge) ∨
  ∃ t ∈ Ioo r q, |test.floorTransportResidualWork M u r t| = charge ∧
    (∀ v ∈ Ico r t, |test.floorTransportResidualWork M u r v| < charge) ∧
    ((∃ e ∈ registry.admittedEvents K E M, e.1.Nonempty ∧ e.1 ⊆ floorTaylorQueueMarks active ∧
      (e.2 = r ∨ e.2 ∈ Ioc r (t - registry.gap)) ∧ registry.frontier ≤ hu.ownershipInputClusterPower e.1 e.2) ∨
      OneSidedInputVelocityTest (ownershipRegistryInputLabels registry.packets) u r (t - registry.gap / 2)
        registry.frontier floor upper (4 * periodicDyadicScale (N : ℤ)) (M / 4))

/-- A fresh transport record advances the active queue. The remaining
    cases certify the transport check at the current active set. -/
theorem RetainedFloorTransportRegistry.withinToleranceOrExit_or_insert
    {T ν r s charge M floor upper q : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (active : Register) (hr : 0 ≤ r) (hq : q ∈ Ioc r s) (hs : s < T) (hM : 0 ≤ M)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper) :
    registry.WorkWithinToleranceOrExit test M floor upper q active ∨
      ∃ e ∈ registry.admittedEvents K E M, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
  classical
  by_cases hExcess : ∃ stop ∈ Icc r q, charge < |test.floorTransportResidualWork M u r stop|
  · obtain ⟨stop, hstop, hbad⟩ := hExcess
    have hreset : |test.floorTransportResidualWork M u r r| < charge := by
      simpa only [PeriodicRetainedTransitionTest.floorTransportResidualWork, intervalIntegral.integral_same, abs_zero] using
        registry.charge_pos
    have hstopS : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => hreset.not_ge (h.symm ▸ hbad).le), hstop.2.trans hq.2⟩
    have hcross := registry.first_crossing test hKM hstopS hbad
    obtain ⟨t, ht, hhit, hfirst, hadmission⟩ := hcross.admission hM hr hstopS.2 hs registry.gap_pos registry.frontier_pos
      hK (fun e he => (registry.records_first e he).2.2.1) registry.record_of
    have htq := ht.2.trans_le hstop.2
    rcases hadmission active with ⟨e, he, hne, _, hWhen, hPower, ⟨_, hNew⟩ | hCovered, _⟩ | hOutside
    · refine Or.inr ⟨e, he, fun ha => ?_, hWhen.imp id ?_⟩
      · rw [Finset.insert_eq_of_mem ha] at hNew
        exact (lt_irrefl _) hNew
      · exact fun h => ⟨h.1, (h.2.trans (sub_le_self _ registry.gap_pos.le)).trans_lt htq⟩
    · exact Or.inl (Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, Or.inl ⟨e, he, hne, hCovered, hWhen, hPower⟩⟩)
    · exact Or.inl (Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, Or.inr hOutside⟩)
  · exact Or.inl (Or.inl (fun t ht => le_of_not_gt (fun h => hExcess ⟨t, ht, h⟩)))

/-- Only active labels whose retained high inputs fit the hull can
    contribute to the marked transport work. -/
noncomputable def RetainedFloorTransportRegistry.markedHighInputs
    {T ν r s charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    (K : Finset ℤ) (E : Finset WaveVector) (M : ℝ) (active : Register) : Finset OwnershipInputPacketIndex := by
  classical
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  exact floorTaylorQueueMarks active ∩ bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K D

/-- After subtracting transport work on represented high inputs, a
    charge that survives the queue needs an outside-shell detector. -/
def RetainedFloorTransportRegistry.UnmarkedWorkWithinToleranceOrExit
    {T ν r s charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (M floor upper q : ℝ) (active : Register) : Prop :=
  let markedHigh := registry.markedHighInputs K E M active
  let work (t : ℝ) := test.floorTransportUnmarkedWork hu M r t registry.packets markedHigh
  (∀ t ∈ Icc r q, |work t| ≤ charge) ∨
    ∃ t ∈ Ioo r q, |work t| = charge ∧ (∀ v ∈ Ico r t, |work v| < charge) ∧
      OneSidedInputVelocityTest (ownershipRegistryInputLabels registry.packets) u r (t - registry.gap / 2)
        registry.frontier floor upper (4 * periodicDyadicScale (N : ℤ)) (M / 4)

set_option maxHeartbeats 850000 in
theorem RetainedFloorTransportRegistry.unmarkedWithinToleranceOrExit_or_insert
    {T ν r s charge M floor upper q : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTransportRegistry hu r s charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (active : Register) (hr : 0 ≤ r) (hq : q ∈ Ioc r s) (hs : s < T) (hM : 0 ≤ M)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper) :
    registry.UnmarkedWorkWithinToleranceOrExit test M floor upper q active ∨
      ∃ e ∈ registry.admittedEvents K E M, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
  classical
  let markedHigh := registry.markedHighInputs K E M active
  let work (t : ℝ) := test.floorTransportUnmarkedWork hu M r t registry.packets markedHigh
  by_cases hbad : ∃ stop ∈ Icc r q, charge < |work stop|
  · obtain ⟨stop, hstop, hlarge⟩ := hbad
    have hreset : |work r| < charge := by
      simpa only [work, test.floorTransportUnmarkedWork_reset, abs_zero] using registry.charge_pos
    have hstopS : stop ∈ Ioc r s :=
      ⟨hstop.1.lt_of_ne (fun h => hreset.not_ge (h.symm ▸ hlarge).le), hstop.2.trans hq.2⟩
    obtain ⟨t, ht, hhit, hfirst, _, _, _, _, P, hP, _, hcontact, ⟨v, hv, hpower⟩, _⟩ :=
      registry.first_unmarked_crossing test hKM markedHigh hstopS hlarge
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let labels := ownershipRegistryInputLabels registry.packets
    let before := t - registry.gap / 2
    have hbefore : before < t := sub_lt_self _ (half_pos registry.gap_pos)
    have hvBefore : v < before := hv.2.trans_lt (by dsimp only [before]; linarith only [registry.gap_pos])
    have htq : t < q := ht.2.trans_le hstop.2
    have hts : t ≤ s := htq.le.trans hq.2
    have hpower' : 2 * registry.frontier ≤ hu.ownershipInputClusterPower P v :=
      (by linarith only [registry.frontier_pos] : 2 * registry.frontier ≤ 3 * registry.frontier).trans hpower
    have hnew (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
        j ∉ floorTaylorQueueMarks active ∩ bandAdmittedLabels labels K D ∧ (ownershipInputPacketModes j ∩ D).Nonempty :=
      ⟨(hcontact j hj).2, (hcontact j hj).1⟩
    rcases split_recovered_input_cluster labels P registry.records active K D registry.frontier_pos hv.1.le
      hvBefore (hbefore.le.trans hts) registry.record_of hP hpower' hnew with
      ⟨e, he, _, hecontact, hwhen, hcard⟩ | houtside
    · have hadmitted : e ∈ registry.admittedEvents K E M := Finset.mem_filter.mpr ⟨he, fun j hj => (hecontact j hj).2⟩
      refine Or.inr ⟨e, hadmitted, fun ha => ?_, hwhen.imp id (fun h => ⟨h.1, h.2.trans_lt (hvBefore.trans (hbefore.trans htq))⟩)⟩
      rw [Finset.insert_eq_of_mem ha] at hcard
      exact (lt_irrefl _) hcard
    · have htest := oneSided_velocity_test_of_high_input_exit labels registry.records test.zeroNotMem hM hK hr
        (hv.1.trans hvBefore) (hbefore.trans (hts.trans_lt hs)) registry.frontier_pos
        (fun e he => (registry.records_first e he).2.2.1) houtside
      exact Or.inl (Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, htest⟩)
  · exact Or.inl (Or.inl (fun t ht => le_of_not_gt (fun h => hbad ⟨t, ht, h⟩)))

/-- An above-floor exit produces a one-sided solenoidal velocity test. -/
theorem RetainedAboveFloorRegistry.oneSided_velocity_test_of_exit
    {T ν r s M charge q floor upper : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} (hE₀ : (0 : WaveVector) ∉ E) (hM : 0 ≤ M)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) :
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let labels := ownershipRegistryInputLabels registry.packets
    let admitted := bandAdmittedLabels labels K D
    EarlierUnadmittedInputEvent labels admitted registry.records (fun P => hu.ownershipInputClusterPower P r)
      D r registry.frontier q →
    OneSidedInputVelocityTest labels u r q registry.frontier floor upper (4 * periodicDyadicScale (N : ℤ)) (M / 4) :=
  oneSided_velocity_test_of_high_input_exit _ registry.records hE₀ hM hK hr hrq hq registry.frontier_pos
    (fun e he => (registry.records_first e he).2.2.1)

/-- At a terminal mixed-work exit, the above-floor test either meets its
    tolerance or has crossed earlier with an outside-band velocity test. -/
def RetainedAboveFloorRegistry.WorkWithinToleranceOrBandExit
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedAboveFloorRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (floor upper q : ℝ) : Prop :=
  (∀ t ∈ Icc r q, |test.highInputWork hu M r t| ≤ charge) ∨
    ∃ t ∈ Ioo r q, |test.highInputWork hu M r t| = charge ∧
      (∀ v ∈ Ico r t, |test.highInputWork hu M r v| < charge) ∧
      OneSidedInputVelocityTest (ownershipRegistryInputLabels registry.packets) u r t registry.frontier floor upper
        (4 * periodicDyadicScale (N : ℤ)) (M / 4)

/-- First hits and resets of floor-residual inputs fitting the fixed shell range. -/
noncomputable def RetainedFloorResidualRegistry.admittedEvents
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorResidualRegistry hu r s M charge N)
    (K : Finset ℤ) (E : Finset WaveVector) : Finset FloorTaylorEvent :=
  let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
  let admitted := bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K D
  floorTaylorQueueEvents admitted (admittedQueueRecords registry.records admitted) r registry.frontier
    (fun P => hu.ownershipInputClusterPower P r)

open scoped Classical in
/-- A floor-remainder crossing recovers the two-low charge or routes a
    charged high residual through the same shell admission as above-floor work. -/
theorem RetainedFloorResidualRegistry.crossing_inserts_or_exits
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorResidualRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (active : Register)
    (hretain : test.RetainsAboveFloorInputs M registry.deficit
      (floorTaylorQueueMarks active ∩ bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) K
        ((retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n))))
    {q τ lowTolerance : ℝ} (hq : q ∈ Ioc r s) (hlow : 0 ≤ lowTolerance) (hallocation : lowTolerance + 2 * charge ≤ τ)
    (hbad : τ < |test.floorRemainderWork hu M r q test.selector|) :
    let D := (retainedRegistryInputModes N E).filter (fun n => M < frequencyMagnitude n)
    let labels := ownershipRegistryInputLabels registry.packets
    let admitted := bandAdmittedLabels labels K D
    ∃ t ∈ Ioo r q, |test.floorRemainderWork hu M r t test.selector| = τ ∧
      (∀ v ∈ Ico r t, |test.floorRemainderWork hu M r v test.selector| < τ) ∧
      (lowTolerance < |test.floorLowLowWork hu M r t| ∨
        ∃ second, charge ≤ |test.floorHighResidualWork hu M r t second| ∧
          ((∃ e ∈ registry.admittedEvents K E, e.1.Nonempty ∧
              (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ D).Nonempty) ∧
              (e.2 = r ∨ e.2 ∈ Ioo r t) ∧ active.card < (insert e active).card) ∨
            EarlierUnadmittedInputEvent labels admitted registry.records (fun P => hu.ownershipInputClusterPower P r)
              D r registry.frontier t)) := by
  classical
  intro D labels admitted
  obtain ⟨t, ht, hhit, hfirst, hresult⟩ :=
    registry.first_crossing test _ hretain hq hlow hallocation hbad
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  rcases hresult with htwoLow | ⟨second, hhigh, P, hP, _, hcontact, v, hv, hpower⟩
  · exact Or.inl htwoLow
  · refine Or.inr ⟨second, hhigh, ?_⟩
    rcases split_recovered_input_cluster labels P registry.records active K D registry.frontier_pos hv.1
      hv.2 (ht.2.le.trans hq.2) registry.record_of hP hpower hcontact with ⟨e, he, hne, hfresh, htime, hcard⟩ | hout
    · exact Or.inl ⟨e, he, hne, hfresh, htime.imp id (fun h => ⟨h.1, h.2.trans_lt hv.2⟩), hcard⟩
    · exact Or.inr hout

/-- An earlier exact crossing certifies either a two-low charge or a
    high residual outside the shell range. -/
def RetainedFloorResidualRegistry.Crossing
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorResidualRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (floor upper q τ lowTolerance : ℝ) : Prop :=
  ∃ t ∈ Ioo r q, |test.floorRemainderWork hu M r t test.selector| = τ ∧
    (∀ v ∈ Ico r t, |test.floorRemainderWork hu M r v test.selector| < τ) ∧
    (lowTolerance < |test.floorLowLowWork hu M r t| ∨
      ∃ second, charge ≤ |test.floorHighResidualWork hu M r t second| ∧
        OneSidedInputVelocityTest (ownershipRegistryInputLabels registry.packets) u r t registry.frontier floor upper
          (4 * periodicDyadicScale (N : ℤ)) (M / 4))

/-- Every prefix meets the remainder tolerance, or the queue certifies an earlier crossing. -/
def RetainedFloorResidualRegistry.WorkWithinToleranceOrExit
    {T ν r s M charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorResidualRegistry hu r s M charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (floor upper q τ lowTolerance : ℝ) : Prop :=
  (∀ t ∈ Icc r q, |test.floorRemainderWork hu M r t test.selector| ≤ τ) ∨
    registry.Crossing test floor upper q τ lowTolerance

/-- The signed Taylor work over a subinterval after subtracting the
    contribution of pairs already marked in the queue. -/
noncomputable def PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) (a b : ℝ) : ℝ :=
  periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
    test.selector u chart.center chart.cutoff a b - test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked a b

/-- The unmarked Taylor work on the prefix from the block reset. -/
noncomputable def PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) (q : ℝ) : ℝ :=
  test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked r q

private theorem PeriodicRetainedTransitionTest.continuousOn_floorTaylorChartSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius) (hr : 0 ≤ r) (hs : s < T) :
    ContinuousOn (fun t => periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
      (chart.center t) (fun x => chart.cutoff (t, x))) (Icc r s) := by
  obtain ⟨C, hC, hsupp⟩ := chart.cutoffCompact
  exact continuousOn_periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector test.selectorMeasurable test.selectorBound (fun t => velocityFourierCoeff (fun x => u (x, t)))
    (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
    chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous C hC hsupp

/-- A uniform bound on the actual chart source charges its marked work
    to dissipation on the tested physical interval. -/
theorem PeriodicRetainedTransitionTest.mul_abs_floorTaylorMarkedWork_le_dissipation
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hν : 0 < ν) (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) (hB : 0 < B) :
    let G (t : ℝ) := periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))) (chart.center t) (fun x => chart.cutoff (t, x))
    (∀ t ∈ Icc a b, ‖G t‖ ≤ B) →
    ν * |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked a b| ≤
      B * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  intro G hbound
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hG := (test.continuousOn_floorTaylorChartSource (M := M) hu chart hr hs).mono hsub
  have hpay := hu.dissipation_of_markedPacketWork hν (hr.trans ha) hab (hb.trans_lt hs) hB
    (ownershipMarkedInputPairs J marked) G hG hbound
    (b := |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked a b|) le_rfl
  exact ((div_le_iff₀ hB).mp hpay).trans_eq (mul_comm _ _)

/-- A chart source norm controls the signed marked contribution on the
    same physical interval. -/
theorem PeriodicRetainedTransitionTest.mul_abs_floorChartMarkedWork_le_dissipation
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hν : 0 < ν) (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) (hB : 0 < B) :
    let G (t : ℝ) := periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
      (chart.center t) (fun x => chart.cutoff (t, x))
    (∀ t ∈ Icc a b, ‖G t‖ ≤ B) →
    ν * |test.floorChartMarkedWork hu part M chart.center chart.cutoff J marked a b| ≤
      B * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  intro G hbound
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound (fun t => velocityFourierCoeff (fun x => u (x, t)))
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
      chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  have hpay := hu.dissipation_of_markedPacketWork hν (hr.trans ha) hab (hb.trans_lt hs) hB
    (ownershipMarkedInputPairs J marked) G (hG.mono hsub) hbound
    (b := |test.floorChartMarkedWork hu part M chart.center chart.cutoff J marked a b|) le_rfl
  exact ((div_le_iff₀ hB).mp hpay).trans_eq (mul_comm _ _)

/-- A retained input cutoff containing the mask support inherits the
    masked energy cap of the full section. -/
theorem SolvesOn.retainedTransition_receiver_le_sqrt_of_maskEnergy_le
    {T ν t cap : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (hKD : ∀ k ∈ K, periodicDyadicBandModes k ⊆ retainedRegistryInputModes N E)
    (hcap : test.maskEnergy u t ≤ cap) (j : Fin 3) :
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d j‖ ≤
      Real.sqrt cap := by
  intro d
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  have hquad := sum_sq_periodicLerayLocalizedSectionSignal_le_quadratic E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.maskNonneg d
  have hsq := (Finset.single_le_sum (fun k _ => sq_nonneg ‖v k‖) (Finset.mem_univ j)).trans
    ((hquad.trans_eq (hu.retainedTransition_cutEnergy_eq ht test hKD)).trans hcap)
  exact Real.le_sqrt_of_sq_le hsq

/-- The entire signed chart debit is bounded by the source-test norm and
    dissipation on the same physical subinterval. -/
theorem PeriodicRetainedTransitionTest.mul_abs_floorChartWork_le_dissipation
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b B : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (part : FloorChartContribution) (chart : FloorTaylorChart r s radius)
    (hν : 0 < ν) (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) :
    let G (t : ℝ) := periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t)))
      (chart.center t) (fun x => chart.cutoff (t, x))
    (∀ t ∈ Icc a b, ‖G t‖ ≤ B) →
    ν * |test.floorChartWork part M u chart.center chart.cutoff a b| ≤
      B * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  intro G hbound
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have ha₀ := hr.trans ha
  have hbT := hb.trans_lt hs
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let work (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  have hG : ContinuousOn G (Icc r s) :=
    continuousOn_periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound (fun t => velocityFourierCoeff (fun x => u (x, t)))
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
      chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  have hF : ContinuousOn F (Icc a b) := (hu.continuousOn_physicalPeriodicSource hbT).mono (Icc_subset_Icc_left ha₀)
  have hwork : ContinuousOn work (Icc a b) := Complex.continuous_re.comp_continuousOn ((hG.mono hsub).inner hF)
  have hχ : ContinuousOn chart.cutoff (Icc a b ×ˢ univ) :=
    chart.cutoffContinuous.mono (fun _ hz => ⟨hsub hz.1, hz.2⟩)
  rw [test.floorChartWork_eq_sourceIntegral hu part ha₀ hab hbT chart.center chart.cutoff hχ]
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : ν * |work t| ≤ B * dissipationDensity T ν 0 u t := by
    have ht₀ : t ∈ Ico 0 T := ⟨ha₀.trans ht.1, ht.2.trans_lt hbT⟩
    have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
    have hnorm : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [hclock]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, hclock,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht₀]
    exact (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (G t) (F t)).trans
      (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))) hν.le).trans_eq (by rw [mul_left_comm, hnorm])
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hbT 0).mono_set fun _ ht => ⟨ha₀.trans ht.1.le, ht.2⟩)
  change ν * |∫ t in a..b, work t| ≤ _
  calc
    _ ≤ ∫ t in a..b, ν * |work t| := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := work) hab) hν.le
    _ ≤ ∫ t in a..b, B * dissipationDensity T ν 0 u t := intervalIntegral.integral_mono_on hab
      ((hwork.abs.intervalIntegrable_of_Icc hab).const_mul ν) (hdiss.const_mul B) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le ha₀ hab hbT 0]

/-- On one marked packet list, the signed chart contributions add to the
    marked part of the original two-low source. -/
theorem PeriodicRetainedTransitionTest.floorLowLowMarkedWork_eq_chartSum
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hr : 0 ≤ r) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) (hs : s < T) :
    test.floorLowLowMarkedWork hu M J marked a b =
      test.floorChartMarkedWork hu .affine M chart.center chart.cutoff J marked a b +
        test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked a b +
        test.floorChartMarkedWork hu .exterior M chart.center chart.cutoff J marked a b := by
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let G (t : ℝ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t)
  let chartSource (part : FloorChartContribution) (t : ℝ) :=
    periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector (c t) (chart.center t) (fun x => chart.cutoff (t, x))
  let taylor (t : ℝ) := periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t) (chart.center t) (fun x => chart.cutoff (t, x))
  let pairs := ownershipMarkedInputPairs J marked
  let pairing (H : ℝ → PhysicalPeriodicSource) (t : ℝ) :=
    (∑ z ∈ pairs, ⟪physicalSourcePacketAnalysis (H t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hF : ContinuousOn F (Icc r s) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hchart (part : FloorChartContribution) : ContinuousOn (chartSource part) (Icc r s) :=
    continuousOn_periodicFloorChartSourceTest part M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
      chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  have hint (H : ℝ → PhysicalPeriodicSource) (hH : ContinuousOn H (Icc r s)) :
      IntervalIntegrable (pairing H) volume a b := by
    have hcont : ContinuousOn (pairing H) (Icc r s) := by
      refine Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum pairs fun z _ => ?_)
      let A := innerSL ℂ (physicalSourcePacketAtom z)
      simpa only [physicalSourcePacketAnalysis_apply] using
        ((A.continuous.comp_continuousOn hH).inner (A.continuous.comp_continuousOn hF))
    exact (hcont.mono hsub).intervalIntegrable_of_Icc hab
  have hit := hint taylor (test.continuousOn_floorTaylorChartSource (M := M) hu chart hr hs)
  have hia := hint (chartSource .affine) (hchart .affine)
  have hie := hint (chartSource .exterior) (hchart .exterior)
  change (∫ t in a..b, pairing G t) = (∫ t in a..b, pairing (chartSource .affine) t) +
    (∫ t in a..b, pairing taylor t) + (∫ t in a..b, pairing (chartSource .exterior) t)
  rw [← intervalIntegral.integral_add hia hit, ← intervalIntegral.integral_add (hia.add hit) hie]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hab] at ht
  have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hsub ht, mem_univ _⟩))
  have heq : G t = chartSource .affine t + taylor t + chartSource .exterior t :=
    periodicFloorLowLowSourceTest_eq_chartSources M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.selector (c t) (chart.center t) (fun x => chart.cutoff (t, x)) hχ
  simp only [pairing, heq, physicalSourcePacketAnalysis_apply, inner_add_right, inner_add_left,
    Finset.sum_add_distrib, Complex.add_re]

private theorem SolvesOn.mul_abs_markedPacketWork_sub_le_dissipation_of_coeff_bound
    {T ν l q η : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T)
    (P : Finset OwnershipSpatialSourceIndex) (G H : ℝ → PhysicalPeriodicSource)
    (hG : ContinuousOn G (Icc l q)) (hH : ContinuousOn H (Icc l q)) (hη : 0 ≤ η) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    (∀ t ∈ Icc l q, ∀ z ∈ P, ‖⟪G t - H t, physicalSourcePacketAtom z⟫_ℂ‖ ≤ η) →
    ν * |ownershipMarkedPacketWork l q P G F - ownershipMarkedPacketWork l q P H F| ≤
      (P.card : ℝ) * η * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  intro F hsmall
  let pairing (V : ℝ → PhysicalPeriodicSource) (t : ℝ) :=
    (∑ z ∈ P, ⟪physicalSourcePacketAnalysis (V t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  have hF : ContinuousOn F (Icc l q) := (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hl)
  have hcont (V : ℝ → PhysicalPeriodicSource) (hV : ContinuousOn V (Icc l q)) : ContinuousOn (pairing V) (Icc l q) := by
    refine Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum P fun z _ => ?_)
    let A := innerSL ℂ (physicalSourcePacketAtom z)
    simpa only [physicalSourcePacketAnalysis_apply] using
      ((A.continuous.comp_continuousOn hV).inner (A.continuous.comp_continuousOn hF))
  let R (t : ℝ) := G t - H t
  have hsplit : ownershipMarkedPacketWork l q P G F - ownershipMarkedPacketWork l q P H F = ∫ t in l..q, pairing R t := by
    change (∫ t in l..q, pairing G t) - (∫ t in l..q, pairing H t) = _
    rw [← intervalIntegral.integral_sub ((hcont G hG).intervalIntegrable_of_Icc hlq)
      ((hcont H hH).intervalIntegrable_of_Icc hlq)]
    exact intervalIntegral.integral_congr fun t _ => by
      simp only [pairing, R, physicalSourcePacketAnalysis_apply, inner_sub_right, inner_sub_left,
        Finset.sum_sub_distrib, Complex.sub_re]
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) : |pairing R t| ≤ (P.card : ℝ) * η * ‖F t‖ := by
    have hcoord (z : OwnershipSpatialSourceIndex) : ‖physicalSourcePacketAnalysis (F t) z‖ ≤ ‖F t‖ :=
      (lp.norm_apply_le_norm (by norm_num) (physicalSourcePacketAnalysis (F t)) z).trans_eq (LinearIsometry.norm_map _ _)
    calc
      _ ≤ ‖∑ z ∈ P, ⟪physicalSourcePacketAnalysis (R t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ‖ :=
        Complex.abs_re_le_norm _
      _ ≤ ∑ z ∈ P, ‖⟪physicalSourcePacketAnalysis (R t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ P, η * ‖F t‖ := by
        refine Finset.sum_le_sum fun z hz => (norm_inner_le_norm _ _).trans ?_
        refine mul_le_mul ?_ (hcoord z) (norm_nonneg _) hη
        rw [physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
        exact hsmall t ht z hz
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  let C := (P.card : ℝ) * η
  have hwork : |∫ t in l..q, pairing R t| ≤ C * (∫ t in l..q, ‖F t‖) := by
    calc
      _ ≤ ∫ t in l..q, |pairing R t| := by
        simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := pairing R) hlq)
      _ ≤ ∫ t in l..q, C * ‖F t‖ := intervalIntegral.integral_mono_on hlq
        ((hcont R (hG.sub hH)).abs.intervalIntegrable_of_Icc hlq) ((hF.norm.const_mul C).intervalIntegrable_of_Icc hlq) hpoint
      _ = _ := intervalIntegral.integral_const_mul _ _
  have hphys : ν * (∫ t in l..q, ‖F t‖) = (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
    rw [← intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hl hlq hq]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlq] at ht
    have ht' : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    have htime : physicalTime 1 0 t = t := by simp [physicalTime]
    dsimp only [F]
    rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
      norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
      dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
  rw [hsplit]
  calc
    _ ≤ ν * (C * ∫ t in l..q, ‖F t‖) := mul_le_mul_of_nonneg_left hwork hν.le
    _ = C * (ν * ∫ t in l..q, ‖F t‖) := by ring
    _ = _ := by rw [hphys]

set_option maxHeartbeats 1000000 in
open scoped Classical in
/-- A deficit chosen before enlarging the hull bounds the error in
    replacing both marked input slots on every interval of the test. -/
theorem SolvesOn.exists_floorLowLowMarkedWork_localization_error
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (N : ℕ)
    (J : Finset OwnershipSpatialSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {K K' : Finset ℤ} {E : Finset WaveVector} {L M l q : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L) (b : PeriodicFramePhase → ℝ) (hb : Measurable b)
      (hb₁ : ∀ z, |b z| ≤ 1), (∀ k ∈ K', periodicDyadicBandModes k ⊆ E) →
      (∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0) →
      0 ≤ l → l ≤ q → q < T → ∀ marked : Finset OwnershipInputPacketIndex,
      let low := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
      (∀ j ∈ marked ∩ ownershipRegistryInputLabels J,
        let f := periodicSolenoidalSectionSignal E test.zeroNotMem (ownershipInverseGradientPacket low j)
        16 * (∑ i : Fin 3, ∫ z, (1 - b z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
          ∂periodicMultiscaleMeasure) ≤ δ ^ 2) →
      ν * |test.floorLowLowMarkedWork hu M J marked l q -
        test.floorLowLowLocalizedMarkedWork hu M J marked b hb hb₁ l q| ≤
        ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  classical
  let labels := ownershipRegistryInputLabels J
  let box := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨B, hB, hBcut⟩ := exists_uniform_norm_inverseGradientPacket_cuts box (zero_notMem_annularCutoffModes _) labels
  obtain ⟨C, hC, hcoeff⟩ := exists_norm_inner_floorLowLowSourceTest_sub_localized_le N
  obtain ⟨Cᵥ, hCᵥ, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := Cᵥ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hCᵥ (Real.sqrt_nonneg _)
  let A := (J.card : ℝ) * (C * B * V)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  let δ := ε / (A + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  refine ⟨δ, hδ, ?_⟩
  intro K K' E L M l q test b hb hb₁ hK' hbK hl hlq hq marked low hretain
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t)
  let H (t : ℝ) := periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound b hb hb₁ test.selector (c t)
  let P := ownershipMarkedInputPairs J marked
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc l q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
  have hG : ContinuousOn G (Icc l q) := continuousOn_periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc
  have hH : ContinuousOn H (Icc l q) := continuousOn_periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound b hb hb₁ test.selector test.selectorMeasurable test.selectorBound c hc
  have herr : ∀ t ∈ Icc l q, ∀ z ∈ P, ‖⟪G t - H t, physicalSourcePacketAtom z⟫_ℂ‖ ≤ C * B * V * δ := by
    intro t ht z hz
    obtain ⟨hzJ, hz₀, hz₁⟩ := Finset.mem_filter.mp hz
    let D := retainedRegistryInputModes N E
    let d (n : WaveVector) := if n ∈ D then c t n else 0
    have hDE : D ⊆ E := Finset.filter_subset _ _
    have hlowD : low ⊆ D := Finset.filter_subset _ _
    have hlowBox : low ⊆ box := hlowD.trans (retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem)
    have hv (i : Fin 3) : ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound d i‖ ≤ V :=
      hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        d _ (Real.sqrt_nonneg _) (hu.norm_cutSolenoidalSection_le_initial hν.le
          ⟨hl.trans ht.1, ht.2.trans_lt hq⟩ D E test.zeroNotMem hDE) i
    refine hcoeff K' M test.shells N E test.zeroNotMem hK' (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound b hb hb₁ hbK test.selector test.selectorMeasurable
      test.selectorBound (c t) z B V δ hB hV hδ.le hv ?_
    intro j hj i
    have hmark : j ∈ marked ∩ labels := by
      rcases hj with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hz₀, Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)⟩
      · exact Finset.mem_inter.mpr ⟨hz₁, Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)⟩
    refine ⟨hBcut E test.zeroNotMem low hlowBox (hlowD.trans hDE) j (Finset.mem_inter.mp hmark).2 i, ?_⟩
    exact le_of_sq_le_sq ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E test.zeroNotMem b hb hb₁
      (ownershipInverseGradientPacket low j) i).trans (hretain j hmark)) hδ.le
  have hpay := hu.mul_abs_markedPacketWork_sub_le_dissipation_of_coeff_bound hν hl hlq hq P G H hG hH (by positivity) herr
  have hcap : (P.card : ℝ) * (C * B * V * δ) ≤ ε := by
    calc
      _ ≤ (J.card : ℝ) * (C * B * V * δ) := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _ : P ⊆ J)) (by positivity)
      _ = A * δ := by dsimp only [A]; ring
      _ ≤ (A + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ = ε := by dsimp only [δ]; field_simp
  exact hpay.trans (mul_le_mul_of_nonneg_right hcap ENNReal.toReal_nonneg)

open scoped Classical in
/-- One amplitude makes the marked replacement error small throughout a
    finite family of enlarged hull states that carry the input traces. -/
theorem SolvesOn.exists_pairedSoftUnion_floorLowLowMarkedWork_localization_error
    {ι α : Type*} {T ν L M width : ℝ} {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (test : PeriodicRetainedTransitionTest K N E L)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (J : Finset OwnershipSpatialSourceIndex) (states : Finset α) (H : α → ℤ → Finset ι)
    (marks : α → Finset OwnershipInputPacketIndex) (ρ : ℤ → ι → PacketPoint → ℝ)
    (hK' : ∀ k ∈ K', periodicDyadicBandModes k ⊆ E)
    (hρ : ∀ x ∈ states, ∀ k ∈ K', ∀ i ∈ H x k, Measurable (ρ k i))
    (hcover : ∀ x ∈ states, ∀ j ∈ marks x ∩ ownershipRegistryInputLabels J,
      ∀ n ∈ (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M) ∩ ownershipInputPacketModes j,
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K' ∧ (H x k).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ x, ∀ hx : x ∈ states,
      let b := periodicPairedSoftUnionMask K' (H x) ρ A width
      let hb := periodicPairedSoftUnionMask_measurable K' (H x) ρ A width (hρ x hx)
      ∀ hb₁ : ∀ z, |b z| ≤ 1, ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
      ν * |test.floorLowLowBandMarkedWork hu M J (marks x) l q -
        test.floorLowLowLocalizedMarkedWork hu M J (marks x) b hb hb₁ l q| ≤
        ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  obtain ⟨δ, hδ, hwork⟩ := hu.exists_floorLowLowMarkedWork_localization_error hν N J hε
  let low := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
  have hlow : low ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  obtain ⟨A₀, hA₀, hamp⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets states K' E low
    test.zeroNotMem hlow H (fun x => marks x ∩ ownershipRegistryInputLabels J) ρ width hρ hcover hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA x hx b hb hb₁ l q hl hlq hq
  rw [← test.floorLowLowMarkedWork_eq_band hu hKM J (marks x)]
  exact hwork test b hb hb₁ hK' (fun _ hk _ => if_neg hk) hl hlq hq (marks x) (hamp A hA x hx)

open scoped Classical in
/-- Canonical insertions retain the admitted source packets in every
    enlarged hull state, with one error budget for the entire register. -/
theorem SolvesOn.exists_canonical_floorLowLowMarkedWork_localization_error
    {γ : Type*} {T ν L M width : ℝ} {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (test : PeriodicRetainedTransitionTest K N E L)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) (hK' : ∀ k ∈ K', periodicDyadicBandModes k ⊆ E)
    (J : Finset OwnershipSpatialSourceIndex) (events : Finset FloorTaylorEvent)
    (base : ℤ → Finset γ) (Ω : ℤ → γ → Set PacketPoint)
    (hΩ : ∀ k ∈ K', ∀ j ∈ base k, (Ω k j).Nonempty) (hwidth : 0 < width) {ε : ℝ} (hε : 0 < ε) :
    let S := K'.image Int.toNat
    let H (active : Finset FloorTaylorEvent) := floorTaylorCanonicalHull S width base floorTaylorEventPacketSeed events active
    let ρ := periodicDyadicTraceCollar hwidth (floorTaylorCanonicalTraceSets S width Ω floorTaylorEventPacketSeed)
    let low := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
    let marks (active : Finset FloorTaylorEvent) :=
      floorTaylorQueueMarks active ∩ bandAdmittedLabels (ownershipRegistryInputLabels J) K' low
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ active ⊆ events,
      let b := periodicPairedSoftUnionMask K' (H active) ρ A width
      ∃ hb : Measurable b, ∃ hb₁ : ∀ z, |b z| ≤ 1, ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
        ν * |test.floorLowLowBandMarkedWork hu M J (marks active) l q -
          test.floorLowLowLocalizedMarkedWork hu M J (marks active) b hb hb₁ l q| ≤
          ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  classical
  intro S H ρ low marks
  have hρ (active : Finset FloorTaylorEvent) (_ : active ∈ events.powerset) (k : ℤ) (hk : k ∈ K')
      (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H active k) : Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) hwidth
      (floorTaylorCanonicalTraceSets_nonempty K' S width base Ω hΩ floorTaylorEventPacketSeed events active k hk j hj)
  have hlow₀ : (0 : WaveVector) ∉ low := fun h => test.zeroNotMem
    (Finset.filter_subset _ _ ((Finset.mem_filter.mp h).1))
  have hcover (active : Finset FloorTaylorEvent) (ha : active ∈ events.powerset) :
      ∀ j ∈ marks active ∩ ownershipRegistryInputLabels J, ∀ n ∈ low ∩ ownershipInputPacketModes j,
        ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K' ∧ (H active k).Nonempty := by
    refine floorTaylorCanonicalHull_covers_selected_input_bands K' width base events active (Finset.mem_powerset.mp ha)
      low hlow₀ _ (Finset.inter_subset_left.trans Finset.inter_subset_left) ?_
    exact fun j hj => (Finset.mem_filter.mp (Finset.mem_inter.mp (Finset.mem_inter.mp hj).1).2).2
  obtain ⟨A₀, hA₀, herror⟩ := hu.exists_pairedSoftUnion_floorLowLowMarkedWork_localization_error hν test hKM J
    events.powerset H marks ρ hK' hρ hcover hε
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA active hactive b
  have ha := Finset.mem_powerset.mpr hactive
  have hb : Measurable b := periodicPairedSoftUnionMask_measurable K' (H active) ρ A width (hρ active ha)
  have hb₁ : ∀ z, |b z| ≤ 1 := periodicPairedSoftUnionMask_abs_le_one K' (H active) ρ (L := width) (hA₀.trans hA)
  exact ⟨hb, hb₁, herror A hA active ha hb₁⟩

set_option maxHeartbeats 900000 in
/-- Patching in the original above-floor mask preserves the retained
    localized two-low work, including its marked spatial projection. -/
theorem PeriodicRetainedTransitionTest.floorLowLowLocalizedMarkedWork_eq_patched
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M T ν l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hK : K ⊆ K')
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) :
    test.floorLowLowLocalizedMarkedWork hu M J marked b hb hb₁ l q =
      test.floorLowLowLocalizedMarkedWork hu M J marked (periodicFloorPatchedMask M test.mask b)
        (periodicFloorPatchedMask_measurable M test.maskMeasurable hb)
        (periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁) l q := by
  unfold PeriodicRetainedTransitionTest.floorLowLowLocalizedMarkedWork
  apply congrArg (fun G => ownershipMarkedPacketWork l q (ownershipMarkedInputPairs J marked) G
    (normalizedFourierSourceAt hu zero_lt_one 0))
  exact funext fun t => (periodicFloorLowLowLocalizedSourceTest_eq_patched K' M test.shells N E test.zeroNotMem
    test.mask b test.maskMeasurable test.maskBound hb hb₁ (fun k hk => test.maskSupported k (fun h => hk (hK h))) hbK
    test.selector (velocityFourierCoeff (fun x => u (x, t)))).symm

/-- Signed two-low work with both inputs localized in the auxiliary mask
    before projecting the physical source onto marked packets. -/
noncomputable def PeriodicRetainedTransitionTest.floorLowLowLocalizedWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) : ℝ :=
  ∫ t in l..q, (⟪periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound b hb hb₁ test.selector (velocityFourierCoeff (fun x => u (x, t))),
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re

set_option maxHeartbeats 1100000 in
/-- With coverage of the whole low input cut, one amplitude bounds the
    replacement error on every regular subinterval. -/
theorem SolvesOn.exists_pairedSoftUnion_floorLowLowWork_localization_error
    {ι : Type*} {T ν L M width : ℝ} {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (test : PeriodicRetainedTransitionTest K N E L)
    (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ)
    (hρ : ∀ k ∈ K', ∀ i ∈ H k, Measurable (ρ k i))
    (hcover : ∀ n ∈ (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M),
      ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K' ∧ (H k).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
      let b := periodicPairedSoftUnionMask K' H ρ A width
      let hb := periodicPairedSoftUnionMask_measurable K' H ρ A width hρ
      ∀ hb₁ : ∀ z, |b z| ≤ 1, ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
        ν * |test.floorLowLowWork hu M l q - test.floorLowLowLocalizedWork hu M b hb hb₁ l q| ≤
          ε * (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  obtain ⟨C, hC, hkernel⟩ := exists_norm_floorLowLowSourceTest_sub_localized_le M test.shells N E test.zeroNotMem
  obtain ⟨Cᵥ, hCᵥ, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := Cᵥ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hCᵥ (Real.sqrt_nonneg _)
  let δ := min 1 (ε / (C * V + 1))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hsmall : C * V * δ ≤ ε := by
    calc
      _ ≤ (C * V + 1) * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hδ.le
      _ ≤ (C * V + 1) * (ε / (C * V + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = _ := by field_simp [show 0 < C * V + 1 by positivity]
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  have hDE : D ⊆ E := Finset.filter_subset _ _
  obtain ⟨A₀, hA₀, hretain⟩ := exists_pairedSoftUnion_amplitude_retains_planeModes K' E low test.zeroNotMem
    ((Finset.filter_subset _ _).trans hDE) H ρ width hρ hcover hδ
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA b hb hb₁ l q hl hlq hq
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t)
  let H' (t : ℝ) := periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound b hb hb₁ test.selector (c t)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc l q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
  have hG : ContinuousOn G (Icc l q) := continuousOn_periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound c hc
  have hH : ContinuousOn H' (Icc l q) := continuousOn_periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem
    test.mask test.maskMeasurable test.maskBound b hb hb₁ test.selector test.selectorMeasurable test.selectorBound c hc
  have hF : ContinuousOn F (Icc l q) := (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hl)
  let work (P : ℝ → PhysicalPeriodicSource) (t : ℝ) := (⟪P t, F t⟫_ℂ).re
  have hwork (P : ℝ → PhysicalPeriodicSource) (hP : ContinuousOn P (Icc l q)) : ContinuousOn (work P) (Icc l q) :=
    Complex.continuous_re.comp_continuousOn (hP.inner hF)
  let err := work (G - H')
  have herr := hwork (G - H') (hG.sub hH)
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) : ν * |err t| ≤ ε * dissipationDensity T ν 0 u t := by
    have ht' : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    let d (n : WaveVector) := if n ∈ D then c t n else 0
    have hv (i : Fin 3) : ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d i‖ ≤ V :=
      hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        d _ (Real.sqrt_nonneg _) (hu.norm_cutSolenoidalSection_le_initial hν.le ht' D E test.zeroNotMem hDE) i
    have hnorm : ‖G t - H' t‖ ≤ ε :=
      (hkernel test.mask test.maskMeasurable test.maskBound b hb hb₁ test.selector test.selectorMeasurable test.selectorBound
        (c t) hV hδ.le (min_le_left _ _) hv (hretain A hA hb₁)).trans hsmall
    have hpay : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
      have htime : physicalTime 1 0 t = t := by simp [physicalTime]
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
    calc
      _ ≤ ν * (‖G t - H' t‖ * ‖F t‖) := mul_le_mul_of_nonneg_left
        ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) hν.le
      _ ≤ ν * (ε * ‖F t‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)) hν.le
      _ = _ := by rw [mul_left_comm, hpay]
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume l q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hq 0).mono_set fun _ ht => ⟨hl.trans ht.1.le, ht.2⟩)
  have hsplit : (∫ t in l..q, work G t) - (∫ t in l..q, work H' t) = ∫ t in l..q, err t := by
    rw [← intervalIntegral.integral_sub ((hwork G hG).intervalIntegrable_of_Icc hlq)
      ((hwork H' hH).intervalIntegrable_of_Icc hlq)]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [work, err, Pi.sub_apply, inner_sub_left, Complex.sub_re]
  change ν * |(∫ t in l..q, work G t) - (∫ t in l..q, work H' t)| ≤ _
  rw [hsplit]
  calc
    _ ≤ ∫ t in l..q, ν * |err t| := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := err) hlq) hν.le
    _ ≤ ∫ t in l..q, ε * dissipationDensity T ν 0 u t :=
      intervalIntegral.integral_mono_on hlq ((herr.abs.intervalIntegrable_of_Icc hlq).const_mul ν) (hdiss.const_mul ε) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hl hlq hq 0]

/-- The original-input part of the receiver correction. `none` uses the
    whole section and `some R` keeps both inputs through frequency `R`. -/
noncomputable def PeriodicRetainedTransitionTest.floorPatchedOldReceiverWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (u : Velocity) (M : ℝ) (R : Option ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) : ℝ :=
  ∫ t in l..q,
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let patch := periodicFloorPatchedMask M test.mask b
    let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
    let added := periodicDyadicLerayLocalizedModes E patch hp hp₁ d - v
    let input := match R with
      | none => v
      | some radius => lowInputModes radius v
    (periodicConvectionWork E input input added).re

/-- The work of the two original inputs against the auxiliary localization
    of the raw velocity through the floor. -/
noncomputable def PeriodicRetainedTransitionTest.floorPatchedLowInputReceiverWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (u : Velocity) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) : ℝ :=
  ∫ t in l..q,
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let f := periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M d)
    (periodicConvectionWork E v v f).re

/-- The near-floor pairing has the added field in both input slots and
    the original localized velocity through `8 * M` in the receiver. -/
noncomputable def PeriodicRetainedTransitionTest.floorPatchedNearReceiverWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (u : Velocity) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) : ℝ :=
  ∫ t in l..q,
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let patch := periodicFloorPatchedMask M test.mask b
    let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
    let added := periodicDyadicLerayLocalizedModes E patch hp hp₁ d - v
    (periodicConvectionWork E added added (lowInputModes (8 * M) v)).re

/-- The pairing of the two specified raw input cuts with the original
    localized receiver. A `true` flag selects the input above the floor. -/
noncomputable def PeriodicRetainedTransitionTest.floorPatchedInputWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (u : Velocity) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) (above₁ above₂ : Bool) : ℝ :=
  ∫ t in l..q,
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let patch := periodicFloorPatchedMask M test.mask b
    let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
    let f := periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M d)
    let g := periodicDyadicLerayLocalizedModes E patch hp hp₁ (fun n => if frequencyMagnitude n ≤ M then 0 else d n)
    (periodicConvectionWork E (if above₁ then g else f) (if above₂ then g else f) v).re

/-- Absolute work of the four input cuts, with the old-input receiver
    correction included in the second mixed pairing before taking its magnitude. -/
noncomputable def PeriodicRetainedTransitionTest.sumAbsFloorPatchedInputWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (u : Velocity) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (l q : ℝ) : ℝ :=
  let work := test.floorPatchedInputWork u M b hb hb₁ l q
  |work false false| + |work false true| +
    |work true false + test.floorPatchedOldReceiverWork u M none b hb hb₁ l q| + |work true true|

/-- The magnitudes of the signed terms in the patched balance, after the
    second mixed term is paired with the original-input receiver work. -/
noncomputable def PeriodicRetainedTransitionTest.sumAbsFloorPatchedBalance
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ) (b : PeriodicFramePhase → ℝ)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (J : Finset OwnershipSpatialSourceIndex)
    (marked : Finset OwnershipInputPacketIndex) (l q : ℝ) : ℝ :=
  let markedPatched := test.floorLowLowLocalizedMarkedWork hu M J marked (periodicFloorPatchedMask M test.mask b)
    (periodicFloorPatchedMask_measurable M test.maskMeasurable hb) (periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁) l q
  let selected := test.floorLowLowLocalizedWork hu M b hb hb₁ l q
  let unmarked := selected - test.floorLowLowLocalizedMarkedWork hu M J marked b hb hb₁ l q
  let work := test.floorPatchedInputWork u M b hb hb₁ l q
  |markedPatched| + |unmarked| + |work false false - selected| + |work false true| +
    |work true false + test.floorPatchedOldReceiverWork u M none b hb hb₁ l q| + |work true true| +
      |test.floorPatchedNearReceiverWork u M b hb hb₁ l q|

/-- The retained marked work is a part of the internal convection pairing
    of the patched hull. The exact balance includes the other packet and
    selector contributions, the three other input cuts and the two signed
    terms from the change of receiver. -/
def PeriodicRetainedTransitionTest.FloorLowLowPatchedBalance
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (M : ℝ)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) : Prop :=
    ∃ S : Finset ℕ, test.shells ⊆ S ∧ ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let d (t : ℝ) (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then c t n else 0
      let lo (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then d t n else 0
      let hi (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d t n
      let patch := periodicFloorPatchedMask M test.mask b
      let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
      let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
      let f (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem b hb hb₁ (lo t)
      let g (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem patch hp hp₁ (hi t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask
        test.maskMeasurable test.maskBound (d t)
      let full (t : ℝ) := periodicLerayLocalizedSectionSignal E test.zeroNotMem patch hp hp₁ (d t)
      let added (t : ℝ) := full t - v t
      let work (f g v : ℝ → Fin 3 → PeriodicMeanZeroL2) := ∫ t in l..q,
        (periodicDyadicConvectionAnalysisSum S ![f t, g t, v t] (fun _ _ _ _ => 1)).re
      let selected := ∫ t in l..q, (periodicDyadicConvectionAnalysisSum test.shells ![f t, f t, v t] test.selector).re
      let unmarked := test.floorLowLowLocalizedWork hu M b hb hb₁ l q -
        test.floorLowLowLocalizedMarkedWork hu M J marked b hb hb₁ l q
      (∀ t ∈ Icc l q, ∀ i n, 4 * M ≤ frequencyMagnitude n → UnitAddTorus.mFourierCoeff (added t i : PeriodicSignalL2) n = 0) ∧
      (test.floorLowLowLocalizedMarkedWork hu M J marked patch hp hp₁ l q + unmarked +
        (work f f v - selected) + work f g v + work g f v + work g g v +
          test.floorPatchedOldReceiverWork u M none b hb hb₁ l q - test.floorPatchedNearReceiverWork u M b hb hb₁ l q = 0) ∧
      selected = test.floorLowLowLocalizedWork hu M b hb hb₁ l q ∧
      ∀ above₁ above₂ : Bool,
        work (if above₁ then g else f) (if above₂ then g else f) v =
          test.floorPatchedInputWork u M b hb hb₁ l q above₁ above₂

set_option maxHeartbeats 1900000 in
theorem PeriodicRetainedTransitionTest.floorLowLowLocalizedMarkedWork_recombination
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hK : K ⊆ K')
    (hER : ∀ n, -n ∈ E ↔ n ∈ E) (haR : ∀ k x n, test.mask (k, (x, -n)) = test.mask (k, (x, n)))
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0)
    (hbR : ∀ k x n, b (k, (x, -n)) = b (k, (x, n)))
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) :
    test.FloorLowLowPatchedBalance hu M b hb hb₁ J marked := by
  unfold FloorLowLowPatchedBalance
  have haK (k : ℤ) (hk : k ∉ K') (z : PacketPoint) : test.mask (k, z) = 0 :=
    test.maskSupported k (fun h => hk (hK h)) z
  obtain ⟨S, hS, hcancel⟩ := exists_periodicFloorPatchedConvection_recombination K' M test.shells E test.zeroNotMem hER
    test.mask b test.maskMeasurable test.maskBound hb hb₁ haK hbK haR hbR
  refine ⟨S, hS, ?_⟩
  intro l q hl hlq hq c d lo hi patch hp hp₁ f g v full added work selected unmarked
  let oldNear (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ 8 * M then
    periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t) n else 0
  let near (t : ℝ) := periodicSolenoidalSectionSignal E test.zeroNotMem (oldNear t)
  have hrefl (t : ℝ) (ht : t ∈ Icc l q) (n : WaveVector) : d t (-n) = conjugateVelocity (d t n) := by
    have hd (n : WaveVector) : -n ∈ retainedRegistryInputModes N E ↔ n ∈ retainedRegistryInputModes N E := by
      simp only [retainedRegistryInputModes, Finset.mem_filter, hER, frequencyMagnitude_neg]
    by_cases hn : n ∈ retainedRegistryInputModes N E
    · simpa only [d, if_pos hn, if_pos ((hd n).mpr hn)] using
        velocityFourierCoeff_hermitian (hu.smoothPeriodicSolenoidal_slice ⟨hl.trans ht.1, ht.2.trans_lt hq⟩) n
    · simp only [d, if_neg hn, if_neg (fun h => hn ((hd n).mp h)), conjugateVelocity_zero]
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc l q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc l q) := by
    by_cases hn : n ∈ retainedRegistryInputModes N E
    · simpa only [d, if_pos hn] using hc n
    · simpa only [d, if_neg hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) _)
  have hlo (n : WaveVector) : ContinuousOn (fun t => lo t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [lo, if_pos hn] using hd n
    · simpa only [lo, if_neg hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) _)
  have hhi (n : WaveVector) : ContinuousOn (fun t => hi t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [hi, if_pos hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) _)
    · simpa only [hi, if_neg hn] using hd n
  have hf := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem b hb hb₁ lo hlo
  have hg := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem patch hp hp₁ hi hhi
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d hd
  have hfull := continuousOn_periodicLerayLocalizedSectionSignal E test.zeroNotMem patch hp hp₁ d hd
  have hadd (i : Fin 3) : ContinuousOn (fun t => added t i) (Icc l q) := (hfull i).sub (hv i)
  have hnearModes (n : WaveVector) : ContinuousOn (fun t => oldNear t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ 8 * M
    · simpa only [oldNear, if_pos hn] using continuousOn_periodicLerayLocalizedModes E test.mask
        test.maskMeasurable test.maskBound d hd n
    · simp only [oldNear, if_neg hn]
      exact continuousOn_const
  have hnear := continuousOn_periodicSolenoidalSectionSignal E test.zeroNotMem oldNear hnearModes
  let form (x y z : ℝ → Fin 3 → PeriodicMeanZeroL2) (t : ℝ) :=
    (periodicDyadicConvectionAnalysisSum S ![x t, y t, z t] (fun _ _ _ _ => 1)).re
  have hint (x y z : ℝ → Fin 3 → PeriodicMeanZeroL2) (hx : ∀ i, ContinuousOn (fun t => x t i) (Icc l q))
      (hy : ∀ i, ContinuousOn (fun t => y t i) (Icc l q)) (hz : ∀ i, ContinuousOn (fun t => z t i) (Icc l q)) :
      IntervalIntegrable (form x y z) volume l q := by
    have hform : ContinuousOn (form x y z) (Icc l q) := by
      apply Complex.continuous_re.comp_continuousOn
      refine continuousOn_periodicDyadicConvectionAnalysisSum S (fun t => ![x t, y t, z t]) ?_
        (fun _ _ _ _ => 1) (fun _ _ _ => measurable_const) (fun _ _ _ _ => by simp)
      intro i j
      fin_cases i
      · exact hx j
      · exact hy j
      · exact hz j
    exact hform.intervalIntegrable_of_Icc hlq
  have hbalance : work f f v + work f g v + work g f v + work g g v + work v v added - work added added near = 0 := by
    change (∫ t in l..q, form f f v t) + (∫ t in l..q, form f g v t) + (∫ t in l..q, form g f v t) +
      (∫ t in l..q, form g g v t) + (∫ t in l..q, form v v added t) - (∫ t in l..q, form added added near t) = 0
    have i₀ := hint f f v hf hf hv
    have i₁ := hint f g v hf hg hv
    have i₂ := hint g f v hg hf hv
    have i₃ := hint g g v hg hg hv
    have i₄ := hint v v added hv hv hadd
    have i₅ := hint added added near hadd hadd hnear
    rw [← intervalIntegral.integral_add i₀ i₁, ← intervalIntegral.integral_add (i₀.add i₁) i₂,
      ← intervalIntegral.integral_add ((i₀.add i₁).add i₂) i₃,
      ← intervalIntegral.integral_add (((i₀.add i₁).add i₂).add i₃) i₄,
      ← intervalIntegral.integral_sub ((((i₀.add i₁).add i₂).add i₃).add i₄) i₅]
    calc
      _ = ∫ t in l..q, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [uIcc_of_le hlq] at ht
        exact (hcancel (d t) (hrefl t ht)).2.2.2.1
      _ = _ := by simp
  have hselected : (∫ t in l..q, (⟪periodicFloorLowLowLocalizedSourceTest M test.shells N E test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound b hb hb₁ test.selector (c t), normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) = selected := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlq] at ht
    have hpair := hu.floorLowLowLocalizedSourceTest_pairing ⟨hl.trans ht.1, ht.2.trans_lt hq⟩ M test.shells N E test.zeroNotMem
      test.mask b test.maskMeasurable test.maskBound hb hb₁ test.selector test.selectorMeasurable test.selectorBound
    have hcut : (fun n => if n ∈ (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
        then c t n else 0) = lo t := by
      funext n
      by_cases hn : n ∈ retainedRegistryInputModes N E <;> by_cases hs : frequencyMagnitude n ≤ M <;> simp [lo, d, hn, hs]
    dsimp only at hpair
    rw [hcut] at hpair
    exact congrArg Complex.re hpair
  refine ⟨fun t ht => (hcancel (d t) (hrefl t ht)).1, ?_⟩
  have holdWork : work v v added = test.floorPatchedOldReceiverWork u M none b hb hb₁ l q := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlq] at ht
    exact (hcancel (d t) (hrefl t ht)).2.1
  have hnearWork : work added added near = test.floorPatchedNearReceiverWork u M b hb hb₁ l q := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlq] at ht
    exact (hcancel (d t) (hrefl t ht)).2.2.1
  refine ⟨?_, hselected.symm, ?_⟩
  · rw [← holdWork, ← hnearWork]
    rw [← test.floorLowLowLocalizedMarkedWork_eq_patched hu hK b hb hb₁ hbK J marked]
    dsimp only [unmarked, floorLowLowLocalizedWork]
    rw [hselected]
    linarith only [hbalance]
  · intro above₁ above₂
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hlq] at ht
    have happly (above : Bool) : (if above then g else f) t = if above then g t else f t := by cases above <;> rfl
    change (periodicDyadicConvectionAnalysisSum S
      ![(if above₁ then g else f) t, (if above₂ then g else f) t, v t] (fun _ _ _ _ => 1)).re = _
    simp only [happly]
    exact (hcancel (d t) (hrefl t ht)).2.2.2.2 above₁ above₂

/-- The exact signed balance controls the change from the selected to the
    full two-low pairing by the other terms. -/
theorem PeriodicRetainedTransitionTest.FloorLowLowPatchedBalance.scale_mul_sumAbs_le
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν M scale l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {test : PeriodicRetainedTransitionTest K N E L}
    {hu : SolvesOn (before T) ν u₀ u p} {b : PeriodicFramePhase → ℝ}
    {hb : Measurable b} {hb₁ : ∀ z, |b z| ≤ 1} {J : Finset OwnershipSpatialSourceIndex}
    {marked : Finset OwnershipInputPacketIndex} (hbalance : test.FloorLowLowPatchedBalance hu M b hb hb₁ J marked)
    (hscale : 0 ≤ scale) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T) :
    let markedPatched := test.floorLowLowLocalizedMarkedWork hu M J marked (periodicFloorPatchedMask M test.mask b)
      (periodicFloorPatchedMask_measurable M test.maskMeasurable hb) (periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁) l q
    let unmarked := test.floorLowLowLocalizedWork hu M b hb hb₁ l q -
      test.floorLowLowLocalizedMarkedWork hu M J marked b hb hb₁ l q
    scale * test.sumAbsFloorPatchedBalance hu M b hb hb₁ J marked l q ≤
      2 * (scale * |markedPatched| + scale * |unmarked| + scale * test.sumAbsFloorPatchedInputWork u M b hb hb₁ l q +
        scale * |test.floorPatchedNearReceiverWork u M b hb hb₁ l q|) := by
  intro markedPatched unmarked
  obtain ⟨S, _, hsection⟩ := hbalance
  obtain ⟨_, hzero, hselected, hwork⟩ := hsection hl hlq hq
  have hff := hwork false false
  have hfg := hwork false true
  have hgf := hwork true false
  have hgg := hwork true true
  simp only [Bool.false_eq_true, if_false, if_true] at hff hfg hgf hgg
  dsimp only at hzero
  rw [hselected, hff, hfg, hgf, hgg] at hzero
  let work := test.floorPatchedInputWork u M b hb hb₁ l q
  let gap := work false false - test.floorLowLowLocalizedWork hu M b hb hb₁ l q
  let mixed := work true false + test.floorPatchedOldReceiverWork u M none b hb hb₁ l q
  let near := test.floorPatchedNearReceiverWork u M b hb hb₁ l q
  have hsum : markedPatched + unmarked + gap + work false true + mixed + work true true - near = 0 := by
    dsimp only [gap, mixed, near, work]
    linarith only [hzero]
  have hgap : |gap| ≤ |markedPatched| + |unmarked| + |work false true| + |mixed| + |work true true| + |near| := by
    apply abs_le.mpr
    constructor
    · linarith only [hsum, le_abs_self markedPatched, le_abs_self unmarked, le_abs_self (work false true),
        le_abs_self mixed, le_abs_self (work true true), neg_le_abs near]
    · linarith only [hsum, neg_le_abs markedPatched, neg_le_abs unmarked, neg_le_abs (work false true),
        neg_le_abs mixed, neg_le_abs (work true true), le_abs_self near]
  have hgapScale := mul_le_mul_of_nonneg_left hgap hscale
  change scale * (|markedPatched| + |unmarked| + |gap| + |work false true| + |mixed| + |work true true| + |near|) ≤
    2 * (scale * |markedPatched| + scale * |unmarked| +
      scale * (|work false false| + |work false true| + |mixed| + |work true true|) + scale * |near|)
  simp only [mul_add] at hgapScale ⊢
  linarith only [hgapScale, mul_nonneg hscale (abs_nonneg (work false false))]

private theorem norm_sq_floorVelocity_le_components (v : ComplexVelocity) :
    ‖v‖ ^ 2 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := by
  have hnonneg : 0 ≤ ∑ i : Fin 3, ‖v i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnorm : ‖v‖ ≤ Real.sqrt (∑ i : Fin 3, ‖v i‖ ^ 2) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
      (Real.le_sqrt (norm_nonneg _) hnonneg).mpr (Finset.single_le_sum (fun j _ => sq_nonneg ‖v j‖) (Finset.mem_univ i))
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hnonneg)

private theorem sum_sq_floorVelocity_sub_le (E : Finset WaveVector)
    (a b : WaveVector → ComplexVelocity) :
    ∑ n ∈ E, ‖a n - b n‖ ^ 2 ≤
      2 * ((∑ n ∈ E, ∑ i : Fin 3, ‖a n i‖ ^ 2) + (∑ n ∈ E, ∑ i : Fin 3, ‖b n i‖ ^ 2)) := by
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, 2 * (‖a n i‖ ^ 2 + ‖b n i‖ ^ 2) := by
      apply Finset.sum_le_sum
      intro n _
      refine (norm_sq_floorVelocity_le_components (a n - b n)).trans (Finset.sum_le_sum fun i _ => ?_)
      change ‖a n i - b n i‖ ^ 2 ≤ 2 * (‖a n i‖ ^ 2 + ‖b n i‖ ^ 2)
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans (by nlinarith [sq_nonneg (‖a n i‖ - ‖b n i‖)])
    _ = _ := by simp only [Finset.mul_sum, Finset.sum_add_distrib, mul_add]

/-- Both contractive localizations spend at most the initial kinetic
    energy. Their difference costs at most four times that energy. -/
private theorem SolvesOn.sum_sq_floorPatchedAddedModes_le_initial {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (D E : Finset WaveVector) (hDE : D ⊆ E)
    (hE₀ : (0 : WaveVector) ∉ E) (M : ℝ)
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) :
    let d (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E a ha ha₁ d
    let patch := periodicFloorPatchedMask M a b
    let hp := periodicFloorPatchedMask_measurable M ha hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M ha₁ hb₁
    let z := periodicDyadicLerayLocalizedModes E patch hp hp₁ d
    ∑ n ∈ E, ‖z n - v n‖ ^ 2 ≤ 4 * cellEnergy 0 u₀ := by
  intro d v patch hp hp₁ z
  have hvE : (∑ n ∈ E, ∑ i : Fin 3, ‖v n i‖ ^ 2) ≤ cellEnergy 0 u₀ :=
    hu.periodicFloor_localized_energy_le_initial hν ht D E hDE hE₀ a ha ha₁
  have hzE : (∑ n ∈ E, ∑ i : Fin 3, ‖z n i‖ ^ 2) ≤ cellEnergy 0 u₀ :=
    hu.periodicFloor_localized_energy_le_initial hν ht D E hDE hE₀ patch hp hp₁
  exact (sum_sq_floorVelocity_sub_le E z v).trans (by linarith only [hvE, hzE])

/-- In the correction with two original inputs, the discarded high
    interactions are controlled by the physical gradient on this slice. -/
theorem PeriodicRetainedTransitionTest.norm_floorPatchedOldWork_sub_lowInputs_le
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M R T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hK : K ⊆ K') (hM : 1 ≤ M) (hR : 8 * M ≤ R)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0) :
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let patch := periodicFloorPatchedMask M test.mask b
    let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
    let added := periodicDyadicLerayLocalizedModes E patch hp hp₁ d - v
    let low := lowInputModes R v
    ‖periodicConvectionWork E v v added - periodicConvectionWork E low low added‖ ≤
      (144 * (4 * M) / R ^ 2) * Real.sqrt ((5 * (4 * M)) ^ 3) *
        ((16 * cellIntegral 0 (gradientSquared (fun x => u (x, t)))) * Real.sqrt (∑ n ∈ E, ‖added n‖ ^ 2)) := by
  intro d v patch hp hp₁ added low
  have hv (n : WaveVector) (hn : n ∉ E) : v n = 0 := if_neg hn
  have hadd (n : WaveVector) (hn : 4 * M < frequencyMagnitude n) : added n = 0 := by
    have h : periodicDyadicLerayLocalizedModes E patch hp hp₁ d n = v n :=
      periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_output K' M E test.zeroNotMem test.mask b
        test.maskMeasurable test.maskBound hb hb₁ (fun k hk => test.maskSupported k (fun h => hk (hK h))) hbK d n hn.le
    simp only [added, Pi.sub_apply, h, sub_self]
  have hgrad : (∑ n ∈ E, modeGradientPower v n) ≤ 16 * cellIntegral 0 (gradientSquared (fun x => u (x, t))) := by
    refine le_trans ?_ (hu.periodicFloor_gradient_le_physical ht (retainedRegistryInputModes N E) K E
      test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.maskSupported 0)
    apply Finset.sum_le_sum
    intro n _
    simpa only [modeGradientPower, mul_pow, Finset.mul_sum] using
      mul_le_mul_of_nonneg_left (norm_sq_floorVelocity_le_components (v n)) (sq_nonneg (frequencyMagnitude n))
  exact (norm_periodicConvectionWork_sub_low_inputs_le E (M := 4 * M) (R := R) (by linarith only [hM])
    (by linarith only [hR]) v added hv hadd).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hgrad (Real.sqrt_nonneg _)) (by positivity))

private theorem continuousOn_periodicConvectionWork_finite {I : Set ℝ} (E : Finset WaveVector)
    {a b c : ℝ → WaveVector → ComplexVelocity}
    (ha : ∀ t n, n ∉ E → a t n = 0) (hca : ∀ n, ContinuousOn (fun t => a t n) I)
    (hcb : ∀ n, ContinuousOn (fun t => b t n) I) (hcc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun t => periodicConvectionWork E (a t) (b t) (c t)) I := by
  have hf (t : ℝ) (n : WaveVector) : fullProjectedConvection (a t) (b t) n =
      lerayMode n (frequencyUnit • ∑ m ∈ E, convectionSummand n (a t) (b t) m) := by
    unfold fullProjectedConvection
    rw [tsum_eq_sum (s := E) (fun m hm => by simp [convectionSummand, ha t m hm])]
  have hF (n : WaveVector) : ContinuousOn (fun t => fullProjectedConvection (a t) (b t) n) I := by
    simp_rw [hf]
    apply (smooth_lerayMode n).continuous.comp_continuousOn
    refine continuousOn_const.smul (continuousOn_finset_sum E fun m _ => ?_)
    exact ((smooth_waveDot n).continuous.comp_continuousOn (hca m)).smul (hcb (n - m))
  unfold periodicConvectionWork periodicModeSynthesis
  refine continuousOn_finset_sum _ fun i _ => ContinuousOn.inner ?_ ?_
  · exact continuousOn_finset_sum E fun n _ => ((continuous_apply i).comp_continuousOn (hcc n)).smul continuousOn_const
  · exact continuousOn_finset_sum E fun n _ => ((continuous_apply i).comp_continuousOn (hF n)).smul continuousOn_const

private theorem PeriodicRetainedTransitionTest.sum_sq_floorPatchedNearModes_le_receiverEnergy
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) (hM : 0 ≤ M)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) :
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let near := lowInputModes (8 * M) v
    ∑ n ∈ E, ‖near n‖ ^ 2 ≤ test.floorReceiverEnergy M u t := by
  intro d v near
  let D := retainedRegistryInputModes N E
  let Dband := D.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 32 * M)
  let c := velocityFourierCoeff (fun x => u (x, t))
  let band (n : WaveVector) := if M < frequencyMagnitude n ∧ frequencyMagnitude n ≤ 32 * M then d n else 0
  let vBand := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound band
  have hband (n : WaveVector) : band n = if n ∈ Dband then c n else 0 := by
    by_cases hn : n ∈ D <;> simp [band, d, c, Dband, D, hn]
  have hnear (n : WaveVector) : near n = lowInputModes (8 * M) vBand n := by
    by_cases hn : frequencyMagnitude n ≤ 8 * M
    · simp only [near, lowInputModes, if_pos hn]
      simpa only [band, show 4 * (8 * M) = 32 * M by ring] using
        periodicDyadicLerayLocalizedModes_eq_band_input_of_low_output K E test.zeroNotMem M (8 * M) hKM
          test.mask test.maskMeasurable test.maskBound test.maskSupported d n hn
    · simp only [near, lowInputModes, if_neg hn]
  have hDE : Dband ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  calc
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖vBand n i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro n _
      rw [hnear n]
      by_cases hn : frequencyMagnitude n ≤ 8 * M
      · simpa only [lowInputModes, if_pos hn] using norm_sq_floorVelocity_le_components (vBand n)
      · simp only [lowInputModes, if_neg hn, norm_zero, zero_pow (by decide : 2 ≠ 0)]
        exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ ≤ ∑ n ∈ E, ∑ i : Fin 3, ‖band n i‖ ^ 2 :=
      sum_sq_periodicLerayLocalizedModes_le_input E test.zeroNotMem test.mask test.maskMeasurable test.maskBound band
    _ = ∑ n ∈ Dband, velocityModeEnergy (fun x => u (x, t)) n := by
      rw [← Finset.sum_subset hDE (fun n _ hn => by simp [hband n, hn])]
      exact Finset.sum_congr rfl fun n hn => by simp only [hband n, if_pos hn, velocityModeEnergy, c]
    _ ≤ _ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => velocityModeEnergy_nonneg _ _)
      intro n hn
      obtain ⟨hnD, hlo, hhi⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hnD, hlo, hhi.trans (by linarith only [hM])⟩

set_option maxHeartbeats 1300000 in
/-- A receiver-band cap controls the pairing of two added inputs on every
    subinterval. Its coefficient is independent of the padded section. -/
theorem PeriodicRetainedTransitionTest.abs_floorPatchedNearReceiverWork_le_of_energy_cap
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M η T ν l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T)
    (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (henergy : ∀ t ∈ Icc l q, test.floorReceiverEnergy M u t ≤ η ^ 2) :
    |test.floorPatchedNearReceiverWork u M b hb hb₁ l q| ≤
      (1843200 * cellEnergy 0 u₀) * (q - l) * (M ^ 3 * η) := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let v (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
  let patch := periodicFloorPatchedMask M test.mask b
  let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
  let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
  let z (t : ℝ) := periodicDyadicLerayLocalizedModes E patch hp hp₁ (d t)
  let added (t : ℝ) := z t - v t
  let near (t : ℝ) := lowInputModes (8 * M) (v t)
  let F (t : ℝ) := (periodicConvectionWork E (added t) (added t) (near t)).re
  let C := (1843200 * cellEnergy 0 u₀) * (M ^ 3 * η)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc l q) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd
  have hz := continuousOn_periodicLerayLocalizedModes E patch hp hp₁ d hd
  have ha (n : WaveVector) : ContinuousOn (fun t => added t n) (Icc l q) := (hz n).sub (hv n)
  have han (t : ℝ) (n : WaveVector) (hn : n ∉ E) : added t n = 0 := by
    simp [added, z, v, periodicDyadicLerayLocalizedModes, hn]
  have hnear (n : WaveVector) : ContinuousOn (fun t => near t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ 8 * M
    · simpa only [near, lowInputModes, if_pos hn] using hv n
    · simp only [near, lowInputModes, if_neg hn]
      exact continuousOn_const
  have hF : ContinuousOn F (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E han ha ha hnear)
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) : |F t| ≤ C := by
    have hreg : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    have hD : D ⊆ E := Finset.filter_subset _ _
    have hA : (∑ n ∈ E, ‖added t n‖ ^ 2) ≤ 4 * cellEnergy 0 u₀ :=
      hu.sum_sq_floorPatchedAddedModes_le_initial hν hreg D E hD test.zeroNotMem M
        test.mask b test.maskMeasurable test.maskBound hb hb₁
    have hB : Real.sqrt (∑ n ∈ E, ‖near t n‖ ^ 2) ≤ η := by
      refine (Real.sqrt_le_sqrt ((test.sum_sq_floorPatchedNearModes_le_receiverEnergy u t
        (zero_le_one.trans hM) hKM).trans (henergy t ht))).trans_eq ?_
      exact Real.sqrt_sq hη
    have hR : 1 ≤ 8 * M := by linarith only [hM]
    have hW := norm_periodicConvectionWork_le_of_low_receiver E hR (added t) (added t) (near t) (han t) (han t)
      (fun n hn => if_neg hn.not_ge)
    dsimp only at hW
    have hs : Real.sqrt ((5 * (8 * M)) ^ 3) ≤ (40 * M) ^ 2 := by
      rw [show 5 * (8 * M) = 40 * M by ring]
      apply (Real.sqrt_le_left (sq_nonneg _)).mpr
      rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, pow_succ (40 * M) 3]
      exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) (by linarith only [hM])
    calc
      _ ≤ _ := (Complex.abs_re_le_norm _).trans hW
      _ = 36 * (8 * M) * Real.sqrt ((5 * (8 * M)) ^ 3) *
          ((∑ n ∈ E, ‖added t n‖ ^ 2) * Real.sqrt (∑ n ∈ E, ‖near t n‖ ^ 2)) := by
        rw [← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ 36 * (8 * M) * (40 * M) ^ 2 * ((4 * cellEnergy 0 u₀) * η) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
          (mul_le_mul hA hB (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) (cellEnergy_nonneg _ _)))
          (by positivity) (by positivity)
      _ = C := by dsimp only [C]; ring
  change |∫ t in l..q, F t| ≤ _
  calc
    _ ≤ ∫ t in l..q, |F t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := F) hlq
    _ ≤ ∫ _ in l..q, C := intervalIntegral.integral_mono_on hlq
      (hF.abs.intervalIntegrable_of_Icc hlq) intervalIntegrable_const hpoint
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [C]; ring

set_option maxHeartbeats 1000000 in
/-- The receiver correction after subtracting the below-floor input has
    output below `4 * M` and draws its energy from the receiver annulus. -/
private theorem PeriodicRetainedTransitionTest.floorPatchedReceiver_sub_low_support_and_energy
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ)
    (hK : K ⊆ K') (hM : 0 ≤ M) (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0) :
    let d (n : WaveVector) := if n ∈ retainedRegistryInputModes N E then velocityFourierCoeff (fun x => u (x, t)) n else 0
    let v := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d
    let patch := periodicFloorPatchedMask M test.mask b
    let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
    let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
    let z := periodicDyadicLerayLocalizedModes E patch hp hp₁ d
    let f := periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M d)
    (∀ n, 4 * M ≤ frequencyMagnitude n → (z - v - f) n = 0) ∧
      (∑ n ∈ E, ‖(z - v - f) n‖ ^ 2) ≤ 4 * test.floorReceiverEnergy M u t := by
  intro d v patch hp hp₁ z f
  let D := retainedRegistryInputModes N E
  let Dband := D.filter (fun n => M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * M)
  let band (n : WaveVector) := if M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * M then d n else 0
  let vBand := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound band
  let zBand := periodicDyadicLerayLocalizedModes E patch hp hp₁ band
  have hshift : z - v - f = zBand - vBand :=
    periodicFloorPatchedReceiver_sub_low_eq_band K K' hK M E test.zeroNotMem test.mask b
      test.maskMeasurable test.maskBound hb hb₁ hKM test.maskSupported hbK d
  rw [hshift]
  refine ⟨?_, ?_⟩
  · intro n hn
    change zBand n - vBand n = 0
    apply sub_eq_zero.mpr
    exact periodicDyadicLerayLocalizedModes_floorPatched_eq_old_of_high_output K' M E test.zeroNotMem test.mask b
      test.maskMeasurable test.maskBound hb hb₁ (fun k hk => test.maskSupported k (fun h => hk (hK h))) hbK band n hn
  · have hband (n : WaveVector) : band n = if n ∈ Dband then velocityFourierCoeff (fun x => u (x, t)) n else 0 := by
      by_cases hn : n ∈ D <;> simp [band, d, Dband, D, hn]
    have hDE : Dband ⊆ E := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
    have hcap : (∑ n ∈ E, ∑ i : Fin 3, ‖band n i‖ ^ 2) ≤ test.floorReceiverEnergy M u t := by
      calc
        _ = ∑ n ∈ Dband, velocityModeEnergy (fun x => u (x, t)) n := by
          rw [← Finset.sum_subset hDE (fun n _ hn => by simp [hband n, hn])]
          exact Finset.sum_congr rfl fun n hn => by simp only [hband n, if_pos hn, velocityModeEnergy]
        _ ≤ _ := by
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun n _ _ => velocityModeEnergy_nonneg _ _)
          intro n hn
          obtain ⟨hnD, hlo, hhi⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_filter.mpr ⟨hnD, hlo, hhi.le.trans (by linarith only [hM])⟩
    have hvE : (∑ n ∈ E, ∑ i : Fin 3, ‖vBand n i‖ ^ 2) ≤ test.floorReceiverEnergy M u t :=
      (sum_sq_periodicLerayLocalizedModes_le_input E test.zeroNotMem test.mask test.maskMeasurable test.maskBound band).trans hcap
    have hzE : (∑ n ∈ E, ∑ i : Fin 3, ‖zBand n i‖ ^ 2) ≤ test.floorReceiverEnergy M u t :=
      (sum_sq_periodicLerayLocalizedModes_le_input E test.zeroNotMem patch hp hp₁ band).trans hcap
    exact (sum_sq_floorVelocity_sub_le E zBand vBand).trans (by linarith only [hzE, hvE])

set_option maxHeartbeats 1400000 in
/-- The receiver-band cap controls the error from replacing the added
    receiver by its localized below-floor input in the old-input pairing. -/
theorem PeriodicRetainedTransitionTest.abs_floorPatchedOldReceiverWork_sub_lowInput_le_of_energy_cap
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M η T ν l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T)
    (hK : K ⊆ K') (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0)
    (henergy : ∀ t ∈ Icc l q, test.floorReceiverEnergy M u t ≤ η ^ 2) :
    |test.floorPatchedOldReceiverWork u M none b hb hb₁ l q - test.floorPatchedLowInputReceiverWork u M b hb hb₁ l q| ≤
      (115200 * cellEnergy 0 u₀) * (q - l) * (M ^ 3 * η) := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let v (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
  let patch := periodicFloorPatchedMask M test.mask b
  let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
  let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
  let z (t : ℝ) := periodicDyadicLerayLocalizedModes E patch hp hp₁ (d t)
  let f (t : ℝ) := periodicDyadicLerayLocalizedModes E b hb hb₁ (lowInputModes M (d t))
  let F (t : ℝ) := (periodicConvectionWork E (v t) (v t) (z t - v t)).re
  let G (t : ℝ) := (periodicConvectionWork E (v t) (v t) (f t)).re
  let C := (115200 * cellEnergy 0 u₀) * (M ^ 3 * η)
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc l q) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hlo (n : WaveVector) : ContinuousOn (fun t => lowInputModes M (d t) n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ M
    · simpa only [lowInputModes, if_pos hn] using hd n
    · simp only [lowInputModes, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd
  have hz := continuousOn_periodicLerayLocalizedModes E patch hp hp₁ d hd
  have hf := continuousOn_periodicLerayLocalizedModes E b hb hb₁ (fun t => lowInputModes M (d t)) hlo
  have hv₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : v t n = 0 := if_neg hn
  have hF : ContinuousOn F (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E hv₀ hv hv (fun n => (hz n).sub (hv n)))
  have hG : ContinuousOn G (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E hv₀ hv hv hf)
  have hR : 1 ≤ 4 * M := by linarith only [hM]
  have hs : Real.sqrt ((5 * (4 * M)) ^ 3) ≤ (20 * M) ^ 2 := by
    rw [show 5 * (4 * M) = 20 * M by ring]
    apply (Real.sqrt_le_left (sq_nonneg _)).mpr
    rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, pow_succ (20 * M) 3]
    exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) (by linarith only [hM])
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) : |F t - G t| ≤ C := by
    have hreg : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    let receiver := z t - v t - f t
    have hA : (∑ n ∈ E, ‖v t n‖ ^ 2) ≤ cellEnergy 0 u₀ :=
      (Finset.sum_le_sum fun n _ => norm_sq_floorVelocity_le_components (v t n)).trans
        (hu.periodicFloor_localized_energy_le_initial hν hreg D E (Finset.filter_subset _ _) test.zeroNotMem
          test.mask test.maskMeasurable test.maskBound)
    have ⟨hsupp, hsum⟩ := test.floorPatchedReceiver_sub_low_support_and_energy u t hK (zero_le_one.trans hM) hKM b hb hb₁ hbK
    have hB : Real.sqrt (∑ n ∈ E, ‖receiver n‖ ^ 2) ≤ 2 * η := by
      refine (Real.sqrt_le_sqrt (hsum.trans (mul_le_mul_of_nonneg_left (henergy t ht) (by norm_num)))).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hη]
      norm_num
    have hW := norm_periodicConvectionWork_le_of_low_receiver E hR (v t) (v t) receiver (hv₀ t) (hv₀ t)
      (fun n hn => hsupp n hn.le)
    dsimp only at hW
    change |(periodicConvectionWork E (v t) (v t) (z t - v t)).re - (periodicConvectionWork E (v t) (v t) (f t)).re| ≤ C
    rw [← Complex.sub_re, ← periodicConvectionWork_sub_receiver]
    calc
      _ ≤ _ := (Complex.abs_re_le_norm _).trans hW
      _ = 36 * (4 * M) * Real.sqrt ((5 * (4 * M)) ^ 3) *
          ((∑ n ∈ E, ‖v t n‖ ^ 2) * Real.sqrt (∑ n ∈ E, ‖receiver n‖ ^ 2)) := by
        rw [← sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      _ ≤ 36 * (4 * M) * (20 * M) ^ 2 * (cellEnergy 0 u₀ * (2 * η)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (by positivity))
          (mul_le_mul hA hB (Real.sqrt_nonneg _) (cellEnergy_nonneg _ _)) (by positivity) (by positivity)
      _ = C := by dsimp only [C]; ring
  change |(∫ t in l..q, F t) - ∫ t in l..q, G t| ≤ _
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc hlq) (hG.intervalIntegrable_of_Icc hlq)]
  calc
    _ ≤ ∫ t in l..q, |F t - G t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := fun t => F t - G t) hlq
    _ ≤ ∫ _ in l..q, C := intervalIntegral.integral_mono_on hlq
      ((hF.sub hG).abs.intervalIntegrable_of_Icc hlq) intervalIntegrable_const hpoint
    _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; dsimp only [C]; ring

set_option maxHeartbeats 2300000 in
/-- Under the annular cap, the full-section input cuts are small after the
    second mixed term is paired with the original-input receiver work.
    The estimate holds on every regular subinterval and is independent of
    the Fourier section and shell cover. -/
theorem PeriodicRetainedTransitionTest.sum_abs_floorPatchedInputWork_le_of_energy_cap
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M η T ν l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T)
    (hK : K ⊆ K') (hKM : ∀ k ∈ K, M ≤ periodicDyadicScale k) (hM : 1 ≤ M) (hη : 0 ≤ η)
    (hER : ∀ n, -n ∈ E ↔ n ∈ E) (haR : ∀ k x n, test.mask (k, (x, -n)) = test.mask (k, (x, n)))
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0) (hbR : ∀ k x n, b (k, (x, -n)) = b (k, (x, n)))
    (henergy : ∀ t ∈ Icc l q, test.floorReceiverEnergy M u t ≤ η ^ 2) :
    test.sumAbsFloorPatchedInputWork u M b hb hb₁ l q ≤
      (921600 * cellEnergy 0 u₀) * (q - l) * (M ^ 3 * η) := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let lo (t : ℝ) := lowInputModes M (d t)
  let hi (t : ℝ) (n : WaveVector) := if frequencyMagnitude n ≤ M then 0 else d t n
  let v (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
  let patch := periodicFloorPatchedMask M test.mask b
  let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
  let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
  let f (t : ℝ) := periodicDyadicLerayLocalizedModes E b hb hb₁ (lo t)
  let g (t : ℝ) := periodicDyadicLerayLocalizedModes E patch hp hp₁ (hi t)
  let z (t : ℝ) := periodicDyadicLerayLocalizedModes E patch hp hp₁ (d t)
  let W (a b c : WaveVector → ComplexVelocity) := (periodicConvectionWork E a b c).re
  let C := (115200 * cellEnergy 0 u₀) * (M ^ 3 * η)
  let F (t : ℝ) := W (f t) (f t) (v t)
  let G (t : ℝ) := W (f t) (g t) (v t)
  let H (t : ℝ) := W (g t) (f t) (v t)
  let J (t : ℝ) := W (v t) (v t) (z t - v t)
  let U (t : ℝ) := W (g t) (g t) (v t)
  have hv₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : v t n = 0 := if_neg hn
  have hf₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : f t n = 0 := if_neg hn
  have hg₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : g t n = 0 := if_neg hn
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc l q) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hlo (n : WaveVector) : ContinuousOn (fun t => lo t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ M <;> simp only [lo, lowInputModes, hn, if_true, if_false]
    · exact hd n
    · exact continuousOn_const
  have hhi (n : WaveVector) : ContinuousOn (fun t => hi t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ M <;> simp only [hi, hn, if_true, if_false]
    · exact continuousOn_const
    · exact hd n
  have hv := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd
  have hf := continuousOn_periodicLerayLocalizedModes E b hb hb₁ lo hlo
  have hg := continuousOn_periodicLerayLocalizedModes E patch hp hp₁ hi hhi
  have hz := continuousOn_periodicLerayLocalizedModes E patch hp hp₁ d hd
  have hF : ContinuousOn F (Icc l q) := Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork_finite E hf₀ hf hf hv)
  have hG : ContinuousOn G (Icc l q) := Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork_finite E hf₀ hf hg hv)
  have hH : ContinuousOn H (Icc l q) := Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork_finite E hg₀ hg hf hv)
  have hJ : ContinuousOn J (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E hv₀ hv hv (fun n => (hz n).sub (hv n)))
  have hU : ContinuousOn U (Icc l q) := Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork_finite E hg₀ hg hg hv)
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) :
      |F t| ≤ 4 * C ∧ |G t| ≤ C ∧ |H t + J t| ≤ 2 * C ∧ |U t| ≤ C := by
    have hreg : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    have hdR (n : WaveVector) : d t (-n) = conjugateVelocity (d t n) := by
      have hD (n : WaveVector) : -n ∈ D ↔ n ∈ D := by
        simp only [D, retainedRegistryInputModes, Finset.mem_filter, hER, frequencyMagnitude_neg]
      by_cases hn : n ∈ D
      · simpa only [d, if_pos hn, if_pos ((hD n).mpr hn)] using
          velocityFourierCoeff_hermitian (hu.smoothPeriodicSolenoidal_slice hreg) n
      · simp only [d, if_neg hn, if_neg (fun h => hn ((hD n).mp h)), conjugateVelocity_zero]
    have hvR := periodicDyadicLerayLocalizedModes_reflect E hER test.zeroNotMem test.mask test.maskMeasurable test.maskBound haR (d t) hdR
    have hfR := periodicDyadicLerayLocalizedModes_reflect E hER test.zeroNotMem b hb hb₁ hbR (lo t) (by
      intro n
      by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, lowInputModes, frequencyMagnitude_neg, hn, hdR])
    have hgR := periodicDyadicLerayLocalizedModes_reflect E hER test.zeroNotMem patch hp hp₁ (periodicFloorPatchedMask_reflect M haR hbR) (hi t) (by
      intro n
      by_cases hn : frequencyMagnitude n ≤ M <;> simp [hi, frequencyMagnitude_neg, hn, hdR])
    have hsol (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (c : WaveVector → ComplexVelocity) (n : WaveVector) :
        waveDot n (periodicDyadicLerayLocalizedModes E a ha ha₁ c n) = 0 := by
      unfold periodicDyadicLerayLocalizedModes
      split_ifs <;> simp
    let s := g t - v t
    let near := lowInputModes (8 * M) (v t)
    have ⟨hG_eq, hH_eq, hU_eq⟩ := re_periodicConvectionWork_floor_split E (v t) (f t) (g t) (hv₀ t) (hf₀ t) (hg₀ t)
      hvR hfR hgR (hsol _ _ _ _) (hsol _ _ _ _) (hsol _ _ _ _)
    have hz_eq : z t = f t + g t := periodicFloorPatchedModes_eq_low_add_high K' M E test.zeroNotMem test.mask b
      test.maskMeasurable test.maskBound hb hb₁ (fun k hk => test.maskSupported k (fun h => hk (hK h))) hbK (d t)
    have hs_eq : z t - v t - f t = s := by rw [hz_eq]; dsimp only [s]; abel
    have hs₀ (n : WaveVector) (hn : n ∉ E) : s n = 0 := by simp [s, hg₀ t n hn, hv₀ t n hn]
    have ⟨hsupp, hsum⟩ := test.floorPatchedReceiver_sub_low_support_and_energy u t hK (zero_le_one.trans hM) hKM b hb hb₁ hbK
    change (∀ n, 4 * M ≤ frequencyMagnitude n → (z t - v t - f t) n = 0) at hsupp
    change (∑ n ∈ E, ‖(z t - v t - f t) n‖ ^ 2) ≤ 4 * test.floorReceiverEnergy M u t at hsum
    rw [hs_eq] at hsupp hsum
    have hfSupp (n : WaveVector) (hn : 4 * M < frequencyMagnitude n) : f t n = 0 := by
      by_cases hnE : n ∈ E
      · funext i
        have h := localizedSection_coeff_eq_zero_above_cutoff K' E test.zeroNotMem M b hb hb₁ hbK (lo t)
          (fun m hm => if_neg hm.not_ge) i n hn.le
        change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun k => f t k i)) n = 0 at h
        simpa only [mFourierCoeff_periodicModeSynthesis, if_pos hnE, Pi.zero_apply] using h
      · exact hf₀ t n hnE
    let size (a : WaveVector → ComplexVelocity) := Real.sqrt (∑ n ∈ E, ‖a n‖ ^ 2)
    have hsize₀ (a : WaveVector → ComplexVelocity) : 0 ≤ size a := Real.sqrt_nonneg _
    have hE₀ := cellEnergy_nonneg 0 u₀
    have hsize (D' : Finset WaveVector) (hD' : D' ⊆ E) (a : PeriodicFramePhase → ℝ)
        (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
        size (periodicDyadicLerayLocalizedModes E a ha ha₁ (fun n => if n ∈ D' then velocityFourierCoeff (fun x => u (x, t)) n else 0)) ≤
          Real.sqrt (cellEnergy 0 u₀) :=
      Real.sqrt_le_sqrt ((Finset.sum_le_sum fun n _ => norm_sq_floorVelocity_le_components _).trans
        (hu.periodicFloor_localized_energy_le_initial hν hreg D' E hD' test.zeroNotMem a ha ha₁))
    have hvSize := hsize D (Finset.filter_subset _ _) test.mask test.maskMeasurable test.maskBound
    have hfSize : size (f t) ≤ Real.sqrt (cellEnergy 0 u₀) := by
      have hlo' : lo t = fun n => if n ∈ D.filter (fun k => frequencyMagnitude k ≤ M) then velocityFourierCoeff (fun x => u (x, t)) n else 0 := by
        funext n
        by_cases hn : frequencyMagnitude n ≤ M <;> simp [lo, lowInputModes, d, hn]
      simpa only [f, hlo'] using hsize (D.filter _) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) b hb hb₁
    have hgSize : size (g t) ≤ Real.sqrt (cellEnergy 0 u₀) := by
      have hhi' : hi t = fun n => if n ∈ D.filter (fun k => M < frequencyMagnitude k) then velocityFourierCoeff (fun x => u (x, t)) n else 0 := by
        funext n
        by_cases hn : frequencyMagnitude n ≤ M
        · simp [hi, hn, not_lt_of_ge hn]
        · simp [hi, d, hn, lt_of_not_ge hn]
      simpa only [g, hhi'] using hsize (D.filter _) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) patch hp hp₁
    have hsSize : size s ≤ 2 * η := by
      refine (Real.sqrt_le_sqrt (hsum.trans (mul_le_mul_of_nonneg_left (henergy t ht) (by norm_num)))).trans_eq ?_
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), Real.sqrt_sq hη]
      norm_num
    have hnSize : size near ≤ η := (Real.sqrt_le_sqrt ((test.sum_sq_floorPatchedNearModes_le_receiverEnergy u t
      (zero_le_one.trans hM) hKM).trans (henergy t ht))).trans_eq (Real.sqrt_sq hη)
    have hprod {a b c : WaveVector → ComplexVelocity} {V : ℝ} (ha : size a ≤ Real.sqrt (cellEnergy 0 u₀))
        (hb : size b ≤ Real.sqrt (cellEnergy 0 u₀)) (hc : size c ≤ V) :
        size a * size b * size c ≤ cellEnergy 0 u₀ * V := by
      calc
        _ ≤ Real.sqrt (cellEnergy 0 u₀) * Real.sqrt (cellEnergy 0 u₀) * V :=
          mul_le_mul (mul_le_mul ha hb (hsize₀ _) (Real.sqrt_nonneg _)) hc (hsize₀ _) (by positivity)
        _ = _ := by rw [← sq, Real.sq_sqrt hE₀]
    have hwork (R : ℝ) (hR : 1 ≤ R) (a b c : WaveVector → ComplexVelocity)
        (ha : ∀ n ∉ E, a n = 0) (hb : ∀ n ∉ E, b n = 0) (hc : ∀ n, R < frequencyMagnitude n → c n = 0)
        {V : ℝ} (hprod : size a * size b * size c ≤ V) : |W a b c| ≤ 36 * R * (5 * R) ^ 2 * V := by
      have hroot : Real.sqrt ((5 * R) ^ 3) ≤ (5 * R) ^ 2 := by
        apply (Real.sqrt_le_left (sq_nonneg _)).mpr
        rw [← pow_mul, show (2 : ℕ) * 2 = 4 by norm_num, pow_succ (5 * R) 3]
        exact le_mul_of_one_le_right (pow_nonneg (by positivity) _) (by linarith only [hR])
      exact ((Complex.abs_re_le_norm _).trans (norm_periodicConvectionWork_le_of_low_receiver E hR a b c ha hb hc)).trans
        (mul_le_mul (mul_le_mul_of_nonneg_left hroot (by positivity)) hprod (by positivity) (by positivity))
    have hR₄ : 1 ≤ 4 * M := by linarith only [hM]
    have hR₈ : 1 ≤ 8 * M := by linarith only [hM]
    have hsmall (a b : WaveVector → ComplexVelocity) (ha₀ : ∀ n ∉ E, a n = 0) (hb₀ : ∀ n ∉ E, b n = 0)
        (haSize : size a ≤ Real.sqrt (cellEnergy 0 u₀)) (hbSize : size b ≤ Real.sqrt (cellEnergy 0 u₀)) : |W a b s| ≤ C := by
      refine (hwork (4 * M) hR₄ a b s ha₀ hb₀ (fun n hn => hsupp n hn.le) (hprod haSize hbSize hsSize)).trans_eq ?_
      dsimp only [C]
      ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hcut := periodicConvectionWork_eq_cut_receiver_of_low_inputs E (f t) (f t) (v t) hfSupp hfSupp
      have heq : F t = W (f t) (f t) near := by
        simpa only [F, W, near, lowInputModes, show 4 * M + 4 * M = 8 * M by ring] using congrArg Complex.re hcut
      rw [heq]
      refine (hwork (8 * M) hR₈ (f t) (f t) near (hf₀ t) (hf₀ t) (fun n hn => if_neg hn.not_ge)
        (hprod hfSize hfSize hnSize)).trans_eq ?_
      dsimp only [C]
      ring
    · change |W (f t) (g t) (v t)| ≤ C
      change W (f t) (g t) (v t) = -W (f t) (v t) s at hG_eq
      rw [hG_eq, abs_neg]
      exact hsmall (f t) (v t) (hf₀ t) (hv₀ t) hfSize hvSize
    · have hshift : W (v t) (v t) s = J t - W (v t) (v t) (f t) := by
        rw [← hs_eq]
        exact congrArg Complex.re (periodicConvectionWork_sub_receiver E (v t) (v t) (z t - v t) (f t))
      have hmixed : H t + J t = -W s (v t) (f t) + W (v t) (v t) s := by
        change H t + W (v t) (v t) (f t) = -W s (v t) (f t) at hH_eq
        linarith only [hH_eq, hshift]
      have hsmall' : |W s (v t) (f t)| ≤ C := by
        have hprod' : size s * size (v t) * size (f t) ≤ cellEnergy 0 u₀ * (2 * η) := by
          calc
            _ = size (v t) * size (f t) * size s := by ring
            _ ≤ _ := hprod hvSize hfSize hsSize
        refine (hwork (4 * M) hR₄ s (v t) (f t) hs₀ (hv₀ t) hfSupp hprod').trans_eq ?_
        dsimp only [C]
        ring
      rw [hmixed]
      exact (abs_add_le _ _).trans (by rw [abs_neg, two_mul]; exact add_le_add hsmall' (hsmall _ _ (hv₀ t) (hv₀ t) hvSize hvSize))
    · change |W (g t) (g t) (v t)| ≤ C
      change W (g t) (g t) (v t) = -W (g t) (v t) s at hU_eq
      rw [hU_eq, abs_neg]
      exact hsmall (g t) (v t) (hg₀ t) (hv₀ t) hgSize hvSize
  have hintegral {A : ℝ → ℝ} {B : ℝ} (hA : ContinuousOn A (Icc l q)) (hcap : ∀ t ∈ Icc l q, |A t| ≤ B) :
      |∫ t in l..q, A t| ≤ (q - l) * B := by
    calc
      _ ≤ ∫ t in l..q, |A t| := by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := A) hlq
      _ ≤ ∫ _ in l..q, B := intervalIntegral.integral_mono_on hlq (hA.abs.intervalIntegrable_of_Icc hlq) intervalIntegrable_const hcap
      _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
  change |∫ t in l..q, F t| + |∫ t in l..q, G t| + |(∫ t in l..q, H t) + ∫ t in l..q, J t| + |∫ t in l..q, U t| ≤ _
  rw [← intervalIntegral.integral_add (hH.intervalIntegrable_of_Icc hlq) (hJ.intervalIntegrable_of_Icc hlq)]
  calc
    _ ≤ (q - l) * (4 * C) + (q - l) * C + (q - l) * (2 * C) + (q - l) * C :=
      add_le_add (add_le_add (add_le_add (hintegral hF (fun t ht => (hpoint t ht).1))
        (hintegral hG (fun t ht => (hpoint t ht).2.1))) (hintegral (hH.add hJ) (fun t ht => (hpoint t ht).2.2.1)))
        (hintegral hU (fun t ht => (hpoint t ht).2.2.2))
    _ = _ := by dsimp only [C]; ring

set_option maxHeartbeats 1400000 in
/-- The high-input part of the receiver correction is bounded on every
    subinterval by the physical dissipation and the initial kinetic energy. -/
theorem PeriodicRetainedTransitionTest.viscosity_mul_abs_floorPatchedOldReceiverWork_sub_low_le
    {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M R T ν l q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hl : 0 ≤ l) (hlq : l ≤ q) (hq : q < T)
    (hK : K ⊆ K') (hM : 1 ≤ M) (hR : 8 * M ≤ R)
    (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
    (hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0) :
    ν * |test.floorPatchedOldReceiverWork u M none b hb hb₁ l q -
      test.floorPatchedOldReceiverWork u M (some R) b hb hb₁ l q| ≤
      ((144 * (4 * M) / R ^ 2) * Real.sqrt ((5 * (4 * M)) ^ 3) * (32 * Real.sqrt (cellEnergy 0 u₀))) *
        (dissipationMeasure T ν 0 u (Ioc l q)).toReal := by
  let D := retainedRegistryInputModes N E
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
  let v (t : ℝ) := periodicDyadicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound (d t)
  let patch := periodicFloorPatchedMask M test.mask b
  let hp := periodicFloorPatchedMask_measurable M test.maskMeasurable hb
  let hp₁ := periodicFloorPatchedMask_abs_le_one M test.maskBound hb₁
  let z (t : ℝ) := periodicDyadicLerayLocalizedModes E patch hp hp₁ (d t)
  let added (t : ℝ) := z t - v t
  let low (t : ℝ) := lowInputModes R (v t)
  let F (t : ℝ) := (periodicConvectionWork E (v t) (v t) (added t)).re
  let G (t : ℝ) := (periodicConvectionWork E (low t) (low t) (added t)).re
  let C := (144 * (4 * M) / R ^ 2) * Real.sqrt ((5 * (4 * M)) ^ 3) * (32 * Real.sqrt (cellEnergy 0 u₀))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) (Icc l q) := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hl)
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedModes E test.mask test.maskMeasurable test.maskBound d hd
  have hz := continuousOn_periodicLerayLocalizedModes E patch hp hp₁ d hd
  have ha (n : WaveVector) : ContinuousOn (fun t => added t n) (Icc l q) := (hz n).sub (hv n)
  have hlow (n : WaveVector) : ContinuousOn (fun t => low t n) (Icc l q) := by
    by_cases hn : frequencyMagnitude n ≤ R
    · simpa only [low, lowInputModes, if_pos hn] using hv n
    · simp only [low, lowInputModes, if_neg hn]
      exact continuousOn_const
  have hv₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : v t n = 0 := if_neg hn
  have hlow₀ (t : ℝ) (n : WaveVector) (hn : n ∉ E) : low t n = 0 := by simp [low, lowInputModes, hv₀ t n hn]
  have hF : ContinuousOn F (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E hv₀ hv hv ha)
  have hG : ContinuousOn G (Icc l q) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork_finite E hlow₀ hlow hlow ha)
  have hFG := hF.sub hG
  have hcap (t : ℝ) (ht : t ∈ Ico 0 T) : Real.sqrt (∑ n ∈ E, ‖added t n‖ ^ 2) ≤ 2 * Real.sqrt (cellEnergy 0 u₀) := by
    have hsum : (∑ n ∈ E, ‖added t n‖ ^ 2) ≤ 4 * cellEnergy 0 u₀ :=
      hu.sum_sq_floorPatchedAddedModes_le_initial hν ht D E (Finset.filter_subset _ _) test.zeroNotMem M
        test.mask b test.maskMeasurable test.maskBound hb hb₁
    refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  have hpoint (t : ℝ) (ht : t ∈ Icc l q) : ν * |F t - G t| ≤ C * dissipationDensity T ν 0 u t := by
    have hreg : t ∈ Ico 0 T := ⟨hl.trans ht.1, ht.2.trans_lt hq⟩
    let grad := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
    have hgrad : 0 ≤ grad := integral_nonneg (gradientSquared_nonneg _)
    have hnorm := test.norm_floorPatchedOldWork_sub_lowInputs_le hu hreg hK hM hR b hb hb₁ hbK
    change ‖periodicConvectionWork E (v t) (v t) (added t) - periodicConvectionWork E (low t) (low t) (added t)‖ ≤
      (144 * (4 * M) / R ^ 2) * Real.sqrt ((5 * (4 * M)) ^ 3) *
        ((16 * grad) * Real.sqrt (∑ n ∈ E, ‖added t n‖ ^ 2)) at hnorm
    have htrunc : |F t - G t| ≤ C * grad := by
      have h := (Complex.abs_re_le_norm (periodicConvectionWork E (v t) (v t) (added t) -
        periodicConvectionWork E (low t) (low t) (added t))).trans hnorm
      rw [Complex.sub_re] at h
      refine h.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hcap t hreg) (by positivity))
        (by positivity)).trans_eq ?_)
      dsimp only [C]
      ring
    rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) hreg]
    exact (mul_le_mul_of_nonneg_left htrunc hν).trans_eq (by change ν * (C * grad) = C * (ν * grad); ring)
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume l q :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hlq).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hq 0).mono_set fun _ ht => ⟨hl.trans ht.1.le, ht.2⟩)
  change ν * |(∫ t in l..q, F t) - ∫ t in l..q, G t| ≤ C * (dissipationMeasure T ν 0 u (Ioc l q)).toReal
  rw [← intervalIntegral.integral_sub (hF.intervalIntegrable_of_Icc hlq) (hG.intervalIntegrable_of_Icc hlq)]
  calc
    _ ≤ ∫ t in l..q, ν * |F t - G t| := by
      rw [intervalIntegral.integral_const_mul]
      exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := fun t => F t - G t) hlq) hν
    _ ≤ ∫ t in l..q, C * dissipationDensity T ν 0 u t :=
      intervalIntegral.integral_mono_on hlq (hFG.abs.intervalIntegrable_of_Icc hlq |>.const_mul ν) (hdiss.const_mul C) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν hl hlq hq 0]

/-- A single input cutoff controls the root-scaled error for every hull
    and every compact regular subinterval. -/
theorem SolvesOn.exists_root_mul_floorPatchedOldReceiverWork_sub_low_le
    {T ν M scale ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hscale : 0 ≤ scale) (hε : 0 < ε) :
    ∃ R₀ ≥ 8 * M, ∀ R ≥ R₀,
      ∀ {K K' : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
        (test : PeriodicRetainedTransitionTest K N E L) (_hK : K ⊆ K')
        (b : PeriodicFramePhase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1)
        (_hbK : ∀ k ∉ K', ∀ z : PacketPoint, b (k, z) = 0),
        ∀ {l q : ℝ}, 0 ≤ l → l ≤ q → q < T →
          scale * |test.floorPatchedOldReceiverWork u M none b hb hb₁ l q -
            test.floorPatchedOldReceiverWork u M (some R) b hb hb₁ l q| ≤ ε := by
  let A := (144 * (4 * M)) * Real.sqrt ((5 * (4 * M)) ^ 3) * (32 * Real.sqrt (cellEnergy 0 u₀))
  let B := cellEnergy 0 u₀ / 2
  let Z := scale * A * B
  let R₀ := max (8 * M) (1 + Z / (ν * ε))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB : 0 ≤ B := div_nonneg (cellEnergy_nonneg 0 u₀) (by norm_num)
  refine ⟨R₀, le_max_left _ _, ?_⟩
  intro R hR K K' N E L test hK b hb hb₁ hbK l q hl hlq hq
  have hRM : 8 * M ≤ R := (le_max_left _ _).trans hR
  have hR₁ : 1 ≤ R := by linarith only [hRM, hM]
  have hR₂ : Z / (ν * ε) ≤ R ^ 2 :=
    ((le_add_of_nonneg_left zero_le_one).trans ((le_max_right _ _).trans hR)).trans
      (by simpa only [one_mul, sq] using mul_le_mul_of_nonneg_right hR₁ (zero_le_one.trans hR₁))
  have hbudget : (dissipationMeasure T ν 0 u (Ioc l q)).toReal ≤ B :=
    ENNReal.toReal_le_of_le_ofReal hB
      ((measure_mono (subset_univ _)).trans (dissipationMeasure_univ_le hu hν.le 0))
  have htail := test.viscosity_mul_abs_floorPatchedOldReceiverWork_sub_low_le hu hν.le hl hlq hq hK hM hRM b hb hb₁ hbK
  have hcoef : (144 * (4 * M) / R ^ 2) * Real.sqrt ((5 * (4 * M)) ^ 3) * (32 * Real.sqrt (cellEnergy 0 u₀)) = A / R ^ 2 := by
    dsimp only [A]
    ring
  rw [hcoef] at htail
  apply le_of_mul_le_mul_left _ hν
  rw [mul_left_comm]
  calc
    _ ≤ scale * ((A / R ^ 2) * B) := mul_le_mul_of_nonneg_left
      (htail.trans (mul_le_mul_of_nonneg_left hbudget (div_nonneg hA (sq_nonneg R)))) hscale
    _ = Z / R ^ 2 := by dsimp only [Z]; ring
    _ ≤ ν * ε := (div_le_iff₀ (sq_pos_of_pos (zero_lt_one.trans_le hR₁))).mpr
      (by rw [mul_comm]; exact (div_le_iff₀ (mul_pos hν hε)).mp hR₂)

/-- A receiver-band energy cap bounds both the marked and the full signed
    two-low work on the same physical interval, uniformly over Fourier sections. -/
theorem SolvesOn.exists_floorLowLowWork_dissipation_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    ∃ C > (0 : ℝ), ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L M a b η : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L), 1 ≤ M → (∀ k ∈ K, M ≤ periodicDyadicScale k) →
      ∀ (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex),
      0 ≤ a → a ≤ b → b < T → 0 < η →
      (∀ t ∈ Icc a b, test.floorReceiverEnergy M u t ≤ η ^ 2) →
      let bound := C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc a b)).toReal
      ν * |test.floorLowLowBandMarkedWork hu M J marked a b| ≤ bound ∧ ν * |test.floorLowLowWork hu M a b| ≤ bound := by
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorLowLowBandSourceTest_le_inputEnergy
  refine ⟨C, hC, ?_⟩
  intro K N E L M a b η test hM hKM J marked ha hab hb hη henergy
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (t : ℝ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector (c t)
  let B := C * (M ^ 3 * Real.sqrt M) * η
  have hB : 0 < B := by dsimp only [B]; positivity
  have hG : ContinuousOn G (Icc a b) :=
    continuousOn_periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem test.mask
      test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hb n).mono (Icc_subset_Icc_left ha))
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : ‖G t‖ ≤ B := by
    dsimp only [G]
    rw [periodicFloorLowLowSourceTest_eq_bandSourceTest M K hKM test.shells N E test.zeroNotMem
        test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorBound,
      periodicFloorLowLowBandSourceTest_eq_cutReceiver M K hKM test.shells N E test.zeroNotMem
        test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector]
    have h := hsource M hM K test.shells N E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable
      test.maskBound test.maskSupported test.selector test.selectorMeasurable test.selectorBound (c t)
    refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (Real.sqrt_le_sqrt (henergy t ht)).trans_eq (Real.sqrt_sq hη.le)
  constructor
  · have hpay := hu.dissipation_of_markedPacketWork hν ha hab hb hB (ownershipMarkedInputPairs J marked) G hG hbound
      (b := |test.floorLowLowMarkedWork hu M J marked a b|) le_rfl
    rw [← test.floorLowLowMarkedWork_eq_band hu hKM J marked]
    exact ((div_le_iff₀ hB).mp hpay).trans_eq (mul_comm _ _)
  · let F := normalizedFourierSourceAt hu zero_lt_one 0
    let work (t : ℝ) := (⟪G t, F t⟫_ℂ).re
    have hF : ContinuousOn F (Icc a b) := (hu.continuousOn_physicalPeriodicSource hb).mono (Icc_subset_Icc_left ha)
    have hwork : ContinuousOn work (Icc a b) := Complex.continuous_re.comp_continuousOn (hG.inner hF)
    have hpoint (t : ℝ) (ht : t ∈ Icc a b) : ν * |work t| ≤ B * dissipationDensity T ν 0 u t := by
      have ht' : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt hb⟩
      have htime : physicalTime 1 0 t = t := by simp [physicalTime]
      have hpay : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
        dsimp only [F]
        rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
          norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
          dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
      have h := (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm (G t) (F t)).trans
        (mul_le_mul_of_nonneg_right (hbound t ht) (norm_nonneg _)))
      exact (mul_le_mul_of_nonneg_left h hν.le).trans_eq (by rw [mul_left_comm, hpay])
    have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume a b :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
        ((dissipationDensity_integrableOn hu.velocitySmooth hb 0).mono_set fun _ ht => ⟨ha.trans ht.1.le, ht.2⟩)
    change ν * |∫ t in a..b, work t| ≤ B * (dissipationMeasure T ν 0 u (Ioc a b)).toReal
    calc
      _ ≤ ∫ t in a..b, ν * |work t| := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (f := work) hab) hν.le
      _ ≤ ∫ t in a..b, B * dissipationDensity T ν 0 u t := intervalIntegral.integral_mono_on hab
        ((hwork.abs.intervalIntegrable_of_Icc hab).const_mul ν) (hdiss.const_mul B) hpoint
      _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le ha hab hb 0]

/-- Marked Taylor work is bounded by physical dissipation on the same
    interval, with the chart-core volume included in the coefficient. -/
theorem SolvesOn.exists_retainedTransition_floorTaylor_markedWork_dissipation_bound
    {T ν M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 0 ≤ M) (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ {r s a b radius : ℝ}, 0 ≤ r → r ≤ a → a ≤ b → b ≤ s → s < T → 0 < radius →
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
        (chart : FloorTaylorChart r s radius) (J : Finset OwnershipSpatialSourceIndex)
        (marked : Finset OwnershipInputPacketIndex),
        ν * |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked a b| ≤
          C * radius ^ 5 * (dissipationMeasure T ν 0 u (Ioc a b)).toReal := by
  obtain ⟨C, hC, htest⟩ := hu.exists_uniform_floorTaylorSourceTest_core_bound hν.le hM N
  refine ⟨8 * C, by positivity, ?_⟩
  intro r s a b radius hr ha hab hb hs hR K E L test chart J marked
  let G (t : ℝ) := periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))) (chart.center t) (fun x => chart.cutoff (t, x))
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hbound (t : ℝ) (ht : t ∈ Icc a b) : ‖G t‖ ≤ 8 * C * radius ^ 5 := by
    have ht' := hsub ht
    have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
      continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht', mem_univ _⟩))
    calc
      _ ≤ C * (radius ^ 2 * min 1 ((2 * |radius|) ^ 3)) :=
        htest radius t ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩ K test.shells E test.zeroNotMem test.sectionCovered
          (fun k hk => (test.shellsBelow k hk).le) test.mask test.maskMeasurable test.maskBound test.maskSupported
          test.selector test.selectorBound (chart.center t) (fun x => chart.cutoff (t, x)) hχ
          (chart.cutoffBound t ht') (chart.cutoffRadius t ht')
      _ ≤ C * (radius ^ 2 * (2 * |radius|) ^ 3) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg _)) hC.le
      _ = _ := by rw [abs_of_pos hR]; ring
  exact test.mul_abs_floorTaylorMarkedWork_le_dissipation hu chart J marked hν hr ha hab hb hs
    (show 0 < 8 * C * radius ^ 5 by positivity) hbound

set_option maxHeartbeats 2000000 in
/-- Restricting the retained test to a later chart segment subtracts the
    two prefix values with the same mask, receiver and marked pairs. -/
theorem PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork_eq_prefix_sub
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r s M radius a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (test : PeriodicRetainedTransitionTest K N E L)
    (hu : SolvesOn (before T) ν u₀ u p) (chart : FloorTaylorChart r s radius)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hr : 0 ≤ r) (hs : s < T) (ha : r ≤ a) (hab : a ≤ b) (hb : b ≤ s) :
    let run := test.floorTaylorUnmarkedWork (M := M) hu chart J marked
    test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked a b = run b - run a := by
  intro run
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let G (t : ℝ) := periodicFloorTaylorSourceTest M test.shells N E test.zeroNotMem test.mask test.maskMeasurable
    test.maskBound test.selector (velocityFourierCoeff (fun x => u (x, t))) (chart.center t) (fun x => chart.cutoff (t, x))
  let direct (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  let spent (t : ℝ) := (∑ z ∈ ownershipMarkedInputPairs J marked,
    ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  have hF : ContinuousOn F (Icc r s) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hG : ContinuousOn G (Icc r s) := test.continuousOn_floorTaylorChartSource (M := M) hu chart hr hs
  have hd : ContinuousOn direct (Icc r s) := Complex.continuous_re.comp_continuousOn (hG.inner hF)
  have hm : ContinuousOn spent (Icc r s) := by
    apply Complex.continuous_re.comp_continuousOn
    refine continuousOn_finset_sum _ fun z _ => ?_
    let Lz := innerSL ℂ (physicalSourcePacketAtom z)
    simpa only [physicalSourcePacketAnalysis_apply] using
      (Lz.continuous.comp_continuousOn hG).inner (Lz.continuous.comp_continuousOn hF)
  have hwork (v w : ℝ) (hv : r ≤ v) (hvw : v ≤ w) (hw : w ≤ s) :
      test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked v w = ∫ t in v..w, (direct t - spent t) := by
    have hsub : Icc v w ⊆ Icc r s := fun _ ht => ⟨hv.trans ht.1, ht.2.trans hw⟩
    rw [intervalIntegral.integral_sub ((hd.mono hsub).intervalIntegrable_of_Icc hvw)
      ((hm.mono hsub).intervalIntegrable_of_Icc hvw)]
    change periodicFloorTaylorRunningWork M test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
      test.selector u chart.center chart.cutoff v w - (∫ t in v..w, spent t) =
      (∫ t in v..w, direct t) - (∫ t in v..w, spent t)
    refine congrArg (fun x => x - (∫ t in v..w, spent t)) ?_
    unfold periodicFloorTaylorRunningWork
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hvw] at ht
    have ht' := hsub ht
    have hχ : Continuous (fun x => chart.cutoff (t, x)) :=
      continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ _ => ⟨ht', mem_univ _⟩))
    exact (hu.floorTaylorSourceTest_pairing_eq_taylor ⟨hr.trans ht'.1, ht'.2.trans_lt hs⟩
      M test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector
      (chart.center t) (fun x => chart.cutoff (t, x)) hχ).symm
  change test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked a b =
    test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked r b -
      test.floorTaylorUnmarkedIntervalWork (M := M) hu chart J marked r a
  rw [hwork a b ha hab hb, hwork r b le_rfl (ha.trans hab) hb, hwork r a le_rfl ha (hab.trans hb)]
  have hcont := hd.sub hm
  have hleft := (hcont.mono (Icc_subset_Icc_right (hab.trans hb))).intervalIntegrable_of_Icc (μ := volume) ha
  have hsub : Icc a b ⊆ Icc r s := fun _ ht => ⟨ha.trans ht.1, ht.2.trans hb⟩
  have hright := (hcont.mono hsub).intervalIntegrable_of_Icc (μ := volume) hab
  linarith only [intervalIntegral.integral_add_adjacent_intervals hleft hright]

/-- The finite Taylor records are fixed before choosing the chart and mask. -/
structure RetainedFloorTaylorRegistry {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (r s M radius charge : ℝ) (N : ℕ) where
  frontier : ℝ
  frontier_pos : 0 < frontier
  packets : Finset OwnershipSpatialSourceIndex
  records : Register
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower e.1 e.2 = frontier ∧ ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier
  first_crossing : ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (chart : FloorTaylorChart r s radius)
    (marked : Finset OwnershipInputPacketIndex) {q : ℝ}, q ∈ Ioc r s →
    let work := test.floorTaylorUnmarkedWork (M := M) hu chart packets marked
    charge < |work q| → ∃ t ∈ Ioo r q, |work t| = charge ∧ (∀ v ∈ Ico r t, |work v| < charge) ∧
      ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
        (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ v ∈ Ioo r t, (P, v) ∈ records)

theorem SolvesOn.exists_retainedTransition_floorTaylor_registry
    {T ν r s M radius charge : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hcharge : 0 < charge) (hM : 0 ≤ M) (N : ℕ) : Nonempty (RetainedFloorTaylorRegistry hu r s M radius charge N) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrecords, hfind⟩ :=
    hu.exists_floorTaylor_unmarked_input_crossing_registry (R := radius) hν hr hrs hs hcharge hM N
  refine ⟨⟨frontier, hfrontier, J, records, hcard, hrecords, ?_⟩⟩
  intro K E L test chart marked q hq work hbad
  exact hfind K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
    test.mask test.maskMeasurable test.maskBound test.maskSupported test.selector test.selectorMeasurable test.selectorBound
    chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous chart.cutoffCompact chart.cutoffBound
    chart.cutoffRadius marked hq le_rfl hbad

noncomputable def RetainedFloorTaylorRegistry.events
    {T ν r s M radius charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTaylorRegistry hu r s M radius charge N) : Register :=
  floorTaylorQueueEvents (ownershipRegistryInputLabels registry.packets) registry.records r registry.frontier
    (fun P => hu.ownershipInputClusterPower P r)

private theorem exists_fresh_floorQueueEvent
    {r t frontier : ℝ} {labels : Finset OwnershipInputPacketIndex} {records active : Register}
    {power : Finset OwnershipInputPacketIndex → ℝ} {P : Finset OwnershipInputPacketIndex}
    (hP : P ⊆ labels) (hne : P.Nonempty) (hfresh : ∀ j ∈ P, j ∉ floorTaylorQueueMarks active)
    (hrecord : frontier ≤ power P ∨ ∃ v ∈ Ioo r t, (P, v) ∈ records) :
    ∃ v, (P, v) ∈ floorTaylorQueueEvents labels records r frontier power ∧
      (P, v) ∉ active ∧ (v = r ∨ v ∈ Ioo r t) := by
  classical
  obtain ⟨v, hv, hwhen⟩ : ∃ v : ℝ, (P, v) ∈ floorTaylorQueueEvents labels records r frontier power ∧
      (v = r ∨ v ∈ Ioo r t) := by
    rcases hrecord with hreset | ⟨v, hv, hrec⟩
    · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset⟩, rfl⟩), Or.inl rfl⟩
    · exact ⟨v, Finset.mem_union_left _ hrec, Or.inr hv⟩
  refine ⟨v, hv, fun ha => ?_, hwhen⟩
  obtain ⟨j, hj⟩ := hne
  exact hfresh j hj (Finset.mem_biUnion.mpr ⟨(P, v), ha, hj⟩)

/-- The Taylor test inserts its actual first input record in the shared hull. -/
theorem RetainedFloorTaylorRegistry.crossing_inserts
    {T ν r s M radius charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorTaylorRegistry hu r s M radius charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (chart : FloorTaylorChart r s radius) (active : Register) {q : ℝ} (hq : q ∈ Ioc r s) :
    let work := test.floorTaylorUnmarkedWork (M := M) hu chart registry.packets (floorTaylorQueueMarks active)
    charge < |work q| → ∃ t ∈ Ioo r q, |work t| = charge ∧ (∀ v ∈ Ico r t, |work v| < charge) ∧
      ∃ e ∈ registry.events, e ∉ active ∧ e.1.Nonempty ∧
        (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (e.2 = r ∨ e.2 ∈ Ioo r t) := by
  classical
  intro work hbad
  obtain ⟨t, ht, hhit, hfirst, P, hP, hne, hfresh, hrecord⟩ :=
    registry.first_crossing test chart (floorTaylorQueueMarks active) hq hbad
  obtain ⟨v, hv, hnew, hwhen⟩ := exists_fresh_floorQueueEvent (r := r) (t := t) (records := registry.records)
    (power := fun Q => hu.ownershipInputClusterPower Q r) hP hne (fun j hj => (hfresh j hj).1) hrecord
  exact ⟨t, ht, hhit, hfirst, (P, v), hv, hnew, hne, hfresh, hwhen⟩

noncomputable def RetainedFloorChartRegistry.events
    {T ν r s M radius charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorChartRegistry hu r s M radius charge N) : Register :=
  floorTaylorQueueEvents (ownershipRegistryInputLabels registry.packets) registry.records r registry.frontier
    (fun P => hu.ownershipInputClusterPower P r)

/-- Excess unmarked affine or exterior work adds a fresh input record. -/
theorem RetainedFloorChartRegistry.crossing_inserts
    {T ν r s M radius charge : ℝ} {N : ℕ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : RetainedFloorChartRegistry hu r s M radius charge N)
    {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
    (part : FloorChartContribution) (chart : FloorTaylorChart r s radius) (active : Register)
    {q : ℝ} (hq : q ∈ Ioc r s) :
    let work := test.floorChartUnmarkedWork hu part M chart.center chart.cutoff registry.packets (floorTaylorQueueMarks active) r
    charge < |work q| → ∃ t ∈ Ioo r q, |work t| = charge ∧ (∀ v ∈ Ico r t, |work v| < charge) ∧
      ∃ e ∈ registry.events, e ∉ active ∧ e.1.Nonempty ∧
        (∀ j ∈ e.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (e.2 = r ∨ e.2 ∈ Ioo r t) := by
  intro work hbad
  obtain ⟨t, ht, hhit, hfirst, P, hP, hne, hfresh, hrecord⟩ :=
    registry.first_crossing_unmarked test part chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
      chart.cutoffBound chart.cutoffRadius (floorTaylorQueueMarks active) hq hbad
  obtain ⟨v, hv, hnew, hwhen⟩ := exists_fresh_floorQueueEvent (r := r) (t := t) (records := registry.records)
    (power := fun Q => hu.ownershipInputClusterPower Q r) hP hne (fun j hj => (hfresh j hj).1) hrecord
  exact ⟨t, ht, hhit, hfirst, (P, v), hv, hnew, hne, hfresh, hwhen⟩

private theorem exists_rootScale_shell_range (floor upper : ℝ) :
    ∃ K : Finset ℤ, ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper := by
  classical
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt upper (by norm_num : (1 : ℝ) < 2)
  let K := ((Finset.range N).image (fun k : ℕ => (k : ℤ))).filter
    (fun k => 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
  refine ⟨K, fun k => ⟨fun hk => (Finset.mem_filter.mp hk).2, fun hk => ?_⟩⟩
  have hlt : k < (N : ℤ) := by
    by_contra! h
    have hN' : upper < periodicDyadicScale (N : ℤ) := by simpa only [periodicDyadicScale, zpow_natCast] using hN
    have hk' : periodicDyadicScale k ≤ 4 * periodicDyadicScale k :=
      le_mul_of_one_le_left (periodicDyadicScale_pos k).le (by norm_num)
    exact (hN'.trans_le (periodicDyadicScale_mono h)).not_ge (hk'.trans hk.2.2)
  have hcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk.1.le
  have hlt' : (k.toNat : ℤ) < (N : ℤ) := hcast.trans_lt hlt
  have hnat : k.toNat < N := by exact_mod_cast hlt'
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k.toNat, Finset.mem_range.mpr hnat, hcast⟩, hk⟩

set_option maxHeartbeats 6100000 in
/-- With a retained terminal detector, saturation either pays at the fixed
    total-work rate or stops at a charged input event outside the recurrent
    shell range and yields its earlier velocity test. The same width and
    amplitude control the floor error on a section padded through the
    retained input bands. The common tolerance for Taylor, affine, and
    exterior work is fixed before the records and mask are chosen. -/
theorem SolvesOn.exists_rootScale_canonicalTotalWork_payment_or_outside_band_at_terminal_visit
    {γ : Type*} {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) :
    ∃ C > (0 : ℝ), ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
    ∀ {basePoint : Space} (w : FourierFrontierInterval (T := T) (ν := ν) u basePoint),
      ∀ {r scale R floor reset charge : ℝ}, 0 ≤ r → r < w.paid.right → 1 ≤ scale → 0 < R → 0 < charge →
      w.paid.scale ≤ R * scale → 4 * floor ≤ w.parameter ^ 3 →
      scale * highVelocityEnergy (fun x => u (x, r)) floor ≤ reset →
      ∀ m : ℕ, 0 < m → ∀ floorTolerance > (0 : ℝ), ∀ taylorTolerance > (0 : ℝ),
      let detector := fourierFrontierEnergy ν / R / 4
      let B := 3072 * R
      let workFloor := max 0 floor
      let remainderLevel := charge / 8 / scale
      let remainderMinimum := remainderLevel / 2
      reset + 2 * charge < detector →
      ∃ K : Finset ℤ, (∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ B * scale) ∧
      ∃ cover ⊆ K, (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ cover) ∧
      (∀ k ∈ cover, ∃ n ∈ w.output, n ∈ periodicDyadicBandModes k) ∧
      ∃ L ≥ (1 : ℝ), ∃ N : ℕ, ∃ cut : ℕ,
        B * scale ≤ 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ∧
        4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      let testBound := testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5
      ∃ frontier > (0 : ℝ),
        frontier = recurrentInputRegistryFrontier u r w.paid.right (charge / 4 / scale) testBound / 2 ∧
        ∃ J : Finset OwnershipSpatialSourceIndex,
        let labels := ownershipRegistryInputLabels J
        ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
        (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r w.paid.right ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
        ∃ floorFrontier > (0 : ℝ), ∃ floorPackets : Finset OwnershipSpatialSourceIndex,
        let floorLabels := ownershipRegistryInputLabels floorPackets
        ∃ floorRecords : Register, floorRecords.card ≤ 2 ^ floorLabels.card ∧
        (∀ x ∈ floorRecords, x.1 ⊆ floorLabels ∧ x.2 ∈ Ioc r w.paid.right ∧ hu.ownershipInputClusterPower x.1 x.2 = floorFrontier ∧
          ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < floorFrontier) ∧
        ∃ aboveFloorRegistry : RetainedAboveFloorRegistry hu r w.paid.right workFloor (charge / 16 / scale) (cut + 3),
        aboveFloorRegistry.bound = aboveTestConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5 ∧
        ∃ floorResidualRegistry : RetainedFloorResidualRegistry hu r w.paid.right workFloor (remainderLevel / 4) (cut + 3),
        ∃ taylorRegistry : RetainedFloorTaylorRegistry hu r w.paid.right workFloor scale⁻¹ taylorTolerance (cut + 3),
        ∃ chartRegistry : RetainedFloorChartRegistry hu r w.paid.right workFloor scale⁻¹ taylorTolerance (cut + 3),
        ∃ transportRegistry : RetainedFloorTransportRegistry hu r w.paid.right (charge / 16 / scale) (cut + 3),
        ∀ (E : Finset WaveVector), w.output ⊆ E → (0 : WaveVector) ∉ E →
        (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
        let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
        ∃ Epad ⊇ Ereg, (0 : WaveVector) ∉ Epad ∧ (∀ n, -n ∈ Epad ↔ n ∈ Epad) ∧
        (∀ k : ℕ, k < cut + 3 + 2 → periodicDyadicBandModes (k : ℤ) ⊆ Epad) ∧
        let inputModes := retainedRegistryInputModes (cut + 3) Ereg
        let admitted := bandAdmittedLabels labels K inputModes
        let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
        let extraEvents := (aboveFloorRegistry.admittedEvents K Epad ∪ floorResidualRegistry.admittedEvents K Epad) ∪
          (taylorRegistry.events ∪ (chartRegistry.events ∪ transportRegistry.admittedEvents K Epad workFloor))
        let events := floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier power ∪ extraEvents
        ∀ (base : ℤ → Finset γ), (∀ k ∈ cover, (base k).Nonempty) →
        ∀ (Ω : ℤ → γ → Set PacketPoint), (∀ k ∈ K, ∀ j ∈ base k, (Ω k j).Nonempty) →
        ∀ chart : FloorTaylorChart r w.paid.right scale⁻¹,
        ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ initial ⊆ events,
          ∃ q ∈ Ioo r w.paid.right,
            ν * (charge / 4) / (C * (B ^ 2 * Real.sqrt B) * Real.sqrt detector) ≤
                (dissipationMeasure T ν 0 u (Ioc r q)).toReal ∨
            EarlierOutsideRootBandInputEvent labels records power inputModes r frontier floor (B * scale) q ∧
            OneSidedInputVelocityTest labels u r q frontier floor (B * scale)
              (4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ)) ∧
            ∃ test : PeriodicRetainedTransitionTest K (cut + 3) Epad L,
              charge / 4 / scale ≤ test.runningWork u r q ∧ test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) ∧
              (∀ k x n, test.mask (k, (x, -n)) = test.mask (k, (x, n))) ∧
              (∀ t ∈ Icc r q, scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ detector) ∧
              aboveFloorRegistry.WorkWithinToleranceOrBandExit test floor (B * scale) q ∧
              (∃ active ⊆ events, (transportRegistry.WorkWithinToleranceOrExit test workFloor floor (B * scale) q active ∧
                transportRegistry.UnmarkedWorkWithinToleranceOrExit test workFloor floor (B * scale) q active ∧
                (∀ lowSecond {a t : ℝ}, r ≤ a → a ≤ t → t ≤ q →
                  |test.floorTransportMarkedWorkInPlacement hu workFloor a t transportRegistry.packets
                      (transportRegistry.markedHighInputs K Epad workFloor active) lowSecond -
                    test.floorTransportLocalizedMarkedWorkInPlacement hu workFloor a t transportRegistry.packets
                      (transportRegistry.markedHighInputs K Epad workFloor active) lowSecond| ≤ taylorTolerance)) ∧
                (test.second = false →
                (∀ t ∈ Icc r q, |test.floorTaylorUnmarkedWork (M := workFloor) hu chart taylorRegistry.packets
                  (floorTaylorQueueMarks active) t| ≤ taylorTolerance) ∧
                ∀ part t, t ∈ Icc r q →
                  |test.floorChartUnmarkedWork hu part workFloor chart.center chart.cutoff chartRegistry.packets
                    (floorTaylorQueueMarks active) r t| ≤ taylorTolerance)) ∧
              (test.second = false →
                floorResidualRegistry.WorkWithinToleranceOrExit test floor (B * scale) q remainderLevel remainderMinimum ∧
                test.floorRemainderError hu workFloor r q ≤ floorTolerance ∧
                (|test.highInputWork hu workFloor r q| + |test.floorLowFirstTransportWork workFloor u r q| +
                    floorTolerance < remainderLevel →
                  test.FloorRemainderCrossing hu workFloor remainderMinimum r q remainderLevel floorFrontier
                    floorLabels floorRecords)) := by
  classical
  obtain ⟨C, hC, testConstant, htest, hqueue⟩ :=
    hu.exists_totalWork_signedTraceQueue_energy_payment_or_event (γ := γ ⊕ FloorTaylorEvent) hν hu₀ hmean
  obtain ⟨aboveTestConstant, haboveTest, haboveRegistry⟩ := hu.exists_retainedTransition_aboveFloor_registry hν.le
  refine ⟨C, hC, testConstant, htest, aboveTestConstant, haboveTest, ?_⟩
  intro basePoint w r scale R floor reset charge hr hrs hscale hR hcharge hband hfloor hreset m hm
    floorTolerance hfloorTolerance taylorTolerance htaylorTolerance detector B workFloor remainderLevel remainderMinimum hgap
  let s := w.paid.right
  let gap := (detector - (reset + 2 * charge)) / 2
  let ε := gap / (2 * scale)
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale
  have hdetector : 0 < detector := div_pos (div_pos (fourierFrontierEnergy_pos hν) hR) (by norm_num)
  have hgap₀ : 0 < gap := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hε : 0 < ε := div_pos hgap₀ (by positivity)
  have hεgap : scale * ε < gap := by
    rw [show scale * ε = gap / 2 by dsimp only [ε]; field_simp [hscale₀.ne']]
    exact half_lt_self hgap₀
  obtain ⟨K, hK⟩ := exists_rootScale_shell_range floor (B * scale)
  let cover := K.filter (fun k => ∃ n ∈ w.output, n ∈ periodicDyadicBandModes k)
  have hcoverK : cover ⊆ K := Finset.filter_subset _ _
  have hcover (n : WaveVector) (hn : n ∈ w.output) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover := by
    refine Finset.mem_filter.mpr ⟨(hK k).mpr ⟨?_, ?_, ?_⟩, n, hn, hk⟩
    · exact lt_of_not_ge fun h => by rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hk; exact Finset.notMem_empty _ hk
    · have h := (hfloor.trans (w.aboveResetCutoff n hn).le).trans_lt (mem_periodicDyadicBandModes.mp hk).2
      linarith only [h]
    · have hupper : periodicDyadicScale k ≤ 768 * (R * scale) :=
        ((mem_periodicDyadicBandModes.mp hk).1.trans (w.belowOutputCutoff n hn)).le.trans
          (mul_le_mul_of_nonneg_left hband (by norm_num))
      rw [show B * scale = 4 * (768 * (R * scale)) by dsimp only [B]; ring]
      exact mul_le_mul_of_nonneg_left hupper (by norm_num)
  obtain ⟨L₀, hL₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, N, cut, hretainCut, hcut, deficit, hdeficit,
    frontier, hfrontier, hfrontierEq, J, records, hcard, hrec, hrun⟩ :=
    hqueue hr hrs w.paid.rightLtTerminal hε m hscale (show 0 < B by dsimp only [B]; positivity)
      (Real.sqrt_pos.mpr hdetector) hcharge hreset
  have hremainderLevel : 0 < remainderLevel := by dsimp only [remainderLevel]; positivity
  obtain ⟨floorFrontier, hfloorFrontier, floorPackets, floorRecords, hfloorCard, hfloorRecords, hfloorRoute⟩ :=
    hu.exists_retainedTransition_floorRemainder_registry hν.le hr hrs w.paid.rightLtTerminal
      (le_max_left 0 floor) (half_pos hremainderLevel) (cut + 3)
  obtain ⟨aboveFloorRegistry, haboveBound⟩ := haboveRegistry
    (M := workFloor) hr hrs w.paid.rightLtTerminal (show 0 < charge / 16 / scale by positivity) (cut + 3)
  obtain ⟨floorResidualRegistry⟩ := hu.exists_retainedTransition_floorResidual_registry (M := workFloor)
    hν.le hr hrs w.paid.rightLtTerminal (show 0 < remainderLevel / 4 by positivity) (cut + 3)
  obtain ⟨taylorRegistry⟩ := hu.exists_retainedTransition_floorTaylor_registry (M := workFloor) (radius := scale⁻¹)
    hν.le hr hrs w.paid.rightLtTerminal htaylorTolerance (le_max_left 0 floor) (cut + 3)
  obtain ⟨chartRegistry⟩ := hu.exists_retainedFloorChartRegistry (M := workFloor) (radius := scale⁻¹)
    hν.le hr hrs w.paid.rightLtTerminal (le_max_left 0 floor) (inv_nonneg.mpr hscale₀.le) htaylorTolerance (cut + 3)
  obtain ⟨transportRegistry⟩ := hu.exists_retainedFloorTransportRegistry hν.le hr hrs w.paid.rightLtTerminal
    (show 0 < charge / 16 / scale by positivity) (cut + 3)
  obtain ⟨Lfloor, _, Afloor, _, hfloorError⟩ := hu.exists_retainedTransition_floorError_collars hν hr hrs.le
    w.paid.rightLtTerminal (show 0 ≤ workFloor from le_max_left _ _) hfloorTolerance m hm
  obtain ⟨L, hL, habsorb, hbudget⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy 0 u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ Lfloor)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg 0 u₀) zero_le_one hCₗ zero_lt_one hscale₀ hεgap
  have hL₀L := (le_max_left L₀ Lfloor).trans habsorb
  have hLfloorL := (le_max_right L₀ Lfloor).trans habsorb
  obtain ⟨τ, hτ, Aenergy, hAenergy, hbudget⟩ := hbudget 0
  refine ⟨K, hK, cover, hcoverK, hcover, fun k hk => (Finset.mem_filter.mp hk).2,
    L, hL, N, cut, hretainCut, hcut, frontier, hfrontier, hfrontierEq,
    J, records, hcard, hrec, floorFrontier, hfloorFrontier, floorPackets, floorRecords, hfloorCard, hfloorRecords,
    aboveFloorRegistry, haboveBound, floorResidualRegistry, taylorRegistry, chartRegistry, transportRegistry, ?_⟩
  intro E hDE hE₀ hER hKE Ereg
  have hEreg₀ : (0 : WaveVector) ∉ Ereg := by
    intro h
    rcases Finset.mem_union.mp h with hE | hull
    · exact hE₀ hE
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hull
      exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk
  obtain ⟨Epad, hpadReg, hEpad₀, hEpadR, _, hpadBands⟩ :=
    exists_retainedTransition_padded_section K (cut + 3) Ereg hEreg₀
  refine ⟨Epad, hpadReg, hEpad₀, hEpadR, hpadBands, ?_⟩
  intro inputModes admitted power extraEvents events base hbase Ω hΩ chart
  have hinput₀ : (0 : WaveVector) ∉ inputModes := fun h => hEreg₀ (Finset.mem_filter.mp h).1
  let lowSlices := (ownershipRegistryInputLabels taylorRegistry.packets ∪ ownershipRegistryInputLabels chartRegistry.packets).image
    (fun j => j.1.elim (fun _ => 0) (fun d => d.1.toNat))
  let S := K.image Int.toNat ∪ lowSlices
  let seedBase (k : ℤ) := (base k).map (⟨Sum.inl, Sum.inl_injective⟩ : γ ↪ γ ⊕ FloorTaylorEvent)
  let traces := floorTaylorCanonicalTraceTags (γ := γ) S L floorTaylorEventPacketSeed
  let Ω' := floorTaylorCanonicalTraceSets S L Ω floorTaylorEventPacketSeed
  let H := floorTaylorQueueHull seedBase traces events
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le hL) Ω'
  have hseedBase (k : ℤ) (hk : k ∈ cover) : (seedBase k).Nonempty := by
    obtain ⟨i, hi⟩ := hbase k hk
    exact ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, hi, rfl⟩⟩
  have hbaseH (active : Register) (k : ℤ) : seedBase k ⊆ H active k := by
    letI : DecidableEq (γ ⊕ FloorTaylorEvent) := Classical.decEq _
    exact Finset.subset_union_left
  have hΩ' (active : Register) (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent)
      (hj : j ∈ H active k) : (Ω' k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K S L base Ω hΩ floorTaylorEventPacketSeed events active k hk j hj
  have hρ (active : Register) (k : ℤ) (hk : k ∈ K) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ H active k) :
      Measurable (ρ k j) := periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le hL) (hΩ' active k hk j hj)
  have hseedρ (k : ℤ) (hk : k ∈ cover) (j : γ ⊕ FloorTaylorEvent) (hj : j ∈ seedBase k) : Measurable (ρ k j) :=
    hρ ∅ k (hcoverK hk) j (hbaseH ∅ k hj)
  let P (active : Register) := floorTaylorQueueMarks active ∩ admitted
  have hpacketCover (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
      (labels : Finset OwnershipInputPacketIndex) (active : Register) (ha : active ∈ events.powerset) :
      ∀ j ∈ floorTaylorQueueMarks active ∩ bandAdmittedLabels labels K D,
        ∀ n ∈ D ∩ ownershipInputPacketModes j, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H active k).Nonempty := by
    refine floorTaylorCanonicalHull_covers_selected_input_bands_of_subset K S Finset.subset_union_left L
      base events active (Finset.mem_powerset.mp ha)
      D hD₀ _ Finset.inter_subset_left ?_
    exact fun j hj n hn k hk => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2 n hn k hk
  obtain ⟨Apacket, hApacket, hretain⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K Ereg inputModes hEreg₀ (Finset.filter_subset _ _) H P ρ L (fun x _ => hρ x)
    (hpacketCover inputModes hinput₀ (ownershipRegistryInputLabels J)) hdeficit
  let aboveModes := (retainedRegistryInputModes (cut + 3) Epad).filter (fun n => workFloor < frequencyMagnitude n)
  let aboveLabels := ownershipRegistryInputLabels aboveFloorRegistry.packets
  let Pabove (active : Register) := floorTaylorQueueMarks active ∩ bandAdmittedLabels aboveLabels K aboveModes
  have hAboveE : aboveModes ⊆ Epad := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hAbove₀ : (0 : WaveVector) ∉ aboveModes := fun h => hEpad₀ (hAboveE h)
  obtain ⟨Aabove, _, hretainAbove⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K Epad aboveModes hEpad₀ hAboveE H Pabove ρ L (fun x _ => hρ x)
    (hpacketCover aboveModes hAbove₀ aboveLabels) aboveFloorRegistry.deficit_pos
  let residualLabels := ownershipRegistryInputLabels floorResidualRegistry.packets
  let Presidual (active : Register) := floorTaylorQueueMarks active ∩ bandAdmittedLabels residualLabels K aboveModes
  obtain ⟨Aresidual, _, hretainResidual⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K Epad aboveModes hEpad₀ hAboveE H Presidual ρ L (fun x _ => hρ x)
    (hpacketCover aboveModes hAbove₀ residualLabels) floorResidualRegistry.deficit_pos
  obtain ⟨transportDeficit, htransportDeficit, hboundedMarkedTransport⟩ :=
    hu.exists_floorTransportMarkedLocalization_bound hν.le w.paid.rightLtTerminal (cut + 3)
      transportRegistry.packets htaylorTolerance
  let Ptransport := transportRegistry.markedHighInputs K Epad workFloor
  obtain ⟨Atransport, _, hretainTransport⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets events.powerset
    K Epad aboveModes hEpad₀ hAboveE H Ptransport ρ L (fun x _ => hρ x)
    (hpacketCover aboveModes hAbove₀ (ownershipRegistryInputLabels transportRegistry.packets)) htransportDeficit
  let v (x : Space) := u (x, s)
  have hv := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.trans hrs.le, w.paid.rightLtTerminal⟩)
  have hzero : (0 : WaveVector) ∉ w.output := by
    intro h
    have hfreq := w.aboveResetCutoff 0 h
    simp only [frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hfreq
    exact (not_lt_of_ge (pow_nonneg (zero_le_one.trans w.parameterGeOne) _)) hfreq
  have hterm : fourierFrontierEnergy ν / R ≤ scale * ∑ n ∈ w.output, velocityModeEnergy v n := by
    apply (div_le_iff₀ hR).mpr
    exact w.terminalEnergy.trans ((mul_le_mul_of_nonneg_right hband
      (Finset.sum_nonneg fun _ _ => velocityModeEnergy_nonneg _ _)).trans_eq (by ring))
  obtain ⟨Aseed, hAseed, hterminal⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover hv.1.continuous
    hv.2.1 w.output hzero hscale₀ (div_pos (fourierFrontierEnergy_pos hν) hR) hterm cover hcover seedBase ρ L hseedρ hseedBase
  let Aretained := max Aenergy (max Afloor (max Apacket (max Aabove (max Aresidual Atransport))))
  refine ⟨max Aseed Aretained, hAseed.trans (le_max_left _ _), ?_⟩
  intro A hA initial hinit
  have hAA := (le_max_left Aseed Aretained).trans hA
  have hAAretained := (le_max_right Aseed Aretained).trans hA
  have hAAenergy := (le_max_left Aenergy _).trans hAAretained
  have hAAfloor := (le_max_left Afloor _).trans ((le_max_right Aenergy _).trans hAAretained)
  have hAAinner := (le_max_right Afloor _).trans ((le_max_right Aenergy _).trans hAAretained)
  have hAApacket := (le_max_left Apacket _).trans hAAinner
  have hAAsource := (le_max_right Apacket _).trans hAAinner
  have hAAabove := (le_max_left Aabove (max Aresidual Atransport)).trans hAAsource
  have hAAother := (le_max_right Aabove (max Aresidual Atransport)).trans hAAsource
  have hAAresidual := (le_max_left Aresidual Atransport).trans hAAother
  have hAAtransport := (le_max_right Aresidual Atransport).trans hAAother
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy 0 u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  have hsmall : scale * (error + ∑ _ ∈ periodicTransitionLabels L 0, τ) < gap := by
    simpa only [error, mul_one, one_mul] using hbudget A hAAenergy
  have herr : scale * error < gap := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hτ.le)) hscale₀.le).trans_lt hsmall
  have htotal : reset + 2 * (scale * error + charge) < detector := by
    linarith only [herr, show 2 * gap = detector - (reset + 2 * charge) by dsimp only [gap]; ring]
  have hcap : reset + 2 * (scale * error + charge) ≤ (Real.sqrt detector) ^ 2 := by
    rw [Real.sq_sqrt hdetector.le]
    exact htotal.le
  have hAdmitted : admitted ⊆ ownershipRegistryInputLabels J := Finset.filter_subset _ _
  let keepAbove (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) :=
    aboveFloorRegistry.WorkWithinToleranceOrBandExit (test.pad hpadReg hEpad₀) floor (B * scale) q
  let keepFloor (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) :=
    test.second = false → floorResidualRegistry.WorkWithinToleranceOrExit (test.pad hpadReg hEpad₀)
      floor (B * scale) q remainderLevel remainderMinimum
  let taylorWork (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (active : Register) (q : ℝ) :=
    (test.pad hpadReg hEpad₀).floorTaylorUnmarkedWork (M := workFloor) hu chart taylorRegistry.packets
      (floorTaylorQueueMarks active) q
  let chartWork (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (part : FloorChartContribution) (active : Register) (q : ℝ) :=
    (test.pad hpadReg hEpad₀).floorChartUnmarkedWork hu part workFloor chart.center chart.cutoff
      chartRegistry.packets (floorTaylorQueueMarks active) r q
  let keepTaylor (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (active : Register) (q : ℝ) :=
    test.second = false → ∀ t ∈ Icc r q, |taylorWork test active t| ≤ taylorTolerance
  let keepChart (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (active : Register) (q : ℝ) :=
    test.second = false → ∀ part t, t ∈ Icc r q → |chartWork test part active t| ≤ taylorTolerance
  let keepTransport (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (active : Register) (q : ℝ) :=
    let padded := test.pad hpadReg hEpad₀
    transportRegistry.WorkWithinToleranceOrExit padded workFloor floor (B * scale) q active ∧
    transportRegistry.UnmarkedWorkWithinToleranceOrExit padded workFloor floor (B * scale) q active ∧
    (∀ lowSecond {a t : ℝ}, r ≤ a → a ≤ t → t ≤ q →
      |padded.floorTransportMarkedWorkInPlacement hu workFloor a t transportRegistry.packets (Ptransport active) lowSecond -
        padded.floorTransportLocalizedMarkedWorkInPlacement hu workFloor a t transportRegistry.packets
          (Ptransport active) lowSecond| ≤ taylorTolerance)
  let keep (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) :=
    (∀ k x n, test.mask (k, (x, -n)) = test.mask (k, (x, n))) ∧ keepAbove test q ∧ keepFloor test q ∧
      ∃ active ⊆ events, keepTransport test active q ∧ (test.second = false →
        (∀ t ∈ Icc r q, |taylorWork test active t| ≤ taylorTolerance) ∧
        ∀ part t, t ∈ Icc r q → |chartWork test part active t| ≤ taylorTolerance)
  have habove (active : Register) (hactive : active ⊆ events) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) (hmask : test.mask = periodicPairedSoftUnionMask K (H active) ρ A L) :
      keepAbove test q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    let padded := test.pad hpadReg hEpad₀
    by_cases hhigh : ∃ stop ∈ Icc r q, charge / 16 / scale < |padded.highInputWork hu workFloor r stop|
    · obtain ⟨stop, hstop, hbad⟩ := hhigh
      have hreset : |padded.highInputWork hu workFloor r r| < charge / 16 / scale := by
        simpa only [PeriodicRetainedTransitionTest.highInputWork, intervalIntegral.integral_same, abs_zero] using
          (show 0 < charge / 16 / scale by positivity)
      have hstop' : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => hreset.not_ge (h.symm ▸ hbad).le),
        hstop.2.trans hq.2.le⟩
      have hret : padded.RetainsAboveFloorInputs workFloor aboveFloorRegistry.deficit (Pabove active) := by
        intro j hj
        simpa only [padded, PeriodicRetainedTransitionTest.pad, hmask, aboveModes] using
          hretainAbove A hAAabove active (Finset.mem_powerset.mpr hactive) j hj
      obtain ⟨t, ht, hhit, hfirst, hresult⟩ :=
        aboveFloorRegistry.crossing_inserts_or_exits padded active hret hstop' hbad
      have htq := ht.2.trans_le hstop.2
      rcases hresult with hins | hout
      · obtain ⟨e, he, _, _, htime, hcard⟩ := hins
        refine Or.inr ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), fun h => ?_, htime.imp id ?_⟩
        · rw [Finset.insert_eq_of_mem h] at hcard
          exact (lt_irrefl _) hcard
        · intro he
          exact ⟨he.1, (he.2.trans_lt (sub_lt_self _ aboveFloorRegistry.input_gap_pos)).trans htq⟩
      · exact Or.inl (Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst,
          aboveFloorRegistry.oneSided_velocity_test_of_exit hEpad₀ (le_max_left _ _) hK hr ht.1
            (htq.trans (hq.2.trans w.paid.rightLtTerminal)) hout⟩)
    · exact Or.inl (Or.inl (fun t ht => le_of_not_gt (fun hexcess => hhigh ⟨t, ht, hexcess⟩)))
  have hfloorResidual (active : Register) (hactive : active ⊆ events) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) (hmask : test.mask = periodicPairedSoftUnionMask K (H active) ρ A L) :
      keepFloor test q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    by_cases hsecond : test.second = false
    · let padded := test.pad hpadReg hEpad₀
      by_cases hlarge : ∃ stop ∈ Icc r q, remainderLevel < |padded.floorRemainderWork hu workFloor r stop padded.selector|
      · obtain ⟨stop, hstop, hbad⟩ := hlarge
        have hatReset : |padded.floorRemainderWork hu workFloor r r padded.selector| < remainderLevel := by
          simpa only [PeriodicRetainedTransitionTest.floorRemainderWork, intervalIntegral.integral_same, abs_zero] using
            hremainderLevel
        have hstop' : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => hatReset.not_ge (h.symm ▸ hbad).le),
          hstop.2.trans hq.2.le⟩
        have hret : padded.RetainsAboveFloorInputs workFloor floorResidualRegistry.deficit (Presidual active) := by
          intro j hj
          simpa only [padded, PeriodicRetainedTransitionTest.pad, hmask, aboveModes] using
            hretainResidual A hAAresidual active (Finset.mem_powerset.mpr hactive) j hj
        have hallocation : remainderMinimum + 2 * (remainderLevel / 4) ≤ remainderLevel := by
          dsimp only [remainderMinimum]
          linarith
        obtain ⟨t, ht, hhit, hfirst, hresult⟩ := floorResidualRegistry.crossing_inserts_or_exits padded active
          hret hstop' (half_pos hremainderLevel).le hallocation hbad
        have htq := ht.2.trans_le hstop.2
        rcases hresult with hlow | ⟨second, hhigh, hins | hout⟩
        · exact Or.inl (fun _ => Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, Or.inl hlow⟩)
        · obtain ⟨e, he, _, _, htime, hcard⟩ := hins
          refine Or.inr ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ he), fun h => ?_, htime.imp id ?_⟩
          · rw [Finset.insert_eq_of_mem h] at hcard
            exact (lt_irrefl _) hcard
          · exact fun h => ⟨h.1, h.2.trans htq⟩
        · have hvelocity := oneSided_velocity_test_of_high_input_exit residualLabels floorResidualRegistry.records
            hEpad₀ (le_max_left 0 floor) hK hr ht.1 (htq.trans (hq.2.trans w.paid.rightLtTerminal))
            floorResidualRegistry.frontier_pos (fun e he => (floorResidualRegistry.records_first e he).2.2.1) hout
          exact Or.inl (fun _ => Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, Or.inr ⟨second, hhigh, hvelocity⟩⟩)
      · exact Or.inl (fun _ => Or.inl (fun t ht => le_of_not_gt (fun hbad => hlarge ⟨t, ht, hbad⟩)))
    · exact Or.inl (fun h => (hsecond h).elim)
  have htaylor (active : Register) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) :
      keepTaylor test active q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    by_cases hbad : test.second = false ∧ ∃ stop ∈ Icc r q, taylorTolerance < |taylorWork test active stop|
    · obtain ⟨_, stop, hstop, hlarge⟩ := hbad
      have hatReset : taylorWork test active r = 0 := by
        simp only [taylorWork, PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork,
          PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork,
          periodicFloorTaylorRunningWork, PeriodicRetainedTransitionTest.floorTaylorMarkedWork,
          ownershipMarkedPacketWork, intervalIntegral.integral_same, sub_zero]
      have hstop' : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => by
        rw [← h, hatReset, abs_zero] at hlarge
        exact htaylorTolerance.le.not_gt hlarge), hstop.2.trans hq.2.le⟩
      obtain ⟨t, ht, _, _, e, he, hfresh, _, _, hwhen⟩ := taylorRegistry.crossing_inserts
        (test.pad hpadReg hEpad₀) chart active hstop' hlarge
      exact Or.inr ⟨e, Finset.mem_union_right _ (Finset.mem_union_left _ he), hfresh,
        hwhen.imp id (fun hv => ⟨hv.1, hv.2.trans (ht.2.trans_le hstop.2)⟩)⟩
    · exact Or.inl (fun hsecond t ht => le_of_not_gt (fun h => hbad ⟨hsecond, t, ht, h⟩))
  have hchart (active : Register) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) :
      keepChart test active q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    by_cases hbad : test.second = false ∧ ∃ part, ∃ stop ∈ Icc r q, taylorTolerance < |chartWork test part active stop|
    · obtain ⟨_, part, stop, hstop, hlarge⟩ := hbad
      have hatReset : chartWork test part active r = 0 := by
        simp only [chartWork, PeriodicRetainedTransitionTest.floorChartUnmarkedWork_reset]
      have hstop' : stop ∈ Ioc r s := ⟨hstop.1.lt_of_ne (fun h => by
        rw [← h, hatReset, abs_zero] at hlarge
        exact htaylorTolerance.le.not_gt hlarge), hstop.2.trans hq.2.le⟩
      obtain ⟨t, ht, _, _, e, he, hfresh, _, _, hwhen⟩ :=
        chartRegistry.crossing_inserts (test.pad hpadReg hEpad₀) part chart active hstop' hlarge
      exact Or.inr ⟨e, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ he)), hfresh,
        hwhen.imp id (fun hv => ⟨hv.1, hv.2.trans (ht.2.trans_le hstop.2)⟩)⟩
    · exact Or.inl (fun hsecond part t ht => le_of_not_gt (fun h => hbad ⟨hsecond, part, t, ht, h⟩))
  have htransport (active : Register) (hactive : active ⊆ events) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) (hmask : test.mask = periodicPairedSoftUnionMask K (H active) ρ A L) :
      keepTransport test active q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    let padded := test.pad hpadReg hEpad₀
    have hKM (k : ℤ) (hk : k ∈ K) : workFloor ≤ periodicDyadicScale k :=
      max_le (periodicDyadicScale_pos k).le ((hK k).mp hk).2.1
    have hlift : (∃ e ∈ transportRegistry.admittedEvents K Epad workFloor,
        e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q)) →
        ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
      rintro ⟨e, he, hnew, hwhen⟩
      exact ⟨e, Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ he)), hnew, hwhen⟩
    rcases transportRegistry.unmarkedWithinToleranceOrExit_or_insert padded active hr
      ⟨hq.1, hq.2.le⟩ w.paid.rightLtTerminal (le_max_left 0 floor) hKM hK with hremain | hnew
    · have hret : padded.RetainsAboveFloorInputs workFloor transportDeficit (Ptransport active) := by
        intro j hj
        simpa only [padded, PeriodicRetainedTransitionTest.pad, hmask, aboveModes] using
          hretainTransport A hAAtransport active (Finset.mem_powerset.mpr hactive) j hj
      exact (transportRegistry.withinToleranceOrExit_or_insert padded active hr
        ⟨hq.1, hq.2.le⟩ w.paid.rightLtTerminal (le_max_left 0 floor) hKM hK).imp
        (fun hraw => ⟨hraw, hremain, fun lowSecond {a t} ha hat ht =>
          hboundedMarkedTransport padded (Ptransport active) hret lowSecond (a := a) (q := t)
            (hr.trans ha) hat (ht.trans hq.2.le)⟩) hlift
    · exact Or.inr (hlift hnew)
  have hkeepOrInsert (active : Register) (hactive : active ⊆ events) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (q : ℝ) (hq : q ∈ Ioo r s) (hmask : test.mask = periodicPairedSoftUnionMask K (H active) ρ A L) :
      keep test q ∨ ∃ e ∈ extraEvents, e ∉ active ∧ (e.2 = r ∨ e.2 ∈ Ioo r q) := by
    rcases habove active hactive test q hq hmask with hstable | hnew
    · rcases hfloorResidual active hactive test q hq hmask with hfloorStable | hnew
      · rcases htaylor active test q hq with hTaylorStable | hnew
        · rcases hchart active test q hq with hChartStable | hnew
          · exact (htransport active hactive test q hq hmask).imp
              (fun h => ⟨by rw [hmask]; exact periodicPairedSoftUnionMask_reflect K (H active) ρ A L,
                hstable, hfloorStable, active, hactive, h, fun hsecond => ⟨hTaylorStable hsecond, hChartStable hsecond⟩⟩) id
          · exact Or.inr hnew
        · exact Or.inr hnew
      · exact Or.inr hnew
    · exact Or.inr hnew
  rcases hrun admitted hAdmitted extraEvents K (fun k hk => ((hK k).mp hk).2.1) (fun k hk => ((hK k).mp hk).2.2)
    E hE₀ hER hKE seedBase traces Ω' hΩ' A L (hAseed.trans hAA) hL₀L 0 hEreg₀
    (fun active hactive j hj hjA => hretain A hAApacket active (Finset.mem_powerset.mpr hactive) j (Finset.mem_inter.mpr ⟨hj, hjA⟩))
    keep (fun active hactive test q hq hmask _ _ => hkeepOrInsert active hactive test q hq hmask) hcap initial hinit with
    ⟨q, hq, hpay | ⟨test, hwork, hdeficitTest, hprefix, hkeep, P, hP, hne, hcontact, hrecord, houtside⟩⟩ |
      ⟨final, _, _, hfinal, _, _⟩
  · exact ⟨q, hq, Or.inl hpay⟩
  · have hexit : EarlierOutsideRootBandInputEvent (ownershipRegistryInputLabels J) records power
        inputModes r frontier floor (B * scale) q :=
      EarlierUnadmittedInputEvent.outside_root_band hK ⟨P, hP, hne, hcontact, hrecord, houtside⟩
    let paddedTest := test.pad hpadReg hEpad₀
    have hpadWork : charge / 4 / scale ≤ paddedTest.runningWork u r q :=
      hwork.trans_eq (test.runningWork_pad hpadReg hEpad₀ u r q).symm
    have hpadPrefix (t : ℝ) (ht : t ∈ Icc r q) :
        scale * (paddedTest.maskEnergy u t + ν * paddedTest.maskDissipation u r t) ≤ detector := by
      dsimp only [paddedTest]
      rw [test.maskEnergy_pad hpadReg hEpad₀, test.maskDissipation_pad hpadReg hEpad₀]
      exact (hprefix t ht).trans htotal.le
    refine ⟨q, hq, Or.inr ⟨hexit, hu.exists_oneSided_velocity_test_of_band_exit hr hq.1
      (hq.2.trans w.paid.rightLtTerminal) hfrontier
      (mul_pos (by norm_num) (periodicDyadicScale_pos _)) ?_ (fun e he => (hrec e he).2.2.1) hexit,
        paddedTest, hpadWork, hdeficitTest, hkeep.1, hpadPrefix, hkeep.2.1, hkeep.2.2.2, ?_⟩⟩
    · exact retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀
    · intro hsecond
      have hfloorSmall := hfloorError hLfloorL hAAfloor paddedTest hsecond
        (fun k hk => max_le (periodicDyadicScale_pos k).le ((hK k).mp hk).2.1) hpadBands hdeficitTest
        q ⟨hq.1.le, hq.2.le⟩
      refine ⟨hkeep.2.2.1 hsecond, hfloorSmall, ?_⟩
      intro hdebits
      apply hfloorRoute paddedTest ⟨hq.1, hq.2.le⟩ (show 2 * remainderMinimum ≤ remainderLevel by dsimp only [remainderMinimum]; linarith)
      change |paddedTest.runningWork u r q - paddedTest.highInputWork hu workFloor r q -
        paddedTest.floorLowFirstTransportWork workFloor u r q -
        paddedTest.floorRemainderWork hu workFloor r q paddedTest.selector| ≤ floorTolerance at hfloorSmall
      have hchargeEq : 2 * remainderLevel = charge / 4 / scale := by dsimp only [remainderLevel]; ring
      linarith only [hpadWork, hchargeEq, hdebits, (le_abs_self _).trans hfloorSmall,
        le_abs_self (paddedTest.highInputWork hu workFloor r q), le_abs_self (paddedTest.floorLowFirstTransportWork workFloor u r q),
        le_abs_self (paddedTest.floorRemainderWork hu workFloor r q paddedTest.selector)]
  · have hlower := hterminal K hcoverK (H final) (fun k _ => hbaseH final k) (hρ final) A hAA E hDE hE₀
    exact (hlower.not_gt (hfinal.trans_lt htotal)).elim

end NavierStokes
