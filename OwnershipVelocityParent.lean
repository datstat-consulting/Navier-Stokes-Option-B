import OwnershipPacketParents
import PeriodicAffineDetector
import FourierSourceDetector

/-!
# Velocity parent tests from charged packet bundles

The input coefficients test the frequency-weighted velocity. Moving the
weight onto the synthesized packet and projecting onto the solenoidal
modes gives a fixed test of the velocity itself.
-/

open Set
open scoped InnerProductSpace

namespace NavierStokes

private theorem norm_sum_conj_mul_le {ι : Type*} (S : Finset ι) (a b : ι → ℂ) :
    ‖∑ j ∈ S, (starRingEnd ℂ) (a j) * b j‖ ≤
      Real.sqrt (∑ j ∈ S, ‖a j‖ ^ 2) * Real.sqrt (∑ j ∈ S, ‖b j‖ ^ 2) := by
  calc
    _ ≤ ∑ j ∈ S, ‖(starRingEnd ℂ) (a j) * b j‖ := norm_sum_le _ _
    _ = ∑ j ∈ S, ‖a j‖ * ‖b j‖ := by simp only [norm_mul, Complex.norm_conj]
    _ ≤ _ := Real.sum_mul_le_sqrt_mul_sqrt S (fun j => ‖a j‖) (fun j => ‖b j‖)

theorem norm_periodicBandPairing_le_component_power (D : Finset WaveVector) (v w : WaveVector → ComplexVelocity) :
    ‖periodicBandPairing D v w‖ ≤ Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
      Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) := by
  simpa only [Finset.sum_product, periodicBandPairing] using
    (norm_sum_conj_mul_le (D ×ˢ (Finset.univ : Finset (Fin 3))) (fun z => v z.1 z.2) (fun z => w z.1 z.2))

/-- The modewise Leray projection is contractive for the squared component
    energy. -/
theorem sum_sq_norm_lerayMode_le (k : WaveVector) (a : ComplexVelocity) :
    ∑ i : Fin 3, ‖lerayMode k a i‖ ^ 2 ≤ ∑ i : Fin 3, ‖a i‖ ^ 2 := by
  let b := lerayMode k a
  let X : ℝ := ∑ i : Fin 3, ‖b i‖ ^ 2
  let Y : ℝ := ∑ i : Fin 3, ‖a i‖ ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : (X : ℂ) = ∑ i : Fin 3, (starRingEnd ℂ) (b i) * a i := by
    refine (show (X : ℂ) = ∑ i : Fin 3, (starRingEnd ℂ) (b i) * b i by
      simp only [X, Complex.ofReal_sum, Complex.conj_mul', Complex.ofReal_pow]).trans ?_
    exact sum_conj_mul_lerayMode_eq_of_solenoidal k a b (waveDot_lerayMode k a)
  have hle : X ≤ Real.sqrt X * Real.sqrt Y := by
    calc
      X = ‖∑ i : Fin 3, (starRingEnd ℂ) (b i) * a i‖ := by rw [← he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hX]
      _ ≤ _ := norm_sum_conj_mul_le Finset.univ b a
  change X ≤ Y
  rcases hX.eq_or_lt with hzero | hpos
  · rwa [← hzero]
  have hs : Real.sqrt X ≤ Real.sqrt Y := by
    apply le_of_mul_le_mul_left _ (Real.sqrt_pos.mpr hpos)
    rw [← pow_two, Real.sq_sqrt hX]
    exact hle
  simpa only [Real.sq_sqrt hX, Real.sq_sqrt hY] using
    pow_le_pow_left₀ (Real.sqrt_nonneg X) hs 2

/-- Move the gradient weight of the input analysis onto its synthesized
    test and apply the physical Leray projection. -/
noncomputable def ownershipClusterVelocityTest (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (k : WaveVector) : ComplexVelocity :=
  lerayMode k ((frequencyMagnitude k : ℂ) • ownershipInputPacketSynthesis S a k)

theorem waveDot_ownershipClusterVelocityTest (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (k : WaveVector) :
    waveDot k (ownershipClusterVelocityTest S a k) = 0 :=
  waveDot_lerayMode _ _

theorem ownershipClusterVelocityTest_eq_zero_of_notMem (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) {k : WaveVector} (hk : k ∉ ownershipInputClusterModes S) :
    ownershipClusterVelocityTest S a k = 0 := by
  simp [ownershipClusterVelocityTest, ownershipInputPacketSynthesis_eq_zero_of_notMem _ _ hk, lerayMode, waveDot]

/-- The test norm has the frequency cost of the selected packet bands and
    no factor for the number of labels. -/
theorem sum_sq_ownershipClusterVelocityTest_le (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (D : Finset WaveVector) {R : ℝ}
    (hRD : ∀ k ∈ D, frequencyMagnitude k ≤ R) :
    (∑ k ∈ D, ∑ i : Fin 3, ‖ownershipClusterVelocityTest S a k i‖ ^ 2) ≤ R ^ 2 * ∑ z ∈ S, ‖a z‖ ^ 2 := by
  calc
    _ ≤ ∑ k ∈ D, ∑ i : Fin 3, ‖((frequencyMagnitude k : ℂ) • ownershipInputPacketSynthesis S a k) i‖ ^ 2 :=
      Finset.sum_le_sum fun k _ => sum_sq_norm_lerayMode_le k _
    _ ≤ ∑ k ∈ D, ∑ i : Fin 3, R ^ 2 * ‖ownershipInputPacketSynthesis S a k i‖ ^ 2 := by
      apply Finset.sum_le_sum
      intro k hk
      apply Finset.sum_le_sum
      intro i _
      have h₀ := frequencyMagnitude_nonneg k
      simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀, mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀ (hRD k hk) 2) (sq_nonneg _)
    _ = R ^ 2 * (∑ k ∈ D, ∑ i : Fin 3, ‖ownershipInputPacketSynthesis S a k i‖ ^ 2) := by
      simp only [Finset.mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_sq_ownershipInputPacketSynthesis_le S a D) (sq_nonneg _)

private theorem pairing_lerayMode_right_eq_of_solenoidal (k : WaveVector) (a b : ComplexVelocity)
    (hb : waveDot k b = 0) :
    (∑ i : Fin 3, (starRingEnd ℂ) (lerayMode k a i) * b i) = ∑ i : Fin 3, (starRingEnd ℂ) (a i) * b i := by
  have h := congrArg (starRingEnd ℂ) (sum_conj_mul_lerayMode_eq_of_solenoidal k a b hb)
  simpa only [map_sum, map_mul, Complex.conj_conj, mul_comm (b _)] using h

/-- The unweighted velocity paired against the synthesized test has
    exactly the original weighted packet pairings. -/
theorem SolvesOn.ownershipClusterVelocityTest_pairing {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (D : Finset WaveVector) (hD : ownershipInputClusterModes S ⊆ D) :
    periodicBandPairing D (ownershipClusterVelocityTest S a) (velocityFourierCoeff (fun x => u (x, t))) =
      ∑ z ∈ S, (starRingEnd ℂ) (a z) * hu.physicalInputPacketCoefficient t z := by
  let c := velocityFourierCoeff (fun x => u (x, t))
  let w (k : WaveVector) := (frequencyMagnitude k : ℂ) • ownershipInputPacketSynthesis S a k
  calc
    _ = ∑ k ∈ D, ∑ i : Fin 3, (starRingEnd ℂ) (w k i) * c k i := by
      apply Finset.sum_congr rfl
      intro k _
      exact pairing_lerayMode_right_eq_of_solenoidal k (w k) (c k)
        (velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) k)
    _ = ∑ z ∈ S, ∑ k ∈ D, ∑ i : Fin 3,
        (starRingEnd ℂ) ((frequencyMagnitude k : ℂ) * (a z * ownershipInputPacketFourier z (k, i))) * c k i := by
      simp only [w, Pi.smul_apply, smul_eq_mul, ownershipInputPacketSynthesis, Finset.mul_sum, map_sum, Finset.sum_mul]
      simp_rw [Finset.sum_comm (s := Finset.univ) (t := S)]
      exact Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [hu.physicalInputPacketCoefficient_eq_sum ht z D fun _ hk => hD (Finset.mem_biUnion.mpr ⟨z, hz, hk⟩)]
      simp only [Finset.mul_sum, map_mul]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro i _
      change _ = _ * (_ * c k i)
      ring

private theorem periodicBandPairing_smul_test (D : Finset WaveVector) (x : ℂ)
    (v w : WaveVector → ComplexVelocity) :
    periodicBandPairing D (fun k => x • v k) w = (starRingEnd ℂ) x * periodicBandPairing D v w := by
  simp only [periodicBandPairing, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

set_option maxHeartbeats 1000000 in
/-- At the first hit of the weighted packet cluster, the normalized
    synthesized solenoidal test has a first hit for the unweighted velocity
    at the same time and in the same input bands. -/
theorem SolvesOn.exists_velocity_test_at_input_cluster_first_crossing {T ν r q L R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hL : 0 < L) (hR : 0 < R)
    (S : Finset OwnershipInputPacketIndex)
    (hband : ∀ k ∈ ownershipInputClusterModes S, frequencyMagnitude k ≤ R)
    (hhit : hu.ownershipInputClusterPower S q = L)
    (hearly : ∀ t ∈ Ico r q, hu.ownershipInputClusterPower S t < L) :
    let D := ownershipInputClusterModes S
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ v : WaveVector → ComplexVelocity,
      (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧ (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
      Real.sqrt L / R ≤ (periodicBandPairing D v (c q)).re ∧
      ∀ t ∈ Ico r q, ‖periodicBandPairing D v (c t)‖ < (periodicBandPairing D v (c q)).re := by
  intro D c
  let a := hu.physicalInputPacketCoefficient q
  let w := ownershipClusterVelocityTest S a
  let W := ∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2
  let N := Real.sqrt W
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN₂ : N ^ 2 = W := Real.sq_sqrt hW
  have hL₂ : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL.le
  have ha : (∑ z ∈ S, ‖a z‖ ^ 2) = L := hhit
  have hpair (t : ℝ) (ht : t ∈ Ico 0 T) :
      periodicBandPairing D w (c t) =
        ∑ z ∈ S, (starRingEnd ℂ) (a z) * hu.physicalInputPacketCoefficient t z :=
    hu.ownershipClusterVelocityTest_pairing ht S a D (fun _ hk => hk)
  have hpair_q : periodicBandPairing D w (c q) = (L : ℂ) := by
    rw [hpair q ⟨hr.trans hrq, hq⟩]
    change (∑ z ∈ S, (starRingEnd ℂ) (a z) * a z) = _
    simp only [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, ha]
  have hN : 0 < N := by
    by_contra! h
    have hNz : N = 0 := le_antisymm h (Real.sqrt_nonneg _)
    rw [hNz, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] at hN₂
    have hw (k : WaveVector) (hk : k ∈ D) (i : Fin 3) : w k i = 0 := by
      have hki := Finset.single_le_sum (fun j _ => sq_nonneg ‖w k j‖) (Finset.mem_univ i)
      have hkW : (∑ i : Fin 3, ‖w k i‖ ^ 2) ≤ W :=
        Finset.single_le_sum (fun j _ => Finset.sum_nonneg fun l _ => sq_nonneg ‖w j l‖) hk
      have hz := hki.trans (hkW.trans_eq hN₂.symm)
      have hz₂ : ‖w k i‖ ^ 2 ≤ (0 : ℝ) ^ 2 := by simpa using hz
      exact norm_eq_zero.mp (le_antisymm (le_of_sq_le_sq hz₂ le_rfl) (norm_nonneg _))
    have hz : periodicBandPairing D w (c q) = 0 := by
      unfold periodicBandPairing
      exact Finset.sum_eq_zero fun k hk => by simp [hw k hk]
    exact hL.ne' (by exact_mod_cast hpair_q.symm.trans hz)
  have hNR : N ≤ R * Real.sqrt L := by
    have hw := sum_sq_ownershipClusterVelocityTest_le S a D hband
    have hpow : N ^ 2 ≤ (R * Real.sqrt L) ^ 2 := by
      rw [hN₂, mul_pow, hL₂, ← ha]
      exact hw
    exact le_of_sq_le_sq hpow (mul_nonneg hR.le (Real.sqrt_nonneg _))
  let v (k : WaveVector) : ComplexVelocity := Complex.ofReal (N⁻¹) • w k
  have hvPair (t : ℝ) : periodicBandPairing D v (c t) = (↑(N⁻¹) : ℂ) * periodicBandPairing D w (c t) := by
    simp only [v, periodicBandPairing_smul_test, Complex.conj_ofReal]
  have hvq : (periodicBandPairing D v (c q)).re = L / N := by
    rw [hvPair, hpair_q, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  refine ⟨v, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    simp [v, w, ownershipClusterVelocityTest_eq_zero_of_notMem S a hk]
  · intro k
    dsimp only [v, w]
    rw [waveDot_smul, waveDot_ownershipClusterVelocityTest, mul_zero]
  · change (∑ k ∈ D, ∑ i : Fin 3, ‖(Complex.ofReal (N⁻¹) • w k) i‖ ^ 2) = 1
    simp only [Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le),
      mul_pow, ← Finset.mul_sum]
    change N⁻¹ ^ 2 * W = 1
    rw [← hN₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hN.ne')]
  · rw [hvq]
    calc
      _ = L / (R * Real.sqrt L) := by
        have hs := (Real.sqrt_pos.mpr hL).ne'
        field_simp [hR.ne', hs]
        nlinarith only [hL₂]
      _ ≤ _ := div_le_div_of_nonneg_left hL.le hN hNR
  · intro t ht
    have hBt : 0 ≤ hu.ownershipInputClusterPower S t := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsqrt := Real.sqrt_lt_sqrt hBt (hearly t ht)
    have hsum := norm_sum_conj_mul_le S a (hu.physicalInputPacketCoefficient t)
    rw [ha] at hsum
    rw [hvPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le),
      hpair t ⟨hr.trans ht.1, ht.2.trans hq⟩, hvq]
    calc
      _ ≤ N⁻¹ * (Real.sqrt L * Real.sqrt (hu.ownershipInputClusterPower S t)) :=
        mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN.le)
      _ < N⁻¹ * (Real.sqrt L * Real.sqrt L) :=
        mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hsqrt (Real.sqrt_pos.mpr hL)) (inv_pos.mpr hN)
      _ = _ := by rw [← pow_two, hL₂, div_eq_mul_inv, mul_comm]

/-- A charged ownership bundle and a lower reset produce a fixed,
    solenoidal, unweighted velocity test strictly before the bundle's
    terminal strip. -/
theorem SolvesOn.exists_earlier_velocity_test_of_charged_ownership_bundle {T ν r s d C E R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (hd : 0 < d) (hC : 0 < C) (hE : 0 < E) (hR : 0 < R)
    (K : Finset OwnershipInteractionPacketIndex) (S : Finset OwnershipInputPacketIndex)
    (hS : ∀ z ∈ K, z.2.1 ∈ S ∧ z.2.2 ∈ S)
    (hband : ∀ k ∈ ownershipInputClusterModes S, frequencyMagnitude k ≤ R)
    (hcap : ∀ t ∈ Icc r s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let D := ownershipInputClusterModes S
    let L := (d / C) / (4 * Real.sqrt (s - r))
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    hu.ownershipInputClusterPower S r < L →
    d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc r s,
      ⟪((C : ℂ) • ownershipInteractionPacketAtom (r := r) (s := s) z) t, F t⟫_ℂ‖ ^ 2 →
    ∃ q ∈ Ioc r (s - (d / C) ^ 2 / (4 * E ^ 2)), ∃ v : WaveVector → ComplexVelocity,
      (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧ (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
      Real.sqrt L / R ≤ (periodicBandPairing D v (c q)).re ∧
      ∀ t ∈ Ico r q, ‖periodicBandPairing D v (c t)‖ < (periodicBandPairing D v (c q)).re := by
  intro D L F c hreset hcharge
  obtain ⟨t, ht, htL⟩ :=
    hu.exists_earlier_ownership_input_cluster_of_calibrated_bundle hr hrs hs hd hC hE K S hS hcap hcharge
  have hts : t ≤ s := ht.2.trans (sub_le_self _ (by positivity))
  have hcont := (hu.continuousOn_ownershipInputClusterPower hs S).mono (Icc_subset_Icc hr hts)
  obtain ⟨q, hq, hhit, hearly⟩ := exists_first_crossing ht.1.le hcont hreset htL
  have hL : 0 < L := by dsimp only [L]; positivity [sub_pos.mpr hrs]
  exact ⟨q, ⟨hq.1, hq.2.trans ht.2⟩,
    hu.exists_velocity_test_at_input_cluster_first_crossing hr hq.1.le ((hq.2.trans hts).trans_lt hs) hL hR
      S hband hhit hearly⟩

private theorem periodicBandPairing_real_weights (D : Finset WaveVector) (a : WaveVector → ℝ)
    (v w : WaveVector → ComplexVelocity) :
    periodicBandPairing D v (fun k => a k • w k) = periodicBandPairing D (fun k => a k • v k) w := by
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  change (starRingEnd ℂ) (v k i) * (a k • w k i) = (starRingEnd ℂ) (a k • v k i) * w k i
  rw [Complex.real_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- Duhamel's identity for a fixed velocity parent test. The output profile
    in the nonlinear integral is the terminal test evolved backward by the
    physical heat adjoint. -/
theorem SolvesOn.periodicBandPairing_duhamel {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
    periodicBandPairing D v (c s) = periodicBandPairing D (z r) (c r) -
      ∫ t in r..s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t)) := by
  intro c z
  let H (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k
  let W (t : ℝ) := fullProjectedConvection (c t) (c t)
  let A (t : ℝ) (k : WaveVector) := H t k • W t k
  have hc (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have ha (k : WaveVector) : ContinuousOn (fun t => A t k) (Icc r s) :=
    continuousOn_heat_weighted k ((smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc k).mono (Icc_subset_Icc_left hr)))
  have hpair (v w : WaveVector → ComplexVelocity) :
      periodicBandPairing D v w = fourierOutputPairing D w v := by
    apply Finset.sum_congr rfl
    intro k _
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hint : (∫ t in r..s, periodicBandPairing D v (A t)) =
      periodicBandPairing D v (fun k => ∫ t in r..s, A t k) := by
    simp only [hpair]
    exact intervalIntegral_fourierOutputPairing D A v hrs (fun k _ => ha k)
  have hd : c s = fun k => H r k • c r k - ∫ t in r..s, A t k :=
    funext fun k => hu.velocityFourierCoeff_duhamel hν hr hrs hs k
  calc
    _ = periodicBandPairing D v (fun k => H r k • c r k - ∫ t in r..s, A t k) :=
      congrArg (periodicBandPairing D v) hd
    _ = periodicBandPairing D v (fun k => H r k • c r k) -
        periodicBandPairing D v (fun k => ∫ t in r..s, A t k) := by
      simp only [periodicBandPairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    _ = _ := by
      rw [← hint, periodicBandPairing_real_weights]
      simp only [A, periodicBandPairing_real_weights, z, H, W]

/-- A positive gap between the terminal velocity test and its inherited
    heat contribution forces a charge in the actual projected convection. -/
theorem SolvesOn.heatAdjoint_convection_charge_of_velocity_test_gap {T ν r s d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
    d ≤ ‖periodicBandPairing D v (c s)‖ - ‖periodicBandPairing D (z r) (c r)‖ →
      d ≤ ‖∫ t in Ioc r s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖ := by
  intro c z hgap
  have h := hu.periodicBandPairing_duhamel hν hr hrs hs D v
  change periodicBandPairing D v (c s) = periodicBandPairing D (z r) (c r) -
    ∫ t in r..s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t)) at h
  rw [intervalIntegral.integral_of_le hrs] at h
  rw [h] at hgap
  exact hgap.trans (sub_le_iff_le_add.mpr ((norm_sub_le _ _).trans_eq (add_comm _ _)))

end NavierStokes
