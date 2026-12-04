import PeriodicInternalConvection

/-!
# The periodic Gaussian convection kernel

The exact lattice relation between the three Fourier modes gives decay in
the detuning of their packet centers. Any two modes determine the third.
-/

open scoped InnerProductSpace Pointwise

namespace NavierStokes

/-- A pair consists of the output mode and the first input mode. The second
    input is their difference. -/
def periodicConvectionPairs (S₁ S₂ S₃ : Finset WaveVector) : Finset (WaveVector × WaveVector) :=
  (S₃ ×ˢ S₁).filter (fun nm => nm.1 - nm.2 ∈ S₂)

theorem mem_periodicConvectionPairs {S₁ S₂ S₃ : Finset WaveVector} {n m : WaveVector} :
    (n, m) ∈ periodicConvectionPairs S₁ S₂ S₃ ↔ n ∈ S₃ ∧ m ∈ S₁ ∧ n - m ∈ S₂ := by
  rw [periodicConvectionPairs, Finset.mem_filter, Finset.mem_product, and_assoc]

theorem card_periodicConvectionPairs_le (S₁ S₂ S₃ : Finset WaveVector) :
    (periodicConvectionPairs S₁ S₂ S₃).card ≤ min (S₁.card * S₂.card)
      (min (S₁.card * S₃.card) (S₂.card * S₃.card)) := by
  have h12 : (periodicConvectionPairs S₁ S₂ S₃).card ≤ (S₁ ×ˢ S₂).card := by
    apply Finset.card_le_card_of_injOn (fun nm => (nm.2, nm.1 - nm.2))
    · rintro ⟨n, m⟩ h
      exact Finset.mem_product.mpr (mem_periodicConvectionPairs.mp h).2
    · rintro ⟨n, m⟩ _ ⟨n', m'⟩ _ h
      have hm : m = m' := congrArg Prod.fst h
      subst m'
      exact Prod.ext (sub_left_injective (congrArg Prod.snd h)) rfl
  have h13 : (periodicConvectionPairs S₁ S₂ S₃).card ≤ (S₃ ×ˢ S₁).card := Finset.card_filter_le _ _
  have h23 : (periodicConvectionPairs S₁ S₂ S₃).card ≤ (S₂ ×ˢ S₃).card := by
    apply Finset.card_le_card_of_injOn (fun nm => (nm.1 - nm.2, nm.1))
    · rintro ⟨n, m⟩ h
      have hm := mem_periodicConvectionPairs.mp h
      exact Finset.mem_product.mpr ⟨hm.2.2, hm.1⟩
    · rintro ⟨n, m⟩ _ ⟨n', m'⟩ _ h
      have hn : n = n' := congrArg Prod.snd h
      subst n'
      exact Prod.ext rfl (sub_right_injective (congrArg Prod.fst h))
  rw [Finset.card_product] at h12 h13 h23
  exact le_min h12 (le_min (by simpa only [Nat.mul_comm] using h13) h23)

private theorem sum_periodicConvectionPairs {V : Type*} [AddCommMonoid V]
    (S₁ S₂ S₃ : Finset WaveVector) (f : WaveVector → WaveVector → V) :
    (∑ nm ∈ periodicConvectionPairs S₁ S₂ S₃, f nm.1 nm.2) =
      ∑ n ∈ S₃, ∑ m ∈ S₁.filter (fun m => n - m ∈ S₂), f n m := by
  rw [periodicConvectionPairs, Finset.sum_filter, Finset.sum_product]
  simp only [Finset.sum_filter]

/-- The signed trilinear kernel of three polarized periodic dyadic Gaussian
    atoms, with the third atom in the conjugate-linear output slot. -/
noncomputable def periodicDyadicConvectionKernel (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) : ℂ :=
  let atom (k : ℤ) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
    (periodicDyadicBandModes k) (periodicDyadicBand k)
  let a := atom k₁ z₁ e₁
  let b := atom k₂ z₂ e₂
  let c := atom k₃ z₃ e₃
  ∑ i : Fin 3, ⟪periodicModeSynthesis (periodicDyadicBandModes k₃) (fun n => c n i),
    periodicModeSynthesis (periodicDyadicBandModes k₃) (fun n => fullProjectedConvection a b n i)⟫_ℂ

private theorem periodicDyadicConvectionKernel_eq_sum (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    let atom (k : ℤ) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
      (periodicDyadicBandModes k) (periodicDyadicBand k)
    let a := atom k₁ z₁ e₁
    let b := atom k₂ z₂ e₂
    let c := atom k₃ z₃ e₃
    periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑ nm ∈ periodicConvectionPairs (periodicDyadicBandModes k₁) (periodicDyadicBandModes k₂)
        (periodicDyadicBandModes k₃), (frequencyUnit * waveDot nm.1 (a nm.2)) *
        (∑ i : Fin 3, (starRingEnd ℂ) (c nm.1 i) * b (nm.1 - nm.2) i) := by
  intro atom a b c
  rw [sum_periodicConvectionPairs _ _ _ (fun n m =>
    (frequencyUnit * waveDot n (a m)) * (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i))]
  exact inner_periodicSolenoidalPacket_convection_eq_sum _ _ _ _ _ _ _ _ _ z₁ z₂ z₃ e₁ e₂ e₃

private theorem periodicConvectionBand_mem_neg (k : ℤ) (n : WaveVector) :
    -n ∈ periodicDyadicBandModes k ↔ n ∈ periodicDyadicBandModes k := by
  simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]

private theorem periodicDyadicSolenoidalPacketModes_conjugate (k : ℤ)
    (z : PacketTorus × WaveVector) (e : ComplexVelocity) (n : WaveVector) :
    periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
      (periodicDyadicBandModes k) (periodicDyadicBand k) (z.1, -z.2) (conjugateVelocity e) (-n) =
      conjugateVelocity (periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
        (periodicDyadicBandModes k) (periodicDyadicBand k) z e n) := by
  simp only [periodicSolenoidalPacketModes_eq, periodicConvectionBand_mem_neg]
  split_ifs with hn
  · simp only [conjugateVelocity_smul, lerayMode_neg_mode, lerayMode_conjugate, map_mul,
      Complex.conj_ofReal, ← UnitAddTorus.mFourier_neg, neg_neg]
    rw [show -n - -z.2 = -(n - z.2) by abel]
    simp only [periodicDyadicBand, frequencyMagnitude_neg,
      mFourierCoeff_periodicGaussianWindow (periodicDyadicScale_pos k), periodicGaussianCoeff,
      periodicGaussianProfile, frequencyMagnitude_neg, Complex.conj_ofReal]
  · exact conjugateVelocity_zero.symm

/-- Integration by parts exchanges the second input and the output of the
    kernel. Conjugating the advecting atom reverses its modulation. -/
theorem periodicDyadicConvectionKernel_swap_output (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      -(starRingEnd ℂ) (periodicDyadicConvectionKernel k₁ k₃ k₂ (z₁.1, -z₁.2) z₃ z₂
        (conjugateVelocity e₁) e₃ e₂) := by
  rw [periodicDyadicConvectionKernel_eq_sum k₁ k₂ k₃, periodicDyadicConvectionKernel_eq_sum k₁ k₃ k₂,
    map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p _ => (p.1 - p.2, -p.2)) ?_ ?_ ?_ ?_
  · rintro ⟨n, m⟩ h
    obtain ⟨hn, hm, hnm⟩ := mem_periodicConvectionPairs.mp h
    exact mem_periodicConvectionPairs.mpr ⟨hnm, (periodicConvectionBand_mem_neg _ _).2 hm,
      by rwa [show n - m - -m = n by abel]⟩
  · rintro ⟨n, m⟩ _ ⟨n', m'⟩ _ h
    have hm : m = m' := neg_injective (congrArg Prod.snd h)
    subst m'
    exact Prod.ext (sub_left_injective (congrArg Prod.fst h)) rfl
  · rintro ⟨n, m⟩ h
    obtain ⟨hn, hm, hnm⟩ := mem_periodicConvectionPairs.mp h
    refine ⟨(n - m, -m), mem_periodicConvectionPairs.mpr
      ⟨hnm, (periodicConvectionBand_mem_neg _ _).2 hm, by rwa [show n - m - -m = n by abel]⟩, ?_⟩
    exact Prod.ext (by change n - m - -m = n; abel) (neg_neg m)
  · rintro ⟨n, m⟩ _
    let atom (k : ℤ) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
      (periodicDyadicBandModes k) (periodicDyadicBand k)
    let a := atom k₁ z₁ e₁ m
    let b := atom k₂ z₂ e₂ (n - m)
    let c := atom k₃ z₃ e₃ n
    have hdiv : waveDot m a = 0 := by dsimp only [a, atom, periodicSolenoidalPacketModes]; simp
    have hdot : waveDot (n - m) a = waveDot n a := by simp [sub_eq_add_neg, hdiv]
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := by
      rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]
    have hunit : (starRingEnd ℂ) frequencyUnit = -frequencyUnit := by simp [frequencyUnit, htwo]
    change (frequencyUnit * waveDot n a) * (∑ i : Fin 3, (starRingEnd ℂ) (c i) * b i) =
      -(starRingEnd ℂ) ((frequencyUnit * waveDot (n - m) (atom k₁ (z₁.1, -z₁.2) (conjugateVelocity e₁) (-m))) *
        (∑ i : Fin 3, (starRingEnd ℂ) (b i) * atom k₃ z₃ e₃ (n - m - -m) i))
    have hreflect : atom k₁ (z₁.1, -z₁.2) (conjugateVelocity e₁) (-m) = conjugateVelocity a :=
      periodicDyadicSolenoidalPacketModes_conjugate k₁ z₁ e₁ m
    rw [hreflect, show n - m - -m = n by abel, waveDot_conjugateVelocity, hdot]
    change _ = -(starRingEnd ℂ) ((frequencyUnit * (starRingEnd ℂ) (waveDot n a)) *
      (∑ i : Fin 3, (starRingEnd ℂ) (b i) * c i))
    simp only [map_mul, hunit, Complex.conj_conj, map_sum, neg_mul, neg_neg]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => mul_comm _ _)

private theorem norm_periodicDyadicSolenoidalPacketModes_le (N : ℕ) (k : ℤ)
    (z : PacketTorus × WaveVector) (e : ComplexVelocity) (n : WaveVector) :
    let R := periodicDyadicScale k
    ‖periodicSolenoidalPacketModes (periodicGaussianWindow R) (periodicDyadicBandModes k)
      (periodicDyadicBand k) z e n‖ ≤
      (4 * periodicGaussianDecayConstant N / (R * Real.sqrt R) * ‖e‖) /
        (1 + frequencyMagnitude (n - z.2) / R) ^ N := by
  intro R
  have hR : 0 < R := periodicDyadicScale_pos k
  have hdis := frequencyMagnitude_nonneg (n - z.2)
  have hden : 0 < 1 + frequencyMagnitude (n - z.2) / R := by positivity
  have hC := (periodicGaussianDecayConstant_pos N).le
  rw [periodicSolenoidalPacketModes_eq]
  split_ifs
  · rw [norm_smul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hchar : ‖UnitAddTorus.mFourier (-n) z.1‖ ≤ 1 :=
      (ContinuousMap.norm_coe_le_norm _ _).trans_eq UnitAddTorus.mFourier_norm
    calc
      _ ≤ (1 * 1 * ((periodicGaussianDecayConstant N / (R * Real.sqrt R)) /
          (1 + frequencyMagnitude (n - z.2) / R) ^ N)) * (4 * ‖e‖) :=
        mul_le_mul (mul_le_mul (mul_le_mul (abs_periodicDyadicBand_le_one k n) hchar (norm_nonneg _) zero_le_one)
          (norm_mFourierCoeff_periodicGaussianWindow_le hR N (n - z.2)) (norm_nonneg _) (by positivity))
          (norm_lerayMode_le n e) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [norm_zero]
    positivity

private theorem norm_packetConvectionSummand_le (a b c : ComplexVelocity) (n : WaveVector) :
    ‖(frequencyUnit * waveDot n a) * (∑ i : Fin 3, (starRingEnd ℂ) (c i) * b i)‖ ≤
      9 * frequencyMagnitude n * (‖a‖ * ‖b‖ * ‖c‖) := by
  have hdot : ‖∑ i : Fin 3, (starRingEnd ℂ) (c i) * b i‖ ≤ 3 * (‖c‖ * ‖b‖) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin 3, ‖c‖ * ‖b‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (norm_le_pi_norm c i) (norm_le_pi_norm b i) (norm_nonneg _) (norm_nonneg _)
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  rw [norm_mul, norm_mul, norm_frequencyUnit]
  calc
    _ ≤ ((2 * Real.pi) * (3 * Real.sqrt (waveLengthSq n) * ‖a‖)) * (3 * (‖c‖ * ‖b‖)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (norm_waveDot_le n a) (by positivity)) hdot (norm_nonneg _) (by positivity)
    _ = _ := by rw [frequencyMagnitude]; ring

private theorem one_add_frequency_detuning_le (R₁ R₂ R₃ : ℝ) (h₁ : 0 < R₁) (h₂ : 0 < R₂) (h₃ : 0 < R₃)
    (q₁ q₂ q₃ n m : WaveVector) :
    1 + frequencyMagnitude (q₃ - q₁ - q₂) / max R₁ (max R₂ R₃) ≤
      (1 + frequencyMagnitude (m - q₁) / R₁) * (1 + frequencyMagnitude (n - m - q₂) / R₂) *
        (1 + frequencyMagnitude (n - q₃) / R₃) := by
  let d₁ := frequencyMagnitude (m - q₁)
  let d₂ := frequencyMagnitude (n - m - q₂)
  let d₃ := frequencyMagnitude (n - q₃)
  let R := max R₁ (max R₂ R₃)
  have hR : 0 < R := h₁.trans_le (le_max_left _ _)
  have h₁R : R₁ ≤ R := le_max_left _ _
  have h₂R : R₂ ≤ R := (le_max_left R₂ R₃).trans (le_max_right _ _)
  have h₃R : R₃ ≤ R := (le_max_right R₂ R₃).trans (le_max_right _ _)
  have hd : frequencyMagnitude (q₃ - q₁ - q₂) ≤ d₁ + d₂ + d₃ := by
    rw [show q₃ - q₁ - q₂ = ((m - q₁) + (n - m - q₂)) - (n - q₃) by abel]
    exact (frequencyMagnitude_sub_le _ _).trans (add_le_add (frequencyMagnitude_add_le _ _) le_rfl)
  have hd₁ := frequencyMagnitude_nonneg (m - q₁)
  have hd₂ := frequencyMagnitude_nonneg (n - m - q₂)
  have hd₃ := frequencyMagnitude_nonneg (n - q₃)
  let x := d₁ / R₁
  let y := d₂ / R₂
  let t := d₃ / R₃
  have hx : 0 ≤ x := div_nonneg hd₁ h₁.le
  have hy : 0 ≤ y := div_nonneg hd₂ h₂.le
  have ht : 0 ≤ t := div_nonneg hd₃ h₃.le
  calc
    _ ≤ 1 + (d₁ + d₂ + d₃) / R := add_le_add le_rfl (div_le_div_of_nonneg_right hd hR.le)
    _ ≤ 1 + (x + y + t) := by
      rw [add_div, add_div]
      exact add_le_add le_rfl (add_le_add (add_le_add (div_le_div_of_nonneg_left hd₁ h₁ h₁R)
        (div_le_div_of_nonneg_left hd₂ h₂ h₂R)) (div_le_div_of_nonneg_left hd₃ h₃ h₃R))
    _ ≤ (1 + x + y) * (1 + t) := by nlinarith only [mul_nonneg hx ht, mul_nonneg hy ht]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith only [mul_nonneg hx hy]) (by positivity)

private theorem min_periodicDyadicBandCard_mul_le {k₁ k₂ k₃ : ℤ}
    (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk₃ : 0 ≤ k₃) :
    let S₁ := periodicDyadicBandModes k₁
    let S₂ := periodicDyadicBandModes k₂
    let S₃ := periodicDyadicBandModes k₃
    let R₁ := periodicDyadicScale k₁
    let R₂ := periodicDyadicScale k₂
    let R₃ := periodicDyadicScale k₃
    min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card)) ≤
      ((8 / (2 * Real.pi) + 3) ^ 3) ^ 2 *
        min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3)) := by
  intro S₁ S₂ S₃ R₁ R₂ R₃
  let B := (8 / (2 * Real.pi) + 3) ^ 3
  have hs (k : ℤ) (hk : 0 ≤ k) : 1 ≤ periodicDyadicScale k := by
    simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  have hc₁ : (S₁.card : ℝ) ≤ B * R₁ ^ 3 := card_periodicDyadicBandModes_le (hs k₁ hk₁)
  have hc₂ : (S₂.card : ℝ) ≤ B * R₂ ^ 3 := card_periodicDyadicBandModes_le (hs k₂ hk₂)
  have hc₃ : (S₃.card : ℝ) ≤ B * R₃ ^ 3 := card_periodicDyadicBandModes_le (hs k₃ hk₃)
  have hpair {a b x y : ℝ} (ha : a ≤ B * x) (hb : b ≤ B * y) (h₁ : 0 ≤ b) (h₂ : 0 ≤ B * x) :
      a * b ≤ B ^ 2 * (x * y) :=
    (mul_le_mul ha hb h₁ h₂).trans_eq (by ring)
  have hmin (x y : ℝ) : B ^ 2 * min x y = min (B ^ 2 * x) (B ^ 2 * y) := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_left h (sq_nonneg B))]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_left h (sq_nonneg B))]
  change _ ≤ B ^ 2 * min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3))
  rw [hmin, hmin]
  exact min_le_min (hpair hc₁ hc₂ (by positivity) ((by positivity : 0 ≤ (S₁.card : ℝ)).trans hc₁))
    (min_le_min (hpair hc₁ hc₃ (by positivity) ((by positivity : 0 ≤ (S₁.card : ℝ)).trans hc₁))
      (hpair hc₂ hc₃ (by positivity) ((by positivity : 0 ≤ (S₂.card : ℝ)).trans hc₂)))

private theorem frequencyMagnitude_center_div_le {R : ℝ} (hR : 0 < R) (q n : WaveVector)
    (hn : frequencyMagnitude n ≤ 4 * R) :
    frequencyMagnitude q / R ≤ 4 + frequencyMagnitude (n - q) / R := by
  have h := frequencyMagnitude_sub_le n (n - q)
  rw [show n - (n - q) = q by abel] at h
  calc
    _ ≤ (4 * R + frequencyMagnitude (n - q)) / R :=
      div_le_div_of_nonneg_right (h.trans (add_le_add hn le_rfl)) hR.le
    _ = _ := by rw [add_div, mul_div_cancel_right₀ _ hR.ne']

/-- Polynomial decay in frequency detuning and in the sizes of the three
    packet centers relative to their bands. -/
theorem norm_periodicDyadicConvectionKernel_le_frequency_centers (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let R := max R₁ (max R₂ R₃)
      let V := min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3))
      let D := 1 + (frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / R +
        frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂ + frequencyMagnitude z₃.2 / R₃)
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * D ^ N) := by
  let B := (8 / (2 * Real.pi) + 3) ^ 3
  let Cg := 4 * periodicGaussianDecayConstant N
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hCg : 0 ≤ Cg := mul_nonneg (by norm_num) (periodicGaussianDecayConstant_pos N).le
  refine ⟨36 * (13 : ℝ) ^ N * B ^ 2 * Cg ^ 3, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ R₁ R₂ R₃ R V D
  let S₁ := periodicDyadicBandModes k₁
  let S₂ := periodicDyadicBandModes k₂
  let S₃ := periodicDyadicBandModes k₃
  let pairs := periodicConvectionPairs S₁ S₂ S₃
  let atom (k : ℤ) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
    (periodicDyadicBandModes k) (periodicDyadicBand k)
  let a := atom k₁ z₁ e₁
  let b := atom k₂ z₂ e₂
  let c := atom k₃ z₃ e₃
  let F (nm : WaveVector × WaveVector) := (frequencyUnit * waveDot nm.1 (a nm.2)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (c nm.1 i) * b (nm.1 - nm.2) i)
  have h₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have h₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have h₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hR : 0 < R := h₁.trans_le (le_max_left _ _)
  have hcard : (pairs.card : ℝ) ≤ B ^ 2 * V := by
    have hcount : (pairs.card : ℝ) ≤
        min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card)) := by
      dsimp only [pairs]
      exact_mod_cast card_periodicConvectionPairs_le S₁ S₂ S₃
    exact hcount.trans (min_periodicDyadicBandCard_mul_le hk₁ hk₂ hk₃)
  let W₁ := Cg / (R₁ * Real.sqrt R₁) * ‖e₁‖
  let W₂ := Cg / (R₂ * Real.sqrt R₂) * ‖e₂‖
  let W₃ := Cg / (R₃ * Real.sqrt R₃) * ‖e₃‖
  have hW₁ : 0 ≤ W₁ := by dsimp only [W₁]; positivity
  have hW₂ : 0 ≤ W₂ := by dsimp only [W₂]; positivity
  have hW₃ : 0 ≤ W₃ := by dsimp only [W₃]; positivity
  have hD : 0 < D := by
    have hq₁ := frequencyMagnitude_nonneg z₁.2
    have hq₂ := frequencyMagnitude_nonneg z₂.2
    have hq₃ := frequencyMagnitude_nonneg z₃.2
    have hq := frequencyMagnitude_nonneg (z₃.2 - z₁.2 - z₂.2)
    dsimp only [D]
    positivity
  let T := 36 * (13 : ℝ) ^ N * R₃ * ((W₁ * W₂ * W₃) / D ^ N)
  have hT : 0 ≤ T := by dsimp only [T]; positivity
  have hterm (nm : WaveVector × WaveVector) (hnm : nm ∈ pairs) : ‖F nm‖ ≤ T := by
    rcases nm with ⟨n, m⟩
    obtain ⟨hn, hm, hnm₂⟩ := mem_periodicConvectionPairs.mp hnm
    have hrout : frequencyMagnitude n ≤ 4 * R₃ := (mem_periodicDyadicBandModes.mp hn).2.le
    let x₁ := 1 + frequencyMagnitude (m - z₁.2) / R₁
    let x₂ := 1 + frequencyMagnitude (n - m - z₂.2) / R₂
    let x₃ := 1 + frequencyMagnitude (n - z₃.2) / R₃
    have hx₁ : 0 < x₁ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (frequencyMagnitude_nonneg _) h₁.le)
    have hx₂ : 0 < x₂ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (frequencyMagnitude_nonneg _) h₂.le)
    have hx₃ : 0 < x₃ := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (frequencyMagnitude_nonneg _) h₃.le)
    have hxdet : 1 + frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / R ≤ x₁ * x₂ * x₃ :=
      one_add_frequency_detuning_le R₁ R₂ R₃ h₁ h₂ h₃ z₁.2 z₂.2 z₃.2 n m
    have hx₁' : 0 ≤ x₁ - 1 := by dsimp only [x₁]; linarith only [div_nonneg (frequencyMagnitude_nonneg (m - z₁.2)) h₁.le]
    have hx₂' : 0 ≤ x₂ - 1 := by dsimp only [x₂]; linarith only [div_nonneg (frequencyMagnitude_nonneg (n - m - z₂.2)) h₂.le]
    have hx₃' : 0 ≤ x₃ - 1 := by dsimp only [x₃]; linarith only [div_nonneg (frequencyMagnitude_nonneg (n - z₃.2)) h₃.le]
    have hprod : x₁ + x₂ + x₃ - 2 ≤ x₁ * x₂ * x₃ := by
      nlinarith only [mul_nonneg hx₁' hx₂', mul_nonneg hx₁' hx₃', mul_nonneg hx₂' hx₃',
        mul_nonneg (mul_nonneg hx₁' hx₂') hx₃']
    have hprod₁ : 1 ≤ x₁ * x₂ * x₃ := by linarith only [hprod, hx₁', hx₂', hx₃']
    have hcenter₁ : frequencyMagnitude z₁.2 / R₁ ≤ 3 + x₁ := by
      dsimp only [x₁]
      linarith only [frequencyMagnitude_center_div_le h₁ z₁.2 m (mem_periodicDyadicBandModes.mp hm).2.le]
    have hcenter₂ : frequencyMagnitude z₂.2 / R₂ ≤ 3 + x₂ := by
      dsimp only [x₂]
      linarith only [frequencyMagnitude_center_div_le h₂ z₂.2 (n - m) (mem_periodicDyadicBandModes.mp hnm₂).2.le]
    have hcenter₃ : frequencyMagnitude z₃.2 / R₃ ≤ 3 + x₃ := by
      dsimp only [x₃]
      linarith only [frequencyMagnitude_center_div_le h₃ z₃.2 n hrout]
    have hx : D / 13 ≤ x₁ * x₂ * x₃ := by
      apply (div_le_iff₀ (by norm_num)).mpr
      dsimp only [D]
      linarith only [hxdet, hcenter₁, hcenter₂, hcenter₃, hprod, hprod₁]
    have haₙ : ‖a m‖ ≤ W₁ / x₁ ^ N := norm_periodicDyadicSolenoidalPacketModes_le N k₁ z₁ e₁ m
    have hbₙ : ‖b (n - m)‖ ≤ W₂ / x₂ ^ N := norm_periodicDyadicSolenoidalPacketModes_le N k₂ z₂ e₂ (n - m)
    have hcₙ : ‖c n‖ ≤ W₃ / x₃ ^ N := norm_periodicDyadicSolenoidalPacketModes_le N k₃ z₃ e₃ n
    calc
      _ ≤ 9 * frequencyMagnitude n * (‖a m‖ * ‖b (n - m)‖ * ‖c n‖) := norm_packetConvectionSummand_le _ _ _ n
      _ ≤ (9 * (4 * R₃)) * (W₁ / x₁ ^ N * (W₂ / x₂ ^ N) * (W₃ / x₃ ^ N)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hrout (by norm_num))
          (mul_le_mul (mul_le_mul haₙ hbₙ (norm_nonneg _) (by positivity)) hcₙ (norm_nonneg _) (by positivity))
          (by positivity) (by positivity)
      _ = (36 * R₃) * ((W₁ * W₂ * W₃) / (x₁ * x₂ * x₃) ^ N) := by
        rw [div_mul_div_comm, div_mul_div_comm, mul_pow, mul_pow]
        ring
      _ ≤ (36 * R₃) * ((W₁ * W₂ * W₃) / (D / 13) ^ N) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (pow_pos (by positivity) _)
          (pow_le_pow_left₀ (by positivity) hx _)) (by positivity)
      _ = T := by rw [div_pow, div_div_eq_mul_div]; dsimp only [T]; ring
  calc
    _ = ‖∑ nm ∈ pairs, F nm‖ := congrArg norm (periodicDyadicConvectionKernel_eq_sum k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃)
    _ ≤ ∑ nm ∈ pairs, ‖F nm‖ := norm_sum_le _ _
    _ ≤ (pairs.card : ℝ) * T := by simpa only [nsmul_eq_mul] using Finset.sum_le_card_nsmul pairs _ T hterm
    _ ≤ B ^ 2 * V * T := mul_le_mul_of_nonneg_right hcard hT
    _ = _ := by
      have hn₁ : R₁ * Real.sqrt R₁ ≠ 0 := (mul_pos h₁ (Real.sqrt_pos.mpr h₁)).ne'
      have hn₂ : R₂ * Real.sqrt R₂ ≠ 0 := (mul_pos h₂ (Real.sqrt_pos.mpr h₂)).ne'
      have hn₃ : R₃ * Real.sqrt R₃ ≠ 0 := (mul_pos h₃ (Real.sqrt_pos.mpr h₃)).ne'
      change B ^ 2 * V * T = (36 * (13 : ℝ) ^ N * B ^ 2 * Cg ^ 3 * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
        (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * D ^ N)
      dsimp only [T, W₁, W₂, W₃]
      field_simp [hn₁, hn₂, hn₃, hD.ne']

/-- All-order decay in frequency detuning normalized by the widest of the
    three Gaussian windows. -/
theorem norm_periodicDyadicConvectionKernel_le_frequency (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let R := max R₁ (max R₂ R₃)
      let V := min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3))
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) *
            (1 + frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / R) ^ N) := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionKernel_le_frequency_centers N
  refine ⟨C, hC, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ R₁ R₂ R₃ R V
  have h₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have h₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have h₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hR : 0 < R := h₁.trans_le (le_max_left _ _)
  have hV : 0 ≤ V := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hq : 0 ≤ frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) := frequencyMagnitude_nonneg _
  have hq₁ : 0 ≤ frequencyMagnitude z₁.2 / R₁ := div_nonneg (frequencyMagnitude_nonneg _) h₁.le
  have hq₂ : 0 ≤ frequencyMagnitude z₂.2 / R₂ := div_nonneg (frequencyMagnitude_nonneg _) h₂.le
  have hq₃ : 0 ≤ frequencyMagnitude z₃.2 / R₃ := div_nonneg (frequencyMagnitude_nonneg _) h₃.le
  refine (h hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃).trans (div_le_div_of_nonneg_left (by positivity) (by positivity) ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith only [hq₁, hq₂, hq₃]) _)
    (by positivity)

private theorem not_dyadic_convection_scale_gap {k k' k'' : ℤ} {n n' n'' : WaveVector}
    (hn : n ∈ periodicDyadicBandModes k) (hn' : n' ∈ periodicDyadicBandModes k')
    (hn'' : n'' ∈ periodicDyadicBandModes k'')
    (htriangle : frequencyMagnitude n ≤ frequencyMagnitude n' + frequencyMagnitude n'') :
    ¬ max k' k'' + 3 ≤ k := by
  intro hgap
  let R := periodicDyadicScale (max k' k'')
  have h8 (l : ℤ) : periodicDyadicScale (l + 3) = 8 * periodicDyadicScale l := by
    rw [periodicDyadicScale, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    norm_num [periodicDyadicScale, mul_comm]
  have hscale : 8 * R ≤ periodicDyadicScale k :=
    (h8 (max k' k'')).symm.le.trans (periodicDyadicScale_mono hgap)
  have hleft : frequencyMagnitude n' < 4 * R := (mem_periodicDyadicBandModes.mp hn').2.trans_le
    (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono (le_max_left k' k'')) (by norm_num))
  have hright : frequencyMagnitude n'' < 4 * R := (mem_periodicDyadicBandModes.mp hn'').2.trans_le
    (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono (le_max_right k' k'')) (by norm_num))
  have hout := (mem_periodicDyadicBandModes.mp hn).1
  linarith only [hscale, hleft, hright, hout, htriangle]

/-- No Fourier pair can satisfy the convolution relation across a gap of
    three shells between the largest shell and each of the other two. -/
theorem periodicConvectionPairs_dyadic_eq_empty_of_scale_gap {k₁ k₂ k₃ : ℤ}
    (hgap : max k₂ k₃ + 3 ≤ k₁ ∨ max k₁ k₃ + 3 ≤ k₂ ∨ max k₁ k₂ + 3 ≤ k₃) :
    periodicConvectionPairs (periodicDyadicBandModes k₁) (periodicDyadicBandModes k₂)
      (periodicDyadicBandModes k₃) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨n, m⟩ hn
  obtain ⟨h₃, h₁, h₂⟩ := mem_periodicConvectionPairs.mp hn
  rcases hgap with h | h | h
  · have htriangle : frequencyMagnitude m ≤ frequencyMagnitude (n - m) + frequencyMagnitude n := by
      simpa only [sub_sub_cancel, add_comm] using frequencyMagnitude_sub_le n (n - m)
    exact not_dyadic_convection_scale_gap h₁ h₂ h₃ htriangle h
  · exact not_dyadic_convection_scale_gap h₂ h₁ h₃
      (by simpa only [add_comm] using frequencyMagnitude_sub_le n m) h
  · have htriangle : frequencyMagnitude n ≤ frequencyMagnitude m + frequencyMagnitude (n - m) := by
      have h := frequencyMagnitude_add_le m (n - m)
      rw [show m + (n - m) = n by abel] at h
      exact h
    exact not_dyadic_convection_scale_gap h₃ h₁ h₂ htriangle h

/-- A trilinear interaction vanishes if its largest shell is at least three
    dyadic steps above both other shells. -/
theorem periodicDyadicConvectionKernel_eq_zero_of_scale_gap {k₁ k₂ k₃ : ℤ}
    (hgap : max k₂ k₃ + 3 ≤ k₁ ∨ max k₁ k₃ + 3 ≤ k₂ ∨ max k₁ k₂ + 3 ≤ k₃)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ = 0 := by
  rw [periodicDyadicConvectionKernel_eq_sum, periodicConvectionPairs_dyadic_eq_empty_of_scale_gap hgap,
    Finset.sum_empty]

private theorem periodicCharacter_at_zero (n : WaveVector) : UnitAddTorus.mFourier n (0 : PacketTorus) = 1 := by
  have h0 : torusPoint (0 : Space) = (0 : PacketTorus) := by funext i; simp [torusPoint]
  calc
    _ = UnitAddTorus.mFourier n (torusPoint (0 : Space)) :=
      congrArg (fun x : PacketTorus => UnitAddTorus.mFourier n x) h0.symm
    _ = modeCharacter n 0 := (modeCharacter_eq_mFourier n 0).symm
    _ = 1 := by simp [modeCharacter]

private theorem periodicSolenoidalPacketModes_translate (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (z : PacketTorus × WaveVector) (e : ComplexVelocity) (n : WaveVector) :
    periodicSolenoidalPacketModes g S p z e n =
      UnitAddTorus.mFourier (-n) z.1 • periodicSolenoidalPacketModes g S p (0, z.2) e n := by
  simp only [periodicSolenoidalPacketModes_eq]
  by_cases hn : n ∈ S
  · simp only [if_pos hn, periodicCharacter_at_zero, mul_one, smul_smul]
    congr 1
    ring
  · simp [hn]

private theorem packetConvectionSummand_smul (n : WaveVector) (a b c : ComplexVelocity) (α β γ : ℂ) :
    (frequencyUnit * waveDot n (α • a)) * (∑ i : Fin 3, (starRingEnd ℂ) ((γ • c) i) * (β • b) i) =
      (α * β * (starRingEnd ℂ) γ) * ((frequencyUnit * waveDot n a) * (∑ i : Fin 3, (starRingEnd ℂ) (c i) * b i)) := by
  have hpair : (∑ i : Fin 3, (starRingEnd ℂ) ((γ • c) i) * (β • b) i) =
      ((starRingEnd ℂ) γ * β) * (∑ i : Fin 3, (starRingEnd ℂ) (c i) * b i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul, map_mul]
    ring
  rw [waveDot_smul, hpair]
  ring

private theorem packetConvectionSummand_phase (x₁ x₂ x₃ : PacketTorus) (n m : WaveVector) :
    UnitAddTorus.mFourier (-m) x₁ * UnitAddTorus.mFourier (-(n - m)) x₂ *
      (starRingEnd ℂ) (UnitAddTorus.mFourier (-n) x₃) =
      UnitAddTorus.mFourier m (x₂ - x₁) * UnitAddTorus.mFourier n (x₃ - x₂) := by
  rw [← UnitAddTorus.mFourier_neg, neg_neg, periodicCharacter_sub, periodicCharacter_sub,
    show -(n - m) = m + -n by abel, UnitAddTorus.mFourier_add]
  ring

/-- The convection amplitude with the spatial characters factored out. -/
noncomputable def periodicDyadicConvectionAmplitude (k₁ k₂ k₃ : ℤ) (q₁ q₂ q₃ : WaveVector)
    (e₁ e₂ e₃ : ComplexVelocity) (n m : WaveVector) : ℂ :=
  let atom (k : ℤ) (q : WaveVector) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
    (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q)
  (frequencyUnit * waveDot n (atom k₁ q₁ e₁ m)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (atom k₃ q₃ e₃ n i) * atom k₂ q₂ e₂ (n - m) i)

private theorem periodicDyadicConvectionAmplitude_zero_off_input (k₁ k₂ k₃ : ℤ) (q₁ q₂ q₃ : WaveVector)
    (e₁ e₂ e₃ : ComplexVelocity) (n m : WaveVector)
    (hm : m ∉ (periodicDyadicBandModes k₁).filter (fun m => n - m ∈ periodicDyadicBandModes k₂)) :
    periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m = 0 := by
  simp only [Finset.mem_filter, not_and_or] at hm
  rcases hm with h | h
  · simp [periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, h]
  · simp [periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, h]

private theorem periodicDyadicConvectionAmplitude_finiteSupport_input
    (k₁ k₂ k₃ : ℤ) (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (n : WaveVector) :
    (periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n).HasFiniteSupport := by
  apply ((periodicDyadicBandModes k₁).filter (fun m => n - m ∈ periodicDyadicBandModes k₂)).finite_toSet.subset
  intro m hm
  by_contra h
  exact hm (periodicDyadicConvectionAmplitude_zero_off_input k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m h)

private theorem periodicDyadicConvectionAmplitude_finiteSupport_output
    (k₁ k₂ k₃ : ℤ) (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (m : WaveVector) :
    (fun n => periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m).HasFiniteSupport := by
  apply (periodicDyadicBandModes k₃).finite_toSet.subset
  intro n hn
  by_contra h
  change n ∉ periodicDyadicBandModes k₃ at h
  exact hn (by simp [periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, h])

/-- Exact spatial phases of the periodic Gaussian convection kernel. The
    lattice variables for the phases are the first input and the output. -/
theorem periodicDyadicConvectionKernel_eq_spatial_sum (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑ n ∈ periodicDyadicBandModes k₃, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
        ∑' m, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * A n m := by
  intro A
  rw [periodicDyadicConvectionKernel_eq_sum]
  let a (n : WaveVector) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k₁))
    (periodicDyadicBandModes k₁) (periodicDyadicBand k₁) z₁ e₁ n
  let b (n : WaveVector) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k₂))
    (periodicDyadicBandModes k₂) (periodicDyadicBand k₂) z₂ e₂ n
  let c (n : WaveVector) := periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k₃))
    (periodicDyadicBandModes k₃) (periodicDyadicBand k₃) z₃ e₃ n
  let F (n m : WaveVector) := (frequencyUnit * waveDot n (a m)) *
    (∑ i : Fin 3, (starRingEnd ℂ) (c n i) * b (n - m) i)
  change (∑ nm ∈ periodicConvectionPairs (periodicDyadicBandModes k₁)
    (periodicDyadicBandModes k₂) (periodicDyadicBandModes k₃), F nm.1 nm.2) = _
  rw [sum_periodicConvectionPairs _ _ _ F]
  apply Finset.sum_congr rfl
  intro n _
  rw [tsum_eq_sum (s := (periodicDyadicBandModes k₁).filter (fun m => n - m ∈ periodicDyadicBandModes k₂))
    (fun m hm => by rw [show A n m = 0 from periodicDyadicConvectionAmplitude_zero_off_input
      k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ n m hm, mul_zero]), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  dsimp only [F, a, b, c]
  rw [periodicSolenoidalPacketModes_translate _ _ _ z₁, periodicSolenoidalPacketModes_translate _ _ _ z₂,
    periodicSolenoidalPacketModes_translate _ _ _ z₃, packetConvectionSummand_smul, packetConvectionSummand_phase]
  change UnitAddTorus.mFourier m (z₂.1 - z₁.1) * UnitAddTorus.mFourier n (z₃.1 - z₂.1) * A n m = _
  ring

/-- Using the second input as the inner frequency variable makes the
    separation of the first input from the output a single character phase. -/
theorem periodicDyadicConvectionKernel_eq_spatial_sum_second_input (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑ n ∈ periodicDyadicBandModes k₃, UnitAddTorus.mFourier n (z₃.1 - z₁.1) *
        ∑' l, UnitAddTorus.mFourier l (z₁.1 - z₂.1) * A n (n - l) := by
  intro A
  rw [periodicDyadicConvectionKernel_eq_spatial_sum]
  apply Finset.sum_congr rfl
  intro n _
  let F (m : WaveVector) := UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
    (UnitAddTorus.mFourier m (z₂.1 - z₁.1) * A n m)
  calc
    _ = ∑' m, F m := by
      dsimp only [F]
      exact tsum_mul_left.symm
    _ = ∑' l, F (n - l) := ((Equiv.subLeft n).tsum_eq F).symm
    _ = ∑' l, UnitAddTorus.mFourier n (z₃.1 - z₁.1) *
          (UnitAddTorus.mFourier l (z₁.1 - z₂.1) * A n (n - l)) := by
      apply tsum_congr
      intro l
      have h : UnitAddTorus.mFourier (n - l) (z₂.1 - z₁.1) *
          UnitAddTorus.mFourier n (z₃.1 - z₂.1) =
            UnitAddTorus.mFourier l (z₁.1 - z₂.1) * UnitAddTorus.mFourier n (z₃.1 - z₁.1) := by
        rw [← packetConvectionSummand_phase, ← packetConvectionSummand_phase,
          show n - (n - l) = l by abel, mul_comm (UnitAddTorus.mFourier (-(n - l)) z₁.1)]
      calc
        F (n - l) = (UnitAddTorus.mFourier (n - l) (z₂.1 - z₁.1) *
            UnitAddTorus.mFourier n (z₃.1 - z₂.1)) * A n (n - l) := by dsimp only [F]; ring
        _ = (UnitAddTorus.mFourier l (z₁.1 - z₂.1) * UnitAddTorus.mFourier n (z₃.1 - z₁.1)) *
            A n (n - l) := by rw [h]
        _ = _ := by ring
    _ = _ := tsum_mul_left

/-- Summation by parts transfers an input-position character difference to
    lattice differences of the trilinear amplitude along the first input. -/
theorem periodicDyadicConvectionKernel_mul_input_character_diff_pow_eq (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (d : WaveVector) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    (UnitAddTorus.mFourier (-d) (z₂.1 - z₁.1) - 1) ^ N *
      periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑ n ∈ periodicDyadicBandModes k₃, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
        ∑' m, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * ((fwdDiff d)^[N] (A n)) m := by
  intro A
  have hsum : periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑ n ∈ periodicDyadicBandModes k₃, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
        ∑' m, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * A n m :=
    periodicDyadicConvectionKernel_eq_spatial_sum k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃
  rw [hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_left_comm]
  exact congrArg (fun v : ℂ => UnitAddTorus.mFourier n (z₃.1 - z₂.1) * v)
    (tsum_periodicCharacter_mul_iterate_forwardDiff
      (periodicDyadicConvectionAmplitude_finiteSupport_input k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ n)
      d (z₂.1 - z₁.1) N).symm

private theorem fwdDiff_iter_sum_mul {ι : Type*} (S : Finset ι) (a : WaveVector → ι → ℂ)
    (f : ι → ℂ) (d : WaveVector) (N : ℕ) (n : WaveVector) :
    ((fwdDiff d)^[N] (fun n => ∑ m ∈ S, f m * a n m)) n =
      ∑ m ∈ S, f m * ((fwdDiff d)^[N] (fun n => a n m)) n := by
  induction N generalizing n with
  | zero => rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change ((fwdDiff d)^[N] (fun n => ∑ m ∈ S, f m * a n m)) (n + d) -
      ((fwdDiff d)^[N] (fun n => ∑ m ∈ S, f m * a n m)) n = _
    rw [ih, ih, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro m _
    rw [Function.iterate_succ_apply']
    change _ = f m * (((fwdDiff d)^[N] (fun n => a n m)) (n + d) - ((fwdDiff d)^[N] (fun n => a n m)) n)
    rw [mul_sub]

/-- Summation by parts along the output mode transfers the second spatial
    separation to finite differences of the same trilinear amplitude. -/
theorem periodicDyadicConvectionKernel_mul_output_character_diff_pow_eq (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (d : WaveVector) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    (UnitAddTorus.mFourier (-d) (z₃.1 - z₂.1) - 1) ^ N *
      periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑' n, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
        ∑ m ∈ periodicDyadicBandModes k₁, UnitAddTorus.mFourier m (z₂.1 - z₁.1) *
          ((fwdDiff d)^[N] (fun n => A n m)) n := by
  intro A
  let G (n : WaveVector) := ∑ m ∈ periodicDyadicBandModes k₁, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * A n m
  have hG (n : WaveVector) (hn : n ∉ periodicDyadicBandModes k₃) : G n = 0 := by
    simp [G, A, periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, hn]
  have hfinite : G.HasFiniteSupport := (periodicDyadicBandModes k₃).finite_toSet.subset fun n hn => by
    by_contra hnot
    exact hn (hG n hnot)
  have hK : periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ =
      ∑' n, UnitAddTorus.mFourier n (z₃.1 - z₂.1) * G n := by
    rw [periodicDyadicConvectionKernel_eq_spatial_sum, tsum_eq_sum (s := periodicDyadicBandModes k₃)
      (fun n hn => by rw [hG n hn, mul_zero])]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    apply tsum_eq_sum
    intro m hm
    have hz : A n m = 0 := periodicDyadicConvectionAmplitude_zero_off_input k₁ k₂ k₃
      z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ n m (fun h => hm (Finset.mem_filter.mp h).1)
    change UnitAddTorus.mFourier m (z₂.1 - z₁.1) * A n m = 0
    rw [hz, mul_zero]
  rw [hK]
  calc
    _ = ∑' n, UnitAddTorus.mFourier n (z₃.1 - z₂.1) * ((fwdDiff d)^[N] G) n :=
      (tsum_periodicCharacter_mul_iterate_forwardDiff hfinite d (z₃.1 - z₂.1) N).symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact congrArg (fun x : ℂ => UnitAddTorus.mFourier n (z₃.1 - z₂.1) * x)
        (fwdDiff_iter_sum_mul (periodicDyadicBandModes k₁) A (fun m => UnitAddTorus.mFourier m (z₂.1 - z₁.1)) d N n)

private theorem norm_sum_periodicCharacter_mul_tsum_le (S : Finset WaveVector)
    (A : WaveVector → WaveVector → ℂ) (hA : ∀ n ∈ S, (A n).HasFiniteSupport) (x y : PacketTorus) :
    ‖∑ n ∈ S, UnitAddTorus.mFourier n x * ∑' m, UnitAddTorus.mFourier m y * A n m‖ ≤
      ∑ n ∈ S, ∑' m, ‖A n m‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, norm_periodicCharacter, one_mul]
  exact norm_tsum_periodicCharacter_mul_le (hA n hn) y

private theorem tsum_periodicCharacter_mul_sum (S : Finset WaveVector)
    (A : WaveVector → WaveVector → ℂ) (hA : ∀ m ∈ S, (fun n => A n m).HasFiniteSupport)
    (x y : PacketTorus) :
    (∑' n, UnitAddTorus.mFourier n x * ∑ m ∈ S, UnitAddTorus.mFourier m y * A n m) =
      ∑ m ∈ S, UnitAddTorus.mFourier m y * ∑' n, UnitAddTorus.mFourier n x * A n m := by
  calc
    _ = ∑' n, ∑ m ∈ S, UnitAddTorus.mFourier m y * (UnitAddTorus.mFourier n x * A n m) := by
      apply tsum_congr
      intro n
      simp only [Finset.mul_sum, mul_left_comm]
    _ = _ := by
      rw [Summable.tsum_finsetSum (fun m hm =>
        (summable_periodicCharacter_mul (hA m hm) x).mul_left (UnitAddTorus.mFourier m y))]
      simp only [tsum_mul_left]

/-- The first input separation is controlled by the absolute sum of the
    corresponding differences of the convection amplitude. -/
theorem norm_periodicDyadicConvectionKernel_mul_input_coordinate_pow_le (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (i : Fin 3) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    (4 * ‖(z₂.1 - z₁.1) i‖) ^ N * ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
      ∑ n ∈ periodicDyadicBandModes k₃, ∑' m, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[N] (A n)) m‖ := by
  intro A
  let d : WaveVector := Pi.single i 1
  calc
    _ ≤ ‖UnitAddTorus.mFourier (-d) (z₂.1 - z₁.1) - 1‖ ^ N *
        ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (norm_periodicCoordinate_mul_four_le_character_sub_one (z₂.1 - z₁.1) i) _) (norm_nonneg _)
    _ = ‖∑ n ∈ periodicDyadicBandModes k₃, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
          ∑' m, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * ((fwdDiff d)^[N] (A n)) m‖ := by
      rw [← norm_pow, ← norm_mul, periodicDyadicConvectionKernel_mul_input_character_diff_pow_eq]
    _ ≤ _ := norm_sum_periodicCharacter_mul_tsum_le _ _ (fun n _ =>
      hasFiniteSupport_iterate_fwdDiff
        (periodicDyadicConvectionAmplitude_finiteSupport_input k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ n) d N) _ _

/-- The output separation is controlled by the absolute sum of the
    corresponding differences of the convection amplitude. -/
theorem norm_periodicDyadicConvectionKernel_mul_output_coordinate_pow_le (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (i : Fin 3) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃
    (4 * ‖(z₃.1 - z₂.1) i‖) ^ N * ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
      ∑ m ∈ periodicDyadicBandModes k₁, ∑' n, ‖((fwdDiff (Pi.single i (1 : ℤ)))^[N] (fun n => A n m)) n‖ := by
  intro A
  let d : WaveVector := Pi.single i 1
  let B (n m : WaveVector) := ((fwdDiff d)^[N] (fun n => A n m)) n
  have hB (m : WaveVector) : (fun n => B n m).HasFiniteSupport :=
    hasFiniteSupport_iterate_fwdDiff
      (periodicDyadicConvectionAmplitude_finiteSupport_output k₁ k₂ k₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ m) d N
  calc
    _ ≤ ‖UnitAddTorus.mFourier (-d) (z₃.1 - z₂.1) - 1‖ ^ N *
        ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (norm_periodicCoordinate_mul_four_le_character_sub_one (z₃.1 - z₂.1) i) _) (norm_nonneg _)
    _ = ‖∑' n, UnitAddTorus.mFourier n (z₃.1 - z₂.1) *
          ∑ m ∈ periodicDyadicBandModes k₁, UnitAddTorus.mFourier m (z₂.1 - z₁.1) * B n m‖ := by
      rw [← norm_pow, ← norm_mul, periodicDyadicConvectionKernel_mul_output_character_diff_pow_eq]
    _ = ‖∑ m ∈ periodicDyadicBandModes k₁, UnitAddTorus.mFourier m (z₂.1 - z₁.1) *
          ∑' n, UnitAddTorus.mFourier n (z₃.1 - z₂.1) * B n m‖ := by
      rw [tsum_periodicCharacter_mul_sum _ B (fun m _ => hB m)]
    _ ≤ _ := norm_sum_periodicCharacter_mul_tsum_le _ (fun m n => B n m) (fun m _ => hB m) _ _

/-- Lattice difference bounds for a polarized atom at the spatial origin,
    with an optional rescaled coordinate multiplying its banded symbol. -/
theorem norm_periodicDyadicSolenoidalPacketModes_origin_weighted_iterate_axis_fwdDiff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (q : WaveVector) (e : ComplexVelocity)
      (p : Option (Fin 3)) (i l : Fin 3) (n : WaveVector),
      let R := periodicDyadicScale k
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[N] (fun a : WaveVector =>
        ((p.elim 1 (fun t => (a t : ℝ) / R) : ℝ) : ℂ) *
          periodicSolenoidalPacketModes (periodicGaussianWindow R) (periodicDyadicBandModes k)
          (periodicDyadicBand k) (0, q) e a i)) n‖ ≤
        C * ‖e‖ / ((R * Real.sqrt R) * R ^ N) := by
  choose B hB hband using norm_periodicAnnularLeraySymbol_weighted_iterate_axis_fwdDiff_le
  have hGExists (r : ℕ) := norm_mFourierCoeff_periodicGaussianWindow_iterate_axis_fwdDiff_le r 0
  choose G hG hgaussian using hGExists
  let D := ∑ r ∈ Finset.range (N + 1), (B r + G r)
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => add_nonneg (hB r) (hG r)
  have hD_le {r : ℕ} (hr : r ≤ N) : B r + G r ≤ D :=
    Finset.single_le_sum (fun t _ => add_nonneg (hB t) (hG t)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨3 * (2 : ℝ) ^ N * D ^ 2, by positivity, ?_⟩
  intro k hk q e p i l n R
  have hR : 0 < R := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  let d : WaveVector := Pi.single l 1
  let s : ℝ := 1 / R
  have hs : 0 ≤ s := by dsimp [s]; positivity
  let W (a : WaveVector) := UnitAddTorus.mFourierCoeff (periodicGaussianWindow R) a
  let F (a : WaveVector) := W (a - q)
  let w (a : WaveVector) := p.elim (1 : ℝ) (fun t => (a t : ℝ) / R)
  let P₀ (t : Fin 3) (a : WaveVector) : ℝ := w a * periodicAnnularLeraySymbol i t k a
  let P (t : Fin 3) (a : WaveVector) : ℂ := (P₀ t a : ℂ)
  have hP (t : Fin 3) (r : ℕ) (hr : r ≤ N) (a : WaveVector) :
      ‖((fwdDiff d)^[r] (P t)) a‖ ≤ D * s ^ r := by
    rw [show ((fwdDiff d)^[r] (P t)) a =
      (↑(((fwdDiff d)^[r] (P₀ t)) a) : ℂ) from
        map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom d (P₀ t) r a,
      Complex.norm_real]
    calc
      _ ≤ B r / R ^ r := hband r p i t l k a
      _ ≤ D / R ^ r := div_le_div_of_nonneg_right
        ((le_add_of_nonneg_right (hG r)).trans (hD_le hr)) (pow_nonneg hR.le _)
      _ = _ := by simp [s, div_eq_mul_inv]
  have hF (r : ℕ) (hr : r ≤ N) (a : WaveVector) :
      ‖((fwdDiff d)^[r] F) a‖ ≤ (D / (R * Real.sqrt R)) * s ^ r := by
    have hshift : ((fwdDiff d)^[r] F) a = ((fwdDiff d)^[r] W) (a - q) := by
      simpa only [F, sub_eq_add_neg] using fwdDiff_iter_comp_add d W (-q) r a
    rw [hshift]
    have hW := hgaussian r hR₁ l (a - q)
    simp only [pow_zero, div_one] at hW
    calc
      _ ≤ G r / ((R * Real.sqrt R) * R ^ r) := hW
      _ ≤ D / ((R * Real.sqrt R) * R ^ r) := div_le_div_of_nonneg_right
        ((le_add_of_nonneg_left (hB r)).trans (hD_le hr)) (by positivity)
      _ = _ := by
        rw [show s ^ r = 1 / R ^ r by change (1 / R) ^ r = _; rw [div_pow, one_pow],
          div_mul_div_comm, mul_one]
  have hatom : (fun a => (w a : ℂ) * periodicSolenoidalPacketModes
      (periodicGaussianWindow R) (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q) e a i) =
      fun a => ∑ t : Fin 3, e t * (P t * F) a := by
    funext a
    have hsum : (∑ t : Fin 3, e t * (P t * F) a) =
        (w a : ℂ) * ((periodicDyadicBand k a : ℂ) * F a * lerayMode a e i) := by
      calc
        _ = (∑ t : Fin 3, P t a * e t) * F a := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun t _ => by change e t * (P t a * F a) = _; ring
        _ = _ := by
          simp only [P, P₀, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum, periodicAnnularLeraySymbol_apply]
          ring
    rw [hsum, periodicSolenoidalPacketModes_eq]
    by_cases ha : a ∈ periodicDyadicBandModes k
    · simp only [if_pos ha, periodicCharacter_at_zero, mul_one, Pi.smul_apply, smul_eq_mul]
      rfl
    · simp [ha, periodicDyadicBand_eq_zero_of_notMem ha]
  rw [hatom, fwdDiff_iter_sum_mul Finset.univ (fun a t => (P t * F) a) e d N n]
  calc
    _ ≤ ∑ t : Fin 3, ‖e t * ((fwdDiff d)^[N] (P t * F)) n‖ := norm_sum_le _ _
    _ ≤ ∑ _t : Fin 3, ‖e‖ * ((2 : ℝ) ^ N * D * (D / (R * Real.sqrt R)) * s ^ N) := by
      apply Finset.sum_le_sum
      intro t _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm e t)
        (norm_iterate_fwdDiff_mul_le d hs hD (div_nonneg hD (by positivity)) (hP t) hF n)
        (norm_nonneg _) (norm_nonneg _)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat,
        s, div_pow, one_pow]
      ring

/-- Lattice differences of a polarized atom gain an inverse power of the
    dyadic scale per difference while retaining the Gaussian normalization. -/
theorem norm_periodicDyadicSolenoidalPacketModes_origin_iterate_axis_fwdDiff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (q : WaveVector) (e : ComplexVelocity)
      (i l : Fin 3) (n : WaveVector),
      let R := periodicDyadicScale k
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[N] (fun a =>
        periodicSolenoidalPacketModes (periodicGaussianWindow R) (periodicDyadicBandModes k)
          (periodicDyadicBand k) (0, q) e a i)) n‖ ≤
        C * ‖e‖ / ((R * Real.sqrt R) * R ^ N) := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicSolenoidalPacketModes_origin_weighted_iterate_axis_fwdDiff_le N
  refine ⟨C, hC, ?_⟩
  intro k hk q e i l n
  simpa only [Option.elim, Complex.ofReal_one, one_mul] using h hk q e none i l n

/-- The frequency pairs that can contribute to a lattice difference through
    order N along a fixed pair of directions. -/
def periodicConvectionDifferencePairs (S₁ S₂ S₃ : Finset WaveVector)
    (d : WaveVector × WaveVector) (N : ℕ) : Finset (WaveVector × WaveVector) :=
  (Finset.range (N + 1)).biUnion fun j =>
    (periodicConvectionPairs S₁ S₂ S₃).map (Equiv.addRight (-(j • d))).toEmbedding

theorem card_periodicConvectionDifferencePairs_le (S₁ S₂ S₃ : Finset WaveVector)
    (d : WaveVector × WaveVector) (N : ℕ) :
    (periodicConvectionDifferencePairs S₁ S₂ S₃ d N).card ≤
      (N + 1) * min (S₁.card * S₂.card) (min (S₁.card * S₃.card) (S₂.card * S₃.card)) := by
  calc
    _ ≤ ∑ j ∈ Finset.range (N + 1),
        ((periodicConvectionPairs S₁ S₂ S₃).map (Equiv.addRight (-(j • d))).toEmbedding).card :=
      Finset.card_biUnion_le
    _ = (N + 1) * (periodicConvectionPairs S₁ S₂ S₃).card := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ (card_periodicConvectionPairs_le S₁ S₂ S₃)

private theorem iterate_fwdDiff_eq_zero_of_window {G V : Type*} [AddCommMonoid G] [AddCommGroup V]
    (f : G → V) (d : G) (N : ℕ) (a : G) (h : ∀ j ≤ N, f (a + j • d) = 0) :
    ((fwdDiff d)^[N] f) a = 0 := by
  induction N generalizing a with
  | zero => simpa using h 0 le_rfl
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change ((fwdDiff d)^[N] f) (a + d) - ((fwdDiff d)^[N] f) a = 0
    have hprev := ih a fun j hj => h j (hj.trans (Nat.le_succ _))
    have hnext := ih (a + d) fun j hj => by
      rw [show (a + d) + j • d = a + (j + 1) • d by
        rw [succ_nsmul, add_assoc, add_comm d (j • d)]]
      exact h (j + 1) (Nat.succ_le_succ hj)
    rw [hnext, hprev, sub_zero]

/-- Differences retain the two-band count up to the number of translates in
    their lattice stencil. The direction may act on either lattice variable. -/
theorem periodicDyadicConvectionAmplitude_iterate_fwdDiff_eq_zero_off_pairs (k₁ k₂ k₃ : ℤ)
    (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (d : WaveVector × WaveVector) (N : ℕ)
    {a : WaveVector × WaveVector}
    (ha : a ∉ periodicConvectionDifferencePairs (periodicDyadicBandModes k₁)
      (periodicDyadicBandModes k₂) (periodicDyadicBandModes k₃) d N) :
    ((fwdDiff d)^[N] (fun nm => periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ nm.1 nm.2)) a = 0 := by
  apply iterate_fwdDiff_eq_zero_of_window
  intro j hj
  have hpair : a + j • d ∉ periodicConvectionPairs (periodicDyadicBandModes k₁)
      (periodicDyadicBandModes k₂) (periodicDyadicBandModes k₃) := by
    intro h
    apply ha
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
    refine Finset.mem_map.mpr ⟨a + j • d, h, ?_⟩
    change (a + j • d) + -(j • d) = a
    abel
  let nm := a + j • d
  change periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ nm.1 nm.2 = 0
  by_cases hn : nm.1 ∈ periodicDyadicBandModes k₃
  · apply periodicDyadicConvectionAmplitude_zero_off_input
    intro hm
    obtain ⟨hm₁, hm₂⟩ := Finset.mem_filter.mp hm
    exact hpair (mem_periodicConvectionPairs.mpr ⟨hn, hm₁, hm₂⟩)
  · simp [periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, hn]

private theorem fwdDiff_iter_comp_sub_from (d b : WaveVector) (f : WaveVector → ℂ)
    (N : ℕ) (m : WaveVector) :
    ((fwdDiff d)^[N] (fun a => f (b - a))) m =
      (-1 : ℂ) ^ N * ((fwdDiff d)^[N] f) (b - m - N • d) := by
  induction N generalizing m with
  | zero => simp
  | succ N ih =>
    rw [Function.iterate_succ_apply']
    change ((fwdDiff d)^[N] (fun a => f (b - a))) (m + d) -
      ((fwdDiff d)^[N] (fun a => f (b - a))) m = _
    rw [ih, ih, show b - (m + d) - N • d = b - m - (N + 1) • d by rw [succ_nsmul]; abel,
      show b - m - N • d = (b - m - (N + 1) • d) + d by rw [succ_nsmul]; abel,
      pow_succ, Function.iterate_succ_apply']
    change _ = (-1 : ℂ) ^ N * (-1) * (((fwdDiff d)^[N] f) ((b - m - (N + 1) • d) + d) -
      ((fwdDiff d)^[N] f) (b - m - (N + 1) • d))
    ring

/-- Pointwise bound for differences along the first input. Both input
    windows are differentiated at their own scales. -/
theorem norm_periodicDyadicConvectionAmplitude_iterate_input_fwdDiff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (l : Fin 3)
        (n : WaveVector) (_ : n ∈ periodicDyadicBandModes k₃) (m : WaveVector),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[N]
        (periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n)) m‖ ≤
        (C * R₃ * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₁ R₂ ^ N) := by
  choose B hB hpacket using norm_periodicDyadicSolenoidalPacketModes_origin_iterate_axis_fwdDiff_le
  let D := ∑ r ∈ Finset.range (N + 1), B r
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => hB r
  have hBD {r : ℕ} (hr : r ≤ N) : B r ≤ D :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨36 * (2 : ℝ) ^ N * D ^ 3, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l n hn m R₁ R₂ R₃
  let d : WaveVector := Pi.single l 1
  let δ := min R₁ R₂
  let s := 1 / δ
  have hδ : 0 < δ := lt_min (periodicDyadicScale_pos k₁) (periodicDyadicScale_pos k₂)
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  let A (k : ℤ) (q : WaveVector) (e : ComplexVelocity) := periodicSolenoidalPacketModes
    (periodicGaussianWindow (periodicDyadicScale k)) (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q) e
  let M (k : ℤ) (e : ComplexVelocity) :=
    D * ‖e‖ / (periodicDyadicScale k * Real.sqrt (periodicDyadicScale k))
  have hM (k : ℤ) (e : ComplexVelocity) : 0 ≤ M k e := by
    have hR := periodicDyadicScale_pos k
    dsimp only [M]
    positivity
  have hdiff (k : ℤ) (hk : 0 ≤ k) (hkδ : δ ≤ periodicDyadicScale k) (q : WaveVector) (e : ComplexVelocity)
      (i : Fin 3) (r : ℕ) (hr : r ≤ N) (a : WaveVector) :
      ‖((fwdDiff d)^[r] (fun a => A k q e a i)) a‖ ≤ M k e * s ^ r := by
    let R := periodicDyadicScale k
    have hR : 0 < R := periodicDyadicScale_pos k
    calc
      _ ≤ B r * ‖e‖ / ((R * Real.sqrt R) * R ^ r) := hpacket r hk q e i l a
      _ ≤ D * ‖e‖ / ((R * Real.sqrt R) * R ^ r) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hBD hr) (norm_nonneg _)) (by positivity)
      _ = M k e * (1 / R) ^ r := by rw [div_pow, one_pow, div_mul_div_comm, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left zero_le_one hδ hkδ) _) (hM k e)
  have hc (i : Fin 3) : ‖A k₃ q₃ e₃ n i‖ ≤ M k₃ e₃ := by
    have h := hpacket 0 hk₃ q₃ e₃ i l n
    simp only [Function.iterate_zero_apply, pow_zero, mul_one] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hBD (Nat.zero_le _))
      (norm_nonneg _)) (mul_nonneg (periodicDyadicScale_pos k₃).le (Real.sqrt_nonneg _)))
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hncoord (j : Fin 3) : ‖frequencyUnit * (n j : ℂ)‖ ≤ 4 * R₃ := by
    rw [norm_mul, norm_frequencyUnit, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (wave_coordinate_le n j) (by positivity)).trans ?_
    exact (mem_periodicDyadicBandModes.mp hn).2.le
  let c (ij : Fin 3 × Fin 3) := (frequencyUnit * (n ij.2 : ℂ)) *
    (starRingEnd ℂ) (A k₃ q₃ e₃ n ij.1)
  let a (j : Fin 3) (m : WaveVector) := A k₁ q₁ e₁ m j
  let b (i : Fin 3) (m : WaveVector) := A k₂ q₂ e₂ (n - m) i
  have hdA (j : Fin 3) := hdiff k₁ hk₁ (min_le_left _ _) q₁ e₁ j
  have hdB (i : Fin 3) (r : ℕ) (hr : r ≤ N) (a' : WaveVector) :
      ‖((fwdDiff d)^[r] (b i)) a'‖ ≤ M k₂ e₂ * s ^ r := by
    rw [show ((fwdDiff d)^[r] (b i)) a' = (-1 : ℂ) ^ r *
      ((fwdDiff d)^[r] (fun a' => A k₂ q₂ e₂ a' i)) (n - a' - r • d) from
      fwdDiff_iter_comp_sub_from d n (fun a' => A k₂ q₂ e₂ a' i) r a',
      norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact hdiff k₂ hk₂ (min_le_right _ _) q₂ e₂ i r hr _
  have hA : periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n =
      fun m => ∑ ij : Fin 3 × Fin 3, c ij * (a ij.2 * b ij.1) m := by
    funext m
    dsimp only [periodicDyadicConvectionAmplitude, waveDot]
    rw [Fintype.sum_prod_type, mul_comm ((frequencyUnit : ℂ) * _), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [c, a, b, A, Pi.mul_apply]
    ring
  rw [hA, fwdDiff_iter_sum_mul Finset.univ (fun m ij => (a ij.2 * b ij.1) m) c d N m]
  calc
    _ ≤ ∑ ij : Fin 3 × Fin 3, ‖c ij * ((fwdDiff d)^[N] (a ij.2 * b ij.1)) m‖ := norm_sum_le _ _
    _ ≤ ∑ _ij : Fin 3 × Fin 3, (4 * R₃ * M k₃ e₃) * ((2 : ℝ) ^ N * M k₁ e₁ * M k₂ e₂ * s ^ N) := by
      apply Finset.sum_le_sum
      intro ij _
      have hcoef : ‖c ij‖ ≤ 4 * R₃ * M k₃ e₃ := by
        dsimp only [c]
        rw [norm_mul, Complex.norm_conj]
        exact mul_le_mul (hncoord ij.2) (hc ij.1) (norm_nonneg _) (by positivity)
      rw [norm_mul]
      exact mul_le_mul hcoef (norm_iterate_fwdDiff_mul_le d hs (hM k₁ e₁) (hM k₂ e₂) (hdA ij.2) (hdB ij.1) m)
        (norm_nonneg _) (mul_nonneg (by positivity) (hM k₃ e₃))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        M, s, div_pow, one_pow, R₁, R₂, R₃, δ]
      ring

private theorem fwdDiff_iter_pair_input (A : WaveVector → WaveVector → ℂ) (d : WaveVector)
    (N : ℕ) (n m : WaveVector) :
    ((fwdDiff ((0, d) : WaveVector × WaveVector))^[N] (fun nm => A nm.1 nm.2)) (n, m) =
      ((fwdDiff d)^[N] (A n)) m := by
  induction N generalizing m with
  | zero => rfl
  | succ N ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Prod.mk_add_mk, add_zero, ih]

private theorem periodicDyadicConvectionAmplitude_input_abs_sum_eq (k₁ k₂ k₃ : ℤ)
    (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (d : WaveVector) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃
    let T := periodicConvectionDifferencePairs (periodicDyadicBandModes k₁)
      (periodicDyadicBandModes k₂) (periodicDyadicBandModes k₃) (0, d) N
    (∑ n ∈ periodicDyadicBandModes k₃, ∑' m, ‖((fwdDiff d)^[N] (A n)) m‖) =
      ∑ nm ∈ T, ‖((fwdDiff d)^[N] (A nm.1)) nm.2‖ := by
  intro A T
  let f (nm : WaveVector × WaveVector) := ‖((fwdDiff d)^[N] (A nm.1)) nm.2‖
  have hzero (nm : WaveVector × WaveVector) (hnm : nm ∉ T) : f nm = 0 := by
    rw [show f nm = ‖((fwdDiff d)^[N] (A nm.1)) nm.2‖ from rfl,
      ← fwdDiff_iter_pair_input A d N nm.1 nm.2]
    exact (congrArg norm (periodicDyadicConvectionAmplitude_iterate_fwdDiff_eq_zero_off_pairs
      k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ (0, d) N hnm)).trans norm_zero
  have hs : Summable f := summable_of_hasFiniteSupport (T.finite_toSet.subset fun nm hnm => by
    by_contra hn
    exact hnm (hzero nm hn))
  have hrow (n : WaveVector) (hn : n ∉ periodicDyadicBandModes k₃) : (∑' m, f (n, m)) = 0 := by
    have hA (m : WaveVector) : A n m = 0 := by
      simp [A, periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, hn]
    have hF (m : WaveVector) : f (n, m) = 0 := by
      change ‖((fwdDiff d)^[N] (A n)) m‖ = 0
      rw [iterate_fwdDiff_eq_zero_of_window (A n) d N m (fun j _ => hA (m + j • d)), norm_zero]
    simp [hF]
  calc
    _ = ∑' n, ∑' m, f (n, m) := (tsum_eq_sum (s := periodicDyadicBandModes k₃) hrow).symm
    _ = ∑' nm, f nm := hs.tsum_prod.symm
    _ = _ := tsum_eq_sum (s := T) hzero

/-- Absolute summation of the input differences retains the count of the
    two smaller bands. The stencil increases the count by at most N + 1. -/
theorem periodicDyadicConvectionAmplitude_input_abs_sum_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (l : Fin 3),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let S₁ := periodicDyadicBandModes k₁
      let S₂ := periodicDyadicBandModes k₂
      let S₃ := periodicDyadicBandModes k₃
      let V := min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card))
      let d : WaveVector := Pi.single l 1
      let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃
      (∑ n ∈ S₃, ∑' m, ‖((fwdDiff d)^[N] (A n)) m‖) ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₁ R₂ ^ N) := by
  obtain ⟨C, hC, hdiff⟩ := norm_periodicDyadicConvectionAmplitude_iterate_input_fwdDiff_le N
  refine ⟨(N + 1 : ℝ) * C, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l R₁ R₂ R₃ S₁ S₂ S₃ V d A
  let T := periodicConvectionDifferencePairs S₁ S₂ S₃ (0, d) N
  let B := (C * R₃ * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
    (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₁ R₂ ^ N)
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcard : (T.card : ℝ) ≤ (N + 1 : ℝ) * V := by
    dsimp only [T, V]
    exact_mod_cast card_periodicConvectionDifferencePairs_le S₁ S₂ S₃ (0, d) N
  calc
    _ = ∑ nm ∈ T, ‖((fwdDiff d)^[N] (A nm.1)) nm.2‖ :=
      periodicDyadicConvectionAmplitude_input_abs_sum_eq k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ d N
    _ ≤ ∑ _nm ∈ T, B := by
      apply Finset.sum_le_sum
      intro nm hnm
      by_cases hn : nm.1 ∈ S₃
      · exact hdiff hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l nm.1 hn nm.2
      · have hA (m : WaveVector) : A nm.1 m = 0 := by
          change nm.1 ∉ periodicDyadicBandModes k₃ at hn
          simp [A, periodicDyadicConvectionAmplitude, periodicSolenoidalPacketModes_eq, hn]
        rw [iterate_fwdDiff_eq_zero_of_window (A nm.1) d N nm.2 (fun j _ => hA (nm.2 + j • d)),
          norm_zero]
        exact hB
    _ = (T.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℝ) * V) * B := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by dsimp only [B]; ring

private theorem le_of_convection_coordinate_bounds (N : ℕ) {K r δ M C₀ Cₙ : ℝ}
    (hK : 0 ≤ K) (hr : 0 ≤ r) (hδ : 0 < δ) (hM : 0 ≤ M) (hC₀ : 0 ≤ C₀) (hCₙ : 0 ≤ Cₙ)
    (hbase : K ≤ C₀ * M) (hpow : (4 * r) ^ N * K ≤ (Cₙ * M) / δ ^ N) :
    K ≤ (2 : ℝ) ^ N * (C₀ + Cₙ) * M / (1 + δ * r) ^ N := by
  have hdiff : r ^ N * K ≤ (Cₙ * M) / δ ^ N :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr (by linarith only [hr]) _) hK).trans hpow
  have hscaled : (δ * r) ^ N * K ≤ Cₙ * M := by
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using (le_div_iff₀ (pow_pos hδ N)).mp hdiff
  rw [mul_assoc]
  exact le_two_pow_mul_div_one_add_pow_of_le N hK (mul_nonneg hδ.le hr)
    (hbase.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCₙ) hM))
    (hscaled.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hM))

/-- Polynomial spatial decay in the separation of the two inputs, at the
    scale of the smaller input band. -/
theorem norm_periodicDyadicConvectionKernel_le_input_spatial (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (i : Fin 3),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let S₁ := periodicDyadicBandModes k₁
      let S₂ := periodicDyadicBandModes k₂
      let S₃ := periodicDyadicBandModes k₃
      let V := min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card))
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) *
            (1 + min R₁ R₂ * ‖(z₂.1 - z₁.1) i‖) ^ N) := by
  obtain ⟨C₀, hC₀, h₀⟩ := periodicDyadicConvectionAmplitude_input_abs_sum_le 0
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := periodicDyadicConvectionAmplitude_input_abs_sum_le N
  refine ⟨(2 : ℝ) ^ N * (C₀ + Cₙ), by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ i R₁ R₂ R₃ S₁ S₂ S₃ V
  let δ := min R₁ R₂
  let r := ‖(z₂.1 - z₁.1) i‖
  let K := ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖
  let M := (R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
    ((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃))
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hδ : 0 < δ := lt_min hR₁ hR₂
  have hK : 0 ≤ K := norm_nonneg _
  have hr : 0 ≤ r := norm_nonneg _
  have hV : 0 ≤ V := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbase : K ≤ C₀ * M := by
    have hh := (norm_periodicDyadicConvectionKernel_mul_input_coordinate_pow_le k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ i 0).trans
      (h₀ hk₁ hk₂ hk₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ i)
    simp only [pow_zero, one_mul, mul_one] at hh
    refine hh.trans_eq ?_
    change C₀ * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖) /
      ((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) = C₀ * M
    dsimp only [M]
    ring
  have hpow : (4 * r) ^ N * K ≤ (Cₙ * M) / δ ^ N :=
    ((norm_periodicDyadicConvectionKernel_mul_input_coordinate_pow_le
      k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ i N).trans (hₙ hk₁ hk₂ hk₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ i)).trans_eq (by
        change Cₙ * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * δ ^ N) = _
        dsimp only [M]
        ring)
  refine (le_of_convection_coordinate_bounds N hK hr hδ hM hC₀ hCₙ hbase hpow).trans_eq ?_
  dsimp only [M, r, δ]
  ring

/-- The output difference differentiates the second input and the symbol
    of the differentiated output atom. Its gain is at the smaller scale
    of those two atoms. -/
theorem norm_periodicDyadicConvectionAmplitude_iterate_output_fwdDiff_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (l : Fin 3) (n m : WaveVector),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      ‖((fwdDiff (Pi.single l (1 : ℤ)))^[N]
        (fun n => periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m)) n‖ ≤
        (C * R₃ * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₂ R₃ ^ N) := by
  choose B hB hpacket using norm_periodicDyadicSolenoidalPacketModes_origin_weighted_iterate_axis_fwdDiff_le
  let D := ∑ r ∈ Finset.range (N + 1), B r
  have hD : 0 ≤ D := Finset.sum_nonneg fun r _ => hB r
  have hBD {r : ℕ} (hr : r ≤ N) : B r ≤ D :=
    Finset.single_le_sum (fun j _ => hB j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  refine ⟨18 * Real.pi * (2 : ℝ) ^ N * D ^ 3, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l n m R₁ R₂ R₃
  let d : WaveVector := Pi.single l 1
  let δ := min R₂ R₃
  let s := 1 / δ
  have hδ : 0 < δ := lt_min (periodicDyadicScale_pos k₂) (periodicDyadicScale_pos k₃)
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  let A (k : ℤ) (q : WaveVector) (e : ComplexVelocity) := periodicSolenoidalPacketModes
    (periodicGaussianWindow (periodicDyadicScale k)) (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q) e
  let M (k : ℤ) (e : ComplexVelocity) :=
    D * ‖e‖ / (periodicDyadicScale k * Real.sqrt (periodicDyadicScale k))
  have hM (k : ℤ) (e : ComplexVelocity) : 0 ≤ M k e := by
    have hR := periodicDyadicScale_pos k
    dsimp only [M]
    positivity
  let V (p : Option (Fin 3)) (k : ℤ) (q : WaveVector) (e : ComplexVelocity) (i : Fin 3) (n : WaveVector) :=
    ((p.elim 1 (fun j => (n j : ℝ) / periodicDyadicScale k) : ℝ) : ℂ) * A k q e n i
  have hdiff (k : ℤ) (hk : 0 ≤ k) (hkδ : δ ≤ periodicDyadicScale k) (q : WaveVector) (e : ComplexVelocity)
      (p : Option (Fin 3)) (i : Fin 3) (r : ℕ) (hr : r ≤ N) (a : WaveVector) :
      ‖((fwdDiff d)^[r] (V p k q e i)) a‖ ≤ M k e * s ^ r := by
    let R := periodicDyadicScale k
    have hR : 0 < R := periodicDyadicScale_pos k
    calc
      _ ≤ B r * ‖e‖ / ((R * Real.sqrt R) * R ^ r) := hpacket r hk q e p i l a
      _ ≤ D * ‖e‖ / ((R * Real.sqrt R) * R ^ r) := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hBD hr) (norm_nonneg _)) (by positivity)
      _ = M k e * (1 / R) ^ r := by rw [div_pow, one_pow, div_mul_div_comm, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left zero_le_one hδ hkδ) _) (hM k e)
  have ha (j : Fin 3) : ‖A k₁ q₁ e₁ m j‖ ≤ M k₁ e₁ := by
    have h := hpacket 0 hk₁ q₁ e₁ none j l m
    simp only [Function.iterate_zero_apply, Option.elim, Complex.ofReal_one, one_mul, pow_zero, mul_one] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hBD (Nat.zero_le _))
      (norm_nonneg _)) (mul_nonneg (periodicDyadicScale_pos k₁).le (Real.sqrt_nonneg _)))
  let a (ij : Fin 3 × Fin 3) := (frequencyUnit * (R₃ : ℂ)) * A k₁ q₁ e₁ m ij.2
  let b (i : Fin 3) (n : WaveVector) := A k₂ q₂ e₂ (n - m) i
  let c (ij : Fin 3 × Fin 3) (n : WaveVector) := (starRingEnd ℂ) (V (some ij.2) k₃ q₃ e₃ ij.1 n)
  have hdB (i : Fin 3) (r : ℕ) (hr : r ≤ N) (n : WaveVector) :
      ‖((fwdDiff d)^[r] (b i)) n‖ ≤ M k₂ e₂ * s ^ r := by
    have hshift : ((fwdDiff d)^[r] (b i)) n =
        ((fwdDiff d)^[r] (fun n => A k₂ q₂ e₂ n i)) (n - m) := by
      simpa only [b, sub_eq_add_neg] using fwdDiff_iter_comp_add d (fun n => A k₂ q₂ e₂ n i) (-m) r n
    rw [hshift]
    simpa only [V, Option.elim, Complex.ofReal_one, one_mul] using
      hdiff k₂ hk₂ (min_le_left _ _) q₂ e₂ none i r hr (n - m)
  have hdC (ij : Fin 3 × Fin 3) (r : ℕ) (hr : r ≤ N) (n : WaveVector) :
      ‖((fwdDiff d)^[r] (c ij)) n‖ ≤ M k₃ e₃ * s ^ r := by
    rw [show ((fwdDiff d)^[r] (c ij)) n =
      (starRingEnd ℂ) (((fwdDiff d)^[r] (V (some ij.2) k₃ q₃ e₃ ij.1)) n) from
        map_iterate_fwdDiff (starRingEnd ℂ).toAddMonoidHom d (V (some ij.2) k₃ q₃ e₃ ij.1) r n,
      Complex.norm_conj]
    exact hdiff k₃ hk₃ (min_le_right _ _) q₃ e₃ (some ij.2) ij.1 r hr n
  have hA : (fun n => periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m) =
      fun n => ∑ ij : Fin 3 × Fin 3, a ij * (b ij.1 * c ij) n := by
    funext n
    dsimp only [periodicDyadicConvectionAmplitude, waveDot]
    rw [Fintype.sum_prod_type, mul_comm ((frequencyUnit : ℂ) * _), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    dsimp only [a, b, c, V, A, Pi.mul_apply, Option.elim]
    rw [map_mul, Complex.conj_ofReal]
    have hrescale : (R₃ : ℂ) * (↑((n j : ℝ) / R₃) : ℂ) = (n j : ℂ) := by
      push_cast
      field_simp [hR₃.ne']
    rw [← hrescale]
    ring
  rw [hA, fwdDiff_iter_sum_mul Finset.univ (fun n ij => (b ij.1 * c ij) n) a d N n]
  calc
    _ ≤ ∑ ij : Fin 3 × Fin 3, ‖a ij * ((fwdDiff d)^[N] (b ij.1 * c ij)) n‖ := norm_sum_le _ _
    _ ≤ ∑ _ij : Fin 3 × Fin 3, ((2 * Real.pi) * R₃ * M k₁ e₁) *
        ((2 : ℝ) ^ N * M k₂ e₂ * M k₃ e₃ * s ^ N) := by
      apply Finset.sum_le_sum
      intro ij _
      have hcoef : ‖a ij‖ ≤ (2 * Real.pi) * R₃ * M k₁ e₁ := by
        dsimp only [a]
        rw [norm_mul, norm_mul, norm_frequencyUnit, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR₃]
        exact mul_le_mul_of_nonneg_left (ha ij.2) (by positivity)
      rw [norm_mul]
      exact mul_le_mul hcoef (norm_iterate_fwdDiff_mul_le d hs (hM k₂ e₂) (hM k₃ e₃) (hdB ij.1) (hdC ij) n)
        (norm_nonneg _) (mul_nonneg (by positivity) (hM k₁ e₁))
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
        M, s, div_pow, one_pow, R₁, R₂, R₃, δ]
      ring

private theorem fwdDiff_iter_pair_output (A : WaveVector → WaveVector → ℂ) (d : WaveVector)
    (N : ℕ) (n m : WaveVector) :
    ((fwdDiff ((d, 0) : WaveVector × WaveVector))^[N] (fun nm => A nm.1 nm.2)) (n, m) =
      ((fwdDiff d)^[N] (fun n => A n m)) n := by
  induction N generalizing n with
  | zero => rfl
  | succ N ih =>
    simp only [Function.iterate_succ_apply', fwdDiff, Prod.mk_add_mk, add_zero, ih]

private theorem periodicDyadicConvectionAmplitude_output_abs_sum_eq (k₁ k₂ k₃ : ℤ)
    (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (d : WaveVector) (N : ℕ) :
    let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃
    let T := periodicConvectionDifferencePairs (periodicDyadicBandModes k₁)
      (periodicDyadicBandModes k₂) (periodicDyadicBandModes k₃) (d, 0) N
    (∑ m ∈ periodicDyadicBandModes k₁, ∑' n, ‖((fwdDiff d)^[N] (fun n => A n m)) n‖) =
      ∑ nm ∈ T, ‖((fwdDiff d)^[N] (fun n => A n nm.2)) nm.1‖ := by
  intro A T
  let swap := Equiv.prodComm WaveVector WaveVector
  let f (nm : WaveVector × WaveVector) := ‖((fwdDiff d)^[N] (fun n => A n nm.2)) nm.1‖
  have hzero (nm : WaveVector × WaveVector) (hnm : nm ∉ T) : f nm = 0 := by
    rw [show f nm = ‖((fwdDiff d)^[N] (fun n => A n nm.2)) nm.1‖ from rfl,
      ← fwdDiff_iter_pair_output A d N nm.1 nm.2]
    exact (congrArg norm (periodicDyadicConvectionAmplitude_iterate_fwdDiff_eq_zero_off_pairs
      k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ (d, 0) N hnm)).trans norm_zero
  have hs : Summable (f ∘ swap) := summable_of_hasFiniteSupport ((T.map swap.toEmbedding).finite_toSet.subset
    fun mn hmn => Finset.mem_map.mpr ⟨swap mn, by by_contra h; exact hmn (hzero _ h), by cases mn; rfl⟩)
  have hrow (m : WaveVector) (hm : m ∉ periodicDyadicBandModes k₁) : (∑' n, f (n, m)) = 0 := by
    have hA (n : WaveVector) : A n m = 0 :=
      periodicDyadicConvectionAmplitude_zero_off_input k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ n m
        (fun h => hm (Finset.mem_filter.mp h).1)
    have hF (n : WaveVector) : f (n, m) = 0 := by
      change ‖((fwdDiff d)^[N] (fun n => A n m)) n‖ = 0
      rw [iterate_fwdDiff_eq_zero_of_window (fun n => A n m) d N n (fun j _ => hA (n + j • d)), norm_zero]
    simp [hF]
  calc
    _ = ∑' m, ∑' n, f (n, m) := (tsum_eq_sum (s := periodicDyadicBandModes k₁) hrow).symm
    _ = ∑' mn, f (swap mn) := hs.tsum_prod.symm
    _ = ∑' nm, f nm := swap.tsum_eq f
    _ = _ := tsum_eq_sum (s := T) hzero

/-- Absolute summation of the output differences retains the two-band
    volume factor, with the gain determined by the second input and output. -/
theorem periodicDyadicConvectionAmplitude_output_abs_sum_le (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (q₁ q₂ q₃ : WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (l : Fin 3),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let S₁ := periodicDyadicBandModes k₁
      let S₂ := periodicDyadicBandModes k₂
      let S₃ := periodicDyadicBandModes k₃
      let V := min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card))
      let d : WaveVector := Pi.single l 1
      let A := periodicDyadicConvectionAmplitude k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃
      (∑ m ∈ S₁, ∑' n, ‖((fwdDiff d)^[N] (fun n => A n m)) n‖) ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₂ R₃ ^ N) := by
  obtain ⟨C, hC, hdiff⟩ := norm_periodicDyadicConvectionAmplitude_iterate_output_fwdDiff_le N
  refine ⟨(N + 1 : ℝ) * C, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l R₁ R₂ R₃ S₁ S₂ S₃ V d A
  let T := periodicConvectionDifferencePairs S₁ S₂ S₃ (d, 0) N
  let B := (C * R₃ * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
    (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * min R₂ R₃ ^ N)
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hcard : (T.card : ℝ) ≤ (N + 1 : ℝ) * V := by
    dsimp only [T, V]
    exact_mod_cast card_periodicConvectionDifferencePairs_le S₁ S₂ S₃ (d, 0) N
  calc
    _ = ∑ nm ∈ T, ‖((fwdDiff d)^[N] (fun n => A n nm.2)) nm.1‖ :=
      periodicDyadicConvectionAmplitude_output_abs_sum_eq k₁ k₂ k₃ q₁ q₂ q₃ e₁ e₂ e₃ d N
    _ ≤ ∑ _nm ∈ T, B := Finset.sum_le_sum fun nm _ => hdiff hk₁ hk₂ hk₃ q₁ q₂ q₃ e₁ e₂ e₃ l nm.1 nm.2
    _ = (T.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N + 1 : ℝ) * V) * B := mul_le_mul_of_nonneg_right hcard hB
    _ = _ := by dsimp only [B]; ring

/-- Polynomial spatial decay between the second input and the output, at
    the smaller of their two scales. -/
theorem norm_periodicDyadicConvectionKernel_le_output_spatial (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity) (i : Fin 3),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let S₁ := periodicDyadicBandModes k₁
      let S₂ := periodicDyadicBandModes k₂
      let S₃ := periodicDyadicBandModes k₃
      let V := min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card))
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) *
            (1 + min R₂ R₃ * ‖(z₃.1 - z₂.1) i‖) ^ N) := by
  obtain ⟨C₀, hC₀, h₀⟩ := periodicDyadicConvectionAmplitude_output_abs_sum_le 0
  obtain ⟨Cₙ, hCₙ, hₙ⟩ := periodicDyadicConvectionAmplitude_output_abs_sum_le N
  refine ⟨(2 : ℝ) ^ N * (C₀ + Cₙ), by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ i R₁ R₂ R₃ S₁ S₂ S₃ V
  let δ := min R₂ R₃
  let r := ‖(z₃.1 - z₂.1) i‖
  let K := ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖
  let M := (R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
    ((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃))
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hδ : 0 < δ := lt_min hR₂ hR₃
  have hV : 0 ≤ V := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hbase : K ≤ C₀ * M := by
    have hh := (norm_periodicDyadicConvectionKernel_mul_output_coordinate_pow_le
      k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ i 0).trans (h₀ hk₁ hk₂ hk₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ i)
    simp only [pow_zero, one_mul, mul_one] at hh
    refine hh.trans_eq ?_
    change C₀ * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖) /
      ((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) = C₀ * M
    dsimp only [M]
    ring
  have hpow : (4 * r) ^ N * K ≤ (Cₙ * M) / δ ^ N :=
    ((norm_periodicDyadicConvectionKernel_mul_output_coordinate_pow_le
      k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃ i N).trans (hₙ hk₁ hk₂ hk₃ z₁.2 z₂.2 z₃.2 e₁ e₂ e₃ i)).trans_eq (by
        change Cₙ * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * δ ^ N) = _
        dsimp only [M]
        ring)
  refine (le_of_convection_coordinate_bounds N (norm_nonneg _) (norm_nonneg _) hδ hM hC₀ hCₙ hbase hpow).trans_eq ?_
  dsimp only [M, r, δ]
  ring

private theorem le_inverse_three_add_pow_of_le_each (N : ℕ) {K x y z C : ℝ}
    (hK : 0 ≤ K) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hₓ : K ≤ C / (1 + x) ^ N) (hᵧ : K ≤ C / (1 + y) ^ N) (h_z : K ≤ C / (1 + z) ^ N) :
    K ≤ (3 : ℝ) ^ N * C / (1 + x + y + z) ^ N := by
  let D := max (1 + x) (max (1 + y) (1 + z))
  have hDx : 1 + x ≤ D := le_max_left _ _
  have hDy : 1 + y ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  have hDz : 1 + z ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  have hKD : K * D ^ N ≤ C := by
    have h₁ := (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + x) N)).mp hₓ
    have h₂ := (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + y) N)).mp hᵧ
    have h₃ := (le_div_iff₀ (pow_pos (by positivity : 0 < 1 + z) N)).mp h_z
    change K * (max (1 + x) (max (1 + y) (1 + z))) ^ N ≤ C
    rcases max_cases (1 + x) (max (1 + y) (1 + z)) with ⟨he, _⟩ | ⟨he, _⟩
    · rwa [he]
    · rw [he]
      rcases max_cases (1 + y) (1 + z) with ⟨he', _⟩ | ⟨he', _⟩
      · rwa [he']
      · rwa [he']
  rw [le_div_iff₀ (pow_pos (by positivity : 0 < 1 + x + y + z) N)]
  calc
    _ ≤ K * (3 * D) ^ N := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith only [hDx, hDy, hDz]) _) hK
    _ = (3 : ℝ) ^ N * (K * D ^ N) := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hKD (by positivity)

private theorem exists_periodicCoordinate_norm_eq (x : PacketTorus) : ∃ i : Fin 3, ‖x i‖ = ‖x‖ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin 3 => ‖x i‖) Finset.univ_nonempty
  exact ⟨i, le_antisymm (norm_le_pi_norm _ _) ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    (fun j => hi j (Finset.mem_univ _)))⟩

/-- Joint decay in the spatial separations, frequency defect, and the
    frequency centers. The volume uses the two smaller bands. -/
theorem norm_periodicDyadicConvectionKernel_le_phase (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let D := min R₁ R₂ * ‖z₂.1 - z₁.1‖ + min R₂ R₃ * ‖z₃.1 - z₂.1‖ +
        (frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / max R₁ (max R₂ R₃) +
          frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂ + frequencyMagnitude z₃.2 / R₃)
      let V := min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3))
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) * (1 + D) ^ N) := by
  obtain ⟨Ci, hCi, hi⟩ := norm_periodicDyadicConvectionKernel_le_input_spatial N
  obtain ⟨Co, hCo, ho⟩ := norm_periodicDyadicConvectionKernel_le_output_spatial N
  obtain ⟨Cf, hCf, hf⟩ := norm_periodicDyadicConvectionKernel_le_frequency_centers N
  let B := (8 / (2 * Real.pi) + 3) ^ 3
  let C := Ci * B ^ 2 + Co * B ^ 2 + Cf
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨(3 : ℝ) ^ N * C, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ R₁ R₂ R₃ D V
  let S₁ := periodicDyadicBandModes k₁
  let S₂ := periodicDyadicBandModes k₂
  let S₃ := periodicDyadicBandModes k₃
  let U := min ((S₁.card : ℝ) * S₂.card) (min ((S₁.card : ℝ) * S₃.card) ((S₂.card : ℝ) * S₃.card))
  let x := min R₁ R₂ * ‖z₂.1 - z₁.1‖
  let y := min R₂ R₃ * ‖z₃.1 - z₂.1‖
  let z := frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / max R₁ (max R₂ R₃) +
    frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂ + frequencyMagnitude z₃.2 / R₃
  let H := (R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)
  let P := ‖e₁‖ * ‖e₂‖ * ‖e₃‖
  let M := R₃ * V * P / H
  let K := ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hx : 0 ≤ x := mul_nonneg (le_min hR₁.le hR₂.le) (norm_nonneg _)
  have hy : 0 ≤ y := mul_nonneg (le_min hR₂.le hR₃.le) (norm_nonneg _)
  have hz : 0 ≤ z := add_nonneg (add_nonneg (add_nonneg
    (div_nonneg (frequencyMagnitude_nonneg _) (hR₁.le.trans (le_max_left _ _)))
    (div_nonneg (frequencyMagnitude_nonneg _) hR₁.le)) (div_nonneg (frequencyMagnitude_nonneg _) hR₂.le))
    (div_nonneg (frequencyMagnitude_nonneg _) hR₃.le)
  have hH : 0 < H := by dsimp only [H]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hV : 0 ≤ V := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have hU : U ≤ B ^ 2 * V := min_periodicDyadicBandCard_mul_le hk₁ hk₂ hk₃
  obtain ⟨i, hxi⟩ := exists_periodicCoordinate_norm_eq (z₂.1 - z₁.1)
  obtain ⟨j, hyj⟩ := exists_periodicCoordinate_norm_eq (z₃.1 - z₂.1)
  have hspatial {Cv t : ℝ} (hCv : 0 ≤ Cv) (ht : 0 ≤ t) (hCmax : Cv * B ^ 2 ≤ C)
      (h : K ≤ (Cv * R₃ * U * P) / (H * (1 + t) ^ N)) : K ≤ C * M / (1 + t) ^ N := by
    calc
      _ ≤ (Cv * R₃ * (B ^ 2 * V) * P) / (H * (1 + t) ^ N) := h.trans
        (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hU (mul_nonneg hCv hR₃.le)) hP) (by positivity))
      _ = (Cv * B ^ 2) * M / (1 + t) ^ N := by dsimp only [M]; ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hCmax hM) (by positivity)
  have hKi : K ≤ C * M / (1 + x) ^ N := by
    apply hspatial hCi hx (by dsimp only [C]; linarith only [mul_nonneg hCo (sq_nonneg B), hCf])
    have hh := hi hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ i
    dsimp only at hh
    rw [hxi] at hh
    exact hh
  have hKo : K ≤ C * M / (1 + y) ^ N := by
    apply hspatial hCo hy (by dsimp only [C]; linarith only [mul_nonneg hCi (sq_nonneg B), hCf])
    have hh := ho hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ j
    dsimp only at hh
    rw [hyj] at hh
    exact hh
  have hKf : K ≤ C * M / (1 + z) ^ N := calc
    _ ≤ (Cf * R₃ * V * P) / (H * (1 + z) ^ N) := hf hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃
    _ = Cf * M / (1 + z) ^ N := by dsimp only [M]; ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (add_nonneg (mul_nonneg hCi (sq_nonneg B)) (mul_nonneg hCo (sq_nonneg B)))) hM)
      (by positivity)
  refine (le_inverse_three_add_pow_of_le_each N (norm_nonneg _) hx hy hz hKi hKo hKf).trans_eq ?_
  have hD : 1 + x + y + z = 1 + D := by dsimp only [x, y, z, D]; ring
  rw [hD]
  dsimp only [M, H, P]
  ring

/-- The phase distance includes all three pairwise spatial separations,
    each at the scale of its smaller band. -/
noncomputable def periodicDyadicConvectionPhaseDistance (k₁ k₂ k₃ : ℤ)
    (z₁ z₂ z₃ : PacketTorus × WaveVector) : ℝ :=
  let R₁ := periodicDyadicScale k₁
  let R₂ := periodicDyadicScale k₂
  let R₃ := periodicDyadicScale k₃
  min R₁ R₂ * ‖z₂.1 - z₁.1‖ + min R₂ R₃ * ‖z₃.1 - z₂.1‖ + min R₁ R₃ * ‖z₃.1 - z₁.1‖ +
    (frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / max R₁ (max R₂ R₃) +
      frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂ + frequencyMagnitude z₃.2 / R₃)

private theorem norm_convection_conjugateVelocity (a : ComplexVelocity) : ‖conjugateVelocity a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [conjugateVelocity, Complex.norm_conj] using norm_le_pi_norm a i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
    intro i
    simpa only [conjugateVelocity, Complex.norm_conj] using norm_le_pi_norm (conjugateVelocity a) i

/-- Joint decay for all spatial pairs with the original output derivative
    weight. The exchanged pairing supplies the first-to-output estimate
    when the second input has the smaller scale. -/
theorem norm_periodicDyadicConvectionKernel_le_full_phase (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k₁ k₂ k₃ : ℤ}, 0 ≤ k₁ → 0 ≤ k₂ → 0 ≤ k₃ →
      ∀ (z₁ z₂ z₃ : PacketTorus × WaveVector) (e₁ e₂ e₃ : ComplexVelocity),
      let R₁ := periodicDyadicScale k₁
      let R₂ := periodicDyadicScale k₂
      let R₃ := periodicDyadicScale k₃
      let V := min (R₁ ^ 3 * R₂ ^ 3) (min (R₁ ^ 3 * R₃ ^ 3) (R₂ ^ 3 * R₃ ^ 3))
      ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖ ≤
        (C * R₃ * V * (‖e₁‖ * ‖e₂‖ * ‖e₃‖)) /
          (((R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)) *
            (1 + periodicDyadicConvectionPhaseDistance k₁ k₂ k₃ z₁ z₂ z₃) ^ N) := by
  obtain ⟨C, hC, h⟩ := norm_periodicDyadicConvectionKernel_le_phase N
  refine ⟨(2 : ℝ) ^ N * C, by positivity, ?_⟩
  intro k₁ k₂ k₃ hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃ R₁ R₂ R₃ V
  let x := min R₁ R₂ * ‖z₂.1 - z₁.1‖
  let y := min R₂ R₃ * ‖z₃.1 - z₂.1‖
  let w := min R₁ R₃ * ‖z₃.1 - z₁.1‖
  let f := frequencyMagnitude (z₃.2 - z₁.2 - z₂.2) / max R₁ (max R₂ R₃) +
    frequencyMagnitude z₁.2 / R₁ + frequencyMagnitude z₂.2 / R₂ + frequencyMagnitude z₃.2 / R₃
  let D := x + y + w + f
  let H := (R₁ * Real.sqrt R₁) * (R₂ * Real.sqrt R₂) * (R₃ * Real.sqrt R₃)
  let P := ‖e₁‖ * ‖e₂‖ * ‖e₃‖
  let K := ‖periodicDyadicConvectionKernel k₁ k₂ k₃ z₁ z₂ z₃ e₁ e₂ e₃‖
  have hR₁ : 0 < R₁ := periodicDyadicScale_pos k₁
  have hR₂ : 0 < R₂ := periodicDyadicScale_pos k₂
  have hR₃ : 0 < R₃ := periodicDyadicScale_pos k₃
  have hx : 0 ≤ x := mul_nonneg (le_min hR₁.le hR₂.le) (norm_nonneg _)
  have hy : 0 ≤ y := mul_nonneg (le_min hR₂.le hR₃.le) (norm_nonneg _)
  have hw : 0 ≤ w := mul_nonneg (le_min hR₁.le hR₃.le) (norm_nonneg _)
  have hf : 0 ≤ f := add_nonneg (add_nonneg (add_nonneg
    (div_nonneg (frequencyMagnitude_nonneg _) (hR₁.le.trans (le_max_left _ _)))
      (div_nonneg (frequencyMagnitude_nonneg _) hR₁.le)) (div_nonneg (frequencyMagnitude_nonneg _) hR₂.le))
      (div_nonneg (frequencyMagnitude_nonneg _) hR₃.le)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  have hP : 0 ≤ P := by dsimp only [P]; positivity
  have hV : 0 ≤ V := le_min (by positivity) (le_min (by positivity) (by positivity))
  have hbase : K ≤ C * R₃ * V * P / (H * (1 + (x + y + f)) ^ N) :=
    h hk₁ hk₂ hk₃ z₁ z₂ z₃ e₁ e₂ e₃
  have htransfer {u : ℝ} (hu : 0 ≤ u) (hDu : 1 + D ≤ 2 * (1 + u))
      (huK : K ≤ C * R₃ * V * P / (H * (1 + u) ^ N)) :
      K ≤ ((2 : ℝ) ^ N * C) * R₃ * V * P / (H * (1 + D) ^ N) := by
    calc
      _ ≤ C * R₃ * V * P / (H * ((1 + D) / 2) ^ N) := huK.trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) (by linarith only [hDu]) _) hH.le))
      _ = _ := by rw [div_pow, ← mul_div_assoc H, div_div_eq_mul_div]; ring
  change K ≤ ((2 : ℝ) ^ N * C) * R₃ * V * P / (H * (1 + D) ^ N)
  by_cases hwx : w ≤ x
  · exact htransfer (by positivity) (by dsimp only [D]; linarith only [hwx, hy, hf]) hbase
  by_cases hR : R₂ ≤ R₃
  · have hs := h hk₁ hk₃ hk₂ (z₁.1, -z₁.2) z₃ z₂ (conjugateVelocity e₁) e₃ e₂
    have hswap : K = ‖periodicDyadicConvectionKernel k₁ k₃ k₂ (z₁.1, -z₁.2) z₃ z₂
        (conjugateVelocity e₁) e₃ e₂‖ := by
      dsimp only [K]
      rw [periodicDyadicConvectionKernel_swap_output, norm_neg, Complex.norm_conj]
    have hf' : frequencyMagnitude (z₂.2 - -z₁.2 - z₃.2) / max R₁ (max R₃ R₂) +
        frequencyMagnitude (-z₁.2) / R₁ + frequencyMagnitude z₃.2 / R₃ + frequencyMagnitude z₂.2 / R₂ = f := by
      rw [show z₂.2 - -z₁.2 - z₃.2 = -(z₃.2 - z₁.2 - z₂.2) by abel,
        frequencyMagnitude_neg, frequencyMagnitude_neg, max_comm R₃ R₂]
      dsimp only [f]
      ring
    have hy' : min R₃ R₂ * ‖z₂.1 - z₃.1‖ = y := by
      rw [min_comm R₃ R₂, norm_sub_rev]
    have hV' : min (R₁ ^ 3 * R₃ ^ 3) (min (R₁ ^ 3 * R₂ ^ 3) (R₃ ^ 3 * R₂ ^ 3)) = V := by
      dsimp only [V]
      rw [mul_comm (R₃ ^ 3) (R₂ ^ 3), min_left_comm]
    have hH' : (R₁ * Real.sqrt R₁) * (R₃ * Real.sqrt R₃) * (R₂ * Real.sqrt R₂) = H := by
      dsimp only [H]
      ring
    have hP' : ‖conjugateVelocity e₁‖ * ‖e₃‖ * ‖e₂‖ = P := by
      rw [norm_convection_conjugateVelocity]
      dsimp only [P]
      ring
    change _ ≤ C * R₂ * min (R₁ ^ 3 * R₃ ^ 3) (min (R₁ ^ 3 * R₂ ^ 3) (R₃ ^ 3 * R₂ ^ 3)) *
      (‖conjugateVelocity e₁‖ * ‖e₃‖ * ‖e₂‖) /
      (((R₁ * Real.sqrt R₁) * (R₃ * Real.sqrt R₃) * (R₂ * Real.sqrt R₂)) *
        (1 + (w + min R₃ R₂ * ‖z₂.1 - z₃.1‖ +
          (frequencyMagnitude (z₂.2 - -z₁.2 - z₃.2) / max R₁ (max R₃ R₂) +
            frequencyMagnitude (-z₁.2) / R₁ + frequencyMagnitude z₃.2 / R₃ + frequencyMagnitude z₂.2 / R₂))) ^ N) at hs
    rw [← hswap, hV', hP', hH', hy', hf'] at hs
    exact htransfer (by positivity) (by dsimp only [D]; linarith only [lt_of_not_ge hwx, hy, hf])
      (hs.trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR hC) hV) hP)
        (by positivity)))
  · have hR' : R₃ ≤ R₂ := (le_of_not_ge hR)
    have hmin₁ : min R₁ R₃ ≤ min R₁ R₂ := min_le_min le_rfl hR'
    have hmin₂ : min R₁ R₃ ≤ min R₂ R₃ := le_min ((min_le_right _ _).trans hR') (min_le_right _ _)
    have htri : ‖z₃.1 - z₁.1‖ ≤ ‖z₂.1 - z₁.1‖ + ‖z₃.1 - z₂.1‖ := by
      rw [show z₃.1 - z₁.1 = (z₂.1 - z₁.1) + (z₃.1 - z₂.1) by abel]
      exact norm_add_le _ _
    have hwxy : w ≤ x + y := calc
      _ ≤ min R₁ R₃ * (‖z₂.1 - z₁.1‖ + ‖z₃.1 - z₂.1‖) :=
        mul_le_mul_of_nonneg_left htri (le_min hR₁.le hR₃.le)
      _ ≤ _ := by
        rw [mul_add]
        exact add_le_add (mul_le_mul_of_nonneg_right hmin₁ (norm_nonneg _))
          (mul_le_mul_of_nonneg_right hmin₂ (norm_nonneg _))
    exact htransfer (by positivity) (by dsimp only [D]; linarith only [hwxy, hf]) hbase

end NavierStokes
