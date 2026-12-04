import PeriodicConvectionCollar
import PeriodicLerayRetention

/-!
# Regional estimates for the physical convection work

A common dyadic scale cover reanalyzes the three finite solenoidal inputs.
The resulting signed form uses the coefficients of those input signals in
the core, exterior, and transition regions.
-/

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "Phase" => PeriodicFramePhase

private def dyadicShellIndices (S : Finset ℕ) : Finset ℤ :=
  S.map (⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩ : ℕ ↪ ℤ)

private theorem mem_dyadicShellIndices {S : Finset ℕ} {k : ℕ} (hk : k ∈ S) : (k : ℤ) ∈ dyadicShellIndices S :=
  Finset.mem_map.mpr ⟨k, hk, rfl⟩

/-- A finite Fourier section has a finite nonnegative scale cover and can
    be padded to contain every band used by that cover. -/
private theorem exists_dyadicPaddedFourierSection (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) :
    ∃ (S : Finset ℕ) (E : Finset WaveVector), (0 : WaveVector) ∉ E ∧ D ⊆ E ∧
      (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ dyadicShellIndices S) ∧
      (∀ k ∈ dyadicShellIndices S, periodicDyadicBandModes k ⊆ E) := by
  classical
  obtain ⟨K, hK⟩ := exists_periodicDyadicScaleCover D
  let S := K.image Int.toNat
  let E := D ∪ (dyadicShellIndices S).biUnion periodicDyadicBandModes
  refine ⟨S, E, ?_, Finset.subset_union_left, ?_, ?_⟩
  · intro h
    rcases Finset.mem_union.mp h with hn | hn
    · exact hD₀ hn
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
      exact periodicDyadicBandModes_zero_notMem k hk
  · intro n hn k hk
    have hnonneg : 0 ≤ k := by
      by_contra! hd
      rw [periodicDyadicBandModes_eq_empty_of_nonpos hd.le] at hk
      exact Finset.notMem_empty _ hk
    have hkn : k.toNat ∈ S := Finset.mem_image.mpr ⟨k, hK n hn k hk, rfl⟩
    simpa only [Int.toNat_of_nonneg hnonneg] using mem_dyadicShellIndices hkn
  · intro k hk n hn
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hn⟩)

/-- The signed coefficient form on three finite shell lists, with a selector
    acting on each packet triple. -/
noncomputable def periodicDyadicConvectionAnalysisBox (S₀ S₁ S₂ : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)]
      ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
      ![periodicDyadicUnmaskedShellCoefficients a (f 0 i), periodicDyadicUnmaskedShellCoefficients b (f 1 j),
        periodicDyadicUnmaskedShellCoefficients c (f 2 l)] (w a b c)

/-- The coefficient form with one common shell list for all three slots. -/
noncomputable def periodicDyadicConvectionAnalysisSum (S : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) : ℂ :=
  periodicDyadicConvectionAnalysisBox S S S f w

theorem periodicSolenoidalSectionSignal_eq_on_support {D E : Finset WaveVector}
    (hD₀ : (0 : WaveVector) ∉ D) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (c : WaveVector → ComplexVelocity) (hc : ∀ n ∉ D, c n = 0) (i : Fin 3) :
    periodicSolenoidalSectionSignal E hE₀ c i = periodicSolenoidalSectionSignal D hD₀ c i := by
  apply Subtype.ext
  change periodicModeSynthesis E (fun n => lerayMode n (c n) i) = periodicModeSynthesis D (fun n => lerayMode n (c n) i)
  unfold periodicModeSynthesis
  exact (Finset.sum_subset hDE (fun n _ hn => by simp [hc n hn])).symm

set_option maxHeartbeats 950000 in
/-- Reanalysis of three independently specified solenoidal sections gives
    their physical convection work with the unit selector. -/
private theorem periodicConvectionWork_eq_analysisSum_on_cover (S : Finset ℕ) (D E : Finset WaveVector)
    (hD₀ : (0 : WaveVector) ∉ D) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (hcover : ∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ dyadicShellIndices S)
    (hE : ∀ k ∈ dyadicShellIndices S, periodicDyadicBandModes k ⊆ E)
    (c : Fin 3 → WaveVector → ComplexVelocity) (hc : ∀ i n, n ∉ D → c i n = 0)
    (hsol : ∀ i n, waveDot n (c i n) = 0) :
    periodicConvectionWork D (c 0) (c 1) (c 2) = periodicDyadicConvectionAnalysisSum S
      (fun i => periodicSolenoidalSectionSignal D hD₀ (c i)) (fun _ _ _ _ => 1) := by
  let K := dyadicShellIndices S
  let a := periodicDyadicScaleIndicator K
  have ha : Measurable a := measurable_periodicDyadicScaleIndicator K
  have ha₁ : ∀ z, |a z| ≤ 1 := periodicDyadicScaleIndicator_abs_le_one K
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a (k, z) = 0 := if_neg hk
  let f (i : Fin 3) := periodicSolenoidalSectionSignal D hD₀ (c i)
  let F (i : Fin 3) (r : ℤ × Fin 3) := periodicDyadicMaskedShellCoefficients a ha ha₁ r.1 (f i r.2)
  have hloc (i : Fin 3) : periodicDyadicLerayLocalizedModes E a ha ha₁ (c i) = c i :=
    funext (periodicDyadicLerayLocalizedModes_scaleIndicator_eq_self K E D hD₀ hDE hcover (c i) (hc i) (hsol i))
  have hsection (i j : Fin 3) : periodicSolenoidalSectionSignal E hE₀ (c i) j = f i j :=
    periodicSolenoidalSectionSignal_eq_on_support hD₀ hE₀ hDE (c i) (hc i) j
  calc
    _ = periodicConvectionWork E (c 0) (c 1) (c 2) :=
      (periodicConvectionWork_eq_on_support hDE (c 0) (c 1) (c 2) (hc 0) (hc 2) (hsol 2)).symm
    _ = periodicDyadicConvectionCoefficientSum K (F 0) (F 1) (F 2) := by
      simpa only [hloc 0, hloc 1, hloc 2, hsection, F, periodicDyadicConvectionCoefficientSum] using
        periodicConvectionWork_localized_inputs_eq_sum_coefficientForm K E hE₀ hE (fun _ => a)
          (fun _ => ha) (fun _ => ha₁) (fun _ => haK) c
    _ = _ := by
      have hsel := periodicDyadicConvectionCoefficientSum_masked_eq_selected S
        (fun j => f 0 j) (fun j => f 1 j) (fun j => f 2 j) (fun _ => a) (fun _ => ha) (fun _ => ha₁)
      change periodicDyadicConvectionCoefficientSum K (F 0) (F 1) (F 2) =
        periodicDyadicConvectionAnalysisSum S f (fun _ _ _ _ => 1)
      rw [show periodicDyadicConvectionCoefficientSum K (F 0) (F 1) (F 2) = _ from hsel]
      unfold periodicDyadicConvectionAnalysisSum periodicDyadicConvectionAnalysisBox
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s hs
      apply Finset.sum_congr rfl
      intro t ht
      have hmask (k : ℕ) (hk : k ∈ S) (z : PacketPoint) : a ((k : ℤ), z) = 1 :=
        if_pos (show (k : ℤ) ∈ K from mem_dyadicShellIndices hk)
      simp only [hmask r hr, hmask s hs, hmask t ht, Complex.ofReal_one, mul_one]

/-- Choose a common shell list for every triple supported on the original
    finite Fourier section. The polarization sums then use each input's
    own analysis coefficients. -/
theorem exists_periodicConvectionAnalysisSum_eq_work (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D) :
    ∃ S : Finset ℕ, ∀ c : Fin 3 → WaveVector → ComplexVelocity, (∀ i n, n ∉ D → c i n = 0) →
      (∀ i n, waveDot n (c i n) = 0) →
      periodicConvectionWork D (c 0) (c 1) (c 2) = periodicDyadicConvectionAnalysisSum S
        (fun i => periodicSolenoidalSectionSignal D hD₀ (c i)) (fun _ _ _ _ => 1) := by
  obtain ⟨S, E, hE₀, hDE, hcover, hE⟩ := exists_dyadicPaddedFourierSection D hD₀
  exact ⟨S, periodicConvectionWork_eq_analysisSum_on_cover S D E hD₀ hE₀ hDE hcover hE⟩

/-- Complete the shell list of a retained test to a common list for the
    full physical trilinear pairing. -/
theorem exists_periodicConvectionAnalysisSum_eq_work_extending (D : Finset WaveVector)
    (hD₀ : (0 : WaveVector) ∉ D) (initial : Finset ℕ) :
    ∃ S : Finset ℕ, initial ⊆ S ∧ ∀ c : Fin 3 → WaveVector → ComplexVelocity,
      (∀ i n, n ∉ D → c i n = 0) → (∀ i n, waveDot n (c i n) = 0) →
      periodicConvectionWork D (c 0) (c 1) (c 2) = periodicDyadicConvectionAnalysisSum S
        (fun i => periodicSolenoidalSectionSignal D hD₀ (c i)) (fun _ _ _ _ => 1) := by
  classical
  obtain ⟨cover, _, _, _, hcover, _⟩ := exists_dyadicPaddedFourierSection D hD₀
  let S := cover ∪ initial
  let E := D ∪ (dyadicShellIndices S).biUnion periodicDyadicBandModes
  have hE₀ : (0 : WaveVector) ∉ E := by
    intro hn
    rcases Finset.mem_union.mp hn with hn | hn
    · exact hD₀ hn
    · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
      exact periodicDyadicBandModes_zero_notMem k hk
  refine ⟨S, Finset.subset_union_right, periodicConvectionWork_eq_analysisSum_on_cover S D E hD₀ hE₀
    Finset.subset_union_left ?_ ?_⟩
  · intro n hn k hk
    obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp (hcover n hn k hk)
    exact mem_dyadicShellIndices (Finset.mem_union_left initial hj)
  · intro k hk n hn
    exact Finset.mem_union_right D (Finset.mem_biUnion.mpr ⟨k, hk, hn⟩)

private theorem periodicConvectionWork_add_first (E : Finset WaveVector)
    (a b c d : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0) (hb : ∀ n ∉ E, b n = 0)
    (hd : ∀ n ∈ E, waveDot n (d n) = 0) :
    periodicConvectionWork E (a + b) c d = periodicConvectionWork E a c d + periodicConvectionWork E b c d := by
  have hab (n : WaveVector) (hn : n ∉ E) : (a + b) n = 0 := by simp [ha n hn, hb n hn]
  unfold periodicConvectionWork
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ hab hd,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hd,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ hb hd]
  simp only [Pi.add_apply, waveDot_add_value, mul_add, add_mul, Finset.sum_add_distrib]

private theorem periodicConvectionWork_add_second (E : Finset WaveVector)
    (a b c d : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0)
    (hd : ∀ n ∈ E, waveDot n (d n) = 0) :
    periodicConvectionWork E a (b + c) d = periodicConvectionWork E a b d + periodicConvectionWork E a c d := by
  unfold periodicConvectionWork
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hd,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hd,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hd]
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]

private theorem periodicConvectionWork_add_receiver (E : Finset WaveVector)
    (a b c d : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0)
    (hc : ∀ n ∈ E, waveDot n (c n) = 0) (hd : ∀ n ∈ E, waveDot n (d n) = 0) :
    periodicConvectionWork E a b (c + d) = periodicConvectionWork E a b c + periodicConvectionWork E a b d := by
  have hcd (n : WaveVector) (hn : n ∈ E) : waveDot n ((c + d) n) = 0 := by simp [hc n hn, hd n hn]
  unfold periodicConvectionWork
  rw [inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hcd,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hc,
    inner_periodicModeSynthesis_projectedConvection_eq_sum E E _ _ _ ha hd]
  simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]

/-- Subtracting receivers subtracts their signed Fourier pairings. -/
theorem periodicConvectionWork_sub_receiver (E : Finset WaveVector) (a b c d : WaveVector → ComplexVelocity) :
    periodicConvectionWork E a b (c - d) = periodicConvectionWork E a b c - periodicConvectionWork E a b d := by
  have h (i : Fin 3) : periodicModeSynthesis E (fun n => (c - d) n i) =
      periodicModeSynthesis E (fun n => c n i) - periodicModeSynthesis E (fun n => d n i) := by
    simp only [periodicModeSynthesis, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  simp only [periodicConvectionWork, h, inner_sub_left, Finset.sum_sub_distrib]

private theorem re_periodicConvectionWork_transport_zero (E : Finset WaveVector)
    (a b : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0) (hb : ∀ n ∉ E, b n = 0)
    (haR : ∀ n, a (-n) = conjugateVelocity (a n)) (hbR : ∀ n, b (-n) = conjugateVelocity (b n))
    (haD : ∀ n, waveDot n (a n) = 0) (hbD : ∀ n, waveDot n (b n) = 0) :
    (periodicConvectionWork E a b b).re = 0 := by
  simpa only [periodicConvectionWork, Complex.re_sum] using
    re_inner_periodicModeSynthesis_projectedTransport_eq_zero E a b ha hb haR hbR haD hbD

/-- Periodic transport is skew in the advected field and the receiver.
    Polarizing the real energy cancellation keeps the same finite section. -/
theorem re_periodicConvectionWork_swap_receiver (E : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0) (hb : ∀ n ∉ E, b n = 0)
    (hc : ∀ n ∉ E, c n = 0) (haR : ∀ n, a (-n) = conjugateVelocity (a n))
    (hbR : ∀ n, b (-n) = conjugateVelocity (b n)) (hcR : ∀ n, c (-n) = conjugateVelocity (c n))
    (haD : ∀ n, waveDot n (a n) = 0) (hbD : ∀ n, waveDot n (b n) = 0)
    (hcD : ∀ n, waveDot n (c n) = 0) :
    (periodicConvectionWork E a b c).re = -(periodicConvectionWork E a c b).re := by
  have hbc (n : WaveVector) (hn : n ∉ E) : (b + c) n = 0 := by simp [hb n hn, hc n hn]
  have hbcR (n : WaveVector) : (b + c) (-n) = conjugateVelocity ((b + c) n) := by
    ext i
    simp [conjugateVelocity, hbR, hcR]
  have hbcD (n : WaveVector) : waveDot n ((b + c) n) = 0 := by simp [hbD, hcD]
  have h := re_periodicConvectionWork_transport_zero E a (b + c) ha hbc haR hbcR haD hbcD
  rw [periodicConvectionWork_add_second E a b c (b + c) ha (fun n _ => hbcD n),
    periodicConvectionWork_add_receiver E a b b c ha (fun n _ => hbD n) (fun n _ => hcD n),
    periodicConvectionWork_add_receiver E a c b c ha (fun n _ => hbD n) (fun n _ => hcD n)] at h
  simp only [Complex.add_re, re_periodicConvectionWork_transport_zero E a b ha hb haR hbR haD hbD,
    re_periodicConvectionWork_transport_zero E a c ha hc haR hcR haD hcD, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

/-- The correction from adding a solenoidal receiver has two signed terms.
    The contribution quadratic in the added field can use the original receiver. -/
theorem re_periodicConvectionWork_added_receiver (E : Finset WaveVector)
    (v a : WaveVector → ComplexVelocity) (hv : ∀ n ∉ E, v n = 0) (ha : ∀ n ∉ E, a n = 0)
    (hvR : ∀ n, v (-n) = conjugateVelocity (v n)) (haR : ∀ n, a (-n) = conjugateVelocity (a n))
    (hvD : ∀ n, waveDot n (v n) = 0) (haD : ∀ n, waveDot n (a n) = 0) :
    (periodicConvectionWork E (v + a) (v + a) a).re =
      (periodicConvectionWork E v v a).re - (periodicConvectionWork E a a v).re := by
  rw [periodicConvectionWork_add_first E v a (v + a) a hv ha (fun n _ => haD n),
    periodicConvectionWork_add_second E v v a a hv (fun n _ => haD n),
    periodicConvectionWork_add_second E a v a a ha (fun n _ => haD n)]
  simp only [Complex.add_re, re_periodicConvectionWork_transport_zero E v a hv ha hvR haR hvD haD,
    re_periodicConvectionWork_transport_zero E a a ha ha haR haR haD haD, add_zero,
    re_periodicConvectionWork_swap_receiver E a v a ha hv ha haR hvR haR haD hvD haD, sub_eq_add_neg]

/-- At a fixed original receiver `v`, the two mixed terms and the term with
    two high inputs reduce to pairings containing the change `g - v`. The
    second mixed term is paired with the work of the low-input receiver. -/
theorem re_periodicConvectionWork_floor_split (E : Finset WaveVector)
    (v f g : WaveVector → ComplexVelocity) (hv : ∀ n ∉ E, v n = 0)
    (hf : ∀ n ∉ E, f n = 0) (hg : ∀ n ∉ E, g n = 0)
    (hvR : ∀ n, v (-n) = conjugateVelocity (v n)) (hfR : ∀ n, f (-n) = conjugateVelocity (f n))
    (hgR : ∀ n, g (-n) = conjugateVelocity (g n))
    (hvD : ∀ n, waveDot n (v n) = 0) (hfD : ∀ n, waveDot n (f n) = 0) (hgD : ∀ n, waveDot n (g n) = 0) :
    let s := g - v
    (periodicConvectionWork E f g v).re = -(periodicConvectionWork E f v s).re ∧
      (periodicConvectionWork E g f v).re + (periodicConvectionWork E v v f).re =
        -(periodicConvectionWork E s v f).re ∧
      (periodicConvectionWork E g g v).re = -(periodicConvectionWork E g v s).re := by
  intro s
  have hs (n : WaveVector) (hn : n ∉ E) : s n = 0 := by simp [s, hg n hn, hv n hn]
  have hsR (n : WaveVector) : s (-n) = conjugateVelocity (s n) := by simp [s, hgR, hvR]
  have hsD (n : WaveVector) : waveDot n (s n) = 0 := by simp [s, hgD, hvD]
  have hsum : v + s = g := by simp [s]
  have hsame (a : WaveVector → ComplexVelocity) (ha : ∀ n ∉ E, a n = 0)
      (haR : ∀ n, a (-n) = conjugateVelocity (a n)) (haD : ∀ n, waveDot n (a n) = 0) :
      (periodicConvectionWork E a g v).re = -(periodicConvectionWork E a v s).re := by
    rw [← hsum, periodicConvectionWork_add_second E a v s v ha (fun n _ => hvD n), Complex.add_re,
      re_periodicConvectionWork_transport_zero E a v ha hv haR hvR haD hvD, zero_add,
      re_periodicConvectionWork_swap_receiver E a s v ha hs hv haR hsR hvR haD hsD hvD]
  refine ⟨hsame f hf hfR hfD, ?_, hsame g hg hgR hgD⟩
  rw [← hsum, periodicConvectionWork_add_first E v s f v hv hs (fun n _ => hvD n), Complex.add_re,
    re_periodicConvectionWork_swap_receiver E v f v hv hf hv hvR hfR hvR hvD hfD hvD,
    re_periodicConvectionWork_swap_receiver E s f v hs hf hv hsR hfR hvR hsD hfD hvD]
  ring

/-- Two low inputs only see the receiver through the sum of their cutoffs. -/
theorem periodicConvectionWork_eq_cut_receiver_of_low_inputs (E : Finset WaveVector) {R₁ R₂ : ℝ}
    (a b c : WaveVector → ComplexVelocity)
    (ha : ∀ n, R₁ < frequencyMagnitude n → a n = 0) (hb : ∀ n, R₂ < frequencyMagnitude n → b n = 0) :
    periodicConvectionWork E a b c = periodicConvectionWork E a b
      (fun n => if frequencyMagnitude n ≤ R₁ + R₂ then c n else 0) := by
  have hz (n : WaveVector) (hn : R₁ + R₂ < frequencyMagnitude n) : fullProjectedConvection a b n = 0 := by
    have h (m : WaveVector) : convectionSummand n a b m = 0 := by
      by_cases hm : frequencyMagnitude m ≤ R₁
      · have htri := frequencyMagnitude_add_le m (n - m)
        rw [show m + (n - m) = n by abel] at htri
        simp [convectionSummand, hb (n - m) (by linarith only [hn, hm, htri])]
      · simp [convectionSummand, ha m (lt_of_not_ge hm)]
    simp [fullProjectedConvection, h]
  unfold periodicConvectionWork
  simp only [inner_periodicModeSynthesis_eq_modePairing]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun n _ => ?_
  by_cases hn : frequencyMagnitude n ≤ R₁ + R₂
  · rw [if_pos hn]
  · simp only [hz n (lt_of_not_ge hn), Pi.zero_apply, mul_zero]

/-- A low receiver bounds any output pairing in terms of a uniform
    coefficient bound on the retained modes. -/
private theorem norm_fourierOutputPairing_le_of_low_receiver (E : Finset WaveVector)
    {R B : ℝ} (hR : 1 ≤ R) (hB : 0 ≤ B) (f c : WaveVector → ComplexVelocity)
    (hf : ∀ n ∈ E, frequencyMagnitude n ≤ R → ‖f n‖ ≤ B)
    (hc : ∀ n, R < frequencyMagnitude n → c n = 0) :
    ‖fourierOutputPairing E f c‖ ≤
      3 * B * Real.sqrt ((5 * R) ^ 3) * Real.sqrt (∑ n ∈ E, ‖c n‖ ^ 2) := by
  classical
  let O := E.filter (fun n => frequencyMagnitude n ≤ R)
  have hpair : fourierOutputPairing E f c = fourierOutputPairing O f c := by
    unfold fourierOutputPairing
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : frequencyMagnitude n ≤ R
    · rw [if_pos hn]
    · simp [hn, hc n (lt_of_not_ge hn)]
  have hcard : (O.card : ℝ) ≤ (5 * R) ^ 3 := by
    have hbox : O ⊆ waveBox ⌈R⌉₊ := by
      intro n hn
      have hfreq : Real.sqrt (waveLengthSq n) ≤ frequencyMagnitude n :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) (by linarith only [Real.pi_gt_three])
      exact mem_waveBox.mpr fun i => (wave_coordinate_le n i).trans
        (hfreq.trans ((Finset.mem_filter.mp hn).2.trans (Nat.le_ceil R)))
    have h := card_enlarged_waveBox_le 0 (A := 1) zero_le_one hR
    have h' : ((waveBox ⌈R⌉₊).card : ℝ) ≤ 5 ^ 3 * R ^ 3 := by norm_num at h ⊢; exact h
    rw [mul_pow]
    exact (by exact_mod_cast Finset.card_le_card hbox : (O.card : ℝ) ≤ (waveBox ⌈R⌉₊).card).trans h'
  have hsum : ∑ n ∈ O, ‖c n‖ ≤ Real.sqrt ((5 * R) ^ 3) * Real.sqrt (∑ n ∈ E, ‖c n‖ ^ 2) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt O (fun _ => (1 : ℝ)) (fun n => ‖c n‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
    exact h.trans (mul_le_mul (Real.sqrt_le_sqrt hcard)
      (Real.sqrt_le_sqrt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun n _ _ => sq_nonneg ‖c n‖))
      (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  rw [hpair]
  calc
    _ ≤ ∑ n ∈ O, 3 * (‖f n‖ * ‖c n‖) := norm_fourierOutputPairing_le_sum f c
    _ ≤ ∑ n ∈ O, (3 * B) * ‖c n‖ := by
      refine Finset.sum_le_sum fun n hn => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (hf n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2) (norm_nonneg _)) (by norm_num)
    _ = (3 * B) * ∑ n ∈ O, ‖c n‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      rw [mul_assoc (3 * B)]
      exact mul_le_mul_of_nonneg_left hsum (mul_nonneg (by norm_num) hB)

private theorem periodicConvectionWork_eq_fourierOutputPairing (E : Finset WaveVector)
    (a b c : WaveVector → ComplexVelocity) :
    periodicConvectionWork E a b c = fourierOutputPairing E (fullProjectedConvection a b) c := by
  simp only [periodicConvectionWork, inner_periodicModeSynthesis_eq_modePairing, fourierOutputPairing]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- A receiver in a low Fourier ball tests the two input square sums with
    a constant independent of the enclosing section. -/
theorem norm_periodicConvectionWork_le_of_low_receiver (E : Finset WaveVector)
    {R : ℝ} (hR : 1 ≤ R) (a b c : WaveVector → ComplexVelocity)
    (ha : ∀ n ∉ E, a n = 0) (hb : ∀ n ∉ E, b n = 0) (hc : ∀ n, R < frequencyMagnitude n → c n = 0) :
    let A := Real.sqrt (∑ n ∈ E, ‖a n‖ ^ 2)
    let B := Real.sqrt (∑ n ∈ E, ‖b n‖ ^ 2)
    let C := Real.sqrt (∑ n ∈ E, ‖c n‖ ^ 2)
    ‖periodicConvectionWork E a b c‖ ≤ 36 * R * Real.sqrt ((5 * R) ^ 3) * (A * B * C) := by
  intro A B C
  have ha₁ : Summable (fun n => ‖a n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by simp [ha n hn]
  have hb₁ : Summable (fun n => ‖b n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by simp [hb n hn]
  have ha₂ : Summable (fun n => ‖a n‖ ^ 2) := summable_of_ne_finset_zero (s := E) fun n hn => by simp [ha n hn]
  have hb₂ : Summable (fun n => ‖b n‖ ^ 2) := summable_of_ne_finset_zero (s := E) fun n hn => by simp [hb n hn]
  have hA : (∑' n, ‖a n‖ ^ 2) = ∑ n ∈ E, ‖a n‖ ^ 2 := tsum_eq_sum fun n hn => by simp [ha n hn]
  have hB : (∑' n, ‖b n‖ ^ 2) = ∑ n ∈ E, ‖b n‖ ^ 2 := tsum_eq_sum fun n hn => by simp [hb n hn]
  have hF (n : WaveVector) (_ : n ∈ E) (hn : frequencyMagnitude n ≤ R) :
      ‖fullProjectedConvection a b n‖ ≤ 12 * R * (A * B) := by
    have h := norm_fullProjectedConvection_le_l2 ha₁ hb₁ ha₂ hb₂ n
    rw [hA, hB] at h
    exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num))
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
  rw [periodicConvectionWork_eq_fourierOutputPairing]
  exact (norm_fourierOutputPairing_le_of_low_receiver E hR (B := 12 * R * (A * B))
    (by dsimp only [A, B]; positivity) (fullProjectedConvection a b) c hF hc).trans_eq (by ring)

/-- At a low receiver, the work discarded by truncating both inputs gains
    two inverse powers of the input cutoff from the input gradients. -/
theorem norm_periodicConvectionWork_sub_low_inputs_le (E : Finset WaveVector)
    {M R : ℝ} (hM : 1 ≤ M) (hMR : 2 * M ≤ R) (a c : WaveVector → ComplexVelocity)
    (ha : ∀ n ∉ E, a n = 0) (hc : ∀ n, M < frequencyMagnitude n → c n = 0) :
    ‖periodicConvectionWork E a a c - periodicConvectionWork E (lowInputModes R a) (lowInputModes R a) c‖ ≤
      (144 * M / R ^ 2) * Real.sqrt ((5 * M) ^ 3) *
        ((∑ n ∈ E, modeGradientPower a n) * Real.sqrt (∑ n ∈ E, ‖c n‖ ^ 2)) := by
  have hR : 0 < R := by linarith only [hM, hMR]
  have ha₁ : Summable (fun n => ‖a n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by simp [ha n hn]
  have hgrad : Summable (modeGradientPower a) :=
    summable_of_ne_finset_zero (s := E) fun n hn => by simp [modeGradientPower, ha n hn]
  let G := ∑ n ∈ E, modeGradientPower a n
  have hG : (∑' n, modeGradientPower a n) = G := tsum_eq_sum fun n hn => by simp [modeGradientPower, ha n hn]
  have hG₀ : 0 ≤ G := Finset.sum_nonneg fun n _ => sq_nonneg _
  have hF (n : WaveVector) (_ : n ∈ E) (hn : frequencyMagnitude n ≤ M) :
      ‖highInputConvection R a n‖ ≤ (48 * M / R ^ 2) * G := by
    have h := norm_highInputConvection_le ha₁ hgrad hR (k := n) (by linarith only [hMR, hn])
    rw [hG] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn (by norm_num)) (sq_nonneg R)) hG₀)
  have hsplit : fullProjectedConvection a a =
      fullProjectedConvection (lowInputModes R a) (lowInputModes R a) + highInputConvection R a :=
    funext (fullProjectedConvection_eq_low_add_high ha₁ R)
  rw [periodicConvectionWork_eq_fourierOutputPairing, periodicConvectionWork_eq_fourierOutputPairing, hsplit,
    fourierOutputPairing_add, add_sub_cancel_left]
  exact (norm_fourierOutputPairing_le_of_low_receiver E hM (B := (48 * M / R ^ 2) * G)
    (by positivity) (highInputConvection R a) c hF hc).trans_eq (by dsimp only [G]; ring)

set_option maxHeartbeats 950000 in
/-- The actual finite-section nonlinear work is the signed sum of the
    two mixed forms built from reanalysis of the original velocity,
    its Leray localization, and the difference of those two signals. -/
theorem exists_re_periodicConvectionWork_localized_eq_mixed_analysisSums (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hER : ∀ n, -n ∈ E ↔ n ∈ E) :
    ∃ S : Finset ℕ, ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k x q, a (k, (x, -q)) = a (k, (x, q))) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ E, c n = 0) →
      (∀ n, c (-n) = conjugateVelocity (c n)) → (∀ n, waveDot n (c n) = 0) →
      let vModes := periodicDyadicLerayLocalizedModes E a ha ha₁ c
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      (periodicConvectionWork E c c vModes).re =
        (periodicDyadicConvectionAnalysisSum S ![f - v, f, v] (fun _ _ _ _ => 1) +
          periodicDyadicConvectionAnalysisSum S ![v, f - v, v] (fun _ _ _ _ => 1)).re := by
  obtain ⟨S, hS⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  refine ⟨S, ?_⟩
  intro a ha ha₁ haR c hc hcR hsol vModes f v
  let r := c - vModes
  have hv₀ (n : WaveVector) (hn : n ∉ E) : vModes n = 0 := if_neg hn
  have hvSol (n : WaveVector) : waveDot n (vModes n) = 0 := by
    change waveDot n (periodicDyadicLerayLocalizedModes E a ha ha₁ c n) = 0
    unfold periodicDyadicLerayLocalizedModes
    split_ifs <;> simp
  have hr₀ (n : WaveVector) (hn : n ∉ E) : r n = 0 := by
    simp only [r, Pi.sub_apply, hc n hn, hv₀ n hn, sub_self]
  have hrSol (n : WaveVector) : waveDot n (r n) = 0 := by
    have h := waveDot_add_value n (r n) (vModes n)
    rw [show r n + vModes n = c n by simp [r, Pi.sub_apply], hsol n, hvSol n, add_zero] at h
    exact h.symm
  have hv (j : Fin 3) : periodicSolenoidalSectionSignal E hE₀ vModes j = v j := by
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (vModes n) j) =
      periodicModeSynthesis E (fun n => vModes n j)
    simp only [lerayMode_of_solenoidal (hvSol _)]
  have hr (j : Fin 3) : periodicSolenoidalSectionSignal E hE₀ r j = (f - v) j := by
    have hpR (n : WaveVector) : lerayMode n (r n) = r n := lerayMode_of_solenoidal (hrSol n)
    have hpC (n : WaveVector) : lerayMode n (c n) = c n := lerayMode_of_solenoidal (hsol n)
    apply Subtype.ext
    change periodicModeSynthesis E (fun n => lerayMode n (r n) j) =
      periodicModeSynthesis E (fun n => lerayMode n (c n) j) - periodicModeSynthesis E (fun n => vModes n j)
    simp only [hpR, hpC, periodicModeSynthesis]
    simp only [r, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  have hfirst : periodicConvectionWork E r c vModes =
      periodicDyadicConvectionAnalysisSum S ![f - v, f, v] (fun _ _ _ _ => 1) := by
    let d : Fin 3 → WaveVector → ComplexVelocity := ![r, c, vModes]
    have h₀ (i : Fin 3) : ∀ n ∉ E, d i n = 0 := by
      fin_cases i
      · exact hr₀
      · exact hc
      · exact hv₀
    have hdiv (i : Fin 3) : ∀ n, waveDot n (d i n) = 0 := by
      fin_cases i
      · exact hrSol
      · exact hsol
      · exact hvSol
    have hf : (fun i => periodicSolenoidalSectionSignal E hE₀ (d i)) = ![f - v, f, v] := by
      funext i j
      fin_cases i
      · exact hr j
      · rfl
      · exact hv j
    rw [← hf]
    exact hS d h₀ hdiv
  have hsecond : periodicConvectionWork E vModes r vModes =
      periodicDyadicConvectionAnalysisSum S ![v, f - v, v] (fun _ _ _ _ => 1) := by
    let d : Fin 3 → WaveVector → ComplexVelocity := ![vModes, r, vModes]
    have h₀ (i : Fin 3) : ∀ n ∉ E, d i n = 0 := by
      fin_cases i
      · exact hv₀
      · exact hr₀
      · exact hv₀
    have hdiv (i : Fin 3) : ∀ n, waveDot n (d i n) = 0 := by
      fin_cases i
      · exact hvSol
      · exact hrSol
      · exact hvSol
    have hf : (fun i => periodicSolenoidalSectionSignal E hE₀ (d i)) = ![v, f - v, v] := by
      funext i j
      fin_cases i
      · exact hv j
      · exact hr j
      · exact hv j
    rw [← hf]
    exact hS d h₀ hdiv
  have hcSum : Summable (fun n => ‖c n‖) := summable_of_ne_finset_zero (s := E) fun n hn => by
    rw [hc n hn, norm_zero]
  have hmix : (periodicConvectionWork E c c vModes).re =
      (periodicConvectionWork E r c vModes).re + (periodicConvectionWork E vModes r vModes).re := by
    simpa only [periodicConvectionWork, Complex.re_sum] using
      re_inner_periodicDyadicLeray_convection_eq_mixed E hER hE₀ a ha ha₁ haR c hcR hcSum
  rw [hmix, hfirst, hsecond, Complex.add_re]

/-- The transition selector, the split of the on-relation part, and the
    regions supporting each of its input and output slots. -/
structure PeriodicConvectionCollarRegions (L : ℝ) where
  transition : ℕ → ℕ → ℕ → Set PacketTriple
  core : ℕ → ℕ → ℕ → Set PacketTriple
  slot : Bool → Fin 3 → Set Phase
  measurable_transition : ∀ a b c, MeasurableSet (transition a b c)
  measurable_core : ∀ a b c, MeasurableSet (core a b c)
  measurable_slot : ∀ t i, MeasurableSet (slot t i)
  near_support : ∀ (t : Bool) (a b c : ℕ) (z : PacketTriple), z ∉ transition a b c →
    periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L →
    z ∈ (if t then core a b c else (core a b c)ᶜ) →
    ((a : ℤ), z.1) ∈ slot t 0 ∧ ((b : ℤ), z.2.1) ∈ slot t 1 ∧ ((c : ℤ), z.2.2) ∈ slot t 2

/-- For each mixed form, an interaction inside the phase-distance cutoff
    belongs to the transition region exactly when the output is outside the
    certified exterior and the residual input is outside the certified core. -/
noncomputable def PeriodicConvectionCollarRegions.ofCoreExterior (L : ℝ) (secondInput : Bool)
    (inputCore outputExterior : Set Phase) (hi : MeasurableSet inputCore)
    (ho : MeasurableSet outputExterior) : PeriodicConvectionCollarRegions L := by
  let residual (a b : ℕ) (z : PacketTriple) : Phase := if secondInput then ((b : ℤ), z.2.1) else ((a : ℤ), z.1)
  let output (c : ℕ) (z : PacketTriple) : Phase := ((c : ℤ), z.2.2)
  let near (a b c : ℕ) := {z : PacketTriple | periodicDyadicConvectionPhaseDistance
    (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L}
  have hr (a b : ℕ) : Measurable (residual a b) := by
    cases secondInput
    · exact measurable_const.prodMk measurable_fst
    · exact measurable_const.prodMk measurable_snd.fst
  have hv (c : ℕ) : Measurable (output c) := measurable_const.prodMk measurable_snd.snd
  have hn (a b c : ℕ) : MeasurableSet (near a b c) := by
    simpa only [Set.compl_setOf, not_le] using
      (measurableSet_periodicDyadicConvectionPhaseTail ![(a : ℤ), (b : ℤ), (c : ℤ)] L).compl
  refine {
    transition := fun a b c => near a b c ∩ (output c ⁻¹' outputExterior)ᶜ ∩ (residual a b ⁻¹' inputCore)ᶜ
    core := fun _ _ c => (output c ⁻¹' outputExterior)ᶜ
    slot := fun t i => if t then (if i = (if secondInput then 1 else 0) then inputCore else univ)
      else (if i = 2 then outputExterior else univ)
    measurable_transition := fun a b c => ((hn a b c).inter (ho.preimage (hv c)).compl).inter
      (hi.preimage (hr a b)).compl
    measurable_core := fun _ _ c => (ho.preimage (hv c)).compl
    measurable_slot := by
      intro t i
      split_ifs <;> first | exact hi | exact ho | exact MeasurableSet.univ
    near_support := ?_ }
  intro t a b c z htrans hnear ht
  cases t
  · have h : output c z ∈ outputExterior := by simpa only [Bool.false_eq_true, if_false, compl_compl] using ht
    simpa using h
  · have houtside : output c z ∉ outputExterior := ht
    have hins : residual a b z ∈ inputCore := by
      by_contra! hn'
      exact htrans ⟨⟨hnear, houtside⟩, hn'⟩
    cases secondInput <;> simpa [residual] using hins

@[simp] theorem PeriodicConvectionCollarRegions.ofCoreExterior_residual (L : ℝ) (secondInput : Bool)
    (inputCore outputExterior : Set Phase) (hi : MeasurableSet inputCore) (ho : MeasurableSet outputExterior) :
    (ofCoreExterior L secondInput inputCore outputExterior hi ho).slot true
      (if secondInput then 1 else 0) = inputCore := by
  simp [ofCoreExterior]

@[simp] theorem PeriodicConvectionCollarRegions.ofCoreExterior_exterior (L : ℝ) (secondInput : Bool)
    (inputCore outputExterior : Set Phase) (hi : MeasurableSet inputCore) (ho : MeasurableSet outputExterior) :
    (ofCoreExterior L secondInput inputCore outputExterior hi ho).slot false 2 = outputExterior := by
  simp [ofCoreExterior]

theorem PeriodicConvectionCollarRegions.mem_ofCoreExterior_transition (L : ℝ) (secondInput : Bool)
    (inputCore outputExterior : Set Phase) (hi : MeasurableSet inputCore) (ho : MeasurableSet outputExterior)
    (a b c : ℕ) (z : PacketTriple) :
    z ∈ (ofCoreExterior L secondInput inputCore outputExterior hi ho).transition a b c ↔
      (periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L ∧
        ((c : ℤ), z.2.2) ∉ outputExterior) ∧
      (if secondInput then ((b : ℤ), z.2.1) else ((a : ℤ), z.1)) ∉ inputCore := Iff.rfl

/-- The two inputs use weight `R²` in coefficient norm, and the output
    uses weight `1`. -/
def periodicConvectionAnalysisWeight (i : Fin 3) : ℕ := if i = 2 then 0 else 2

/-- Regional and whole-space coefficient norm bounds, uniform over the
    three Cartesian components in each slot. -/
structure PeriodicConvectionCollarBudget {L : ℝ} (R : PeriodicConvectionCollarRegions L)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) where
  near : Bool → Fin 3 → ℝ
  full : Fin 3 → ℝ
  near_nonneg : ∀ t i, 0 ≤ near t i
  full_nonneg : ∀ i, 0 ≤ full i
  near_power : ∀ t i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) (R.slot t i)
    (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (near t i ^ 2)
  full_power : ∀ i j, periodicDyadicCoefficientPower (periodicConvectionAnalysisWeight i) univ
    (periodicDyadicGaussianIsometry (f i j)) ≤ ENNReal.ofReal (full i ^ 2)

/-- The same signed coefficient form integrated on the transition triples. -/
noncomputable def PeriodicConvectionCollarRegions.transitionSum {L : ℝ} (R : PeriodicConvectionCollarRegions L)
    (S : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) : ℂ :=
  periodicDyadicConvectionAnalysisSum S f (fun a b c => (R.transition a b c).indicator (fun _ => 1))

/-- The sum of the core, exterior, and off-relation bounds at one time. -/
noncomputable def PeriodicConvectionCollarBudget.error {L : ℝ} {R : PeriodicConvectionCollarRegions L}
    {f : Fin 3 → Fin 3 → PeriodicMeanZeroL2} (b : PeriodicConvectionCollarBudget R f) (C₀ C : ℝ) (m : ℕ) : ℝ :=
  C₀ * (b.near true 0 * b.near true 1 * b.near true 2 + b.near false 0 * b.near false 1 * b.near false 2) +
    (C / (1 + L) ^ m) * b.full 0 * b.full 1 * b.full 2

private theorem periodicDyadicRestrictCoefficients_univ_eq (F : PeriodicPhaseL2) :
    periodicDyadicRestrictCoefficients univ MeasurableSet.univ F = F := by
  let a : PacketPoint → ℝ := univ.indicator (fun _ => 1)
  have ha : Measurable a := measurable_const.indicator MeasurableSet.univ
  have ha₁ (z : PacketPoint) : |a z| ≤ 1 := by simp [a]
  change realL2Multiplier a ha ha₁ F = F
  apply Lp.ext
  filter_upwards [coeFn_realL2Multiplier ha ha₁ F] with z hz
  simpa only [a, indicator_univ, Complex.ofReal_one, one_mul] using hz

theorem sqrt_sum_periodicDyadicCoefficient_norm_sq_le (p : ℕ) (S : Finset ℕ) (u : PeriodicMeanZeroL2)
    (B : ℝ) (hB : 0 ≤ B)
    (hpow : periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry u) ≤ ENNReal.ofReal (B ^ 2)) :
    Real.sqrt (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖periodicDyadicUnmaskedShellCoefficients k u‖) ^ 2) ≤ B := by
  let castScale : ℕ ↪ ℤ := ⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩
  have hs : ENNReal.ofReal (∑ k ∈ S, (((2 : ℝ) ^ k) ^ p * ‖periodicDyadicUnmaskedShellCoefficients k u‖) ^ 2) ≤
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry u) := by
    simpa only [Finset.sum_map, castScale, Function.Embedding.coeFn_mk, periodicDyadicScale, zpow_natCast,
      Set.mem_univ, Set.setOf_true, periodicDyadicRestrictCoefficients_univ_eq] using
      ofReal_sum_periodicDyadicRestrictedCoefficient_norm_sq_le p (S.map castScale) univ MeasurableSet.univ u
  exact (Real.sqrt_le_sqrt ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp (hs.trans hpow))).trans_eq (Real.sqrt_sq hB)

set_option maxHeartbeats 1200000 in
/-- The collar bound holds for the signed sum over all vector polarizations.
    Subtraction of the transition form precedes the estimate. -/
theorem norm_sub_periodicDyadicConvectionAnalysisSum_transitionSum_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (S : Finset ℕ) {L : ℝ}, 0 ≤ L →
      ∀ (R : PeriodicConvectionCollarRegions L) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
        (b : PeriodicConvectionCollarBudget R f),
      ‖periodicDyadicConvectionAnalysisSum S f (fun _ _ _ _ => 1) - R.transitionSum S f‖ ≤ b.error C₀ C m := by
  obtain ⟨C₀, hC₀, C, hC, h⟩ := norm_sub_periodicDyadicSelectedConvection_transition_le_of_regions m
  refine ⟨27 * C₀, by positivity, 27 * C, by positivity, ?_⟩
  intro S L hL R f b
  let A (i j l : Fin 3) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) := ∑ r ∈ S, ∑ s ∈ S, ∑ t ∈ S,
    periodicDyadicSelectedConvectionForm ![(r : ℤ), (s : ℤ), (t : ℤ)]
      ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
      ![periodicDyadicUnmaskedShellCoefficients r (f 0 i), periodicDyadicUnmaskedShellCoefficients s (f 1 j),
        periodicDyadicUnmaskedShellCoefficients t (f 2 l)] (w r s t)
  let one : ℕ → ℕ → ℕ → PacketTriple → ℂ := fun _ _ _ _ => 1
  let w (r s t : ℕ) := (R.transition r s t).indicator (fun _ => (1 : ℂ))
  have hsingle (j : Fin 3) : ‖(Pi.single j (1 : ℂ) : ComplexVelocity)‖ = 1 := by rw [Pi.norm_single, norm_one]
  have hsum (i j l : Fin 3) : ‖A i j l one - A i j l w‖ ≤ b.error C₀ C m := by
    let u : Fin 3 → PeriodicMeanZeroL2 := ![f 0 i, f 1 j, f 2 l]
    let e : Fin 3 → ComplexVelocity := ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
    have hu₀ : u 0 = f 0 i := rfl
    have hu₁ : u 1 = f 1 j := rfl
    have hu₂ : u 2 = f 2 l := rfl
    have he₀ : ‖e 0‖ = 1 := hsingle i
    have he₁ : ‖e 1‖ = 1 := hsingle j
    have he₂ : ‖e 2‖ = 1 := hsingle l
    have hn := h S S S e u hL one R.transition R.core
      (fun _ _ _ => measurable_const) (fun _ _ _ _ => norm_one.le) R.measurable_transition R.measurable_core
      R.slot R.measurable_slot b.near b.near_nonneg
      (fun t => b.near_power t 0 i) (fun t => b.near_power t 1 j) (fun t => b.near_power t 2 l)
      (fun t r s q z _ => R.near_support t r s q z)
    have hn' : ‖A i j l one - A i j l w‖ ≤
        C₀ * (b.near true 0 * b.near true 1 * b.near true 2 + b.near false 0 * b.near false 1 * b.near false 2) +
          (C / (1 + L) ^ m) *
            Real.sqrt (∑ r ∈ S, (((2 : ℝ) ^ r) ^ 2 * ‖periodicDyadicUnmaskedShellCoefficients r (f 0 i)‖) ^ 2) *
            Real.sqrt (∑ s ∈ S, (((2 : ℝ) ^ s) ^ 2 * ‖periodicDyadicUnmaskedShellCoefficients s (f 1 j)‖) ^ 2) *
            Real.sqrt (∑ t ∈ S, ‖periodicDyadicUnmaskedShellCoefficients t (f 2 l)‖ ^ 2) := by
      simpa only [A, one, w, hu₀, hu₁, hu₂, he₀, he₁, he₂, mul_one] using hn
    have hN₀ := sqrt_sum_periodicDyadicCoefficient_norm_sq_le 2 S (f 0 i) (b.full 0) (b.full_nonneg 0) (b.full_power 0 i)
    have hN₁ := sqrt_sum_periodicDyadicCoefficient_norm_sq_le 2 S (f 1 j) (b.full 1) (b.full_nonneg 1) (b.full_power 1 j)
    have hN₂ : Real.sqrt (∑ t ∈ S, ‖periodicDyadicUnmaskedShellCoefficients t (f 2 l)‖ ^ 2) ≤ b.full 2 := by
      simpa only [pow_zero, one_mul] using
        sqrt_sum_periodicDyadicCoefficient_norm_sq_le 0 S (f 2 l) (b.full 2) (b.full_nonneg 2) (b.full_power 2 l)
    have hfactor : 0 ≤ C / (1 + L) ^ m := by positivity
    have hfirst := mul_le_mul_of_nonneg_left hN₀ hfactor
    have hsecond := mul_le_mul hfirst hN₁ (Real.sqrt_nonneg _) (mul_nonneg hfactor (b.full_nonneg 0))
    exact hn'.trans (add_le_add le_rfl (mul_le_mul hsecond hN₂ (Real.sqrt_nonneg _)
      (mul_nonneg (mul_nonneg hfactor (b.full_nonneg 0)) (b.full_nonneg 1))))
  change ‖(∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, A i j l one) -
    (∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, A i j l w)‖ ≤ _
  simp only [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ‖A i j l one - A i j l w‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => norm_sum_le _ _))
    _ ≤ ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _l : Fin 3, b.error C₀ C m :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ => hsum i j l
    _ = _ := by simp [PeriodicConvectionCollarBudget.error, nsmul_eq_mul]; ring

set_option maxHeartbeats 850000 in
/-- Bound the actual signed nonlinear work in the localized finite-section
    energy identity after subtracting the transition form of each mixed
    pairing. Both pairings use the same scale cover of the data section. -/
theorem exists_re_periodicConvectionWork_localized_sub_transition_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ n, -n ∈ E ↔ n ∈ E) → ∃ S : Finset ℕ,
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k x q, a (k, (x, -q)) = a (k, (x, q))) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ E, c n = 0) →
      (∀ n, c (-n) = conjugateVelocity (c n)) → (∀ n, waveDot n (c n) = 0) →
      let vModes := periodicDyadicLerayLocalizedModes E a ha ha₁ c
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let u₁ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![f - v, f, v]
      let u₂ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![v, f - v, v]
      ∀ {L : ℝ}, 0 ≤ L → ∀ (R₁ R₂ : PeriodicConvectionCollarRegions L)
        (b₁ : PeriodicConvectionCollarBudget R₁ u₁) (b₂ : PeriodicConvectionCollarBudget R₂ u₂),
      |(periodicConvectionWork E c c vModes).re - (R₁.transitionSum S u₁ + R₂.transitionSum S u₂).re| ≤
        b₁.error C₀ C m + b₂.error C₀ C m := by
  obtain ⟨C₀, hC₀, C, hC, hbound⟩ := norm_sub_periodicDyadicConvectionAnalysisSum_transitionSum_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro E hE₀ hER
  obtain ⟨S, hWork⟩ := exists_re_periodicConvectionWork_localized_eq_mixed_analysisSums E hE₀ hER
  refine ⟨S, ?_⟩
  intro a ha ha₁ haR c hc hcR hsol vModes f v u₁ u₂ L hL R₁ R₂ b₁ b₂
  let A₁ := periodicDyadicConvectionAnalysisSum S u₁ (fun _ _ _ _ => 1)
  let A₂ := periodicDyadicConvectionAnalysisSum S u₂ (fun _ _ _ _ => 1)
  let T₁ := R₁.transitionSum S u₁
  let T₂ := R₂.transitionSum S u₂
  have heq : (periodicConvectionWork E c c vModes).re = (A₁ + A₂).re := hWork a ha ha₁ haR c hc hcR hsol
  change |(periodicConvectionWork E c c vModes).re - (T₁ + T₂).re| ≤ _
  calc
    _ = |((A₁ - T₁) + (A₂ - T₂)).re| := by
      rw [heq]
      simp only [Complex.add_re, Complex.sub_re]
      congr 1
      ring
    _ ≤ ‖(A₁ - T₁) + (A₂ - T₂)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖A₁ - T₁‖ + ‖A₂ - T₂‖ := norm_add_le _ _
    _ ≤ _ := add_le_add (hbound S hL R₁ u₁ b₁) (hbound S hL R₂ u₂ b₂)

private theorem periodicDyadicCoefficientPower_mono_region (p : ℕ) {U W : Set Phase}
    (hUW : U ⊆ W) (F : Phase → ℂ) :
    periodicDyadicCoefficientPower p U F ≤ periodicDyadicCoefficientPower p W F :=
  lintegral_mono' (Measure.restrict_mono hUW le_rfl) le_rfl

set_option maxHeartbeats 900000 in
private theorem exists_mixedCollarBudget {L : ℝ} (R : PeriodicConvectionCollarRegions L)
    (f v : Fin 3 → PeriodicMeanZeroL2) (first : Bool) (M : ℕ → ℝ) (hM : ∀ p, 0 ≤ M p)
    {G α β : ℝ} (hG : 0 ≤ G) (hα : 0 ≤ α) (hβ : 0 ≤ β) (core exterior : Set Phase)
    (hcore : R.slot true (if first then 0 else 1) ⊆ core) (hexterior : R.slot false 2 ⊆ exterior)
    (hglobal : ∀ p : ℕ, p ≤ 2 → ∀ j,
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j - v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2))
    (hretain : ∀ j, periodicDyadicCoefficientPower 2 core (periodicDyadicGaussianIsometry (f j - v j)) ≤
      ENNReal.ofReal ((α * M 2) ^ 2))
    (hsuppress : ∀ j, periodicDyadicCoefficientPower 0 exterior (periodicDyadicGaussianIsometry (v j)) ≤
      ENNReal.ofReal ((β * M 0) ^ 2)) :
    let u : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := if first then ![f - v, f, v] else ![v, f - v, v]
    ∃ b : PeriodicConvectionCollarBudget R u, ∀ C₀ C m,
      b.error C₀ C m = (C₀ * G ^ 2 * (α + β) + (C / (1 + L) ^ m) * G ^ 3) * M 2 ^ 2 * M 0 := by
  intro u
  let r : Fin 3 := if first then 0 else 1
  let p := periodicConvectionAnalysisWeight
  let full (i : Fin 3) := G * M (p i)
  let near (t : Bool) (i : Fin 3) :=
    if t then (if i = r then α else G) * M (p i) else (if i = 2 then β else G) * M (p i)
  have huR : u r = f - v := by cases first <;> rfl
  have hr : p r = 2 := by cases first <;> rfl
  have huV : u 2 = v := by cases first <;> rfl
  have hv : p 2 = 0 := rfl
  have hFull (i j : Fin 3) : periodicDyadicCoefficientPower (p i) univ (periodicDyadicGaussianIsometry (u i j)) ≤
      ENNReal.ofReal (full i ^ 2) := by
    cases first <;> fin_cases i
    · exact (hglobal 2 (by decide) j).2.1
    · exact (hglobal 2 (by decide) j).2.2
    · exact (hglobal 0 (by decide) j).2.1
    · exact (hglobal 2 (by decide) j).2.2
    · exact (hglobal 2 (by decide) j).1
    · exact (hglobal 0 (by decide) j).2.1
  have hNear (t : Bool) (i j : Fin 3) :
      periodicDyadicCoefficientPower (p i) (R.slot t i) (periodicDyadicGaussianIsometry (u i j)) ≤
        ENNReal.ofReal (near t i ^ 2) := by
    have hwhole := (periodicDyadicCoefficientPower_mono_region (p i) (Set.subset_univ (R.slot t i))
      (periodicDyadicGaussianIsometry (u i j))).trans (hFull i j)
    cases t
    · by_cases hi : i = 2
      · subst i
        simpa only [near, Bool.false_eq_true, if_false, if_pos rfl, huV, hv] using
          (periodicDyadicCoefficientPower_mono_region 0 hexterior (periodicDyadicGaussianIsometry (v j))).trans (hsuppress j)
      · simpa only [near, Bool.false_eq_true, if_false, if_neg hi, full] using hwhole
    · by_cases hi : i = r
      · subst i
        simpa only [near, if_pos rfl, huR, Pi.sub_apply, hr] using
          (periodicDyadicCoefficientPower_mono_region 2 hcore (periodicDyadicGaussianIsometry (f j - v j))).trans (hretain j)
      · simpa only [near, if_pos rfl, if_neg hi, full] using hwhole
  let b : PeriodicConvectionCollarBudget R u := {
    near := near
    full := full
    near_nonneg := fun t i => by dsimp only [near]; split <;> split <;> exact mul_nonneg (by assumption) (hM _)
    full_nonneg := fun i => mul_nonneg hG (hM _)
    near_power := hNear
    full_power := hFull
  }
  refine ⟨b, fun C₀ C m => ?_⟩
  cases first <;> simp [b, PeriodicConvectionCollarBudget.error, near, full, p, periodicConvectionAnalysisWeight, r] <;> ring

set_option maxHeartbeats 1150000 in
/-- Localized work with one small input in the core and a small test field
    in the exterior. The finite coordinate and shell sums preserve these
    small factors. -/
theorem exists_re_periodicConvectionWork_localized_sub_transition_le_of_projection (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ n, -n ∈ E ↔ n ∈ E) → ∃ S : Finset ℕ,
      ∀ (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      (∀ k x q, a (k, (x, -q)) = a (k, (x, q))) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ E, c n = 0) →
      (∀ n, c (-n) = conjugateVelocity (c n)) → (∀ n, waveDot n (c n) = 0) →
      let vModes := periodicDyadicLerayLocalizedModes E a ha ha₁ c
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let u₁ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![f - v, f, v]
      let u₂ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![v, f - v, v]
      ∀ {L G α β : ℝ}, 0 ≤ L → 0 ≤ G → 0 ≤ α → 0 ≤ β →
      ∀ (R₁ R₂ : PeriodicConvectionCollarRegions L) (core exterior : Set Phase) (M : ℕ → ℝ), (∀ p, 0 ≤ M p) →
      R₁.slot true 0 ⊆ core → R₂.slot true 1 ⊆ core → R₁.slot false 2 ⊆ exterior → R₂.slot false 2 ⊆ exterior →
      (∀ p : ℕ, p ≤ 2 → ∀ j,
        periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
        periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
        periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j - v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2)) →
      (∀ j, periodicDyadicCoefficientPower 2 core (periodicDyadicGaussianIsometry (f j - v j)) ≤
        ENNReal.ofReal ((α * M 2) ^ 2)) →
      (∀ j, periodicDyadicCoefficientPower 0 exterior (periodicDyadicGaussianIsometry (v j)) ≤
        ENNReal.ofReal ((β * M 0) ^ 2)) →
      |(periodicConvectionWork E c c vModes).re - (R₁.transitionSum S u₁ + R₂.transitionSum S u₂).re| ≤
        2 * (C₀ * G ^ 2 * (α + β) + (C / (1 + L) ^ m) * G ^ 3) * M 2 ^ 2 * M 0 := by
  obtain ⟨C₀, hC₀, C, hC, h⟩ := exists_re_periodicConvectionWork_localized_sub_transition_le m
  refine ⟨C₀, hC₀, C, hC, ?_⟩
  intro E hE₀ hER
  obtain ⟨S, hS⟩ := h E hE₀ hER
  refine ⟨S, ?_⟩
  intro a ha ha₁ haR c hc hcR hsol vModes f v u₁ u₂ L G α β hL hG hα hβ R₁ R₂ core exterior M hM
    hR₁ hR₂ hA₁ hA₂ hglobal hretain hsuppress
  obtain ⟨b₁, hb₁⟩ := exists_mixedCollarBudget R₁ f v true M hM hG hα hβ core exterior hR₁ hA₁ hglobal hretain hsuppress
  obtain ⟨b₂, hb₂⟩ := exists_mixedCollarBudget R₂ f v false M hM hG hα hβ core exterior hR₂ hA₂ hglobal hretain hsuppress
  calc
    _ ≤ b₁.error C₀ C m + b₂.error C₀ C m := hS a ha ha₁ haR c hc hcR hsol hL R₁ R₂ b₁ b₂
    _ = _ := by rw [hb₁, hb₂]; ring

private theorem projected_power_mul_le {X : ℝ≥0∞} {T M B : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M)
    (hB : Real.sqrt 3 * T ≤ B) (hX : X ≤ ENNReal.ofReal (M ^ 2)) :
    3 * ENNReal.ofReal T ^ (2 : ℕ) * X ≤ ENNReal.ofReal ((B * M) ^ 2) := by
  calc
    _ ≤ (3 : ℝ≥0∞) * ENNReal.ofReal T ^ (2 : ℕ) * ENNReal.ofReal (M ^ 2) := mul_le_mul_right hX _
    _ = ENNReal.ofReal ((Real.sqrt 3 * T * M) ^ 2) := by
      rw [← ENNReal.ofReal_pow hT, ← (show ENNReal.ofReal (3 : ℝ) = 3 by norm_num),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ← ENNReal.ofReal_mul (mul_nonneg (by norm_num) (sq_nonneg T))]
      congr 1
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right hB hM) _)

set_option maxHeartbeats 1700000 in
/-- In the localized finite-section energy identity, a paired soft-union
    mask yields exponential core and exterior errors plus the off-relation
    tail after subtracting the two signed transition forms. The source
    norms bound the original velocity's coefficient powers. -/
theorem exists_re_periodicConvectionWork_paired_sub_transition_le (m : ℕ) :
    ∃ C₀ ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ P₀ ≥ (0 : ℝ), ∃ P ≥ (0 : ℝ), ∃ G ≥ (0 : ℝ),
    ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E), (∀ n, -n ∈ E ↔ n ∈ E) → ∃ S : Finset ℕ,
      ∀ {ι : Type*} (K : Finset ℤ) (D : Finset WaveVector), D ⊆ E →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → (PacketTorus × WaveVector) → ℝ)
      {A L cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 0 < L → ∀ {N : ℕ},
      (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ N) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase),
      MeasurableSet core → MeasurableSet exterior →
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (N : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      ∀ c : WaveVector → ComplexVelocity, (∀ n ∉ D, c n = 0) →
      (∀ n, c (-n) = conjugateVelocity (c n)) → (∀ n, waveDot n (c n) = 0) →
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let vModes := periodicDyadicLerayLocalizedModes E a ha ha₁ c
      let f := periodicSolenoidalSectionSignal E hE₀ c
      let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c
      let u₁ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![f - v, f, v]
      let u₂ : Fin 3 → Fin 3 → PeriodicMeanZeroL2 := ![v, f - v, v]
      ∀ (R₁ R₂ : PeriodicConvectionCollarRegions L) (M : ℕ → ℝ), (∀ p, 0 ≤ M p) →
      (∀ p, p ≤ 2 → ∑ j : Fin 3, periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) ≤
        ENNReal.ofReal (M p ^ 2)) →
      R₁.slot true 0 ⊆ core → R₂.slot true 1 ⊆ core → R₁.slot false 2 ⊆ exterior → R₂.slot false 2 ⊆ exterior →
      let α := Real.sqrt 3 * 4 * (P₀ * Real.exp (-(A * Real.exp (-cIn))) + P / L ^ m)
      let β := Real.sqrt 3 * (P₀ * Real.exp (-(cOut * A)) + P / L ^ m)
      |(periodicConvectionWork E c c vModes).re - (R₁.transitionSum S u₁ + R₂.transitionSum S u₂).re| ≤
        2 * (C₀ * G ^ 2 * (α + β) + (C / (1 + L) ^ m) * G ^ 3) * M 2 ^ 2 * M 0 := by
  obtain ⟨C₀, hC₀, C, hC, hWork⟩ := exists_re_periodicConvectionWork_localized_sub_transition_le_of_projection m
  obtain ⟨P₀, hP₀, P, hP, hpaired⟩ := periodicDyadicCoefficientPower_pairedLerayLocalized_regions_le m
  obtain ⟨U₀, hU₀, U, hU, hwhole⟩ := periodicDyadicCoefficientPower_lerayLocalized_regions_le 0
  let G := 1 + Real.sqrt 3 * 4 * (U₀ + U)
  have hG : 0 ≤ G := by positivity
  have hG₁ : 1 ≤ G := le_add_of_nonneg_right (by positivity)
  refine ⟨C₀, hC₀, C, hC, P₀, hP₀, P, hP, G, hG, ?_⟩
  intro E hE₀ hER
  obtain ⟨S, hS⟩ := hWork E hE₀ hER
  refine ⟨S, ?_⟩
  intro ι K D hDE hE hcover H ρ A L cIn cOut hA hL N hcount hρ core exterior hcore hexterior hinner houter
    c hc hcR hsol a ha ha₁ vModes f v u₁ u₂ R₁ R₂ M hM hMpower hR₁ hR₂ hA₁ hA₂ α β
  have ha₀ (w : Phase) : 0 ≤ a w := (periodicPairedSoftUnionMask_bounds K H ρ hA w).1
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a (k, z) = 0 := if_neg hk
  have hcE (n : WaveVector) (hn : n ∉ E) : c n = 0 := hc n (fun h => hn (hDE h))
  have hglobal (p : ℕ) (hp : p ≤ 2) (j : Fin 3) :
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) ∧
      periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j - v j)) ≤ ENNReal.ofReal ((G * M p) ^ 2) := by
    have hg : Real.sqrt 3 * (2 : ℝ) ^ p * (U₀ + U) ≤ G := by
      have hpow : (2 : ℝ) ^ p ≤ 4 := (pow_le_pow_right₀ (by norm_num) hp).trans_eq (by norm_num)
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg (3 : ℝ))) (add_nonneg hU₀ hU)
      exact h.trans (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1))
    have hm := hwhole p K E D hE₀ hDE hE hcover univ univ MeasurableSet.univ MeasurableSet.univ
      (L := 1) (δIn := 1) (δOut := 1) (by norm_num) zero_le_one zero_le_one a ha ha₀ ha₁ haK
      (fun _ _ w _ _ _ _ => sub_le_self 1 (ha₀ w)) (fun _ _ w _ _ _ => (le_abs_self _).trans (ha₁ w)) c hc hsol j
    simp only [pow_zero, div_one, mul_one] at hm
    refine ⟨?_, hm.2.trans ?_, hm.1.trans ?_⟩
    · have hsrc : periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f j)) ≤ ENNReal.ofReal (M p ^ 2) :=
        (Finset.single_le_sum (fun l _ => zero_le _) (Finset.mem_univ j)).trans (hMpower p hp)
      exact hsrc.trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hM p)
        (le_mul_of_one_le_left (hM p) hG₁) _))
    · exact projected_power_mul_le (by positivity) (hM p) (by simpa only [mul_assoc] using hg) (hMpower p hp)
    · exact projected_power_mul_le (by positivity) (hM p) (by simpa only [mul_assoc] using hg) (hMpower p hp)
  have hretain (j : Fin 3) : periodicDyadicCoefficientPower 2 core (periodicDyadicGaussianIsometry (f j - v j)) ≤
      ENNReal.ofReal ((α * M 2) ^ 2) := by
    have hp := (hpaired 2 K E D hE₀ hDE hE hcover H ρ hA hL hcount hρ core exterior hcore hexterior
      hinner houter c hc hsol j).1
    simp only [show (2 : ℝ) ^ (2 : ℕ) = 4 by norm_num] at hp
    exact hp.trans (projected_power_mul_le (by positivity) (hM 2) (by simp only [α, mul_assoc, le_rfl]) (hMpower 2 le_rfl))
  have hsuppress (j : Fin 3) : periodicDyadicCoefficientPower 0 exterior (periodicDyadicGaussianIsometry (v j)) ≤
      ENNReal.ofReal ((β * M 0) ^ 2) := by
    have hp := (hpaired 0 K E D hE₀ hDE hE hcover H ρ hA hL hcount hρ core exterior hcore hexterior
      hinner houter c hc hsol j).2
    simp only [pow_zero, one_mul] at hp
    exact hp.trans (projected_power_mul_le (by positivity) (hM 0) le_rfl (hMpower 0 (by decide)))
  exact hS a ha ha₁ (periodicPairedSoftUnionMask_reflect K H ρ A L) c hcE hcR hsol hL.le hG (by positivity) (by positivity)
    R₁ R₂ core exterior M hM hR₁ hR₂ hA₁ hA₂ hglobal hretain hsuppress

/-- A pointwise collar bound with two weighted input norms and one energy
    norm integrates on a time block by using one input supremum and
    Cauchy--Schwarz on the other two factors. -/
theorem abs_integral_convection_sub_transition_le (μ : Measure ℝ)
    (work transition M₂ M₀ : ℝ → ℝ) {ε A B D : ℝ}
    (hε : 0 ≤ ε) (hA : 0 ≤ A) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hw : Integrable work μ) (ht : Integrable transition μ)
    (hM₂ : MemLp M₂ 2 μ) (hM₀ : MemLp M₀ 2 μ)
    (hM₂₀ : ∀ᵐ t ∂μ, 0 ≤ M₂ t) (hM₀₀ : ∀ᵐ t ∂μ, 0 ≤ M₀ t)
    (hmax : ∀ᵐ t ∂μ, M₂ t ≤ A)
    (h₂ : (∫ t, M₂ t ^ 2 ∂μ) ≤ B ^ 2) (h₀ : (∫ t, M₀ t ^ 2 ∂μ) ≤ D ^ 2)
    (hpoint : ∀ᵐ t ∂μ, |work t - transition t| ≤ ε * M₂ t ^ 2 * M₀ t) :
    |(∫ t, work t ∂μ) - ∫ t, transition t ∂μ| ≤ ε * A * B * D := by
  have hp : ∀ᵐ t ∂μ, |work t - transition t| ≤ (ε * A) * (M₂ t * M₀ t) := by
    filter_upwards [hpoint, hmax, hM₂₀, hM₀₀] with t ht' hm₂ hn₂ hn₀
    calc
      _ ≤ ε * M₂ t ^ 2 * M₀ t := ht'
      _ = ε * (M₂ t * (M₂ t * M₀ t)) := by ring
      _ ≤ ε * (A * (M₂ t * M₀ t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hm₂ (mul_nonneg hn₂ hn₀)) hε
      _ = _ := by ring
  have hprod : Integrable (fun t => M₂ t * M₀ t) μ := hM₂.integrable_mul hM₀
  have hM₂' : MemLp M₂ (ENNReal.ofReal 2) μ := by simpa using hM₂
  have hM₀' : MemLp M₀ (ENNReal.ofReal 2) μ := by simpa using hM₀
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two hM₂₀ hM₀₀ hM₂' hM₀'
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hcs
  have hcs' : (∫ t, M₂ t * M₀ t ∂μ) ≤ B * D := hcs.trans (mul_le_mul
    ((Real.sqrt_le_sqrt h₂).trans_eq (Real.sqrt_sq hB)) ((Real.sqrt_le_sqrt h₀).trans_eq (Real.sqrt_sq hD))
    (Real.sqrt_nonneg _) hB)
  rw [← integral_sub hw ht]
  calc
    _ ≤ ∫ t, |work t - transition t| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ t, (ε * A) * (M₂ t * M₀ t) ∂μ := integral_mono_ae (hw.sub ht).abs (hprod.const_mul _) hp
    _ = (ε * A) * ∫ t, M₂ t * M₀ t ∂μ := integral_const_mul _ _
    _ ≤ (ε * A) * (B * D) := mul_le_mul_of_nonneg_left hcs' (mul_nonneg hε hA)
    _ = _ := by ring

end NavierStokes
