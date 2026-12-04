import PeriodicTiltedConvectionCharge
import PeriodicConvectionWorkBounds

open Filter MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace

namespace NavierStokes

private theorem periodicConvectionWork_eq_outputPairing (D : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) :
    periodicConvectionWork D a b v = fourierOutputPairing D (fullProjectedConvection a b) v := by
  simp only [periodicConvectionWork, fourierOutputPairing, inner_periodicModeSynthesis_eq_modePairing]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _

private theorem periodicConvectionWork_eq_restricted_receiver (D O : Finset WaveVector) (hO : O ⊆ D)
    (a b c : WaveVector → ComplexVelocity) :
    periodicConvectionWork D a b (fun n => if n ∈ O then c n else 0) =
      fourierOutputPairing O (fullProjectedConvection a b) c := by
  rw [periodicConvectionWork_eq_outputPairing]
  unfold fourierOutputPairing
  rw [← Finset.sum_subset (f := fun k => ∑ i : Fin 3, fullProjectedConvection a b k i *
    conj ((if k ∈ O then c k else 0) i)) hO]
  · exact Finset.sum_congr rfl fun k hk => by simp only [if_pos hk]
  · intro k _ hk
    simp [hk]

private theorem fullProjectedConvection_zero_first (a : WaveVector → ComplexVelocity) (k : WaveVector) :
    fullProjectedConvection 0 a k = 0 := by
  simp [fullProjectedConvection, convectionSummand]

private theorem fullProjectedConvection_zero_second (a : WaveVector → ComplexVelocity) (k : WaveVector) :
    fullProjectedConvection a 0 k = 0 := by
  simp [fullProjectedConvection, convectionSummand]

private theorem periodicConvectionWork_split_both (D : Finset WaveVector)
    (f low v : WaveVector → ComplexVelocity) (hf : Summable (fun k => ‖f k‖))
    (hl : Summable (fun k => ‖low k‖)) :
    let high := f - low
    periodicConvectionWork D f f v = periodicConvectionWork D low low v +
      (periodicConvectionWork D high low v + periodicConvectionWork D low high v +
        periodicConvectionWork D high high v) := by
  intro high
  have hSplit : fullProjectedConvection f f = fullProjectedConvection low low +
      (fullProjectedConvection high low + fullProjectedConvection low high + fullProjectedConvection high high) := by
    funext k
    simpa only [high, Pi.add_apply, sub_self, fullProjectedConvection_zero_first,
      fullProjectedConvection_zero_second, zero_add, add_zero] using
      (fullProjectedConvection_section_core_split hf hf hl k)
  simp_rw [periodicConvectionWork_eq_outputPairing]
  rw [hSplit, fourierOutputPairing_add, fourierOutputPairing_add, fourierOutputPairing_add]

private theorem periodicConvectionWork_lowLow_eq_zero {D O : Finset WaveVector} (hO : O ⊆ D)
    {L : ℝ} (f c : WaveVector → ComplexVelocity) (hf : ∀ k, L < frequencyMagnitude k → f k = 0)
    (hgap : ∀ k ∈ O, 2 * L < frequencyMagnitude k) :
    periodicConvectionWork D f f (fun n => if n ∈ O then c n else 0) = 0 := by
  rw [periodicConvectionWork_eq_restricted_receiver D O hO]
  have hzero (k : WaveVector) (hk : k ∈ O) : fullProjectedConvection f f k = 0 := by
    have hterm (m : WaveVector) : convectionSummand k f f m = 0 := by
      by_cases hm : L < frequencyMagnitude m
      · simp [convectionSummand, hf m hm]
      · have htri := frequencyMagnitude_add_le m (k - m)
        rw [show m + (k - m) = k by abel] at htri
        have hL : L < frequencyMagnitude (k - m) := by linarith only [hgap k hk, le_of_not_gt hm, htri]
        simp [convectionSummand, hf (k - m) hL]
    simp [fullProjectedConvection, hterm]
  unfold fourierOutputPairing
  exact Finset.sum_eq_zero fun k hk => by simp [hzero k hk]

private theorem periodicConvectionWork_boundary_receiver {D : Finset WaveVector} {a L : ℝ}
    (low v s : WaveVector → ComplexVelocity) (hLow : ∀ k, L < frequencyMagnitude k → low k = 0)
    (hBand : ∀ k, v k ≠ 0 → a < frequencyMagnitude k ∧ frequencyMagnitude k < 4 * a)
    (hs : ∀ k, s k ≠ 0 → ¬ (a < frequencyMagnitude k ∧ frequencyMagnitude k < 4 * a)) :
    let strip (k : WaveVector) :=
      (a - L < frequencyMagnitude k ∧ frequencyMagnitude k ≤ a) ∨
      (4 * a ≤ frequencyMagnitude k ∧ frequencyMagnitude k < 4 * a + L)
    periodicConvectionWork D low v s =
      periodicConvectionWork D low v (fun k => if strip k then s k else 0) := by
  classical
  intro strip
  have hraw (k : WaveVector) (hk : ¬ strip k) (hs' : s k ≠ 0) : fullProjectedConvection low v k = 0 := by
    have hOutside : frequencyMagnitude k ≤ a - L ∨ 4 * a + L ≤ frequencyMagnitude k := by
      by_contra! h
      have hEdge : frequencyMagnitude k ≤ a ∨ 4 * a ≤ frequencyMagnitude k := by
        by_contra! he
        exact hs k hs' he
      rcases hEdge with he | he
      · exact hk (Or.inl ⟨h.1, he⟩)
      · exact hk (Or.inr ⟨he, h.2⟩)
    have hterm (m : WaveVector) : convectionSummand k low v m = 0 := by
      by_cases hm : L < frequencyMagnitude m
      · simp [convectionSummand, hLow m hm]
      by_cases hv : v (k - m) = 0
      · simp [convectionSummand, hv]
      have hmid := hBand (k - m) hv
      have htri₁ := frequencyMagnitude_sub_le k m
      have htri₂ := frequencyMagnitude_add_le m (k - m)
      rw [show m + (k - m) = k by abel] at htri₂
      rcases hOutside with h | h <;> linarith only [h, hmid.1, hmid.2, le_of_not_gt hm, htri₁, htri₂]
    simp [fullProjectedConvection, hterm]
  rw [periodicConvectionWork_eq_outputPairing, periodicConvectionWork_eq_outputPairing]
  unfold fourierOutputPairing
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : strip k
  · simp only [if_pos hk]
  · by_cases hz : s k = 0
    · simp [hz, hk]
    · simp [hraw k hk hz, hk]

/-- On the actual winning hard section, transport within the section
    cancels. Below the upper input cutoff, a signed charge must come from
    strain by the low velocity, transport across one of the two shell edges,
    or the two retained high inputs. -/
theorem SolvesOn.tiltedCrossing_finiteSource_alternative
    {T ν r t θ b L : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht : t ∈ Ioo 0 T) (hrt : r < t) (hθ : 0 ≤ θ) {K j : ℤ} (hK : 0 ≤ K) (hj : K ≤ j)
    (hL : 0 ≤ L) (hLow : 2 * L ≤ periodicDyadicScale j)
    (hb : b ≤ (ν / (2 * (periodicTiltedFarInputConstant + 1))) ^ 2)
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b)
    (hBefore : ∀ q ∈ Ico r t, periodicTiltedH3BandEnergy u θ K j q < b) :
    let w (x : Space) := u (x, t)
    let c := velocityFourierCoeff w
    let O := periodicDyadicBandModes j
    let a := periodicDyadicScale j
    let e := ∑ k ∈ O, velocityModeEnergy w k
    let D := annularCutoffModes (8 * a)
    let f := annularCutoffVelocityModes (8 * a) u t
    let low := annularCutoffVelocityModes L u t
    let high := f - low
    let v (k : WaveVector) := if k ∈ O then c k else 0
    let edge (k : WaveVector) := if
      (a - L < frequencyMagnitude k ∧ frequencyMagnitude k ≤ a) ∨
        (4 * a ≤ frequencyMagnitude k ∧ frequencyMagnitude k < 4 * a + L)
      then (high - v) k else 0
    let debit := (ν / 6) * (a ^ 2 * e)
    debit ≤ -(periodicConvectionWork D high low v).re ∨
      debit ≤ (periodicConvectionWork D low v edge).re ∨
      debit ≤ -(periodicConvectionWork D high high v).re := by
  classical
  intro w c O a e D f low high v edge debit
  have ha : 0 < a := periodicDyadicScale_pos j
  have hw := hu.smoothPeriodicSolenoidal_slice ⟨ht.1.le, ht.2⟩
  let cut (S : Finset WaveVector) (k : WaveVector) := if k ∈ S then c k else 0
  let D₀ := annularCutoffModes L
  have hO : O ⊆ D := fun k hk => mem_annularCutoffModes.mpr
    ⟨fun h => periodicDyadicBandModes_zero_notMem j (h ▸ hk), by
      have h := (mem_periodicDyadicBandModes.mp hk).2.le
      linarith only [h, ha]⟩
  have hD₀ : D₀ ⊆ D := by
    intro k hk
    obtain ⟨hk₀, hkL⟩ := mem_annularCutoffModes.mp hk
    exact mem_annularCutoffModes.mpr ⟨hk₀, by linarith only [hkL, hLow, hL, ha]⟩
  have hCut (S : Finset WaveVector) (hS : S ⊆ D) (k : WaveVector) (hk : k ∉ D) : cut S k = 0 :=
    if_neg (fun h => hk (hS h))
  have hCutR (S : Finset WaveVector) (hS : ∀ k, -k ∈ S ↔ k ∈ S) (k : WaveVector) :
      cut S (-k) = conjugateVelocity (cut S k) := by
    by_cases hk : k ∈ S
    · simpa only [cut, if_pos hk, if_pos ((hS k).mpr hk)] using velocityFourierCoeff_hermitian hw k
    · simp [cut, hk, hS k]
  have hCutD (S : Finset WaveVector) (k : WaveVector) : waveDot k (cut S k) = 0 := by
    by_cases hk : k ∈ S
    · rw [show cut S k = c k from if_pos hk]
      exact velocityFourierCoeff_solenoidal hw k
    · simp [cut, hk]
  have hSym (R : ℝ) (k : WaveVector) : -k ∈ annularCutoffModes R ↔ k ∈ annularCutoffModes R := by
    simp [mem_annularCutoffModes, frequencyMagnitude_neg]
  have hSymO (k : WaveVector) : -k ∈ O ↔ k ∈ O := by
    simp [O, mem_periodicDyadicBandModes, frequencyMagnitude_neg]
  have hLowR : ∀ k, low (-k) = conjugateVelocity (low k) := hCutR D₀ (hSym L)
  have hHighR (k : WaveVector) : high (-k) = conjugateVelocity (high k) := by
    change (cut D (-k) - cut D₀ (-k)) = conjugateVelocity (cut D k - cut D₀ k)
    simp [hCutR D (hSym (8 * a)), hCutR D₀ (hSym L)]
  have hHighD (k : WaveVector) : waveDot k (high k) = 0 := by
    change waveDot k (cut D k - cut D₀ k) = 0
    rw [waveDot_sub_value, hCutD, hCutD, sub_self]
  have hHigh₀ (k : WaveVector) (hk : k ∉ D) : high k = 0 := by
    change cut D k - cut D₀ k = 0
    rw [hCut D Subset.rfl k hk, hCut D₀ hD₀ k hk, sub_zero]
  obtain ⟨hBoundary, _, _⟩ := re_periodicConvectionWork_floor_split D v low high
    (hCut O hO) (hCut D₀ hD₀) hHigh₀ (hCutR O hSymO) hLowR hHighR (hCutD O) (hCutD D₀) hHighD
  have hLow₀ (k : WaveVector) (hk : L < frequencyMagnitude k) : low k = 0 :=
    if_neg (fun h => hk.not_ge (mem_annularCutoffModes.mp h).2)
  have hLowLow : periodicConvectionWork D low low v = 0 :=
    periodicConvectionWork_lowLow_eq_zero hO low c hLow₀
      (fun k hk => hLow.trans_lt (mem_periodicDyadicBandModes.mp hk).1)
  have hStrip : periodicConvectionWork D low v (high - v) = periodicConvectionWork D low v edge := by
    apply periodicConvectionWork_boundary_receiver low v (high - v) hLow₀
    · intro k hk
      apply mem_periodicDyadicBandModes.mp
      exact not_not.mp (fun hn => hk (if_neg hn))
    · intro k hs hinside
      have hk : k ∈ O := mem_periodicDyadicBandModes.mpr hinside
      have hkD : k ∈ D := hO hk
      have hLo : L < frequencyMagnitude k := by linarith only [hLow, hL, hinside.1]
      apply hs
      change ((cut D k - low k) - cut O k) = 0
      rw [hLow₀ k hLo]
      simp [cut, hk, hkD]
  have hs (S : Finset WaveVector) : Summable (fun k => ‖cut S k‖) :=
    summable_of_ne_finset_zero (s := S) fun k hk => by simp [cut, hk]
  have hSplit := periodicConvectionWork_split_both D f low v (hs D) (hs D₀)
  have hCharge := hu.signed_finiteInputConvection_ge_of_tiltedCrossing hν hmean ht hrt hθ hK hj hb hHit hCap hBefore
  change (ν / 2) * (a ^ 2 * e) ≤ -(fourierOutputPairing O (fullProjectedConvection f f) c).re at hCharge
  rw [← periodicConvectionWork_eq_restricted_receiver D O hO f f c] at hCharge
  change (ν / 2) * (a ^ 2 * e) ≤ -(periodicConvectionWork D f f v).re at hCharge
  rw [hSplit, hLowLow, zero_add, Complex.add_re, Complex.add_re, hBoundary, hStrip] at hCharge
  by_contra! h
  dsimp only [debit] at h
  linarith only [hCharge, h.1, h.2.1, h.2.2]

#print axioms SolvesOn.tiltedCrossing_finiteSource_alternative

end NavierStokes

