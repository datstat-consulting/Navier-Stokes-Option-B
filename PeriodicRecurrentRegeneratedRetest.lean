import PeriodicRecurrentRegeneratedHull
import PeriodicRecurrentBlockBudget
import PeriodicSignedTransitionQueue

/-!
# Signed retesting of the regenerated recurrent hull

The enlarged shell set stays fixed during the retest. The signed test of
the current mask either pays at its first crossing, finds a cluster with
a center outside the analysis shells, or inserts the recorded cluster
in the common finite universe and retests the new mask.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

private noncomputable def meanZeroFourierMode (n : WaveVector) : PeriodicMeanZeroL2 := by
  classical
  exact if h : n = 0 then 0 else ⟨UnitAddTorus.mFourierBasis n, (mem_periodicMeanZero _).mpr (by
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply]
    simp [Ne.symm h])⟩

private theorem coe_meanZeroFourierMode {n : WaveVector} (hn : n ≠ 0) :
    (meanZeroFourierMode n : PeriodicSignalL2) = UnitAddTorus.mFourierBasis n := by
  simp [meanZeroFourierMode, hn]

private noncomputable def periodicFourierModesDeficit (a : PeriodicFramePhase → ℝ) (S : Finset WaveVector) : ℝ :=
  ∑ n ∈ S, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (meanZeroFourierMode n) z‖ ^ 2
    ∂periodicMultiscaleMeasure

/-- Choose one amplitude for the marked Fourier modes across a finite
    family of hull states. The summed deficit has a single tolerance. -/
private theorem exists_pairedSoftUnion_amplitude_retains_markedModes {ι γ : Type*}
    (states : Finset γ) (K : Finset ℤ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (H : γ → ℤ → Finset ι) (S : γ → Finset WaveVector)
    (ρ : ℤ → ι → PacketTorus × WaveVector → ℝ) (L : ℝ)
    (hρ : ∀ x ∈ states, ∀ k ∈ K, ∀ j ∈ H x k, Measurable (ρ k j))
    (hS : ∀ x ∈ states, S x ⊆ E)
    (hcover : ∀ x ∈ states, ∀ n ∈ S x, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K ∧ (H x k).Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ x ∈ states,
      periodicFourierModesDeficit (periodicPairedSoftUnionMask K (H x) ρ A L) (S x) ≤ ε := by
  classical
  let δ := ε / ((E.card : ℝ) + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hstate (x : γ) (hx : x ∈ states) : ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀,
      periodicFourierModesDeficit (periodicPairedSoftUnionMask K (H x) ρ A L) (S x) ≤ ε := by
    let Kx := K.filter fun k => (H x k).Nonempty
    let g (n : WaveVector) := periodicDyadicGaussianIsometry (meanZeroFourierMode n)
    have hKx : Kx ⊆ K := Finset.filter_subset _ _
    have hg (n : WaveVector) (hn : n ∈ S x) :
        ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ Kx → g n z = 0 := by
      have hn₀ : n ≠ 0 := fun h => hE₀ (hS x hx (h ▸ hn))
      have hsingle : (0 : WaveVector) ∉ ({n} : Finset WaveVector) := by simpa using Ne.symm hn₀
      have hCov (m : WaveVector) (hm : m ∈ ({n} : Finset WaveVector)) (k : ℤ)
          (hk : m ∈ periodicDyadicBandModes k) : k ∈ Kx := by
        rw [Finset.mem_singleton.mp hm] at hk
        exact Finset.mem_filter.mpr (hcover x hx n hn k hk)
      have hplane : (meanZeroFourierMode n : PeriodicSignalL2) = periodicModeSynthesis {n} (fun _ => 1) := by
        rw [coe_meanZeroFourierMode hn₀]
        simp [periodicModeSynthesis]
      have heq : meanZeroFourierMode n = ⟨periodicModeSynthesis {n} (fun _ => 1),
          (mem_periodicMeanZero _).mpr (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hsingle])⟩ :=
        Subtype.ext hplane
      simpa only [g, heq] using
        periodicDyadicGaussianIsometry_ae_eq_zero_off_cover Kx {n} hsingle hCov (fun _ => 1)
    obtain ⟨A₀, hA₀, hamp⟩ := exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients Kx (H x) ρ L
      (fun k hk => hρ x hx k (hKx hk)) (fun k hk => (Finset.mem_filter.mp hk).2) (S x) g hg hδ
    refine ⟨A₀, hA₀, fun A hA => ?_⟩
    have hcard : ((S x).card : ℝ) ≤ E.card := by exact_mod_cast Finset.card_le_card (hS x hx)
    calc
      _ ≤ ∑ _ ∈ S x, δ := Finset.sum_le_sum fun n hn =>
        hamp K hKx (H x) (fun _ _ => Finset.Subset.rfl) (hρ x hx) A hA n hn
      _ = ((S x).card : ℝ) * δ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((E.card : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (hcard.trans (le_add_of_nonneg_right zero_le_one)) hδ.le
      _ = ε := mul_div_cancel₀ _ (ne_of_gt (by positivity))
  have hlarge (x : γ) (hx : x ∈ states) : ∀ᶠ A₀ : ℝ in atTop, ∀ A ≥ A₀,
      periodicFourierModesDeficit (periodicPairedSoftUnionMask K (H x) ρ A L) (S x) ≤ ε := by
    obtain ⟨A₀, _, h⟩ := hstate x hx
    exact (eventually_ge_atTop A₀).mono fun a ha A hA => h A (ha.trans hA)
  obtain ⟨A₀, hA₀, hall⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((Finset.eventually_all states).mpr hlarge)).exists
  exact ⟨A₀, hA₀, fun A hA x hx => hall x hx A hA⟩

private theorem sum_sq_periodicModeFunctional_le_of_mask_deficit
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (ha₀ : ∀ z, 0 ≤ a z)
    (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S) (f : PeriodicMeanZeroL2) {ε : ℝ}
    (hε : periodicFourierModesDeficit a S ≤ ε) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    (∑ n ∈ S, ‖periodicModeFunctional n (f : PeriodicSignalL2)‖ ^ 2) ≤
      2 * (⟪Q (f : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ).re + 2 * ε * ‖f‖ ^ 2 := by
  intro Q
  let V := periodicDyadicGaussianIsometry
  let Q₀ := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁
  have hQ : Q.adjoint = Q := periodicAmbientAntiWick_adjoint_eq
    (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
  have hquad : ‖Q (f : PeriodicSignalL2)‖ ^ 2 ≤ (⟪Q (f : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ).re := by
    unfold Q periodicDyadicAmbientAntiWick
    rw [periodicAmbientAntiWick_apply_meanZero]
    exact @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁ ha₀ f
  let e (n : WaveVector) := UnitAddTorus.mFourierBasis n
  let defect (n : WaveVector) := ‖e n - Q (e n)‖ ^ 2
  have hdef : (∑ n ∈ S, defect n) ≤ ε := by
    refine (Finset.sum_le_sum fun n hn => ?_).trans hε
    have hn₀ : n ≠ 0 := fun h => hS₀ (h ▸ hn)
    have h := @norm_sq_antiWick_sub_apply_le PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      V (a := a) (b := fun _ => 1) ha measurable_const ha₁ (fun _ => by norm_num) (meanZeroFourierMode n)
    rw [@antiWick_one PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V] at h
    change ‖meanZeroFourierMode n - Q₀ (meanZeroFourierMode n)‖ ^ 2 ≤ _ at h
    change ‖(meanZeroFourierMode n : PeriodicSignalL2) -
      (Q₀ (meanZeroFourierMode n) : PeriodicSignalL2)‖ ^ 2 ≤ _ at h
    have hmaskMode : Q (meanZeroFourierMode n) = (Q₀ (meanZeroFourierMode n) : PeriodicSignalL2) :=
      periodicAmbientAntiWick_apply_meanZero (fun k => periodicGaussianWindow (periodicDyadicScale k))
        periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
        (fun _ hk => tsum_periodicDyadicBandWeight_eq_one hk) a ha ha₁ (meanZeroFourierMode n)
    rw [← hmaskMode, coe_meanZeroFourierMode hn₀] at h
    exact h
  have hpoint (n : WaveVector) : ‖periodicModeFunctional n (f : PeriodicSignalL2)‖ ^ 2 ≤
      2 * ‖periodicModeFunctional n (Q (f : PeriodicSignalL2))‖ ^ 2 + 2 * defect n * ‖f‖ ^ 2 := by
    have hp : ⟪e n, Q (f : PeriodicSignalL2)⟫_ℂ = ⟪Q (e n), (f : PeriodicSignalL2)⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQ]
    have hpair : ⟪e n, (f : PeriodicSignalL2)⟫_ℂ =
        ⟪e n, Q (f : PeriodicSignalL2)⟫_ℂ + ⟪e n - Q (e n), (f : PeriodicSignalL2)⟫_ℂ := by
      rw [hp, inner_sub_left]
      ring
    simp only [periodicModeFunctional_apply, mFourierCoeff_eq_inner_basis]
    change ‖⟪e n, (f : PeriodicSignalL2)⟫_ℂ‖ ^ 2 ≤ _
    rw [hpair]
    calc
      _ ≤ (‖⟪e n, Q (f : PeriodicSignalL2)⟫_ℂ‖ + ‖e n - Q (e n)‖ * ‖f‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le _ _).trans
          (add_le_add le_rfl (norm_inner_le_norm _ _))) 2
      _ ≤ _ := by
        have hsq := sq_nonneg (‖⟪e n, Q (f : PeriodicSignalL2)⟫_ℂ‖ - ‖e n - Q (e n)‖ * ‖f‖)
        dsimp only [defect, e] at hsq ⊢
        nlinarith only [hsq]
  calc
    _ ≤ ∑ n ∈ S, (2 * ‖periodicModeFunctional n (Q (f : PeriodicSignalL2))‖ ^ 2 + 2 * defect n * ‖f‖ ^ 2) :=
      Finset.sum_le_sum fun n _ => hpoint n
    _ = 2 * (∑ n ∈ S, ‖periodicModeFunctional n (Q (f : PeriodicSignalL2))‖ ^ 2) +
        2 * (∑ n ∈ S, defect n) * ‖f‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
      ((sum_norm_sq_periodicModeFunctional_le S (Q (f : PeriodicSignalL2))).trans hquad) (by norm_num))
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdef (by norm_num)) (sq_nonneg _))

private theorem norm_inner_antiWick_le_quadratic
    {X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a)
    (ha₁ : ∀ x, |a x| ≤ 1) (ha₀ : ∀ x, 0 ≤ a x) (f g : H) :
    ‖⟪antiWick V a ha ha₁ f, g⟫_ℂ‖ ≤
      Real.sqrt (⟪antiWick V a ha ha₁ f, f⟫_ℂ).re *
        Real.sqrt (⟪antiWick V a ha ha₁ g, g⟫_ℂ).re := by
  let b (x : X) := Real.sqrt (a x)
  have hb : Measurable b := Real.continuous_sqrt.measurable.comp ha
  have hb₁ (x : X) : |b x| ≤ 1 := by
    rw [abs_of_nonneg (Real.sqrt_nonneg (a x))]
    exact (Real.sqrt_le_sqrt ((le_abs_self (a x)).trans (ha₁ x))).trans_eq Real.sqrt_one
  let S := realL2Multiplier (μ := μ) b hb hb₁
  have hsq (p : Lp ℂ 2 μ) : S (S p) = realL2Multiplier a ha ha₁ p := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier hb hb₁ (S p),
      coeFn_realL2Multiplier hb hb₁ p, coeFn_realL2Multiplier ha ha₁ p] with x h₁ h₂ h₃
    change S (S p) x = realL2Multiplier a ha ha₁ p x
    rw [show S (S p) x = (b x : ℂ) * S p x from h₁, show S p x = (b x : ℂ) * p x from h₂, h₃,
      ← mul_assoc, ← Complex.ofReal_mul, ← pow_two, Real.sq_sqrt (ha₀ x)]
  have hpair (p q : H) : ⟪antiWick V a ha ha₁ p, q⟫_ℂ = ⟪S (V p), S (V q)⟫_ℂ := by
    simp only [antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left]
    change ⟪realL2Multiplier a ha ha₁ (V p), V q⟫_ℂ = _
    calc
      _ = ⟪S.adjoint (S (V p)), V q⟫_ℂ := by
        rw [show S.adjoint = S from realL2Multiplier_adjoint_eq b hb hb₁, hsq]
      _ = _ := ContinuousLinearMap.adjoint_inner_left S _ _
  have hnorm (p : H) : Real.sqrt (⟪antiWick V a ha ha₁ p, p⟫_ℂ).re = ‖S (V p)‖ := by
    have hdiag : (⟪S (V p), S (V p)⟫_ℂ).re = ‖S (V p)‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) (S (V p))
    rw [hpair, hdiag, Real.sqrt_sq (norm_nonneg _)]
  rw [hpair, hnorm, hnorm]
  exact norm_inner_le_norm _ _

/-- The instantaneous gradient form integrated by `maskDissipation`. -/
noncomputable def PeriodicRetainedTransitionTest.maskGradientPower
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) : ℝ :=
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let D (i j : Fin 3) := periodicSpectralDerivative E j
    (periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, t)) n i))
  ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (D i j), D i j⟫_ℂ).re

/-- The finite mask sees only the gradient power of its active Fourier bands. -/
theorem PeriodicRetainedTransitionTest.maskGradientPower_le_bandGradient
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) :
    test.maskGradientPower u t ≤ ∑ n ∈ K.biUnion periodicDyadicBandModes,
      frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n := by
  classical
  let modes := K.biUnion periodicDyadicBandModes
  let w (x : Space) := u (x, t)
  let c (i j : Fin 3) (n : WaveVector) := (frequencyUnit * (n j : ℂ)) * velocityFourierCoeff w n i
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let F (i j : Fin 3) := periodicModeSynthesis modes (c i j)
  have hcover (k : ℤ) (hk : k ∈ K) : periodicDyadicBandModes k ⊆ modes :=
    fun _ hn => Finset.mem_biUnion.mpr ⟨k, hk, hn⟩
  have hsub : modes ⊆ E := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    exact test.sectionCovered k hk hnk
  have hzero : (0 : WaveVector) ∉ modes := fun h => test.zeroNotMem (hsub h)
  have hpad (i j : Fin 3) : (⟪Q (F i j), F i j⟫_ℂ).re =
      (⟪Q (periodicModeSynthesis E (c i j)), periodicModeSynthesis E (c i j)⟫_ℂ).re :=
    congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding K modes E hsub
      hzero test.zeroNotMem hcover test.mask test.maskMeasurable test.maskBound test.maskSupported (c i j))
  have hquad (f : PeriodicSignalL2) : (⟪Q f, f⟫_ℂ).re ≤ ‖f‖ ^ 2 := by
    have hQ : ‖Q f‖ ≤ ‖f‖ := (Q.le_opNorm _).trans
      ((mul_le_mul_of_nonneg_right (norm_periodicDyadicAmbientAntiWick_le_one test.mask
        test.maskMeasurable test.maskBound) (norm_nonneg _)).trans_eq (one_mul _))
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (by rw [sq]; exact mul_le_mul_of_nonneg_right hQ (norm_nonneg _)))
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (F i j), F i j⟫_ℂ).re := by
      simp only [PeriodicRetainedTransitionTest.maskGradientPower, periodicSpectralDerivative_synthesis]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (hpad i j).symm
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖F i j‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hquad (F i j)
    _ = ∑ n ∈ modes, ∑ i : Fin 3, ∑ j : Fin 3, ‖c i j n‖ ^ 2 := by
      simp only [F, norm_sq_periodicModeSynthesis]
      simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := modes)]
    _ = ∑ n ∈ modes, ∑ i : Fin 3, ‖gradientAmplitude w (n, i)‖ ^ 2 := by
      exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ => (gradientAmplitude_sq_eq_sum w n i).symm
    _ = _ := by
      simp only [gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum, velocityModeEnergy, modes, w]

theorem PeriodicRetainedTransitionTest.continuousOn_maskGradientPower
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (ht : t < T) : ContinuousOn (test.maskGradientPower u) (Icc a t) := by
  apply continuousOn_finset_sum
  intro i _
  apply continuousOn_finset_sum
  intro j _
  let F (q : ℝ) := periodicModeSynthesis E (fun n => velocityFourierCoeff (fun x => u (x, q)) n i)
  let D := periodicSpectralDerivative E j
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  have hF : ContinuousOn F (Icc a t) := continuousOn_finset_sum E fun n _ =>
    ((continuous_apply i).comp_continuousOn ((hu.continuousOn_velocityFourierCoeff ht n).mono
      (Icc_subset_Icc_left ha))).smul continuousOn_const
  have hD := D.continuous.comp_continuousOn hF
  exact Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn hD).inner hD)

/-- A first hit after the regular ledger, followed by a strict detection inside the heat window. -/
def PeriodicRetainedTransitionTest.HasEarlierMaskGradientCrossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (ledger a t level : ℝ) : Prop :=
  ∃ q ∈ Ioo a t, level < test.maskGradientPower u q ∧
    ∃ v ∈ Ioo ledger q, test.maskGradientPower u v = level ∧
      ∀ z ∈ Ico ledger v, test.maskGradientPower u z < level

private theorem PeriodicRetainedTransitionTest.hasEarlierMaskGradientCrossing_of_hit
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν ledger a t level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (hledger : 0 ≤ ledger) (ha : ledger ≤ a) (ht : t < T)
    (hreset : test.maskGradientPower u ledger < level)
    (hhit : ∃ q ∈ Ioo a t, level < test.maskGradientPower u q) :
    test.HasEarlierMaskGradientCrossing u ledger a t level := by
  obtain ⟨q, hq, hlevel⟩ := hhit
  obtain ⟨v, hv, hval, hprior⟩ := exists_first_crossing (ha.trans hq.1.le)
    (test.continuousOn_maskGradientPower hu hledger (hq.2.trans ht)) hreset hlevel.le
  have hvq : v < q := hv.2.lt_of_ne (fun h => hlevel.ne (h ▸ hval).symm)
  exact ⟨q, hq, hlevel, v, ⟨hv.1, hvq⟩, hval, hprior⟩

/-- The gradient tail on a regular prefix is smaller than the prescribed
    inverse power of the root scale, uniformly over finite high bands. -/
private theorem SolvesOn.exists_scale_bandGradient_lt_on_prefix
    {T ν b ρ frontier : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) (hρ : 0 < ρ) (hfrontier : 0 < frontier)
    (loss : ℕ) :
    ∃ Λ ≥ (1 : ℝ), ∀ {scale t : ℝ}, Λ ≤ scale → t ∈ Icc 0 b →
      ∀ modes : Finset WaveVector, (∀ n ∈ modes, ρ * Real.sqrt scale ≤ frequencyMagnitude n) →
        (∑ n ∈ modes, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n) <
          frontier / scale ^ loss := by
  let m := loss + 1
  obtain ⟨C, _, hdecay⟩ := hu.exists_high_bandGradient_decay_on_prefix hb m
  let coefficient := ρ ^ (2 * m) * frontier
  have hcoefficient : 0 < coefficient := mul_pos (pow_pos hρ _) hfrontier
  refine ⟨max 1 (C / coefficient + 1), le_max_left _ _, ?_⟩
  intro scale t hscale ht modes hmodes
  have hscale₀ := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
  have hρscale : 0 < ρ * Real.sqrt scale := mul_pos hρ (Real.sqrt_pos.mpr hscale₀)
  have hbound := hdecay t ht hρscale modes hmodes
  have hlt : C / coefficient < scale :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le ((le_max_right _ _).trans hscale)
  have hstrict : C < coefficient * scale := by
    simpa only [mul_comm] using (div_lt_iff₀ hcoefficient).mp hlt
  refine lt_of_mul_lt_mul_left (a := (ρ * Real.sqrt scale) ^ (2 * m)) ?_ (pow_nonneg hρscale.le _)
  calc
    _ ≤ C := hbound
    _ < coefficient * scale := hstrict
    _ = _ := by
      rw [mul_pow, pow_mul (Real.sqrt scale), Real.sq_sqrt hscale₀.le]
      dsimp only [coefficient, m]
      rw [pow_succ scale loss]
      field_simp [hscale₀.ne']

private theorem PeriodicRetainedTransitionTest.viscosity_mul_maskDissipation_le
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t < T) :
    ν * test.maskDissipation u a t ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal := by
  let W := test.maskGradientPower u
  let G (q : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, q)))
  have hW₀ (q : ℝ) : 0 ≤ W q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg test.mask test.maskMeasurable
      test.maskBound test.maskNonneg E j _
  have hW (q : ℝ) (hq : q ∈ Ioc a t) : W q ≤ G q := by
    have hreg := hu.smoothPeriodicSolenoidal_slice (show q ∈ Ico 0 T from ⟨ha.trans hq.1.le, hq.2.trans_lt ht⟩)
    have hsum := frequency_sq_mul_velocityModeEnergy_hasSum hreg.1 hreg.2.1 0
    have hband := hsum.summable.sum_le_tsum (K.biUnion periodicDyadicBandModes)
      (fun n _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg _ n))
    exact (test.maskGradientPower_le_bandGradient u q).trans (hband.trans_eq hsum.tsum_eq)
  have hG : IntegrableOn G (Ioc a t) :=
    (hu.integrableOn_slice_gradientSquared ht 0).mono_set (fun _ hq => ⟨ha.trans hq.1.le, hq.2⟩)
  have hbound : (∫ q in Ioc a t, W q) ≤ ∫ q in Ioc a t, G q := by
    apply integral_mono_of_nonneg (ae_of_all _ hW₀) hG
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with q hq
    exact hW q hq
  have hmask : test.maskDissipation u a t = ∫ q in Ioc a t, W q := intervalIntegral.integral_of_le hat
  rw [hmask, ← hu.viscosity_mul_integral_slice_gradientSquared hν ha hat ht 0]
  exact mul_le_mul_of_nonneg_left hbound hν

/-- The missing gradient power of marked labels outside the retained cut. -/
noncomputable def markedGradientTail (P : Finset OwnershipInputPacketIndex)
    (inputs : Finset WaveVector) (u : Velocity) (t : ℝ) : ℝ := by
  classical
  exact ∑ n ∈ ownershipInputClusterModes P \ inputs,
    frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n

/-- Enlarge the retained cut by the opposite side of the split at four
    times the floor. The omitted modes now belong to just the selected side. -/
noncomputable def markedGradientSideCut (labels : Finset OwnershipInputPacketIndex)
    (inputs : Finset WaveVector) (floor : ℝ) (low : Bool) : Finset WaveVector := by
  classical
  exact inputs ∪ (ownershipInputClusterModes labels).filter
    (fun n => if low then 4 * floor ≤ frequencyMagnitude n else frequencyMagnitude n < 4 * floor)

private theorem mem_omitted_markedGradientSideCut_iff
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels)
    {inputs : Finset WaveVector} {floor : ℝ} {low : Bool} {n : WaveVector} :
    n ∈ ownershipInputClusterModes P \ markedGradientSideCut labels inputs floor low ↔
      n ∈ ownershipInputClusterModes P \ inputs ∧
        (if low then frequencyMagnitude n < 4 * floor else 4 * floor ≤ frequencyMagnitude n) := by
  classical
  have hsub : ownershipInputClusterModes P ⊆ ownershipInputClusterModes labels := by
    intro j hj
    obtain ⟨k, hk, hjk⟩ := Finset.mem_biUnion.mp hj
    exact Finset.mem_biUnion.mpr ⟨k, hP hk, hjk⟩
  cases low <;>
    simp only [markedGradientSideCut, Finset.mem_sdiff, Finset.mem_union, Finset.mem_filter, Bool.false_eq_true,
      if_false, if_true, not_or]
  · constructor
    · exact fun ⟨hn, hi, hb⟩ => ⟨⟨hn, hi⟩, le_of_not_gt fun h => hb ⟨hsub hn, h⟩⟩
    · exact fun ⟨⟨hn, hi⟩, hb⟩ => ⟨hn, hi, fun h => hb.not_gt h.2⟩
  · constructor
    · exact fun ⟨hn, hi, hb⟩ => ⟨⟨hn, hi⟩, lt_of_not_ge fun h => hb ⟨hsub hn, h⟩⟩
    · exact fun ⟨⟨hn, hi⟩, hb⟩ => ⟨hn, hi, fun h => hb.not_ge h.2⟩

private theorem markedGradientTail_eq_sum_sides
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels)
    (inputs : Finset WaveVector) (floor : ℝ) (u : Velocity) (t : ℝ) :
    markedGradientTail P inputs u t =
      markedGradientTail P (markedGradientSideCut labels inputs floor false) u t +
      markedGradientTail P (markedGradientSideCut labels inputs floor true) u t := by
  classical
  let S := ownershipInputClusterModes P \ inputs
  let high (n : WaveVector) := 4 * floor ≤ frequencyMagnitude n
  let g (n : WaveVector) := frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, t)) n
  have hhigh : ownershipInputClusterModes P \ markedGradientSideCut labels inputs floor false = S.filter high := by
    ext n
    rw [Finset.mem_filter, mem_omitted_markedGradientSideCut_iff hP]
    rfl
  have hlow : ownershipInputClusterModes P \ markedGradientSideCut labels inputs floor true = S.filter (fun n => ¬ high n) := by
    ext n
    rw [Finset.mem_filter, mem_omitted_markedGradientSideCut_iff hP]
    simp only [high, not_le, if_true]
    rfl
  change (∑ n ∈ S, g n) = (∑ n ∈ _, g n) + ∑ n ∈ _, g n
  rw [hhigh, hlow]
  exact (Finset.sum_filter_add_sum_filter_not S high g).symm

private theorem SolvesOn.continuousOn_markedGradientTail
    {T ν s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hs : s < T)
    (P : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector) :
    ContinuousOn (markedGradientTail P inputs u) (Icc 0 s) := by
  apply continuousOn_finset_sum
  intro n _
  apply continuousOn_const.mul
  exact continuousOn_finset_sum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn (hu.continuousOn_velocityFourierCoeff hs n)).norm.pow 2

private theorem SolvesOn.exists_markedGradientSide_of_weighted_integral
    {T ν a t charge floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (ht : t < T)
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels) (inputs : Finset WaveVector)
    (hmass : charge ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q * markedGradientTail P inputs u q) :
    ∃ low : Bool, charge / 2 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q *
      markedGradientTail P (markedGradientSideCut labels inputs floor low) u q := by
  let X := hu.ownershipInputClusterPower P
  let W (low : Bool) := fun q => X q * markedGradientTail P (markedGradientSideCut labels inputs floor low) u q
  have hInt (low : Bool) : IntegrableOn (W low) (Ioc a t) :=
    (((hu.continuousOn_ownershipInputClusterPower ht P).mul
      (hu.continuousOn_markedGradientTail ht P _)).integrableOn_compact isCompact_Icc).mono_set
      (fun _ hq => ⟨ha.trans hq.1.le, hq.2⟩)
  have hsum : (∫ q in Ioc a t, X q * markedGradientTail P inputs u q) =
      (∫ q in Ioc a t, W false q) + ∫ q in Ioc a t, W true q := by
    rw [← integral_add (hInt false) (hInt true)]
    exact integral_congr_ae (ae_of_all _ fun q => by
      simpa only [W, mul_add] using congrArg (X q * ·) (markedGradientTail_eq_sum_sides hP inputs floor u q))
  by_cases hhigh : charge / 2 ≤ ∫ q in Ioc a t, W false q
  · exact ⟨false, hhigh⟩
  · exact ⟨true, by linarith only [hmass.trans_eq hsum, lt_of_not_ge hhigh]⟩

private def IsMarkedGradientFirstCrossing (P : Finset OwnershipInputPacketIndex)
    (inputs : Finset WaveVector) (u : Velocity) (r s level v : ℝ) : Prop :=
  v ∈ Ioc r s ∧ markedGradientTail P inputs u v = level ∧
    ∀ z ∈ Ico r v, markedGradientTail P inputs u z < level

/-- The possible first hits of the omitted gradient power are fixed by the
    packet labels, Fourier cut, time block and frontier. -/
noncomputable def markedGradientCrossingRecords (labels : Finset OwnershipInputPacketIndex)
    (inputs : Finset WaveVector) (u : Velocity) (r s level : ℝ) :
    Finset (Finset OwnershipInputPacketIndex × ℝ) := by
  classical
  exact labels.powerset.biUnion fun P =>
    if h : ∃ v, IsMarkedGradientFirstCrossing P inputs u r s level v then {(P, h.choose)} else ∅

/-- Each record is a first crossing of the actual Fourier sum for its own
    cluster, measured from the block reset. -/
theorem mem_markedGradientCrossingRecords_iff
    {labels : Finset OwnershipInputPacketIndex} {inputs : Finset WaveVector}
    {u : Velocity} {r s level v : ℝ} {P : Finset OwnershipInputPacketIndex} :
    (P, v) ∈ markedGradientCrossingRecords labels inputs u r s level ↔
      P ⊆ labels ∧ v ∈ Ioc r s ∧ markedGradientTail P inputs u v = level ∧
        ∀ z ∈ Ico r v, markedGradientTail P inputs u z < level := by
  classical
  unfold markedGradientCrossingRecords
  constructor
  · intro h
    obtain ⟨Q, hQ, hmem⟩ := Finset.mem_biUnion.mp h
    split at hmem
    · rename_i hQhit
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Finset.mem_singleton.mp hmem)
      exact ⟨Finset.mem_powerset.mp hQ, hQhit.choose_spec⟩
    · exact (Finset.notMem_empty _ hmem).elim
  · rintro ⟨hP, ht, hval, hbefore⟩
    have hhit : ∃ w, IsMarkedGradientFirstCrossing P inputs u r s level w := ⟨v, ht, hval, hbefore⟩
    obtain ⟨hw, hwval, hwbefore⟩ := hhit.choose_spec
    have heq : v = hhit.choose := le_antisymm
      (le_of_not_gt fun h => (hbefore _ ⟨hw.1.le, h⟩).ne hwval)
      (le_of_not_gt fun h => (hwbefore _ ⟨ht.1.le, h⟩).ne hval)
    exact Finset.mem_biUnion.mpr ⟨P, Finset.mem_powerset.mpr hP, by simp [dif_pos hhit, heq]⟩

/-- Assign all reset and first-hit events for the two omitted-frequency
    sides and every input cut relevant to the finite packet registry. -/
noncomputable def markedGradientQueueEvents (labels : Finset OwnershipInputPacketIndex)
    (u : Velocity) (r s level floor : ℝ) : Finset FloorTaylorEvent := by
  classical
  exact (ownershipInputClusterModes labels).powerset.biUnion fun inputs =>
    (Finset.univ : Finset Bool).biUnion fun low =>
      let cut := markedGradientSideCut labels inputs floor low
      floorTaylorQueueEvents labels (markedGradientCrossingRecords labels cut u r s level) r level
        (fun P => markedGradientTail P cut u r)

private theorem markedGradientTail_inter_registryModes
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels)
    (inputs : Finset WaveVector) (floor : ℝ) (low : Bool) (u : Velocity) (t : ℝ) :
    markedGradientTail P (markedGradientSideCut labels (inputs ∩ ownershipInputClusterModes labels) floor low) u t =
      markedGradientTail P (markedGradientSideCut labels inputs floor low) u t := by
  classical
  have hsub : ownershipInputClusterModes P ⊆ ownershipInputClusterModes labels := by
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact Finset.mem_biUnion.mpr ⟨j, hP hj, hnj⟩
  have hcut : ownershipInputClusterModes P \ markedGradientSideCut labels (inputs ∩ ownershipInputClusterModes labels) floor low =
      ownershipInputClusterModes P \ markedGradientSideCut labels inputs floor low := by
    ext n
    have hn := hsub (a := n)
    simp only [markedGradientSideCut, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_filter]
    tauto
  unfold markedGradientTail
  rw [hcut]

/-- A reset hit belongs to the registry independently of the chosen cut. -/
theorem markedGradientQueueEvents.mem_reset
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels)
    (inputs : Finset WaveVector) (floor : ℝ) (low : Bool) (u : Velocity) (r s level : ℝ)
    (hreset : level ≤ markedGradientTail P (markedGradientSideCut labels inputs floor low) u r) :
    (P, r) ∈ markedGradientQueueEvents labels u r s level floor := by
  classical
  let I := inputs ∩ ownershipInputClusterModes labels
  have heq := markedGradientTail_inter_registryModes hP inputs floor low u r
  refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powerset.mpr Finset.inter_subset_right,
    Finset.mem_biUnion.mpr ⟨low, Finset.mem_univ _, ?_⟩⟩
  exact Finset.mem_union_right _ (Finset.mem_image.mpr
    ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, by simpa only [I, heq] using hreset⟩, rfl⟩)

/-- A first hit for any input cut belongs to the same preassigned registry. -/
theorem markedGradientQueueEvents.mem_crossing
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels)
    (inputs : Finset WaveVector) (floor : ℝ) (low : Bool) (u : Velocity) (r s level v : ℝ)
    (hrecord : (P, v) ∈ markedGradientCrossingRecords labels (markedGradientSideCut labels inputs floor low) u r s level) :
    (P, v) ∈ markedGradientQueueEvents labels u r s level floor := by
  classical
  let I := inputs ∩ ownershipInputClusterModes labels
  obtain ⟨_, hv, hval, hfirst⟩ := mem_markedGradientCrossingRecords_iff.mp hrecord
  have hrec : (P, v) ∈ markedGradientCrossingRecords labels (markedGradientSideCut labels I floor low) u r s level := by
    apply mem_markedGradientCrossingRecords_iff.mpr
    refine ⟨hP, hv, ?_, ?_⟩
    · simpa only [I, markedGradientTail_inter_registryModes hP inputs floor low u v] using hval
    · intro z hz
      simpa only [I, markedGradientTail_inter_registryModes hP inputs floor low u z] using hfirst z hz
  refine Finset.mem_biUnion.mpr ⟨I, Finset.mem_powerset.mpr Finset.inter_subset_right,
    Finset.mem_biUnion.mpr ⟨low, Finset.mem_univ _, ?_⟩⟩
  exact Finset.mem_union_left _ hrec

private theorem SolvesOn.reset_or_markedGradientCrossing_of_weighted_integral
    {T ν r a t s charge budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hra : r ≤ a)
    (hts : t ≤ s) (hs : s < T) (hcharge : 0 < charge) (hbudget : 0 < budget)
    {labels P : Finset OwnershipInputPacketIndex} (hP : P ⊆ labels) (inputs : Finset WaveVector)
    (hcap : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ budget)
    (hmass : charge ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q * markedGradientTail P inputs u q) :
    let level := charge / (2 * budget)
    level ≤ markedGradientTail P inputs u r ∨
      ∃ v ∈ Ioo r t, (P, v) ∈ markedGradientCrossingRecords labels inputs u r s level := by
  intro level
  let F := markedGradientTail P inputs u
  let X := hu.ownershipInputClusterPower P
  have hlevel : 0 < level := div_pos hcharge (by positivity)
  have hcont := hu.continuousOn_markedGradientTail hs P inputs
  have hX : ContinuousOn X (Icc 0 s) := hu.continuousOn_ownershipInputClusterPower hs P
  have hproduct : level * budget = charge / 2 := by
    dsimp only [level]
    field_simp
  have hlarge : ∃ w ∈ Ioo a t, level ≤ F w := by
    by_contra! hsmall
    have hsub : Ioo a t ⊆ Icc 0 s := Ioo_subset_Icc_self.trans (Icc_subset_Icc (hr.trans hra) hts)
    have hbound : (∫ q in Ioc a t, X q * F q) ≤ level * (∫ q in Ioc a t, X q) := by
      rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      exact setIntegral_mono_on (((hX.mul hcont).integrableOn_compact isCompact_Icc).mono_set hsub)
        (((hX.integrableOn_compact isCompact_Icc).mono_set hsub).const_mul level) measurableSet_Ioo (fun w hw => by
          rw [mul_comm level]
          exact mul_le_mul_of_nonneg_left (hsmall w hw).le (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    have hle := hmass.trans (hbound.trans (mul_le_mul_of_nonneg_left hcap hlevel.le))
    linarith only [hle, hproduct, hcharge]
  by_cases hreset : level ≤ F r
  · exact Or.inl hreset
  · obtain ⟨w, hw, hwval⟩ := hlarge
    have hrw := hra.trans_lt hw.1
    have hws := hw.2.le.trans hts
    obtain ⟨v, hv, hvval, hvbefore⟩ := exists_first_crossing hrw.le
      (hcont.mono (Icc_subset_Icc hr hws)) (lt_of_not_ge hreset) hwval
    exact Or.inr ⟨v, ⟨hv.1, hv.2.trans_lt hw.2⟩, mem_markedGradientCrossingRecords_iff.mpr
      ⟨hP, ⟨hv.1, hv.2.trans hws⟩, hvval, hvbefore⟩⟩

/-- A unit solenoidal test supported on a finite Fourier band and strictly
    below its terminal pairing throughout the preceding prefix. -/
def IsFourierBandVelocityTest (D : Finset WaveVector) (u : Velocity) (r t level R : ℝ)
    (v : WaveVector → ComplexVelocity) : Prop :=
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  (∀ n ∉ D, v n = 0) ∧ (∀ n, waveDot n (v n) = 0) ∧
  (∑ n ∈ D, ∑ i : Fin 3, ‖v n i‖ ^ 2) = 1 ∧
  Real.sqrt level / R ≤ (periodicBandPairing D v (c t)).re ∧
  ∀ q ∈ Ico r t, ‖periodicBandPairing D v (c q)‖ < (periodicBandPairing D v (c t)).re

def FourierBandVelocityTest (D : Finset WaveVector) (u : Velocity) (r t level R : ℝ) : Prop :=
  ∃ v : WaveVector → ComplexVelocity, IsFourierBandVelocityTest D u r t level R v

private theorem FourierBandVelocityTest.of_pairing
    {D : Finset WaveVector} {u : Velocity} {r t level R H : ℝ} {w : WaveVector → ComplexVelocity}
    (hH : 0 < H) (hR : 0 < R) (hlevel : level ≤ H)
    (hzero : ∀ n ∉ D, w n = 0) (hsol : ∀ n, waveDot n (w n) = 0)
    (hnorm : (∑ n ∈ D, ∑ i : Fin 3, ‖w n i‖ ^ 2) ≤ R ^ 2 * H)
    (hhit : periodicBandPairing D w (velocityFourierCoeff (fun x => u (x, t))) = (H : ℂ))
    (hbefore : ∀ q ∈ Ico r t, ‖periodicBandPairing D w (velocityFourierCoeff (fun x => u (x, q)))‖ < H) :
    FourierBandVelocityTest D u r t level R := by
  let W := ∑ n ∈ D, ∑ i : Fin 3, ‖w n i‖ ^ 2
  let N := Real.sqrt W
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hN₂ : N ^ 2 = W := Real.sq_sqrt hW
  have hN : 0 < N := by
    apply Real.sqrt_pos.mpr
    by_contra! h
    have hw (n : WaveVector) (hn : n ∈ D) (i : Fin 3) : w n i = 0 := by
      have hnW : (∑ j : Fin 3, ‖w n j‖ ^ 2) ≤ W :=
        Finset.single_le_sum (fun k _ => Finset.sum_nonneg fun j _ => sq_nonneg ‖w k j‖) hn
      have hiW := Finset.single_le_sum (fun j _ => sq_nonneg ‖w n j‖) (Finset.mem_univ i)
      exact norm_eq_zero.mp (le_antisymm
        (le_of_sq_le_sq (by simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using hiW.trans (hnW.trans h))
          (by norm_num)) (norm_nonneg _))
    exact hH.ne' (Complex.ofReal_eq_zero.mp (hhit.symm.trans
      (Finset.sum_eq_zero fun n hn => by simp [hw n hn])))
  have hNR : N ≤ R * Real.sqrt H := by
    apply le_of_sq_le_sq _ (mul_nonneg hR.le (Real.sqrt_nonneg _))
    rw [hN₂, mul_pow, Real.sq_sqrt hH.le]
    exact hnorm
  let v (n : WaveVector) := (↑(N⁻¹) : ℂ) • w n
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  have hvPair (q : ℝ) : periodicBandPairing D v (c q) = (↑(N⁻¹) : ℂ) * periodicBandPairing D w (c q) := by
    simp only [periodicBandPairing, v, Pi.smul_apply, smul_eq_mul,
      map_mul, Complex.conj_ofReal, Finset.mul_sum, mul_assoc]
  have hvHit : (periodicBandPairing D v (c t)).re = H / N := by
    rw [hvPair, show periodicBandPairing D w (c t) = (H : ℂ) from hhit, ← Complex.ofReal_mul,
      Complex.ofReal_re, div_eq_mul_inv, mul_comm]
  refine ⟨v, fun n hn => by simp [v, hzero n hn], fun n => by simp [v, waveDot_smul, hsol n], ?_, ?_, ?_⟩
  · simp only [v, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hN.le), mul_pow, ← Finset.mul_sum]
    change N⁻¹ ^ 2 * W = 1
    rw [← hN₂, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hN.ne')]
  · rw [hvHit]
    calc
      Real.sqrt level / R ≤ Real.sqrt H / R := div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hlevel) hR.le
      _ = H / (R * Real.sqrt H) := by
        field_simp [hR.ne', (Real.sqrt_pos.mpr hH).ne']
        nlinarith only [Real.sq_sqrt hH.le]
      _ ≤ _ := div_le_div_of_nonneg_left hH.le hN hNR
  · intro q hq
    rw [hvPair, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN.le), hvHit]
    have h := mul_lt_mul_of_pos_left (hbefore q hq) (inv_pos.mpr hN)
    simpa only [c, div_eq_mul_inv, mul_comm] using h

/-- A normalized solenoidal velocity test on the omitted modes of a
    marked input bundle. -/
def MarkedGradientVelocityTest (P : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (u : Velocity) (r t level R : ℝ) : Prop :=
  FourierBandVelocityTest (ownershipInputClusterModes P \ inputs) u r t level R

set_option maxHeartbeats 1200000 in
/-- Moving the gradient weight onto the test and normalizing its component
    energy preserves the first hit of the omitted gradient power. -/
theorem SolvesOn.exists_velocity_test_at_markedGradientCrossing
    {T ν r t level R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (hlevel : 0 < level) (hR : 0 < R)
    (P : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (hband : ∀ n ∈ ownershipInputClusterModes P \ inputs, frequencyMagnitude n ≤ R)
    (hhit : level ≤ markedGradientTail P inputs u t)
    (hbefore : ∀ q ∈ Ico r t, markedGradientTail P inputs u q < level) :
    MarkedGradientVelocityTest P inputs u r t level R := by
  classical
  let D := ownershipInputClusterModes P \ inputs
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let g (q : ℝ) (n : WaveVector) := (frequencyMagnitude n : ℂ) • c q n
  let w (n : WaveVector) := if n ∈ D then (frequencyMagnitude n : ℂ) • g t n else 0
  let G := markedGradientTail P inputs u
  let H := G t
  have hH : 0 < H := hlevel.trans_le hhit
  have hG (q : ℝ) : (∑ n ∈ D, ∑ i : Fin 3, ‖g q n i‖ ^ 2) = G q := by
    simp only [g, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum]
    rfl
  have hpair (q : ℝ) : periodicBandPairing D w (c q) = periodicBandPairing D (g t) (g q) := by
    apply Finset.sum_congr rfl
    intro n hn
    apply Finset.sum_congr rfl
    intro i _
    simp only [w, if_pos hn, g, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal]
    ring
  have hpairHit : periodicBandPairing D w (c t) = (H : ℂ) := by
    rw [hpair]
    simp only [periodicBandPairing, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_sum, hG, H]
  have hnorm : (∑ n ∈ D, ∑ i : Fin 3, ‖w n i‖ ^ 2) ≤ R ^ 2 * H := by
    change _ ≤ R ^ 2 * G t
    rw [← hG t, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    simp only [w, if_pos hn, Pi.smul_apply, norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (frequencyMagnitude_nonneg _) (hband n hn) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine FourierBandVelocityTest.of_pairing (D := D) (w := w) hH hR hhit
    (fun n hn => by simp only [w, if_neg hn]) ?_ hnorm hpairHit ?_
  · intro n
    by_cases hn : n ∈ D
    · simp only [w, if_pos hn, waveDot_smul, g, c,
        velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht), mul_zero]
    · simp [w, hn, waveDot]
  · intro q hq
    have hG₀ : 0 ≤ G q := by
      rw [← hG]
      exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hCauchy := norm_periodicBandPairing_le_component_power D (g t) (g q)
    rw [hG, hG] at hCauchy
    change ‖periodicBandPairing D w (c q)‖ < H
    rw [hpair]
    calc
      _ ≤ Real.sqrt H * Real.sqrt (G q) := hCauchy
      _ < Real.sqrt H * Real.sqrt H :=
        mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hG₀ ((hbefore q hq).trans_le hhit)) (Real.sqrt_pos.mpr hH)
      _ = _ := by rw [← pow_two, Real.sq_sqrt hH.le]

set_option maxHeartbeats 2200000 in
/-- Moving the spectral derivative and the same positive mask onto the
    velocity test preserves the first hit of the masked gradient. -/
theorem PeriodicRetainedTransitionTest.exists_velocityTest_at_maskGradientCrossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r t level R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < T) (hlevel : 0 < level) (hR : 0 < R)
    (hband : ∀ n ∈ K.biUnion periodicDyadicBandModes, frequencyMagnitude n ≤ R)
    (hhit : test.maskGradientPower u t = level)
    (hbefore : ∀ q ∈ Ico r t, test.maskGradientPower u q < level) :
    FourierBandVelocityTest (K.biUnion periodicDyadicBandModes) u r t level R := by
  classical
  let D := K.biUnion periodicDyadicBandModes
  let c (q : ℝ) := velocityFourierCoeff (fun x => u (x, q))
  let d (n : WaveVector) (j : Fin 3) := frequencyUnit * (n j : ℂ)
  let F (q : ℝ) (i j : Fin 3) := periodicModeSynthesis E (fun n => d n j * c q n i)
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let W := test.maskGradientPower u
  let coeff (i j : Fin 3) (n : WaveVector) := UnitAddTorus.mFourierCoeff (Q (F t i j)) n
  let raw (n : WaveVector) (i : Fin 3) := ∑ j : Fin 3, (starRingEnd ℂ) (d n j) * coeff i j n
  let w (n : WaveVector) := if n ∈ D then lerayMode n (raw n) else 0
  have hcover (k : ℤ) (hk : k ∈ K) : periodicDyadicBandModes k ⊆ D :=
    fun _ hn => Finset.mem_biUnion.mpr ⟨k, hk, hn⟩
  have hDE : D ⊆ E := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    exact test.sectionCovered k hk hnk
  have hfinite (i j : Fin 3) : Q (F t i j) = periodicModeSynthesis D (coeff i j) :=
    periodicAmbientAntiWick_eq_finite_synthesis (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn)
      test.mask test.maskMeasurable test.maskBound (K : Set ℤ) test.maskSupported D hcover (F t i j)
  have hinner (q : ℝ) (i j : Fin 3) : ⟪Q (F t i j), F q i j⟫_ℂ =
      ∑ n ∈ D, (starRingEnd ℂ) (coeff i j n) * (d n j * c q n i) := by
    rw [hfinite]
    change ⟪∑ n ∈ D, coeff i j n • UnitAddTorus.mFourierBasis n, F q i j⟫_ℂ = _
    simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
    apply Finset.sum_congr rfl
    intro n hn
    rw [show F q i j = periodicModeSynthesis E (fun n => d n j * c q n i) from rfl,
      mFourierCoeff_periodicModeSynthesis, if_pos (hDE hn)]
  have hpair (q : ℝ) (hq : q ∈ Icc r t) : periodicBandPairing D w (c q) =
      ∑ i : Fin 3, ∑ j : Fin 3, ⟪Q (F t i j), F q i j⟫_ℂ := by
    have hqT : q ∈ Ico 0 T := ⟨hr.trans hq.1, hq.2.trans_lt ht⟩
    calc
      _ = ∑ n ∈ D, ∑ i : Fin 3, (starRingEnd ℂ) (raw n i) * c q n i := by
        apply Finset.sum_congr rfl
        intro n hn
        have h := congrArg (starRingEnd ℂ) (sum_conj_mul_lerayMode_eq_of_solenoidal n (raw n) (c q n)
          (velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice hqT) n))
        simpa only [w, if_pos hn, map_sum, map_mul, Complex.conj_conj, mul_comm (c q n _)] using h
      _ = _ := by
        simp only [hinner, raw, map_sum, map_mul, Complex.conj_conj, Finset.sum_mul]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := D)]
        exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => by ring
  have hW (q : ℝ) : W q = ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (F q i j), F q i j⟫_ℂ).re := by
    simp only [W, PeriodicRetainedTransitionTest.maskGradientPower, periodicSpectralDerivative_synthesis, F, d, c, Q]
  let V := periodicDyadicGaussianIsometry
  let Q₀ := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V
    test.mask test.maskMeasurable test.maskBound
  have hQ (f : PeriodicMeanZeroL2) : Q (f : PeriodicSignalL2) = (Q₀ f : PeriodicSignalL2) :=
    periodicAmbientAntiWick_apply_meanZero (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) test.mask test.maskMeasurable test.maskBound f
  let F₀ (q : ℝ) (i j : Fin 3) : PeriodicMeanZeroL2 :=
    ⟨F q i j, (mem_periodicMeanZero _).mpr (by dsimp only [F]; rw [mFourierCoeff_periodicModeSynthesis, if_neg test.zeroNotMem])⟩
  have hquad (q : ℝ) (i j : Fin 3) : ‖Q (F q i j)‖ ^ 2 ≤ (⟪Q (F q i j), F q i j⟫_ℂ).re := by
    change ‖Q (F₀ q i j : PeriodicSignalL2)‖ ^ 2 ≤
      (⟪Q (F₀ q i j : PeriodicSignalL2), (F₀ q i j : PeriodicSignalL2)⟫_ℂ).re
    rw [hQ]
    exact @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V
      test.mask test.maskMeasurable test.maskBound test.maskNonneg (F₀ q i j)
  have hcross (q : ℝ) (i j : Fin 3) : ‖⟪Q (F t i j), F q i j⟫_ℂ‖ ≤
      Real.sqrt (⟪Q (F t i j), F t i j⟫_ℂ).re * Real.sqrt (⟪Q (F q i j), F q i j⟫_ℂ).re := by
    change ‖⟪Q (F₀ t i j : PeriodicSignalL2), (F₀ q i j : PeriodicSignalL2)⟫_ℂ‖ ≤
      Real.sqrt (⟪Q (F₀ t i j : PeriodicSignalL2), (F₀ t i j : PeriodicSignalL2)⟫_ℂ).re *
        Real.sqrt (⟪Q (F₀ q i j : PeriodicSignalL2), (F₀ q i j : PeriodicSignalL2)⟫_ℂ).re
    rw [hQ, hQ]
    exact @norm_inner_antiWick_le_quadratic _ PeriodicMeanZeroL2 _ _ _ _ periodicMeanZeroComplete V _
      test.maskMeasurable test.maskBound test.maskNonneg (F₀ t i j) (F₀ q i j)
  have hdiag (q : ℝ) (i j : Fin 3) : 0 ≤ (⟪Q (F q i j), F q i j⟫_ℂ).re :=
    (sq_nonneg _).trans (hquad q i j)
  have hnorm : (∑ n ∈ D, ∑ i : Fin 3, ‖w n i‖ ^ 2) ≤ R ^ 2 * W t := by
    have hraw (n : WaveVector) (hn : n ∈ D) (i : Fin 3) :
        ‖raw n i‖ ^ 2 ≤ R ^ 2 * ∑ j : Fin 3, ‖coeff i j n‖ ^ 2 := by
      have hfreq : (∑ j : Fin 3, ‖d n j‖ ^ 2) = frequencyMagnitude n ^ 2 := by
        rw [frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg n)]
        simp only [d, waveLengthSq, norm_mul, norm_frequencyUnit, Complex.norm_intCast, mul_pow, sq_abs,
          Finset.mul_sum]
      have hbound : ‖raw n i‖ ≤ R * Real.sqrt (∑ j : Fin 3, ‖coeff i j n‖ ^ 2) := calc
        _ ≤ ∑ j : Fin 3, ‖d n j‖ * ‖coeff i j n‖ := by
          simpa only [raw, norm_mul, Complex.norm_conj] using (norm_sum_le Finset.univ
            (fun j : Fin 3 => (starRingEnd ℂ) (d n j) * coeff i j n))
        _ ≤ _ := by
          have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
            (fun j : Fin 3 => ‖d n j‖) (fun j : Fin 3 => ‖coeff i j n‖)
          rw [hfreq, Real.sqrt_sq (frequencyMagnitude_nonneg n)] at h
          exact h.trans (mul_le_mul_of_nonneg_right (hband n hn) (Real.sqrt_nonneg _))
      simpa only [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)] using
        pow_le_pow_left₀ (norm_nonneg _) hbound 2
    calc
      _ ≤ ∑ n ∈ D, ∑ i : Fin 3, ‖raw n i‖ ^ 2 := Finset.sum_le_sum fun n hn => by
        simpa only [w, if_pos hn] using sum_sq_norm_lerayMode_le n (raw n)
      _ ≤ ∑ n ∈ D, ∑ i : Fin 3, R ^ 2 * ∑ j : Fin 3, ‖coeff i j n‖ ^ 2 :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun i _ => hraw n hn i
      _ = R ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ D, ‖coeff i j n‖ ^ 2 := by
        simp only [Finset.mul_sum]
        simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := D)]
      _ ≤ _ := by
        rw [hW]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_) (sq_nonneg _)
        have h : ‖Q (F t i j)‖ ^ 2 = ∑ n ∈ D, ‖coeff i j n‖ ^ 2 := by
          rw [hfinite, norm_sq_periodicModeSynthesis]
        exact h.ge.trans (hquad t i j)
  have hpairHit : periodicBandPairing D w (c t) = (level : ℂ) := by
    rw [hpair t ⟨hrt, le_rfl⟩, ← show W t = level from hhit, hW t]
    simp only [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hself : Q.adjoint = Q := periodicAmbientAntiWick_adjoint_eq
      (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
      (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) test.mask test.maskMeasurable test.maskBound
    let z := ⟪Q (F t i j), F t i j⟫_ℂ
    have hz : (starRingEnd ℂ) z = z := by
      dsimp only [z]
      rw [inner_conj_symm, ← ContinuousLinearMap.adjoint_inner_left, hself]
    have him := congrArg Complex.im hz
    rw [Complex.conj_im] at him
    exact Complex.ext rfl (by simp only [Complex.ofReal_im]; linarith only [him])
  have hsol (n : WaveVector) : waveDot n (w n) = 0 := by
    by_cases hn : n ∈ D
    · simpa only [w, if_pos hn] using waveDot_lerayMode n (raw n)
    · simp [w, hn, waveDot]
  refine FourierBandVelocityTest.of_pairing (D := D) (w := w) hlevel hR le_rfl
    (fun n hn => by simp only [w, if_neg hn]) hsol ?_ hpairHit ?_
  · simpa only [W, hhit] using hnorm
  · intro q hq
    change ‖periodicBandPairing D w (c q)‖ < level
    rw [hpair q ⟨hq.1, hq.2.le⟩]
    have hupper : ‖∑ i : Fin 3, ∑ j : Fin 3, ⟪Q (F t i j), F q i j⟫_ℂ‖ ≤
        Real.sqrt (W t) * Real.sqrt (W q) := by
      calc
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖⟪Q (F t i j), F q i j⟫_ℂ‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3,
            Real.sqrt (⟪Q (F t i j), F t i j⟫_ℂ).re * Real.sqrt (⟪Q (F q i j), F q i j⟫_ℂ).re :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hcross q i j
        _ ≤ _ := by
          have hsquare (a : ℝ) (i j : Fin 3) : (Real.sqrt (⟪Q (F a i j), F a i j⟫_ℂ).re) ^ 2 =
              (⟪Q (F a i j), F a i j⟫_ℂ).re := Real.sq_sqrt (hdiag a i j)
          rw [hW t, hW q]
          simpa only [Finset.sum_product, hsquare] using (Real.sum_mul_le_sqrt_mul_sqrt
            ((Finset.univ : Finset (Fin 3)) ×ˢ (Finset.univ : Finset (Fin 3)))
            (fun z => Real.sqrt (⟪Q (F t z.1 z.2), F t z.1 z.2⟫_ℂ).re)
            (fun z => Real.sqrt (⟪Q (F q z.1 z.2), F q z.1 z.2⟫_ℂ).re))
    have hq₀ : 0 ≤ W q := by rw [hW]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hdiag q i j
    have hlt : W q < level := hbefore q hq
    have heq : W t = level := hhit
    rw [heq] at hupper
    refine hupper.trans_lt ?_
    simpa only [← pow_two, Real.sq_sqrt hlevel.le] using
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hq₀ hlt) (Real.sqrt_pos.mpr hlevel)

/-- A retained first hit carries a fixed solenoidal test at that same time. -/
def PeriodicRetainedTransitionTest.HasEarlierMaskGradientVelocityTest
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (ledger a t level R : ℝ) : Prop :=
  ∃ q ∈ Ioo a t, level < test.maskGradientPower u q ∧
    ∃ v ∈ Ioo ledger q, test.maskGradientPower u v = level ∧
      (∀ z ∈ Ico ledger v, test.maskGradientPower u z < level) ∧
      FourierBandVelocityTest (K.biUnion periodicDyadicBandModes) u ledger v level R

theorem PeriodicRetainedTransitionTest.HasEarlierMaskGradientCrossing.velocityTest
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν ledger a t level R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {test : PeriodicRetainedTransitionTest K N E L} (h : test.HasEarlierMaskGradientCrossing u ledger a t level)
    (hu : SolvesOn (before T) ν u₀ u p) (hledger : 0 ≤ ledger) (ht : t < T)
    (hlevel : 0 < level) (hR : 0 < R)
    (hband : ∀ n ∈ K.biUnion periodicDyadicBandModes, frequencyMagnitude n ≤ R) :
    test.HasEarlierMaskGradientVelocityTest u ledger a t level R := by
  obtain ⟨q, hq, hdetect, v, hv, hval, hprior⟩ := h
  exact ⟨q, hq, hdetect, v, hv, hval, hprior,
    test.exists_velocityTest_at_maskGradientCrossing hu hledger hv.1.le (hv.2.trans (hq.2.trans ht))
      hlevel hR hband hval hprior⟩

/-- The same velocity test drives the heat bundle once the reset gradient
    bounds the part inherited through the linear heat evolution. -/
theorem IsFourierBandVelocityTest.hasTransportHeatPackets
    {T ν b t scale level α R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (h : IsFourierBandVelocityTest D u b t level R v) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hb : 0 ≤ b) (hbt : b < t) (ht : t < T)
    (hlevel : 0 < level) (hα : 0 < α) (hR : 0 < R) (hrad : 4 * R ^ 2 ≤ α ^ 2 * scale ^ 4)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R)
    (hgrad : (∑ k ∈ D, frequencyMagnitude k ^ 2 * velocityModeEnergy (fun x => u (x, b)) k) ≤
      level / scale ^ 4) :
    hu.HasTransportHeatPackets D v α R (Real.sqrt level / R) b t := by
  obtain ⟨_, hsol, hunit, hhit, _⟩ := h
  have hhalf : 2 * level / 2 = level := by ring
  have hpackets := hu.hasTransportHeatPackets_of_bandGradient_reset (frontier := 2 * level)
    hν hmean hb hbt ht (mul_pos (by norm_num) hlevel) hα hR hrad D
    (fun n hn => (hband n hn).1) (fun n hn => (hband n hn).2) v (fun n _ => hsol n) hunit
    (by rwa [hhalf]) (by rwa [hhalf])
  simpa only [hhalf] using hpackets

private theorem MarkedGradientVelocityTest.lowFrequencyVelocity
    {T ν r t level R M : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrt : r ≤ t) (ht : t < T)
    {P : Finset OwnershipInputPacketIndex} {inputs : Finset WaveVector}
    (hband : ownershipInputClusterModes P \ inputs ⊆ annularCutoffModes M)
    (h : MarkedGradientVelocityTest P inputs u r t level R) :
    MarkedGradientVelocityTest P inputs
      (fun z => periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1) r t level R := by
  let D := ownershipInputClusterModes P \ inputs
  let U : Velocity := fun z => periodicLowFrequencyVelocity M (fun x => u (x, z.2)) z.1
  obtain ⟨v, hsupport, hsol, hnorm, hhit, hfirst⟩ := h
  have hpair (q : ℝ) (hq : q ∈ Icc r t) :
      periodicBandPairing D v (velocityFourierCoeff (fun x => U (x, q))) =
        periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, q))) := by
    apply Finset.sum_congr rfl
    intro n hn
    change (∑ i : Fin 3, (starRingEnd ℂ) (v n i) *
      velocityFourierCoeff (periodicLowFrequencyVelocity M (fun x => u (x, q))) n i) = _
    rw [velocityFourierCoeff_periodicLowFrequencyVelocity
      (hu.smoothPeriodicSolenoidal_slice ⟨hr.trans hq.1, hq.2.trans_lt ht⟩), if_pos (hband hn)]
  refine ⟨v, hsupport, hsol, hnorm, ?_, ?_⟩
  · rwa [hpair t ⟨hrt, le_rfl⟩]
  · intro q hq
    rw [hpair q ⟨hq.1, hq.2.le⟩, hpair t ⟨hrt, le_rfl⟩]
    exact hfirst q hq

set_option maxHeartbeats 1400000 in
/-- Retaining the marked modes controls their physical input power by the
    mask gradient form, with the omitted modes and frame leakage explicit. -/
private theorem PeriodicRetainedTransitionTest.ownershipInputClusterPower_le_maskGradientPower
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν t ε : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (P : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (hinputs : inputs ⊆ E) (hε : 0 ≤ ε)
    (hretain : periodicFourierModesDeficit test.mask (ownershipInputClusterModes P ∩ inputs) ≤ ε) :
    hu.ownershipInputClusterPower P t ≤ 2 * test.maskGradientPower u t +
      2 * ε * cellIntegral 0 (gradientSquared (fun x => u (x, t))) + markedGradientTail P inputs u t := by
  classical
  let C := ownershipInputClusterModes P
  let S := C ∩ inputs
  let w (x : Space) := u (x, t)
  let Q := periodicDyadicAmbientAntiWick test.mask test.maskMeasurable test.maskBound
  let D (i j : Fin 3) := periodicSpectralDerivative E j (periodicModeSynthesis E (fun n => velocityFourierCoeff w n i))
  let B (n : WaveVector) := frequencyMagnitude n ^ 2 * velocityModeEnergy w n
  have hSE : S ⊆ E := Finset.inter_subset_right.trans hinputs
  have hS₀ : (0 : WaveVector) ∉ S := fun hn => test.zeroNotMem (hSE hn)
  have hD₀ (i j : Fin 3) : D i j ∈ periodicMeanZero := by
    apply (mem_periodicMeanZero _).mpr
    dsimp only [D]
    rw [periodicSpectralDerivative_synthesis, mFourierCoeff_periodicModeSynthesis, if_neg test.zeroNotMem]
  have hmode (n : WaveVector) (hn : n ∈ S) (i j : Fin 3) :
      periodicModeFunctional n (D i j) = (frequencyUnit * (n j : ℂ)) * velocityFourierCoeff w n i := by
    simp only [D, periodicSpectralDerivative_synthesis, periodicModeFunctional_apply,
      mFourierCoeff_periodicModeSynthesis, if_pos (hSE hn)]
  have hband : (∑ n ∈ S, B n) = ∑ i : Fin 3, ∑ j : Fin 3, ∑ n ∈ S,
      ‖periodicModeFunctional n (D i j)‖ ^ 2 := by
    calc
      _ = ∑ n ∈ S, ∑ i : Fin 3, ‖gradientAmplitude w (n, i)‖ ^ 2 := by
        simp only [B, gradientAmplitude, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (frequencyMagnitude_nonneg _), mul_pow, ← Finset.mul_sum, velocityModeEnergy]
      _ = ∑ n ∈ S, ∑ i : Fin 3, ∑ j : Fin 3, ‖periodicModeFunctional n (D i j)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro n hn
        exact Finset.sum_congr rfl fun i _ => by
          simp_rw [hmode n hn i, ← gradientAmplitude_sq_eq_sum]
      _ = _ := by simp_rw [Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin 3)))]
  have hD (i j : Fin 3) : (∑ n ∈ S, ‖periodicModeFunctional n (D i j)‖ ^ 2) ≤
      2 * (⟪Q (D i j), D i j⟫_ℂ).re + 2 * ε * ‖D i j‖ ^ 2 :=
    sum_sq_periodicModeFunctional_le_of_mask_deficit test.mask test.maskMeasurable test.maskBound
      test.maskNonneg S hS₀ ⟨D i j, hD₀ i j⟩ hretain
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have hgrad : (∑ i : Fin 3, ∑ j : Fin 3, ‖D i j‖ ^ 2) ≤ cellIntegral 0 (gradientSquared w) :=
    sum_periodicSpectralDerivative_norm_sq_le_cellGradient E hreg.1 hreg.2.1 0
  have hcore : (∑ n ∈ S, B n) ≤ 2 * test.maskGradientPower u t + 2 * ε * cellIntegral 0 (gradientSquared w) := by
    calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, (2 * (⟪Q (D i j), D i j⟫_ℂ).re + 2 * ε * ‖D i j‖ ^ 2) :=
        hband.le.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hD i j)
      _ = 2 * test.maskGradientPower u t + 2 * ε * ∑ i : Fin 3, ∑ j : Fin 3, ‖D i j‖ ^ 2 := by
        simp only [PeriodicRetainedTransitionTest.maskGradientPower, D, w, Q, Finset.mul_sum, Finset.sum_add_distrib]
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hgrad (mul_nonneg (by norm_num) hε))
  have htail : C \ S = C \ inputs := by
    ext n
    simp only [S, Finset.mem_sdiff, Finset.mem_inter]
    tauto
  calc
    _ ≤ ∑ n ∈ C, B n := hu.ownershipInputClusterPower_le_bandGradient ht P
    _ = (∑ n ∈ S, B n) + markedGradientTail P inputs u t := by
      change _ = (∑ n ∈ S, B n) + ∑ n ∈ C \ inputs, B n
      rw [add_comm, ← htail, Finset.sum_sdiff (f := B) Finset.inter_subset_left]
    _ ≤ _ := add_le_add hcore le_rfl

set_option maxHeartbeats 1400000 in
/-- Keep the input power inside the retained gradient integral. The uniform
    gradient cap bounds the frame leakage and recovers the dissipation bound. -/
private theorem PeriodicRetainedTransitionTest.markedHeatCharge_weighted
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a t ε cap charge : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (hat : a ≤ t) (ht : t < T) (P : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (hinputs : inputs ⊆ E) (hε : 0 ≤ ε)
    (hgradient : ∀ q ∈ Icc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ cap)
    (hretain : periodicFourierModesDeficit test.mask (ownershipInputClusterModes P ∩ inputs) ≤ ε)
    (hcharge : charge ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) :
    let X := hu.ownershipInputClusterPower P
    let W := test.maskGradientPower u
    let weighted := ∫ q in Ioc a t, X q * W q
    weighted ≤ cap * test.maskDissipation u a t ∧
      charge ≤ 2 * weighted +
        cap * (2 * ε * (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))))) +
        ∫ q in Ioc a t, X q * markedGradientTail P inputs u q := by
  intro X W weighted
  let I := Ioc a t
  let G (q : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, q)))
  let U := markedGradientTail P inputs u
  have hreg (q : ℝ) (hq : q ∈ I) : q ∈ Ico 0 T := ⟨ha.trans hq.1.le, hq.2.trans_lt ht⟩
  have hX : ContinuousOn X (Icc a t) := (hu.continuousOn_ownershipInputClusterPower ht P).mono (Icc_subset_Icc_left ha)
  have hUse {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a t)) : IntegrableOn f I :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hW : ContinuousOn W (Icc a t) := test.continuousOn_maskGradientPower hu ha ht
  have hU : ContinuousOn U (Icc a t) :=
    (hu.continuousOn_markedGradientTail ht P inputs).mono (Icc_subset_Icc_left ha)
  have hG : IntegrableOn G I := (hu.integrableOn_slice_gradientSquared ht 0).mono_set
    (fun _ hq => ⟨(hreg _ hq).1, hq.2⟩)
  have hpoint (q : ℝ) (hq : q ∈ I) : X q ≤ 2 * W q + 2 * ε * G q + U q :=
    test.ownershipInputClusterPower_le_maskGradientPower hu (hreg q hq) P inputs hinputs hε hretain
  have hXcap (q : ℝ) (hq : q ∈ I) : X q ≤ cap :=
    (hu.ownershipInputClusterPower_le_gradientSquared (hreg q hq) P 0).trans
      (hgradient q (Ioc_subset_Icc_self hq))
  have hW₀ (q : ℝ) : 0 ≤ W q := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg test.mask test.maskMeasurable
      test.maskBound test.maskNonneg E j _
  have hWeighted := hUse (hX.mul hW)
  refine ⟨?_, ?_⟩
  · rw [show test.maskDissipation u a t = ∫ q in I, W q from intervalIntegral.integral_of_le hat,
      ← integral_const_mul]
    exact setIntegral_mono_on hWeighted ((hUse hW).const_mul cap) measurableSet_Ioc
      (fun q hq => mul_le_mul_of_nonneg_right (hXcap q hq) (hW₀ q))
  have hbounded (q : ℝ) (hq : q ∈ I) : X q ^ 2 ≤
      (2 * (X q * W q) + cap * (2 * ε * G q)) + X q * U q := by
    have hleak₀ : 0 ≤ 2 * ε * G q := mul_nonneg (by positivity) (integral_nonneg (gradientSquared_nonneg _))
    calc
      _ ≤ X q * (2 * W q + 2 * ε * G q + U q) := by
        rw [pow_two]
        exact mul_le_mul_of_nonneg_left (hpoint q hq) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (2 * (X q * W q) + X q * (2 * ε * G q)) + X q * U q := by ring
      _ ≤ _ := add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (hXcap q hq) hleak₀)) le_rfl
  have hIntW := hWeighted.const_mul (2 : ℝ)
  have hIntG := (hG.const_mul (2 * ε)).const_mul cap
  have hIntTail : IntegrableOn (fun q => X q * U q) I := hUse (hX.mul hU)
  calc
    _ ≤ ∫ q in I, X q ^ 2 := hcharge
    _ ≤ ∫ q in I, (2 * (X q * W q) + cap * (2 * ε * G q)) + X q * U q :=
      setIntegral_mono_on (hUse (hX.pow 2)) ((hIntW.add hIntG).add hIntTail) measurableSet_Ioc hbounded
    _ = _ := by
      have hsum : (∫ q in I, (2 * (X q * W q) + cap * (2 * ε * G q)) + X q * U q) =
          (∫ q in I, 2 * (X q * W q) + cap * (2 * ε * G q)) + ∫ q in I, X q * U q :=
        integral_add (hIntW.add hIntG) hIntTail
      have hsplit : (∫ q in I, 2 * (X q * W q) + cap * (2 * ε * G q)) =
          (∫ q in I, 2 * (X q * W q)) + ∫ q in I, cap * (2 * ε * G q) := integral_add hIntW hIntG
      rw [hsum, hsplit]
      simp only [weighted, I, G, U, integral_const_mul]

private theorem PeriodicRetainedTransitionTest.exists_earlier_maskGradientPower
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a t d budget : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (ht : t < T) (hd : 0 < d) (hbudget : 0 < budget) (P : Finset OwnershipInputPacketIndex)
    (hcap : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ budget)
    (hcharge : d ^ 2 / 8 ≤ 2 * (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q)) :
    ∃ q ∈ Ioo a t, d ^ 2 / (32 * budget) < test.maskGradientPower u q := by
  let level := d ^ 2 / (32 * budget)
  let X := hu.ownershipInputClusterPower P
  let W := test.maskGradientPower u
  have hlevel : 0 ≤ level := by dsimp only [level]; positivity
  by_contra! hsmall
  have hX₀ (q : ℝ) : 0 ≤ X q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : IntegrableOn X (Ioo a t) :=
    (((hu.continuousOn_ownershipInputClusterPower ht P).integrableOn_compact isCompact_Icc).mono_set
      (fun _ hq => ⟨ha.trans hq.1.le, hq.2.le⟩))
  have hbound : (∫ q in Ioc a t, X q * W q) ≤ level * (∫ q in Ioc a t, X q) := by
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    apply integral_mono_of_nonneg
      (ae_of_all _ fun q => mul_nonneg (hX₀ q) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg test.mask test.maskMeasurable
          test.maskBound test.maskNonneg E j _)) (hX.const_mul level)
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact (mul_le_mul_of_nonneg_left (hsmall q hq) (hX₀ q)).trans_eq (mul_comm _ _)
  have hmass := hbound.trans (mul_le_mul_of_nonneg_left hcap hlevel)
  have hproduct : level * budget = d ^ 2 / 32 := by
    dsimp only [level]
    field_simp [hbudget.ne']
  rw [hproduct] at hmass
  linarith only [hcharge, hmass, sq_pos_of_pos hd]

set_option maxHeartbeats 1000000 in
/-- A squared input charge with a bounded integral has an earlier input
    crossing at a fixed positive fraction of that charge. -/
theorem SolvesOn.exists_earlier_inputClusterPower_of_squared_integral
    {T ν a t d budget : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ha : 0 ≤ a) (ht : t < T)
    (hd : 0 < d) (hbudget : 0 < budget) (P : Finset OwnershipInputPacketIndex)
    (hcap : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ budget)
    (hmass : d ^ 2 / 2 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) :
    ∃ q ∈ Ioo a t, d ^ 2 / (4 * budget) < hu.ownershipInputClusterPower P q := by
  let level := d ^ 2 / (4 * budget)
  let X := hu.ownershipInputClusterPower P
  have hlevel : 0 ≤ level := by dsimp only [level]; positivity
  by_contra! hsmall
  have hX₀ (q : ℝ) : 0 ≤ X q := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : IntegrableOn X (Ioo a t) :=
    (((hu.continuousOn_ownershipInputClusterPower ht P).integrableOn_compact isCompact_Icc).mono_set
      (fun _ hq => ⟨ha.trans hq.1.le, hq.2.le⟩))
  have hXsq : IntegrableOn (fun q => X q ^ 2) (Ioo a t) :=
    (((hu.continuousOn_ownershipInputClusterPower ht P).pow 2).integrableOn_compact isCompact_Icc).mono_set
      (fun _ hq => ⟨ha.trans hq.1.le, hq.2.le⟩)
  have hbound : (∫ q in Ioc a t, X q ^ 2) ≤ level * (∫ q in Ioc a t, X q) := by
    rw [← integral_const_mul, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on hXsq (hX.const_mul level) measurableSet_Ioo (fun q hq => by
      rw [pow_two, mul_comm level]
      exact mul_le_mul_of_nonneg_left (hsmall q hq) (hX₀ q))
  have hmass' := hmass.trans (hbound.trans (mul_le_mul_of_nonneg_left hcap hlevel))
  have hproduct : level * budget = d ^ 2 / 4 := by
    dsimp only [level]
    field_simp
  rw [hproduct] at hmass'
  linarith only [hmass', sq_pos_of_pos hd]

private noncomputable def PeriodicRetainedTransitionTest.residualSource
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (u : Velocity) (t : ℝ) : PhysicalPeriodicSource :=
  periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
    test.second test.selector (velocityFourierCoeff (fun x => u (x, t)))

open scoped Classical in
/-- The contribution of the registered pairs whose residual input is marked. -/
noncomputable def PeriodicRetainedTransitionTest.markedResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) (a q : ℝ) : ℝ :=
  ownershipMarkedPacketWork a q (J.filter fun z => (if test.second then z.2 else z.1) ∈ marked)
    (test.residualSource u) (normalizedFourierSourceAt hu zero_lt_one 0)

open scoped Classical in
/-- The residual work over the complement of the marked spatial pairs. -/
noncomputable def PeriodicRetainedTransitionTest.unmarkedResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex) (a q : ℝ) : ℝ :=
  let selected := J.filter fun z => (if test.second then z.2 else z.1) ∈ marked
  let G := test.residualSource u
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  ∫ t in a..q, (∑' z : {z : OwnershipSpatialSourceIndex // z ∉ selected},
    ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re

private theorem PeriodicRetainedTransitionTest.runningWork_eq_residualSourcePairing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (ha : 0 ≤ a) (haq : a ≤ q) (hq : q < T) :
    test.runningWork u a q = ∫ t in a..q, (⟪test.residualSource u t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re := by
  unfold PeriodicRetainedTransitionTest.runningWork
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc a q := by simpa only [uIcc_of_le haq] using ht
  exact (congrArg Complex.re (hu.lowMixedRegistrySourceTest_pairing ⟨ha.trans ht'.1, ht'.2.trans_lt hq⟩
    K test.shells N test.shellsBelow E test.zeroNotMem test.sectionCovered test.shellsCovered
    test.mask test.maskMeasurable test.maskBound test.maskSupported test.second test.selector
    test.selectorMeasurable test.selectorBound)).symm

/-- The actual signed crossing work splits into the marked work and the
    pairing over all remaining spatial packet pairs. -/
theorem PeriodicRetainedTransitionTest.runningWork_eq_marked_add_unmarked
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (ha : 0 ≤ a) (haq : a ≤ q) (hq : q < T) :
    test.runningWork u a q = test.markedResidualWork hu J marked a q + test.unmarkedResidualWork hu J marked a q := by
  classical
  let selected := J.filter fun z => (if test.second then z.2 else z.1) ∈ marked
  let V := physicalSourcePacketAnalysis
  let G := test.residualSource u
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let c (t : ℝ) (z : OwnershipSpatialSourceIndex) := ⟪V (G t) z, V (F t) z⟫_ℂ
  let full (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  let spent (t : ℝ) := (∑ z ∈ selected, c t z).re
  let remain (t : ℝ) := (∑' z : {z : OwnershipSpatialSourceIndex // z ∉ selected}, c t z).re
  have hsplit (t : ℝ) : spent t + remain t = full t := by
    have hsum : Summable (c t) := lp.summable_inner (V (G t)) (V (F t))
    have h := hsum.sum_add_tsum_subtype_compl selected
    rw [← lp.inner_eq_tsum, V.inner_map_map] at h
    exact congrArg Complex.re h
  have hG : ContinuousOn G (Icc a q) :=
    continuousOn_periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.second test.selector test.selectorMeasurable test.selectorBound _
      (fun n => (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left ha))
  have hF : ContinuousOn F (Icc a q) := (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left ha)
  have hfull : ContinuousOn full (Icc a q) := Complex.continuous_re.comp_continuousOn (hG.inner hF)
  have hspent : ContinuousOn spent (Icc a q) := by
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_finset_sum
    intro z _
    simp only [c, V, physicalSourcePacketAnalysis_apply]
    exact (continuousOn_const.inner hG).inner (continuousOn_const.inner hF)
  have hremain : ContinuousOn remain (Icc a q) := by
    rw [show remain = fun t => full t - spent t from funext fun t => by linarith only [hsplit t]]
    exact hfull.sub hspent
  change test.runningWork u a q = (∫ t in a..q, spent t) + ∫ t in a..q, remain t
  rw [← intervalIntegral.integral_add (hspent.intervalIntegrable_of_Icc haq) (hremain.intervalIntegrable_of_Icc haq),
    test.runningWork_eq_residualSourcePairing hu ha haq hq]
  apply intervalIntegral.integral_congr
  exact fun t _ => (hsplit t).symm

private theorem PeriodicRetainedTransitionTest.integral_sub_marked_eq_unmarkedResidualWork
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν a q : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (ha : 0 ≤ a) (haq : a ≤ q) (hq : q < T) :
    (∫ t in a..q, (⟪test.residualSource u t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) -
      test.markedResidualWork hu J marked a q = test.unmarkedResidualWork hu J marked a q := by
  rw [← test.runningWork_eq_residualSourcePairing hu ha haq hq,
    test.runningWork_eq_marked_add_unmarked hu J marked ha haq hq, add_sub_cancel_left]

/-- The complementary signed work reaches its first positive frontier
    with the same mask, selector, and marked spatial pairs. -/
theorem PeriodicRetainedTransitionTest.first_unmarkedResidualWork_crossing
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L T ν r q level : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (test : PeriodicRetainedTransitionTest K N E L) (hu : SolvesOn (before T) ν u₀ u p)
    (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex)
    (hr : 0 ≤ r) (hrq : r ≤ q) (hq : q < T) (hlevel : 0 < level)
    (hcharged : level < test.unmarkedResidualWork hu J marked r q) :
    ∃ v ∈ Ioo r q, test.unmarkedResidualWork hu J marked r v = level ∧
      ∀ t ∈ Ico r v, test.unmarkedResidualWork hu J marked r t < level := by
  classical
  let G := test.residualSource u
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let selected := J.filter fun z => (if test.second then z.2 else z.1) ∈ marked
  let work := test.unmarkedResidualWork hu J marked r
  have hG : ContinuousOn G (Icc r q) :=
    continuousOn_periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.second test.selector test.selectorMeasurable test.selectorBound _
      (fun n => (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr))
  have hF : ContinuousOn F (Icc r q) := (hu.continuousOn_physicalPeriodicSource hq).mono (Icc_subset_Icc_left hr)
  have hpair := Complex.continuous_re.comp_continuousOn (hG.inner hF)
  have hmarked : ContinuousOn (fun t => (∑ z ∈ selected,
      ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re) (Icc r q) := by
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_finset_sum
    intro z _
    simp only [physicalSourcePacketAnalysis_apply]
    exact (continuousOn_const.inner hG).inner (continuousOn_const.inner hF)
  have hcont : ContinuousOn work (Icc r q) := by
    have h := (intervalIntegral.continuousOn_primitive_interval'
      (hpair.intervalIntegrable_of_Icc (μ := volume) hrq) (left_mem_uIcc : r ∈ uIcc r q)).sub
      (intervalIntegral.continuousOn_primitive_interval'
        (hmarked.intervalIntegrable_of_Icc (μ := volume) hrq) (left_mem_uIcc : r ∈ uIcc r q))
    rw [uIcc_of_le hrq] at h
    exact h.congr (fun t ht => (test.integral_sub_marked_eq_unmarkedResidualWork hu J marked hr ht.1 (ht.2.trans_lt hq)).symm)
  have hreset : work r < level := by
    simpa only [work, PeriodicRetainedTransitionTest.unmarkedResidualWork, intervalIntegral.integral_same] using hlevel
  obtain ⟨v, hv, hhit, hfirst⟩ := exists_first_crossing hrq hcont hreset hcharged.le
  exact ⟨v, ⟨hv.1, hv.2.lt_of_ne (fun he => hcharged.ne (he ▸ hhit.symm))⟩, hhit, hfirst⟩

/-- The packet deficit is measured on the same Fourier cut as the signed test. -/
def PeriodicRetainedTransitionTest.RetainsResidualInputs
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (δ : ℝ) (marked : Finset OwnershipInputPacketIndex) : Prop :=
  ∀ j ∈ marked,
    let f := periodicSolenoidalSectionSignal E test.zeroNotMem (ownershipInverseGradientPacket (retainedRegistryInputModes N E) j)
    16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 *
      ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2 ∂periodicMultiscaleMeasure) ≤ δ ^ 2

set_option maxHeartbeats 1900000 in
/-- A single deficit for a finite spatial registry bounds its marked
    residual work on every subinterval and for every eligible selector. -/
theorem SolvesOn.exists_retainedTransition_markedResidualWork_bound
    {T ν s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hs : s < T) (N : ℕ) (J : Finset OwnershipSpatialSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ}
      (test : PeriodicRetainedTransitionTest K N E L) (marked : Finset OwnershipInputPacketIndex),
      test.RetainsResidualInputs δ marked → ∀ {a q : ℝ}, 0 ≤ a → a ≤ q → q ≤ s →
      |test.markedResidualWork hu J marked a q| ≤ ε := by
  classical
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  let labels := ownershipRegistryInputLabels J
  obtain ⟨B, hB, hpacket⟩ := exists_uniform_norm_inverseGradientPacket_cuts U
    (zero_notMem_annularCutoffModes _) labels
  obtain ⟨C, hC, hcoeff⟩ := exists_norm_inner_periodicLowMixedRegistrySourceTest_le_of_retention N
  obtain ⟨V₀, hV₀, hloc⟩ := exists_norm_periodicLerayLocalizedSectionSignal_le
  let V := V₀ * Real.sqrt (cellEnergy 0 u₀)
  have hV : 0 ≤ V := mul_nonneg hV₀ (Real.sqrt_nonneg _)
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hF : ContinuousOn F (Icc 0 s) := hu.continuousOn_physicalPeriodicSource hs
  obtain ⟨F₀, hF₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hF
  let Fmax := max 1 F₀
  have hFmax : 0 ≤ Fmax := zero_le_one.trans (le_max_left _ _)
  let weight := (J.card : ℝ) * (C * B * V) * Fmax
  have hweight : 0 ≤ weight := by positivity
  let δ := ε / (1 + weight * max 0 s)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  refine ⟨δ, hδ, ?_⟩
  intro K E L test marked hretain a q ha haq hqs
  let G := test.residualSource u
  let selected := J.filter fun z => (if test.second then z.2 else z.1) ∈ marked
  let W (t : ℝ) := (∑ z ∈ selected, ⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ).re
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let D := retainedRegistryInputModes N E
  have hDE : D ⊆ E := Finset.filter_subset _ _
  have hDU : D ⊆ U := retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem
  have hG : ContinuousOn G (Icc a q) :=
    continuousOn_periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.second test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc ha hqs))
  have hW : ContinuousOn W (Icc a q) := by
    apply Complex.continuous_re.comp_continuousOn
    apply continuousOn_finset_sum
    intro z _
    simp only [physicalSourcePacketAnalysis_apply]
    exact (continuousOn_const.inner hG).inner (continuousOn_const.inner (hF.mono (Icc_subset_Icc ha hqs)))
  have hpair (t : ℝ) (ht : t ∈ Icc a q) (z : OwnershipSpatialSourceIndex) (hz : z ∈ selected) :
      ‖physicalSourcePacketAnalysis (G t) z‖ ≤ C * B * V * δ := by
    obtain ⟨hzJ, hzmark⟩ := Finset.mem_filter.mp hz
    let left := if test.second then z.1 else z.2
    let right := if test.second then z.2 else z.1
    have hleft : left ∈ labels := by
      dsimp only [left]
      split
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
    have htreg : t ∈ Ico 0 T := ⟨ha.trans ht.1, ht.2.trans_lt (hqs.trans_lt hs)⟩
    have hv (i : Fin 3) :
        ‖periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
          (fun n => if n ∈ D then c t n else 0) i‖ ≤ V :=
      hloc K E test.zeroNotMem test.sectionCovered test.mask test.maskMeasurable test.maskBound test.maskSupported
        _ _ (Real.sqrt_nonneg _) (hu.norm_cutSolenoidalSection_le_initial hν htreg D E test.zeroNotMem hDE) i
    have hr (i : Fin 3) :
        ‖periodicSolenoidalSectionSignal E test.zeroNotMem (ownershipInverseGradientPacket D right) i -
          periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound
            (ownershipInverseGradientPacket D right) i‖ ≤ δ :=
      le_of_sq_le_sq ((norm_sq_periodicLerayLocalizedSectionSignal_sub_le_frame_deficit E test.zeroNotMem
        test.mask test.maskMeasurable test.maskBound (ownershipInverseGradientPacket D right) i).trans
        (hretain right hzmark)) hδ.le
    rw [physicalSourcePacketAnalysis_apply, ← inner_conj_symm, Complex.norm_conj]
    exact hcoeff K test.shells E test.zeroNotMem test.sectionCovered (fun k hk => (test.shellsBelow k hk).le)
      test.mask test.maskMeasurable test.maskBound test.maskSupported
      test.second test.selector test.selectorMeasurable test.selectorBound (c t) z B V δ hB hV hδ.le
      (hpacket E test.zeroNotMem D hDU hDE left hleft) hv hr
  have hcard : (selected.card : ℝ) ≤ J.card := by
    exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)
  have hpoint (t : ℝ) (ht : t ∈ Icc a q) : |W t| ≤ δ * weight := by
    have hnormF (z : OwnershipSpatialSourceIndex) : ‖physicalSourcePacketAnalysis (F t) z‖ ≤ Fmax :=
      ((lp.norm_apply_le_norm (by norm_num) (physicalSourcePacketAnalysis (F t)) z).trans_eq
        (LinearIsometry.norm_map physicalSourcePacketAnalysis (F t))).trans
        ((hF₀ t ⟨ha.trans ht.1, ht.2.trans hqs⟩).trans (le_max_right _ _))
    have hcoefficient : 0 ≤ C * B * V * δ := mul_nonneg (mul_nonneg (mul_nonneg hC hB) hV) hδ.le
    calc
      _ ≤ ∑ z ∈ selected, ‖⟪physicalSourcePacketAnalysis (G t) z, physicalSourcePacketAnalysis (F t) z⟫_ℂ‖ :=
        (Complex.abs_re_le_norm _).trans (norm_sum_le _ _)
      _ ≤ ∑ z ∈ selected, (C * B * V * δ) * Fmax := Finset.sum_le_sum fun z hz =>
        (norm_inner_le_norm _ _).trans (mul_le_mul (hpair t ht z hz) (hnormF z) (norm_nonneg _) hcoefficient)
      _ = (selected.card : ℝ) * ((C * B * V * δ) * Fmax) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (J.card : ℝ) * ((C * B * V * δ) * Fmax) := mul_le_mul_of_nonneg_right hcard (mul_nonneg hcoefficient hFmax)
      _ = _ := by dsimp only [weight]; ring
  change |∫ t in a..q, W t| ≤ ε
  have htime : q - a ≤ max 0 s := (sub_le_self q ha).trans (hqs.trans (le_max_right _ _))
  calc
    _ ≤ ∫ t in a..q, |W t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := W) haq
    _ ≤ ∫ _ in a..q, δ * weight := intervalIntegral.integral_mono_on haq
      (hW.abs.intervalIntegrable_of_Icc haq) intervalIntegrable_const hpoint
    _ = (q - a) * (δ * weight) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ max 0 s * (δ * weight) := mul_le_mul_of_nonneg_right htime (mul_nonneg hδ.le hweight)
    _ ≤ δ * (1 + weight * max 0 s) := by
      rw [show max 0 s * (δ * weight) = δ * (weight * max 0 s) by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hδ.le
    _ = ε := div_mul_cancel₀ _ (ne_of_gt (by linarith only [mul_nonneg hweight (le_max_left 0 s)]))

set_option maxHeartbeats 1800000 in
/-- Split the charge of the complementary residual slot between the
    admitted and excluded labels at a uniform gap before the signed crossing. -/
theorem SolvesOn.exists_retainedTransition_unmarkedResidual_crossing_registry
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) :
    ∃ C > (0 : ℝ), ∀ {r s minimumCharge : ℝ}, 0 ≤ r → r < s → s < T → 0 < minimumCharge → ∀ N : ℕ,
    ∃ gap > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
    ∃ frontier > (0 : ℝ), frontier = recurrentInputRegistryFrontier u r s minimumCharge
      (C * periodicDyadicScale (N : ℤ) ^ 5) / 2 ∧
    ∃ records : Finset FloorTaylorEvent,
      (∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels J ∧ e.2 ∈ Ioc r s ∧
        hu.ownershipInputClusterPower e.1 e.2 = frontier ∧
        ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < frontier) ∧
      ∀ {K : Finset ℤ} {E : Finset WaveVector} {L : ℝ} (test : PeriodicRetainedTransitionTest K N E L)
        (pairs : Finset OwnershipSpatialSourceIndex) (active : Finset FloorTaylorEvent),
        J ⊆ pairs → ∀ {q : ℝ}, q ∈ Ioc r s →
        minimumCharge ≤ test.unmarkedResidualWork hu pairs (floorTaylorQueueMarks active) r q →
        let inputs := retainedRegistryInputModes N E
        let admitted := bandAdmittedLabels (ownershipRegistryInputLabels J) K inputs
        let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
        q - gap ∈ Ioo r q ∧
        minimumCharge / 2 ≤ test.unmarkedResidualWork hu pairs (floorTaylorQueueMarks active) r (q - gap) ∧
        ((∃ event ∈ floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier power,
          event ∉ active ∧ (event.2 = r ∨ event.2 ∈ Ioo r (q - gap))) ∨
        EarlierUnadmittedInputEvent (ownershipRegistryInputLabels J) admitted records power inputs r frontier (q - gap)) := by
  classical
  obtain ⟨C, hC, hSource⟩ := hu.exists_uniform_lowMixedRegistrySourceTest_bound_pow hν
  refine ⟨C, hC, ?_⟩
  intro r s minimumCharge hr hrs hs hmin N
  let B := C * periodicDyadicScale (N : ℤ) ^ 5
  have hB : 0 < B := mul_pos hC (pow_pos (periodicDyadicScale_pos _) 5)
  let U := annularCutoffModes (4 * periodicDyadicScale (N : ℤ))
  obtain ⟨J, hfind⟩ := hu.exists_finiteSupportedSource_spatial_packet_registry_of_unmarked_charge hs hmin hB U
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let grad (t : ℝ) := cellIntegral 0 (gradientSquared (fun x => u (x, t)))
  have hgrad (t : ℝ) : 0 ≤ grad t := integral_nonneg fun _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨C₀, hC₀⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr))
  let cap := max 1 C₀
  have hcap : 0 < cap := zero_lt_one.trans_le (le_max_left _ _)
  have hgradCap (t : ℝ) (ht : t ∈ Icc r s) : grad t ≤ cap := by
    have htime : physicalTime 1 0 t = t := by simp [physicalTime]
    have hreg : physicalTime 1 0 t ∈ Ico 0 T := by
      rw [htime]
      exact ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hnorm := hC₀ t ht
    rw [normalizedFourierSourceAt, dif_pos hreg, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, htime] at hnorm
    exact hnorm.trans (le_max_right _ _)
  have hgradInt : IntegrableOn grad (Ioc r s) := (hu.integrableOn_slice_gradientSquared hs 0).mono_set
    (fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  let W := minimumCharge + ∫ t in Ioc r s, grad t
  have hW : 0 < W := add_pos_of_pos_of_nonneg hmin (integral_nonneg hgrad)
  let d := minimumCharge / (2 * B * Real.sqrt (s - r))
  have hd : 0 < d := div_pos hmin (mul_pos (mul_pos (by norm_num) hB) (Real.sqrt_pos.mpr (sub_pos.mpr hrs)))
  let separation := d ^ 2 / (4 * cap ^ 2)
  have hseparation : 0 < separation := by dsimp only [separation]; positivity
  let workGap := minimumCharge / (4 * (B * cap))
  have hworkGap : 0 < workGap := by dsimp only [workGap]; positivity
  let gap := min (separation / 2) workGap
  have hgap : 0 < gap := lt_min (half_pos hseparation) hworkGap
  let frontier := (d ^ 2 / (2 * W)) / 2
  have hfrontier : 0 < frontier := by dsimp only [frontier]; positivity
  obtain ⟨records, _, hrec, hrecordOf⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := frontier) hr hs (ownershipRegistryInputLabels J)
  refine ⟨gap, hgap, J, frontier, hfrontier, rfl, records, hrec, ?_⟩
  intro K E L test pairs active hpairs q hq hexcess
  let marked := floorTaylorQueueMarks active
  let G := test.residualSource u
  let selected := pairs.filter fun z => (if test.second then z.2 else z.1) ∈ marked
  let D := retainedRegistryInputModes N E
  have hqT := hq.2.trans_lt hs
  have hG : ContinuousOn G (Icc 0 s) :=
    continuousOn_periodicLowMixedRegistrySourceTest test.shells N E test.zeroNotMem test.mask test.maskMeasurable
      test.maskBound test.second test.selector test.selectorMeasurable test.selectorBound _
      (hu.continuousOn_velocityFourierCoeff hs)
  have hGreg (t : ℝ) (ht : t ∈ Ioc r q) : t ∈ Ico 0 T := ⟨hr.trans ht.1.le, ht.2.trans_lt hqT⟩
  have hGnorm (t : ℝ) (ht : t ∈ Ioc r q) : ‖G t‖ ≤ B :=
    hSource N t (hGreg t ht) K test.shells E test.zeroNotMem test.sectionCovered test.shellsBelow
      test.mask test.maskMeasurable test.maskBound test.maskSupported test.second test.selector test.selectorBound
  have hGsupport (t : ℝ) (_ : t ∈ Ioc r q) (z : PeriodicSourceIndex) (hz : z ∉ sourceInputPairs D) :
      physicalPeriodicSourceBasis.repr (G t) z = 0 :=
    finitePeriodicSourceTest_one_repr_eq_zero_of_notMem _ _ z hz
  let pairing (t : ℝ) := (⟪G t, F t⟫_ℂ).re
  have hdecomp {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T) :
      (∫ t in a..b, pairing t) - ownershipMarkedPacketWork a b selected G F =
        test.unmarkedResidualWork hu pairs marked a b :=
    test.integral_sub_marked_eq_unmarkedResidualWork hu pairs marked ha hab hb
  have hremain : minimumCharge ≤ |(∫ t in r..q, (⟪G t, F t⟫_ℂ).re) - ownershipMarkedPacketWork r q selected G F| := by
    change minimumCharge ≤ |(∫ t in r..q, pairing t) - ownershipMarkedPacketWork r q selected G F|
    rw [hdecomp hr hq.1.le hqT]
    exact hexcess.trans (le_abs_self _)
  obtain ⟨Q, hQ, hmass⟩ := hfind D (retainedRegistryInputModes_subset_cutoff N E test.zeroNotMem)
    selected G hG hr hq (le_refl minimumCharge) hGnorm hGsupport hremain
  let P := Q.image (fun z => if test.second then z.2.2 else z.2.1)
  let L₀ := Q.image (fun z => if test.second then z.2.1 else z.2.2)
  have hP (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      j ∈ ownershipRegistryInputLabels J ∧ j ∉ marked ∧ (ownershipInputPacketModes j ∩ D).Nonempty := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    have hzJ := (hQ z hz).1
    have hunmarked : (if test.second then z.2.2 else z.2.1) ∉ marked :=
      fun hm => (hQ z hz).2.1 (Finset.mem_filter.mpr ⟨hpairs hzJ, hm⟩)
    refine ⟨?_, hunmarked, ?_⟩
    · split
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzJ)
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzJ)
    · split
      · exact (hQ z hz).2.2.2
      · exact (hQ z hz).2.2.1
  have hdq : d ≤ minimumCharge / (2 * B * Real.sqrt (q - r)) :=
    div_le_div_of_nonneg_left hmin.le (by positivity [sub_pos.mpr hq.1])
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (sub_le_sub_right hq.2 r)) (by positivity))
  have hmass' := (pow_le_pow_left₀ hd.le hdq 2).trans hmass
  have hbudget : (∫ t in Ioc r q, hu.ownershipInputClusterPower L₀ t) ≤ W :=
    (hu.integral_ownershipInputClusterPower_le_gradient hr hqT L₀ 0).trans
      ((setIntegral_mono_set hgradInt (ae_of_all _ hgrad) (.of_forall (Ioc_subset_Ioc_right hq.2))).trans
        (le_add_of_nonneg_left hmin.le))
  obtain ⟨t, ht, hcharge⟩ := hu.exists_earlier_ownership_residual_input_power_with_gap hr hq hs
    hd hcap hW Q L₀ P test.second (fun _ hz => Finset.mem_image_of_mem _ hz) (fun _ hz => Finset.mem_image_of_mem _ hz)
    hgradCap hbudget hmass'
  have htBefore : t < q - gap := lt_of_le_of_lt ht.2
    (sub_lt_sub_left ((min_le_left _ _).trans_lt (half_lt_self hseparation)) q)
  have hbefore : q - gap < q := sub_lt_self q hgap
  have hdeadline : r < q - gap := ht.1.trans htBefore
  have hprefixWork : minimumCharge / 2 ≤ test.unmarkedResidualWork hu pairs marked r (q - gap) := by
    let a := q - gap
    have hGa : ContinuousOn G (Icc r q) := hG.mono (Icc_subset_Icc hr hq.2)
    have hFa : ContinuousOn F (Icc r q) :=
      (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc hr hq.2)
    have hpair : ContinuousOn pairing (Icc r q) := Complex.continuous_re.comp_continuousOn (hGa.inner hFa)
    have hinterval : Icc a q ⊆ Icc r q := Icc_subset_Icc_left hdeadline.le
    have hGcap (x : ℝ) (hx : x ∈ Icc a q) : ‖G x‖ ≤ B :=
      hGnorm x ⟨hdeadline.trans_le hx.1, hx.2⟩
    have hFcap (x : ℝ) (hx : x ∈ Icc a q) : ‖F x‖ ≤ cap :=
      (hC₀ x ⟨hdeadline.le.trans hx.1, hx.2.trans hq.2⟩).trans (le_max_right _ _)
    have hfull : (∫ x in a..q, pairing x) ≤ (q - a) * (B * cap) := by
      calc
        _ ≤ ∫ _ in a..q, B * cap := intervalIntegral.integral_mono_on hbefore.le
          ((hpair.mono hinterval).intervalIntegrable_of_Icc hbefore.le) intervalIntegrable_const (fun x hx =>
            (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
              (mul_le_mul (hGcap x hx) (hFcap x hx) (norm_nonneg _) hB.le)))
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]
    have hspent : |ownershipMarkedPacketWork a q selected G F| ≤ (q - a) * (B * cap) := by
      calc
        _ ≤ B * ∫ x in a..q, ‖F x‖ := abs_ownershipMarkedPacketWork_le hbefore.le selected G F
          (hGa.mono hinterval) (hFa.mono hinterval) hGcap
        _ ≤ B * (∫ _ in a..q, cap) := mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hbefore.le
          ((hFa.mono hinterval).norm.intervalIntegrable_of_Icc hbefore.le) intervalIntegrable_const hFcap) hB.le
        _ = _ := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    have hallowance : (q - a) * (B * cap) ≤ minimumCharge / 4 := calc
      _ = gap * (B * cap) := by dsimp only [a]; ring
      _ ≤ workGap * (B * cap) := mul_le_mul_of_nonneg_right (min_le_right _ _) (mul_nonneg hB.le hcap.le)
      _ = _ := by dsimp only [workGap]; field_simp [hB.ne', hcap.ne']
    have hpairAdd : (∫ x in r..a, pairing x) + (∫ x in a..q, pairing x) = ∫ x in r..q, pairing x :=
      intervalIntegral.integral_add_adjacent_intervals
        ((hpair.mono (Icc_subset_Icc_right hbefore.le)).intervalIntegrable_of_Icc (μ := volume) hdeadline.le)
        ((hpair.mono hinterval).intervalIntegrable_of_Icc (μ := volume) hbefore.le)
    have hspentAdd := ownershipMarkedPacketWork_add_adjacent hdeadline.le hbefore.le selected hGa hFa
    rw [← hdecomp hr hq.1.le hqT, ← hpairAdd, ← hspentAdd] at hexcess
    rw [← hdecomp hr hdeadline.le (hbefore.trans hqT)]
    linarith only [hexcess, hfull, (abs_le.mp hspent).1, hallowance]
  refine ⟨⟨hdeadline, hbefore⟩, hprefixWork, ?_⟩
  have hPJ : P ⊆ ownershipRegistryInputLabels J := fun j hj => (hP j hj).1
  have htwice : 2 * frontier ≤ hu.ownershipInputClusterPower P t := calc
    _ = d ^ 2 / (2 * W) := by dsimp only [frontier]; ring
    _ ≤ _ := hcharge
  rcases split_recovered_input_cluster (ownershipRegistryInputLabels J) P records active K D
      hfrontier ht.1.le htBefore (hbefore.le.trans hq.2) hrecordOf hPJ htwice
      (fun j hj => ⟨fun hm => (hP j hj).2.1 (Finset.mem_inter.mp hm).1, (hP j hj).2.2⟩) with
    ⟨event, he, _, _, hwhen, hcard⟩ | hout
  · refine Or.inl ⟨event, he, ?_, hwhen.imp id fun h => ⟨h.1, h.2.trans_lt htBefore⟩⟩
    intro hactive
    exact (lt_irrefl _) (by simpa only [Finset.insert_eq_of_mem hactive] using hcard)
  · exact Or.inr hout

/-- A floor-receiver bundle supplies its normalized input test at the
    input's own registered time, inside the receiver heat window. -/
def SolvesOn.HasFloorReceiverQueueParent
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (M η r t payment : ℝ) (shells : Finset ℤ) : Prop :=
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  let len := ownershipHeatWindowLength ν 1 δ δ
  let cutoff := floorReceiverInputRatio ν M η payment * M
  let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
  let frontier := (M * (d / (4 * Real.sqrt len))) / 2
  ∃ U : Finset OwnershipInputPacketIndex, ∃ records : Finset FloorTaylorEvent,
    (∀ j ∈ U, (ownershipInputPacketModes j ∩ annularCutoffModes cutoff).Nonempty) ∧
    records.card ≤ 2 ^ U.card ∧
    (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc a t ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
      ∀ v ∈ Ico a x.2, hu.ownershipInputClusterPower x.1 v < frontier) ∧
    ∃ x ∈ floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a),
      x.1 ⊆ U ∧ x.1.Nonempty ∧ x.2 ∈ Ico a t ∧
      let admitted := bandAdmittedLabels U shells (annularCutoffModes cutoff)
      (x.1 ⊆ admitted ∨ ∀ j ∈ x.1, j ∉ admitted) ∧ HeatInputVelocityParent u a x.2 cutoff frontier x.1

set_option maxHeartbeats 1500000 in
theorem SolvesOn.HasFloorReceiverInputRecord.exists_queueParentBefore
    {T ν M η r t payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (h : hu.HasFloorReceiverInputRecord M η r t payment)
    (hν : 0 < ν) (hM : 0 < M) (hη : 0 < η) (hr : 0 ≤ r) (hrt : r < t) (ht : t < T) (shells : Finset ℤ) :
    hu.HasFloorReceiverQueueParent M η r t payment shells := by
  classical
  obtain ⟨U, _, hcontact, hband, records, hcard, hrecords, hroute⟩ := h
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  let len := ownershipHeatWindowLength ν 1 δ δ
  let cutoff := floorReceiverInputRatio ν M η payment * M
  let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
  let frontier := (M * (d / (4 * Real.sqrt len))) / 2
  let events := floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
  have hfrontier : 0 < frontier := by dsimp only [frontier, d]; positivity
  have hcutoff : 0 < cutoff := mul_pos ((by norm_num : (0 : ℝ) < 128).trans_le (le_max_left _ _)) hM
  obtain ⟨ha, hat, _⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hM hrt
  have hvelocity (x : FloorTaylorEvent) (hx : x ∈ events) (hxt : x.2 < t) :
      HeatInputVelocityParent u a x.2 cutoff frontier x.1 := by
    obtain ⟨hP, hax, hpower, hprior⟩ : x.1 ⊆ U ∧ a ≤ x.2 ∧ frontier ≤ hu.ownershipInputClusterPower x.1 x.2 ∧
        ∀ v ∈ Ico a x.2, hu.ownershipInputClusterPower x.1 v < hu.ownershipInputClusterPower x.1 x.2 := by
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hp, htime, hhit, hfirst⟩ := hrecords x hx
        exact ⟨hp, htime.1.le, hhit.ge, fun z hz => (hfirst z hz).trans_eq hhit.symm⟩
      · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hPU, hhit⟩ := Finset.mem_filter.mp hP
        exact ⟨Finset.mem_powerset.mp hPU, le_rfl, hhit, fun _ hz => (hz.2.not_ge hz.1).elim⟩
    have hupper (k : WaveVector) (hk : k ∈ ownershipInputClusterModes x.1) : frequencyMagnitude k ≤ 4 * cutoff := by
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
      exact hband k (Finset.mem_biUnion.mpr ⟨j, hP hj, hkj⟩)
    have hxT := hxt.trans ht
    have ha₀ := hr.trans ha
    have hR := mul_pos (by norm_num : (0 : ℝ) < 4) hcutoff
    obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
      ha₀ hax hxT (hfrontier.trans_le hpower) hR x.1 hupper rfl hprior
    exact ⟨hupper, hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨ha₀.trans hax, hxT⟩ x.1),
      v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) hR.le).trans hhit, hfirst⟩
  refine ⟨U, records, hcontact, hcard, hrecords, ?_⟩
  rcases hroute shells with ⟨x, hx, hne, hinside, hxt, _⟩ | ⟨P, hP, hne, _, htime, houtside⟩
  · exact ⟨x, hx, hinside.trans (Finset.filter_subset _ _), hne, hxt, Or.inl hinside, hvelocity x hx hxt.2⟩
  · obtain ⟨q, hq, hevent⟩ : ∃ q ∈ Ico a t, (P, q) ∈ events := by
      rcases htime with hreset | ⟨q, hq, hrec⟩
      · exact ⟨a, ⟨le_rfl, hat⟩, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset⟩, rfl⟩)⟩
      · exact ⟨q, ⟨hq.1.le, hq.2⟩, Finset.mem_union_left _ hrec⟩
    exact ⟨(P, q), hevent, hP, hne, hq, Or.inr houtside, hvelocity (P, q) hevent hq.2⟩

namespace RecurrentBlockBandExit

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint
local notation "Register" => Finset FloorTaylorEvent
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

variable {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
variable {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
variable {seeds : Finset WaveVector}
variable {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
variable {regs : e.RegeneratedInputRegistries b payment}

/-- Radii for the two sides of a signed retest's shell range. -/
noncomputable def retestHeatRadii (floor : ℝ) (cutoff : ℕ) : Finset ℝ :=
  {max 1 (4 * (2 * floor)), max 1 (4 * (4 * periodicDyadicScale (cutoff : ℤ)))}

/-- The marked source charge and its input-power threshold. -/
noncomputable def sourceMarkedParentCharge (T r R A : ℝ) : ℝ :=
  ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - r)))) / Real.sqrt 2

noncomputable def sourceMarkedParentLevel (T ν r R A payment : ℝ) : ℝ :=
  sourceMarkedParentCharge T r R A ^ 2 / (4 * (payment / ν))

/-- One fixed input-crossing registry and one fixed heat registry for the
    marked source. Both are chosen before the saturation register. -/
structure SourceMarkedParentRegistry
    (hu : SolvesOn (before T) ν u₀ u p) (r s R A payment : ℝ)
    (labels : Finset OwnershipInputPacketIndex) where
  records : Register
  records_card : records.card ≤ 2 ^ labels.card
  records_first : ∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = sourceMarkedParentLevel T ν r R A payment ∧
    ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < sourceMarkedParentLevel T ν r R A payment
  record_of : ∀ P ⊆ labels, ∀ t ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < sourceMarkedParentLevel T ν r R A payment →
    sourceMarkedParentLevel T ν r R A payment ≤ hu.ownershipInputClusterPower P t →
    ∃ q ∈ Ioc r t, (P, q) ∈ records
  heatInputs : TransportHeatInputRegistry hu r s (4 * transportHeatInputCutoff ν R A payment)
    (Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * transportHeatInputCutoff ν R A payment)) payment

/-- The marked source's reset and first-crossing events. -/
noncomputable def SourceMarkedParentRegistry.queueEvents
    {R A : ℝ} {labels : Finset OwnershipInputPacketIndex}
    (registry : SourceMarkedParentRegistry hu r s R A payment labels) : Register :=
  floorTaylorQueueEvents labels registry.records r (sourceMarkedParentLevel T ν r R A payment)
    (fun P => hu.ownershipInputClusterPower P r)

/-- The second heat registry's one-sided input crossings are fixed before
    any active hull is selected. -/
noncomputable def SourceMarkedParentRegistry.sideEvents
    {R A : ℝ} {labels : Finset OwnershipInputPacketIndex}
    (registry : SourceMarkedParentRegistry hu r s R A payment labels) : Register :=
  let heat := registry.heatInputs
  let radius := 4 * transportHeatInputCutoff ν R A payment
  let amplitude := Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / radius
  let level := transportHeatInputLevel ν (T - r) radius amplitude payment / 8
  floorTaylorQueueEvents (ownershipRegistryInputLabels heat.packets) heat.splitRecords r level
    (fun P => hu.ownershipInputClusterPower P r)

/-- Every queued heat input carries its original power at its event time. -/
theorem TransportHeatInputRegistry.queueEvent_power
    {T ν b s R A payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : TransportHeatInputRegistry hu b s R A payment)
    {x : FloorTaylorEvent} (hx : x ∈ registry.queueEvents) :
    x.1 ⊆ ownershipRegistryInputLabels registry.packets ∧ b ≤ x.2 ∧
      transportHeatInputLevel ν (T - b) R A payment ≤ hu.ownershipInputClusterPower x.1 x.2 := by
  classical
  rcases Finset.mem_union.mp hx with hrecord | hreset
  · have h := registry.records_first x hrecord
    exact ⟨h.1, h.2.1.1.le, h.2.2.1.ge⟩
  · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hreset
    obtain ⟨hlabels, hpower⟩ := Finset.mem_filter.mp hP
    exact ⟨Finset.mem_powerset.mp hlabels, le_rfl, hpower⟩

/-- The marked source's two registries are constructed from the fixed block. -/
theorem SolvesOn.exists_sourceMarkedParentRegistry
    (hu : SolvesOn (before T) ν u₀ u p) {r s R A payment : ℝ}
    (labels : Finset OwnershipInputPacketIndex) (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hA : 0 < A) (hpayment : 0 < payment) :
    Nonempty (SourceMarkedParentRegistry hu r s R A payment labels) := by
  have hlen : 0 < T - r := sub_pos.mpr (hrs.trans hs)
  have hd : 0 < sourceMarkedParentCharge T r R A := by dsimp only [sourceMarkedParentCharge]; positivity
  have hlevel : 0 < sourceMarkedParentLevel T ν r R A payment := by
    dsimp only [sourceMarkedParentLevel]; positivity
  have hcutoff : 0 < transportHeatInputCutoff ν R A payment :=
    (show 0 < 2 * max 1 R from mul_pos (by norm_num)
      (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  obtain ⟨records, hcard, hfirst, hfind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := sourceMarkedParentLevel T ν r R A payment)
      hr hs labels
  let heatInputs : TransportHeatInputRegistry hu r s (4 * transportHeatInputCutoff ν R A payment)
      (Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * transportHeatInputCutoff ν R A payment)) payment :=
    Classical.choice (hu.exists_transportHeatInputRegistry hν hr hrs hs
      (div_pos (Real.sqrt_pos.mpr hlevel) (mul_pos (by norm_num) hcutoff)) hpayment)
  exact ⟨⟨records, hcard, hfirst, hfind, heatInputs⟩⟩

set_option maxHeartbeats 1200000 in
/-- A squared marked-source charge produces a reset hit or an earlier
    registered input crossing with a normalized velocity parent. -/
theorem SourceMarkedParentRegistry.exists_parent_before
    {R A a t : ℝ} {labels P : Finset OwnershipInputPacketIndex}
    (registry : SourceMarkedParentRegistry hu r s R A payment labels)
    (hν : 0 < ν) (hr : 0 ≤ r) (hra : r ≤ a) (hat : a < t) (ht : t ≤ s) (hs : s < T)
    (hA : 0 < A) (hpayment : 0 < payment) (hP : P ⊆ labels)
    (hband : ∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * transportHeatInputCutoff ν R A payment)
    (hcap : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ payment / ν)
    (hmass : sourceMarkedParentCharge T r R A ^ 2 / 2 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) :
    ∃ v ∈ Ico r t, (P, v) ∈ registry.queueEvents ∧
      (v = r ∨ (P, v) ∈ registry.records) ∧
      HeatInputVelocityParent u r v (transportHeatInputCutoff ν R A payment)
        (sourceMarkedParentLevel T ν r R A payment) P := by
  let d := sourceMarkedParentCharge T r R A
  let level := sourceMarkedParentLevel T ν r R A payment
  let cutoff := transportHeatInputCutoff ν R A payment
  have hlen : 0 < T - r := sub_pos.mpr (hra.trans_lt (hat.trans (ht.trans_lt hs)))
  have hd : 0 < d := by dsimp only [d, sourceMarkedParentCharge]; positivity
  have hbudget : 0 < payment / ν := div_pos hpayment hν
  have hlevel : 0 < level := by dsimp only [level, sourceMarkedParentLevel]; positivity
  have hcutoff : 0 < cutoff := (show 0 < 2 * max 1 R from mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  have htT : t < T := ht.trans_lt hs
  obtain ⟨q, hq, hpower⟩ := hu.exists_earlier_inputClusterPower_of_squared_integral
    (hr.trans hra) htT hd hbudget P hcap hmass
  have hrq : r < q := hra.trans_lt hq.1
  have hqT : q < T := hq.2.trans htT
  obtain ⟨v, hv, hqueue, hwhen, hval, hprior⟩ : ∃ v ∈ Ico r t,
      (P, v) ∈ registry.queueEvents ∧ (v = r ∨ (P, v) ∈ registry.records) ∧
      level ≤ hu.ownershipInputClusterPower P v ∧
      ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < hu.ownershipInputClusterPower P v := by
    by_cases hreset : level ≤ hu.ownershipInputClusterPower P r
    · refine ⟨r, ⟨le_rfl, hra.trans_lt hat⟩, ?_, Or.inl rfl, hreset, ?_⟩
      · exact Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset⟩, rfl⟩)
      · intro z hz
        exact (hz.1.not_gt hz.2).elim
    · obtain ⟨v, hv, hrecord⟩ := registry.record_of P hP q ⟨hrq, hq.2.le.trans ht⟩
        (lt_of_not_ge hreset) hpower.le
      have hhit := (registry.records_first (P, v) hrecord).2.2.1
      have hvq : v < q := hv.2.lt_of_ne fun he => (ne_of_lt hpower) (he ▸ hhit.symm)
      refine ⟨v, ⟨hv.1.le, hvq.trans hq.2⟩, Finset.mem_union_left _ hrecord,
        Or.inr hrecord, hhit.ge, ?_⟩
      intro z hz
      exact ((registry.records_first (P, v) hrecord).2.2.2 z hz).trans_eq hhit.symm
  obtain ⟨w, hw, hsol, hunit, htest, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr hv.1 (hv.2.trans htT) (hlevel.trans_le hval) (mul_pos (by norm_num) hcutoff) P hband rfl hprior
  refine ⟨v, hv, hqueue, hwhen, hband, ?_, w, hw, hsol, hunit, ?_, hfirst⟩
  · exact hval.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hv.1, hv.2.trans htT⟩ P)
  · exact (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval) (by positivity)).trans htest

set_option maxHeartbeats 1800000 in
/-- Split a second-generation heat input at the recurrent floor. The
    charged side has a preassigned reset or first hit and a velocity test. -/
theorem SourceMarkedParentRegistry.heatInput_floorSplit
    {R A t H : ℝ} {labels : Finset OwnershipInputPacketIndex}
    (registry : SourceMarkedParentRegistry hu r s R A payment labels)
    (hν : 0 < ν) (hr : 0 ≤ r) (ht : t ≤ s) (hs : s < T) (hA : 0 < A) (hpayment : 0 < payment) (hH : 0 < H)
    {x : FloorTaylorEvent} (hx : x ∈ registry.heatInputs.queueEvents) (hxt : x.2 ∈ Ico r t)
    (hpositive : ∀ n ∈ ownershipInputClusterModes x.1, 0 < frequencyMagnitude n)
    (hparent : HeatInputVelocityParent u r x.2
      (transportHeatInputCutoff ν (4 * transportHeatInputCutoff ν R A payment)
        (Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * transportHeatInputCutoff ν R A payment)) payment)
      (transportHeatInputLevel ν (T - r) (4 * transportHeatInputCutoff ν R A payment)
        (Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * transportHeatInputCutoff ν R A payment)) payment) x.1) :
    let amplitude := Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * transportHeatInputCutoff ν R A payment)
    let cutoff := transportHeatInputCutoff ν (4 * transportHeatInputCutoff ν R A payment) amplitude payment
    let level := transportHeatInputLevel ν (T - r) (4 * transportHeatInputCutoff ν R A payment) amplitude payment / 8
    ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r t, (P, v) ∈ registry.sideEvents ∧
      (v = r ∨ hu.ownershipInputClusterPower P v = level ∧
        ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < level) ∧
      (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
          HeatInputVelocityParent u r v H level P ∧
          HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * H) (fun y => u (y, z.2)) z.1)
            r v H level P) ∨
        (∀ n ∈ ownershipInputClusterModes P, H ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u r v cutoff level P) := by
  classical
  let heat := registry.heatInputs
  let baseCutoff := transportHeatInputCutoff ν R A payment
  let amplitude := Real.sqrt (sourceMarkedParentLevel T ν r R A payment) / (4 * baseCutoff)
  let cutoff := transportHeatInputCutoff ν (4 * baseCutoff) amplitude payment
  let totalLevel := transportHeatInputLevel ν (T - r) (4 * baseCutoff) amplitude payment
  let level := totalLevel / 8
  have hlen : 0 < T - r := sub_pos.mpr (hxt.1.trans_lt (hxt.2.trans (ht.trans_lt hs)))
  have hbaseCutoff : 0 < baseCutoff := (show 0 < 2 * max 1 R from mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  have hcharge : 0 < sourceMarkedParentCharge T r R A := by dsimp only [sourceMarkedParentCharge]; positivity
  have hparentLevel : 0 < sourceMarkedParentLevel T ν r R A payment := by
    dsimp only [sourceMarkedParentLevel]; positivity
  have hamp : 0 < amplitude := div_pos (Real.sqrt_pos.mpr hparentLevel) (by positivity)
  have hcutoff : 0 < cutoff := (show 0 < 2 * max 1 (4 * baseCutoff) from mul_pos (by norm_num)
    (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  have htotalLevel : 0 < totalLevel := by dsimp only [totalLevel, transportHeatInputLevel]; positivity
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hchild := TransportHeatInputRegistry.queueEvent_power heat hx
  have hchildZero : (0 : WaveVector) ∉ ownershipInputClusterModes x.1 := by
    intro hn
    have h := hpositive 0 hn
    simp [frequencyMagnitude] at h
  let high := x.1.filter fun j => ∀ n ∈ ownershipInputPacketModes j, H ≤ frequencyMagnitude n
  let low := x.1 \ high
  have hhigh : high ⊆ x.1 := Finset.filter_subset _ _
  have hlow : low ⊆ x.1 := Finset.sdiff_subset
  have hsplit : hu.ownershipInputClusterPower low x.2 + hu.ownershipInputClusterPower high x.2 =
      hu.ownershipInputClusterPower x.1 x.2 := Finset.sum_sdiff hhigh
  have hupper (Q : Finset OwnershipInputPacketIndex) (hQ : Q ⊆ x.1)
      (n : WaveVector) (hn : n ∈ ownershipInputClusterModes Q) : frequencyMagnitude n ≤ 4 * cutoff := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact hparent.1 n (Finset.mem_biUnion.mpr ⟨j, hQ hj, hnj⟩)
  have hcross (Q : Finset OwnershipInputPacketIndex) (hQ : Q ⊆ x.1)
      (hpower : level ≤ hu.ownershipInputClusterPower Q x.2) (C : ℝ) (hC : 0 < C)
      (hband : ∀ n ∈ ownershipInputClusterModes Q, frequencyMagnitude n ≤ 4 * C) :
      Q.Nonempty ∧ ∃ v ∈ Ico r t, (Q, v) ∈ registry.sideEvents ∧
        (v = r ∨ hu.ownershipInputClusterPower Q v = level ∧
          ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < level) ∧
        HeatInputVelocityParent u r v C level Q := by
    have hne : Q.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
      exact hlevel.not_ge hpower
    have hlabels : Q ⊆ ownershipRegistryInputLabels heat.packets := hQ.trans hchild.1
    obtain ⟨v, hv, hevent, hwhen, hval, hprior⟩ : ∃ v ∈ Ico r t, (Q, v) ∈ registry.sideEvents ∧
        (v = r ∨ hu.ownershipInputClusterPower Q v = level ∧
          ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < level) ∧
        level ≤ hu.ownershipInputClusterPower Q v ∧
        ∀ z ∈ Ico r v, hu.ownershipInputClusterPower Q z < hu.ownershipInputClusterPower Q v := by
      by_cases hreset : level ≤ hu.ownershipInputClusterPower Q r
      · refine ⟨r, ⟨le_rfl, hxt.1.trans_lt hxt.2⟩, ?_, Or.inl rfl, hreset, ?_⟩
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨Q, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hlabels, hreset⟩, rfl⟩)
        · intro z hz
          exact (hz.1.not_gt hz.2).elim
      · have hneq : x.2 ≠ r := fun he => hreset (by simpa only [he] using hpower)
        have hrx : r < x.2 := hxt.1.lt_of_ne (Ne.symm hneq)
        obtain ⟨v, hv, hrecord⟩ := heat.splitRecord_of Q hlabels x.2 ⟨hrx, hxt.2.le.trans ht⟩
          (lt_of_not_ge hreset) hpower
        have hfirst := heat.splitRecords_first (Q, v) hrecord
        have hvTime : v ∈ Ico r t := ⟨hv.1.le, hv.2.trans_lt hxt.2⟩
        refine ⟨v, hvTime, Finset.mem_union_left _ hrecord, Or.inr ⟨hfirst.2.2.1, hfirst.2.2.2⟩,
          hfirst.2.2.1.ge, ?_⟩
        intro z hz
        exact (hfirst.2.2.2 z hz).trans_eq hfirst.2.2.1.symm
    obtain ⟨w, hw, hsol, hunit, htest, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
      hr hv.1 (hv.2.trans (ht.trans_lt hs)) (hlevel.trans_le hval) (mul_pos (by norm_num) hC) Q hband rfl hprior
    exact ⟨hne, v, hv, hevent, hwhen, hband,
      hval.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hv.1, hv.2.trans (ht.trans_lt hs)⟩ Q),
      w, hw, hsol, hunit,
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hval) (by positivity)).trans htest, hfirst⟩
  by_cases hhighPower : totalLevel / 2 ≤ hu.ownershipInputClusterPower high x.2
  · have hlevelPower : level ≤ hu.ownershipInputClusterPower high x.2 := by
      dsimp only [level]; linarith only [htotalLevel, hhighPower]
    obtain ⟨hne, v, hv, hevent, hwhen, htest⟩ := hcross high hhigh hlevelPower cutoff hcutoff (hupper high hhigh)
    refine ⟨high, hhigh, hne, v, hv, hevent, hwhen, Or.inr ⟨?_, htest⟩⟩
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hj).2 n hnj
  · have hlowPower : totalLevel / 2 ≤ hu.ownershipInputClusterPower low x.2 := by
      linarith only [hsplit, hchild.2.2, lt_of_not_ge hhighPower]
    have hlevelPower : level ≤ hu.ownershipInputClusterPower low x.2 := by
      dsimp only [level]; linarith only [htotalLevel, hlowPower]
    have hlowBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes low) : frequencyMagnitude n ≤ 4 * H := by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      have hnot : ¬ ∀ m ∈ ownershipInputPacketModes j, H ≤ frequencyMagnitude m :=
        fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hlow hj, h⟩)
      push Not at hnot
      obtain ⟨m, hm, hmH⟩ := hnot
      have hmpos := hpositive m (Finset.mem_biUnion.mpr ⟨j, hlow hj, hm⟩)
      have hmzero : m ≠ 0 := by
        intro he
        subst m
        simp [frequencyMagnitude] at hmpos
      exact ownershipInputPacket_frequency_le_of_cutoff_overlap
        ⟨m, Finset.mem_inter.mpr ⟨hm, mem_annularCutoffModes.mpr ⟨hmzero, hmH.le⟩⟩⟩ hnj
    obtain ⟨hne, v, hv, hevent, hwhen, htest⟩ := hcross low hlow hlevelPower H hH hlowBand
    have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes low := by
      intro hn
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact hchildZero (Finset.mem_biUnion.mpr ⟨j, hlow hj, hnj⟩)
    exact ⟨low, hlow, hne, v, hv, hevent, hwhen, Or.inl ⟨hzero, htest,
      htest.lowFrequencyVelocity (hu := hu) hr hv.1 (hv.2.trans (ht.trans_lt hs)) le_rfl hzero⟩⟩

/-- All physical parameters, labels, and first crossings of a retest are
    fixed before the active set starts to change. -/
structure RegeneratedRetest (regs : e.RegeneratedInputRegistries b payment) (basePoint : Space) where
  cutoff : ℕ
  width : ℝ
  width_ge_one : 1 ≤ width
  width_ge_old : e.width ≤ width
  amplitude : ℝ
  amplitude_nonneg : 0 ≤ amplitude
  tolerance : ℝ
  tolerance_pos : 0 < tolerance
  bound : ℝ
  bound_pos : 0 < bound
  frontier : ℝ
  frontier_pos : 0 < frontier
  labels : Finset OwnershipInputPacketIndex
  records : Register
  records_card : records.card ≤ 2 ^ labels.card
  records_first : ∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
    ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier
  sideRecords : Register
  sideRecords_card : sideRecords.card ≤ 2 ^ labels.card
  sideRecords_first : ∀ x ∈ sideRecords, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = frontier / 2 ∧
    ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier / 2
  sideRecord_of : ∀ P ⊆ labels, ∀ t ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < frontier / 2 → frontier / 2 ≤ hu.ownershipInputClusterPower P t →
    ∃ q ∈ Ioc r t, (P, q) ∈ sideRecords
  heatInputs : ∀ R ∈ retestHeatRadii floor cutoff,
    TransportHeatInputRegistry hu r s R (Real.sqrt (frontier / 2) / R) payment
  sourceHeatFrontier : ℝ
  sourceHeatInputs : TransportHeatInputRegistry hu r s (4 * heatInputFloor scale)
    (Real.sqrt (sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment
  sourceMarkedParents : SourceMarkedParentRegistry hu r s (4 * heatInputFloor scale)
    (Real.sqrt (sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment
    (ownershipRegistryInputLabels sourceHeatInputs.packets)
  sourceEvents : Register

namespace RegeneratedRetest

variable {basePoint : Space}

/-- The shells assigned from a heat registry cover every input label of
    that registry, independently of the later active set. -/
theorem sourceHeatRegistry_admits_all_labels {R A : ℝ}
    (registry : TransportHeatInputRegistry hu r s R A payment) (inputs : Finset WaveVector) :
    bandAdmittedLabels (ownershipRegistryInputLabels registry.packets) (registry.traceShells ∅) inputs =
      ownershipRegistryInputLabels registry.packets := by
  classical
  apply Finset.Subset.antisymm (Finset.filter_subset _ _)
  intro j hj
  refine Finset.mem_filter.mpr ⟨hj, ?_⟩
  intro n hn k hk
  have hnPacket := (Finset.mem_inter.mp hn).2
  cases hp : j.1 with
  | inl h =>
    have hnzero : n = 0 := by
      simpa only [ownershipInputPacketModes, hp, Sum.elim_inl, Finset.mem_singleton] using hnPacket
    subst n
    exact (periodicDyadicBandModes_zero_notMem k hk).elim
  | inr d =>
    have hd : n ∈ periodicDyadicBandModes d.1 := by
      simpa only [ownershipInputPacketModes, hp, Sum.elim_inr] using hnPacket
    have h₁ : k ≤ d.1 + 1 := by
      by_contra! h
      exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show d.1 + 2 ≤ k by omega)) hd hk
    have h₂ : d.1 ≤ k + 1 := by
      by_contra! h
      exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ d.1 by omega)) hk hd
    change k ∈ ∅ ∪ (ownershipRegistryInputLabels registry.packets).biUnion _
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj, ?_⟩)
    simp only [hp, Sum.elim_inr, Finset.mem_insert, Finset.mem_singleton]
    omega

noncomputable def seedBase (_ret : RegeneratedRetest regs basePoint) (k : ℤ) : Finset WaveVector :=
  seeds.filter (fun n => n ∈ periodicDyadicBandModes k)

/-- Both heat radii share one finite queue. Their labels and reset events
    are assigned before a signed crossing is selected. -/
noncomputable def heatEvents (ret : RegeneratedRetest regs basePoint) : Register :=
  (retestHeatRadii floor ret.cutoff).attach.biUnion fun R => (ret.heatInputs R R.property).queueEvents

/-- The low-source heat split is assigned before any active register is chosen. -/
noncomputable def sourceHeatSplitEvents (ret : RegeneratedRetest regs basePoint) : Register :=
  ret.sourceHeatInputs.splitEvents (ret.sourceHeatInputs.traceShells ∅)
    (annularCutoffModes (transportHeatInputCutoff ν (4 * heatInputFloor scale)
      (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment))

/-- Quantitative charge attached to the low-source heat registry. -/
noncomputable def sourceHeatCharge (ret : RegeneratedRetest regs basePoint) : ℝ :=
  let R := 4 * heatInputFloor scale
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / R
  ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - r)))) / Real.sqrt 2

/-- The input cutoff is fixed with the first low-source heat registry. -/
noncomputable def sourceHeatInputCutoff (ret : RegeneratedRetest regs basePoint) : ℝ :=
  transportHeatInputCutoff ν (4 * heatInputFloor scale)
    (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment

/-- Parameters of the second marked-input heat registry. -/
noncomputable def sourceMarkedHeatAmplitude (ret : RegeneratedRetest regs basePoint) : ℝ :=
  Real.sqrt (sourceMarkedParentLevel T ν r (4 * heatInputFloor scale)
    (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment) /
    (4 * ret.sourceHeatInputCutoff)

noncomputable def sourceMarkedHeatCutoff (ret : RegeneratedRetest regs basePoint) : ℝ :=
  transportHeatInputCutoff ν (4 * ret.sourceHeatInputCutoff) ret.sourceMarkedHeatAmplitude payment

noncomputable def sourceMarkedSideLevel (ret : RegeneratedRetest regs basePoint) : ℝ :=
  transportHeatInputLevel ν (T - r) (4 * ret.sourceHeatInputCutoff) ret.sourceMarkedHeatAmplitude payment / 8

/-- Reset and first-hit records for every possible marked-gradient cut,
    fixed by the heat registry before the active set is selected. -/
noncomputable def sourceGradientEvents (ret : RegeneratedRetest regs basePoint) : Register :=
  markedGradientQueueEvents (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) u r s
    (ret.sourceHeatCharge ^ 2 / (32 * (payment / ν))) floor

/-- The charged heat interaction whose two input labels are already marked. -/
def HasMarkedSourceHeatCharge (ret : RegeneratedRetest regs basePoint)
    (D : Finset WaveVector) (t : ℝ) (active : Register) : Prop :=
  let R := 4 * heatInputFloor scale
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / R
  let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  let cut := annularCutoffModes (transportHeatInputCutoff ν R A payment)
  let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - r)))) / Real.sqrt 2
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  ∃ Q : Finset OwnershipInteractionPacketIndex,
    (∀ z ∈ Q, z.2 ∈ ownershipMarkedInputPairs ret.sourceHeatInputs.packets (floorTaylorQueueMarks active) ∧
      z.2.MeetsConvectionSupport cut D) ∧
    d ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q, F q⟫_ℂ‖ ^ 2

/-- The marked heat charge bounds the weighted mask gradient, with the
    frame deficit and the omitted-frequency tail kept explicit. -/
private theorem HasMarkedSourceHeatCharge.weighted_gradient
    (ret : RegeneratedRetest regs basePoint) {D : Finset WaveVector} {t : ℝ} {active : Register}
    (hcharge : ret.HasMarkedSourceHeatCharge D t active)
    {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L ε cap : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (inputs : Finset WaveVector)
    (hr : 0 ≤ r) (ht : t < T) (hinputs : inputs ⊆ E) (hε : 0 ≤ ε)
    (hat : ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t < t)
    (hgradient : ∀ q ∈ Icc (ownershipHeatWindowStart ν 1
      (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t) t,
      cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ cap)
    (hretain : periodicFourierModesDeficit test.mask
      (ownershipInputClusterModes (floorTaylorQueueMarks active) ∩ inputs) ≤ ε) :
    let A := Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)
    let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
    let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 (4 * heatInputFloor scale)) * Real.sqrt (T - r)))) / Real.sqrt 2
    ∃ P ⊆ floorTaylorQueueMarks active,
      P ⊆ ownershipRegistryInputLabels ret.sourceHeatInputs.packets ∧
      (∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * ret.sourceHeatInputCutoff) ∧
      d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) ∧
      (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q) ≤
        cap * test.maskDissipation u a t ∧
      d ^ 2 / 2 ≤ 2 * (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q) +
        cap * (2 * ε * (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))))) +
        ∫ q in Ioc a t, hu.ownershipInputClusterPower P q * markedGradientTail P inputs u q := by
  classical
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)
  let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 (4 * heatInputFloor scale)) * Real.sqrt (T - r)))) / Real.sqrt 2
  obtain ⟨Q, hQ, hmass⟩ := hcharge
  let P := ownershipRegistryInputLabels (Q.image Prod.snd)
  have hP : P ⊆ floorTaylorQueueMarks active := by
    intro j hj
    rcases Finset.mem_union.mp hj with hleft | hright
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hleft
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (hQ z hz).1).2.1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hright
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact (Finset.mem_filter.mp (hQ z hz).1).2.2
  have hPlabels : P ⊆ ownershipRegistryInputLabels ret.sourceHeatInputs.packets := by
    intro j hj
    rcases Finset.mem_union.mp hj with hleft | hright
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hleft
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (Finset.mem_filter.mp (hQ z hz).1).1)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hright
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (Finset.mem_filter.mp (hQ z hz).1).1)
  have hboth (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ P ∧ z.2.2 ∈ P := by
    have hp := Finset.mem_image_of_mem Prod.snd hz
    exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hp),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hp)⟩
  have hcontact (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      (ownershipInputPacketModes j ∩ annularCutoffModes ret.sourceHeatInputCutoff).Nonempty := by
    rcases Finset.mem_union.mp hj with hleft | hright
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hleft
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact (hQ z hz).2.meets_both_inputs.1
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hright
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
      exact (hQ z hz).2.meets_both_inputs.2
  have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
      frequencyMagnitude n ≤ 4 * ret.sourceHeatInputCutoff := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcontact j hj) hnj
  have hsubset : ownershipInputClusterModes P ∩ inputs ⊆
      ownershipInputClusterModes (floorTaylorQueueMarks active) ∩ inputs := by
    intro n hn
    obtain ⟨hmode, hinput⟩ := Finset.mem_inter.mp hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hmode
    exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hP hj, hnj⟩, hinput⟩
  have hretainP : periodicFourierModesDeficit test.mask (ownershipInputClusterModes P ∩ inputs) ≤ ε :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun n _ _ =>
      integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hretain
  have ha : 0 ≤ a := hr.trans (le_max_left _ _)
  have hpower := hu.sum_ownership_packet_charge_sq_on_le_input_powers
    ha hat ht Q P P hboth (Ioc a t) measurableSet_Ioc Subset.rfl
  have hmassPower : d ^ 2 / 2 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2 :=
    hmass.trans (show _ ≤ _ by simpa only [pow_two] using hpower)
  obtain ⟨hweighted, hbound⟩ := test.markedHeatCharge_weighted hu ha hat.le ht P inputs hinputs hε
    hgradient hretainP hmassPower
  exact ⟨P, hP, hPlabels, hband, hmassPower, hweighted, hbound⟩

/-- A registered low-source heat charge is already marked or has a fresh
    split event in the queue assigned before saturation. -/
theorem sourceHeatCharge_marked_or_split (ret : RegeneratedRetest regs basePoint)
    {D : Finset WaveVector} {t : ℝ} (active : Register)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrt : r < t) (ht : t ≤ s) (hs : s < T)
    (hA : 0 < Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
    (hpayment : 0 ≤ payment)
    (hrecord : hu.HasTransportHighInputRecord D 1 (4 * heatInputFloor scale)
      (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) r t payment
      (ret.sourceHeatInputs.packets : Set OwnershipSpatialSourceIndex))
    (hsmall : (dissipationMeasure T ν 0 u
      (Ioc (ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
        (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t) t)).toReal ≤ payment) :
    ret.HasMarkedSourceHeatCharge D t active ∨
      ∃ x ∈ ret.sourceHeatSplitEvents, x ∉ active ∧ (x.2 = r ∨ x.2 ∈ Ioo r t) := by
  classical
  let registry := ret.sourceHeatInputs
  let K := registry.traceShells ∅
  let inputs := annularCutoffModes (transportHeatInputCutoff ν (4 * heatInputFloor scale)
    (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)) payment)
  rcases registry.markedCharge_or_splitInput hrecord hν hr hrt ht hs hA hpayment K inputs Subset.rfl active hsmall with
    hmarked | hsplit | hunadmitted
  · exact Or.inl hmarked
  · exact Or.inr hsplit
  · obtain ⟨P, hP, hne, _, _, hnot⟩ := hunadmitted
    obtain ⟨j, hj⟩ := hne
    apply False.elim
    apply hnot j hj
    rw [sourceHeatRegistry_admits_all_labels]
    exact hP hj

/-- Heat and source inputs above the fixed reset floor enter the spectral hull. -/
noncomputable def admittedHeatEvents (ret : RegeneratedRetest regs basePoint) : Register := by
  classical
  exact (ret.heatEvents ∪ ret.sourceEvents).filter fun x =>
    ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n

open scoped Classical in
/-- A heat charge is internal to active heat events or its fresh split
    lies below the recurrent input floor. -/
def SourceHeatChargeResolved (ret : RegeneratedRetest regs basePoint)
    (D : Finset WaveVector) (t : ℝ) (active : Register) : Prop :=
  ret.HasMarkedSourceHeatCharge D t (active ∩ ret.admittedHeatEvents) ∨
    ∃ x ∈ ret.sourceHeatSplitEvents, x ∉ (active ∩ ret.admittedHeatEvents) ∧ (x.2 = r ∨ x.2 ∈ Ioo r t) ∧
      ∃ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n < heatInputFloor scale

noncomputable def analysisShells (ret : RegeneratedRetest regs basePoint) : Finset ℕ := by
  classical
  exact regs.analysisShells ∪ (floorTaylorQueueMarks ret.admittedHeatEvents).biUnion fun j =>
    if (ownershipInputPacketModes j).Nonempty then j.1.elim (fun _ => ∅) (fun d => {d.1.toNat}) else ∅

noncomputable def shells (ret : RegeneratedRetest regs basePoint) : Finset ℤ :=
  regs.shells ∪ ret.analysisShells.biUnion (fun k => {(k : ℤ) - 1, (k : ℤ), (k : ℤ) + 1})

/-- An admitted input can use a preassigned center and its adjoining slices. -/
noncomputable def admitted (ret : RegeneratedRetest regs basePoint) : Finset OwnershipInputPacketIndex := by
  classical
  exact ret.labels.filter fun j => j.1.elim (fun _ => False)
    (fun d => 0 ≤ d.1 ∧ d.1.toNat ∈ ret.analysisShells)

noncomputable def admittedEvents (ret : RegeneratedRetest regs basePoint) : Register :=
  floorTaylorQueueEvents ret.admitted (admittedQueueRecords ret.records ret.admitted) r ret.frontier
    (fun P => hu.ownershipInputClusterPower P r)

noncomputable def events (ret : RegeneratedRetest regs basePoint) : Register :=
  (regs.events ∪ ret.admittedEvents) ∪ ret.admittedHeatEvents

theorem adjacent_mem_shells (ret : RegeneratedRetest regs basePoint) {k : ℕ} (hk : k ∈ ret.analysisShells)
    {l : ℤ} (hkl : (k : ℤ) ≤ l + 1) (hlk : l ≤ (k : ℤ) + 1) : l ∈ ret.shells := by
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, ?_⟩)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

theorem analysisShell_scale_ge (ret : RegeneratedRetest regs basePoint) {k : ℕ} (hk : k ∈ ret.analysisShells) :
    min floor (heatInputFloor scale / 4) ≤ periodicDyadicScale (k : ℤ) := by
  classical
  rcases Finset.mem_union.mp hk with hk | hk
  · exact regs.analysisShell_scale_ge hk
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
  have hband := (Finset.mem_filter.mp hx).2
  by_cases hne : (ownershipInputPacketModes j).Nonempty
  · obtain ⟨n, hn⟩ := hne
    have hsupp : (ownershipInputPacketModes j).Nonempty := ⟨n, hn⟩
    cases hlabel : j.1 with
    | inl d => simp [hsupp, hlabel] at hk
    | inr d =>
      have hk' : k = d.1.toNat := by simpa only [if_pos hsupp, hlabel, Sum.elim_inr, Finset.mem_singleton] using hk
      have hn' : n ∈ periodicDyadicBandModes d.1 := by
        simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hn
      have hd : 0 < d.1 := lt_of_not_ge fun h => by
        rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hn'
        exact Finset.notMem_empty _ hn'
      rw [hk', Int.toNat_of_nonneg hd.le]
      refine (min_le_right _ _).trans ((div_le_iff₀ (by norm_num)).mpr ?_)
      exact (hband n (Finset.mem_biUnion.mpr ⟨j, hjx, hn⟩)).trans
        (by simpa only [mul_comm] using (mem_periodicDyadicBandModes.mp hn').2.le)
  · simp [if_neg hne] at hk

/-- The neighboring slices of the heat records preserve the reset floor. -/
theorem shell_scale_ge (ret : RegeneratedRetest regs basePoint) {k : ℤ} (hk : k ∈ ret.shells) :
    min floor (heatInputFloor scale / 4) / 2 ≤ periodicDyadicScale k := by
  rcases Finset.mem_union.mp hk with hk | hk
  · exact regs.shell_scale_ge hk
  obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
  have hmin : (j : ℤ) - 1 ≤ k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  have hhalf : periodicDyadicScale ((j : ℤ) - 1) = periodicDyadicScale (j : ℤ) / 2 := by
    simp [periodicDyadicScale, zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  exact (div_le_div_of_nonneg_right (ret.analysisShell_scale_ge hj) (by norm_num)).trans
    (hhalf.ge.trans (periodicDyadicScale_mono hmin))

noncomputable def hull (ret : RegeneratedRetest regs basePoint) (active : Register) :
    ℤ → Finset (WaveVector ⊕ FloorTaylorEvent) :=
  floorTaylorCanonicalHull ret.analysisShells ret.width ret.seedBase floorTaylorEventPacketSeed ret.events active

/-- Every nonzero mode of the activated packet is covered by that event's
    own trace in each dyadic band containing the mode. -/
theorem heatEvent_band_has_trace (ret : RegeneratedRetest regs basePoint) {active : Register}
    {x : FloorTaylorEvent} (hx : x ∈ ret.admittedHeatEvents) (hactive : x ∈ active)
    {j : OwnershipInputPacketIndex} (hj : j ∈ x.1) {n : WaveVector} (hn : n ∈ ownershipInputPacketModes j)
    (hn₀ : n ≠ 0) {k : ℤ} (hk : n ∈ periodicDyadicBandModes k) :
    k ∈ ret.shells ∧ Sum.inr x ∈ ret.hull active k := by
  classical
  obtain ⟨d, _, p, hp, hpd, hseed⟩ := floorTaylorEventPacketSeed_of_annular_hit hj
    (show (ownershipInputPacketModes j ∩ annularCutoffModes (frequencyMagnitude n)).Nonempty from
      ⟨n, Finset.mem_inter.mpr ⟨hn, mem_annularCutoffModes.mpr ⟨hn₀, le_rfl⟩⟩⟩)
  have hd : d ∈ ret.analysisShells := by
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_biUnion.mpr ⟨x, hx, hj⟩, ?_⟩)
    simp only [if_pos (show (ownershipInputPacketModes j).Nonempty from ⟨n, hn⟩), hp, Sum.elim_inr, hpd,
      Int.toNat_natCast, Finset.mem_singleton]
  have hnd : n ∈ periodicDyadicBandModes (d : ℤ) := by
    simpa only [ownershipInputPacketModes, hp, Sum.elim_inr, hpd] using hn
  have h₁ : (d : ℤ) ≤ k + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (d : ℤ) by omega)) hk hnd
  have h₂ : k ≤ (d : ℤ) + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (d : ℤ) + 2 ≤ k by omega)) hnd hk
  have htrace : (periodicCanonicalTrace ret.analysisShells ret.width (floorTaylorEventPacketSeed x) k).Nonempty :=
    ⟨(periodicPacketGridPoint p.2.1, p.2.2), Or.inl ⟨d, hd, h₁, h₂, hseed⟩⟩
  refine ⟨ret.adjacent_mem_shells hd h₁ h₂, floorTaylorQueueHull_retains_event
    (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags ret.analysisShells ret.width floorTaylorEventPacketSeed)
    ret.events active (Finset.mem_union_right _ hx) hactive k ?_⟩
  simp only [floorTaylorCanonicalTraceTags, if_pos htrace, Finset.mem_singleton]

def traces (ret : RegeneratedRetest regs basePoint) : ℤ → (WaveVector ⊕ FloorTaylorEvent) → Set PacketPoint :=
  floorTaylorCanonicalTraceSets ret.analysisShells ret.width (fun _ n => {(torusPoint basePoint, n)}) floorTaylorEventPacketSeed

theorem old_trace_subset (ret : RegeneratedRetest regs basePoint) (k : ℤ) (j : WaveVector ⊕ FloorTaylorEvent) :
    regs.traces (fun _ n => {(torusPoint basePoint, n)}) k j ⊆ ret.traces k j := by
  cases j with
  | inl n => exact Set.Subset.rfl
  | inr x =>
    rintro p (⟨c, hc, h₁, h₂, hp⟩ | ⟨a, ha, b, hb, c, hc, z₁, z₂, z₃, hz, hnear, hp⟩)
    · exact Or.inl ⟨c, Finset.mem_union_left _ hc, h₁, h₂, hp⟩
    · exact Or.inr ⟨a, Finset.mem_union_left _ ha, b, Finset.mem_union_left _ hb, c, Finset.mem_union_left _ hc,
        z₁, z₂, z₃, hz, hnear.trans_le ret.width_ge_old, hp⟩

theorem trace_nonempty (ret : RegeneratedRetest regs basePoint) (active : Register)
    (k : ℤ) (hk : k ∈ ret.shells) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ ret.hull active k) :
    (ret.traces k j).Nonempty :=
  floorTaylorCanonicalTraceSets_nonempty ret.shells ret.analysisShells ret.width ret.seedBase (fun _ n => {(torusPoint basePoint, n)})
    (fun _ _ _ _ => Set.singleton_nonempty _) floorTaylorEventPacketSeed ret.events active k hk j hj

noncomputable def count (ret : RegeneratedRetest regs basePoint) : ℕ :=
  ret.shells.sup fun k => ((ret.hull ret.events k).product (Finset.univ : Finset Bool)).card

theorem card_le_count (ret : RegeneratedRetest regs basePoint) (active : Register) (k : ℤ) (hk : k ∈ ret.shells) :
    ((ret.hull active k).product (Finset.univ : Finset Bool)).card ≤ ret.count :=
  floorTaylorQueueHull_card_le ret.shells (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags ret.analysisShells ret.width floorTaylorEventPacketSeed) ret.events active k hk

noncomputable def localizedModes (ret : RegeneratedRetest regs basePoint) : Finset WaveVector :=
  regs.sectionModes ∪ ret.shells.biUnion periodicDyadicBandModes

theorem zero_notMem_localizedModes (ret : RegeneratedRetest regs basePoint) : (0 : WaveVector) ∉ ret.localizedModes := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact regs.zero_notMem_sectionModes h
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem k hk

theorem localizedModes_reflect (ret : RegeneratedRetest regs basePoint) (n : WaveVector) :
    -n ∈ ret.localizedModes ↔ n ∈ ret.localizedModes := by
  have hband (k : ℤ) : -n ∈ periodicDyadicBandModes k ↔ n ∈ periodicDyadicBandModes k := by
    simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]
  simp only [localizedModes, Finset.mem_union, Finset.mem_biUnion, regs.sectionModes_reflect n, hband]

theorem band_subset_localizedModes (ret : RegeneratedRetest regs basePoint) (k : ℤ) (hk : k ∈ ret.shells) :
    periodicDyadicBandModes k ⊆ ret.localizedModes :=
  fun _ hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hk, hn⟩)

noncomputable def sectionModes (ret : RegeneratedRetest regs basePoint) : Finset WaveVector :=
  ret.localizedModes ∪ (Finset.range ret.cutoff).biUnion (fun k => periodicDyadicBandModes (k : ℤ))

theorem zero_notMem_sectionModes (ret : RegeneratedRetest regs basePoint) : (0 : WaveVector) ∉ ret.sectionModes := by
  intro h
  rcases Finset.mem_union.mp h with h | h
  · exact ret.zero_notMem_localizedModes h
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
    exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk

private theorem width_pos (ret : RegeneratedRetest regs basePoint) : 0 < ret.width :=
  zero_lt_one.trans_le ret.width_ge_one

noncomputable def collar (ret : RegeneratedRetest regs basePoint) : ℤ → (WaveVector ⊕ FloorTaylorEvent) → PacketPoint → ℝ :=
  periodicDyadicTraceCollar ret.width_pos ret.traces

theorem collar_measurable (ret : RegeneratedRetest regs basePoint) (active : Register)
    (k : ℤ) (hk : k ∈ ret.shells) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ ret.hull active k) :
    Measurable (ret.collar k j) :=
  periodicTraceCollar_measurable (periodicDyadicScale_pos k) ret.width_pos (ret.trace_nonempty active k hk j hj)

noncomputable def mask (ret : RegeneratedRetest regs basePoint) (active : Register) : PeriodicFramePhase → ℝ :=
  periodicPairedSoftUnionMask ret.shells (ret.hull active) ret.collar ret.amplitude ret.width

theorem mask_measurable (ret : RegeneratedRetest regs basePoint) (active : Register) : Measurable (ret.mask active) :=
  periodicPairedSoftUnionMask_measurable _ _ _ _ _ (ret.collar_measurable active)

theorem mask_bound (ret : RegeneratedRetest regs basePoint) (active : Register) (z : PeriodicFramePhase) :
    |ret.mask active z| ≤ 1 :=
  periodicPairedSoftUnionMask_abs_le_one _ _ _ (L := ret.width) ret.amplitude_nonneg z

open scoped Classical in
/-- One preassigned amplitude retains the marked heat-input modes for
    every possible active register of the finite saturation queue. -/
private theorem exists_heatMarkedGradientAmplitude (ret : RegeneratedRetest regs basePoint)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ active ⊆ ret.events,
      periodicFourierModesDeficit (periodicPairedSoftUnionMask ret.shells (ret.hull active) ret.collar A ret.width)
        (ownershipInputClusterModes (floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents)) ∩ ret.sectionModes) ≤ ε := by
  classical
  let modes (active : Register) :=
    ownershipInputClusterModes (floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents)) ∩ ret.sectionModes
  have hcover (active : Register) (_ : active ∈ ret.events.powerset) (n : WaveVector)
      (hn : n ∈ modes active) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ ret.shells ∧ (ret.hull active k).Nonempty := by
    obtain ⟨hmode, _⟩ := Finset.mem_inter.mp hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hmode
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hxActive, hxHeat⟩ := Finset.mem_inter.mp hx
    obtain ⟨hkShell, hxHull⟩ := ret.heatEvent_band_has_trace hxHeat hxActive hjx hnj
      (fun heq => periodicDyadicBandModes_zero_notMem k (heq ▸ hk)) hk
    exact ⟨hkShell, ⟨Sum.inr x, hxHull⟩⟩
  obtain ⟨A₀, hA₀, hretain⟩ := exists_pairedSoftUnion_amplitude_retains_markedModes
    ret.events.powerset ret.shells ret.sectionModes ret.zero_notMem_sectionModes ret.hull modes ret.collar ret.width
    (fun active _ k hk j hj => ret.collar_measurable active k hk j hj)
    (fun _ _ => Finset.inter_subset_right) hcover hε
  exact ⟨A₀, hA₀, fun A hA active hactive => hretain A hA active (Finset.mem_powerset.mpr hactive)⟩

noncomputable def exteriorRadius (ret : RegeneratedRetest regs basePoint) : ℝ :=
  (ret.amplitude + Real.log (2 + ret.amplitude * (ret.count : ℝ)) + 4) * ret.width

noncomputable def stage (ret : RegeneratedRetest regs basePoint) (active : Register) (S : Finset ℕ)
    (hS : S ⊆ Finset.range ret.cutoff) : PeriodicSignedTransitionStage ret.shells ret.cutoff ret.sectionModes where
  shells := S
  shellsBelow := fun _ hk => Finset.mem_range.mp (hS hk)
  shellsCovered := fun k hk _ hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hS hk, hn⟩)
  mask := ret.mask active
  maskMeasurable := ret.mask_measurable active
  maskBound := ret.mask_bound active
  maskSupported := fun _ hk _ => if_neg hk
  core := periodicTraceCore ret.shells (ret.hull active) ret.traces ret.width
  exterior := periodicTraceExterior ret.shells (ret.hull active) ret.traces ret.exteriorRadius
  coreMeasurable := measurableSet_periodicTraceCore (ret.trace_nonempty active) ret.width
  exteriorMeasurable := measurableSet_periodicTraceExterior (ret.trace_nonempty active) ret.exteriorRadius

noncomputable def cells (ret : RegeneratedRetest regs basePoint) : Finset CellLabel :=
  periodicTransitionLabels ret.width ret.cutoff

noncomputable def run (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) : CellLabel → ℝ → ℝ :=
  (ret.stage active (S active) (hS active)).run ret.zero_notMem_sectionModes u r ret.width

/-- The auxiliary Taylor input cutoff covers the mask's shells, including
    the shells introduced by the heat records. The cell labels use the
    original cutoff. -/
noncomputable def taylorCutoff (ret : RegeneratedRetest regs basePoint) : ℕ :=
  max ret.cutoff (ret.shells.sup Int.toNat)

theorem shell_subset_taylorInput (ret : RegeneratedRetest regs basePoint) (k : ℤ) (hk : k ∈ ret.shells) :
    periodicDyadicBandModes k ⊆ retainedRegistryInputModes ret.taylorCutoff ret.sectionModes := by
  intro n hn
  have hkn : k ≤ (k.toNat : ℤ) := by
    by_cases hnonneg : 0 ≤ k
    · rw [Int.toNat_of_nonneg hnonneg]
    · exact (le_of_not_ge hnonneg).trans (Int.natCast_nonneg _)
  have hle : k.toNat ≤ ret.taylorCutoff := (Finset.le_sup (f := Int.toNat) hk).trans (le_max_right _ _)
  have hkN : k ≤ (ret.taylorCutoff : ℤ) := hkn.trans (by exact_mod_cast hle)
  exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (ret.band_subset_localizedModes k hk hn),
    (mem_periodicDyadicBandModes.mp hn).2.le.trans (mul_le_mul_of_nonneg_left (periodicDyadicScale_mono hkN) (by norm_num))⟩

/-- Use the actual signed cell as a retained transition test for the
    frequency and Taylor decomposition. -/
noncomputable def cellTest (ret : RegeneratedRetest regs basePoint) (active : Register) (S : Finset ℕ)
    (hS : S ⊆ Finset.range ret.cutoff) (i : CellLabel) :
    PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width := by
  classical
  let st := ret.stage active S hS
  let cell := periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i
  refine { shells := st.shells
           shellsBelow := fun k hk => (st.shellsBelow k hk).trans_le (le_max_left _ _)
           shellsCovered := st.shellsCovered
           sectionCovered := fun k hk => (ret.band_subset_localizedModes k hk).trans Finset.subset_union_left
           zeroNotMem := ret.zero_notMem_sectionModes
           mask := st.mask
           maskMeasurable := st.maskMeasurable
           maskBound := st.maskBound
           maskNonneg := fun z => (periodicPairedSoftUnionMask_bounds ret.shells (ret.hull active) ret.collar (L := ret.width)
             ret.amplitude_nonneg z).1
           maskSupported := st.maskSupported
           core := st.core
           exterior := st.exterior
           coreMeasurable := st.coreMeasurable
           exteriorMeasurable := st.exteriorMeasurable
           second := i.1
           selector := fun a b c => (cell a b c).indicator (fun _ => 1)
           selectorMeasurable := fun a b c => measurable_const.indicator
             (measurableSet_periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i a b c)
           selectorBound := fun a b c z => by rw [Set.indicator_apply]; split <;> simp
           selectorSupported := ?_ }
  intro a b c z hz
  have hmem : z ∈ cell a b c := by
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  exact hmem.1

theorem cellTest_runningWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (i : CellLabel) (q : ℝ) :
    (ret.cellTest active (S active) (hS active) i).runningWork u r q = ret.run S hS active i q := rfl

private theorem floorLowLowSourceTest_weighted_selectors {ι : Type*} {K : Finset ℤ} {N : ℕ}
    {E : Finset WaveVector} {L M : ℝ} (test : PeriodicRetainedTransitionTest K N E L) (J : Finset ι)
    (w : ι → ℕ → ℕ → ℕ → PacketTriple → ℂ) (σ : ι → ℝ)
    (hw : ∀ i ∈ J, ∀ a b c, Measurable (w i a b c))
    (hw₁ : ∀ i ∈ J, ∀ a b c z, ‖w i a b c z‖ ≤ 1) (hσ : ∀ i ∈ J, |σ i| ≤ 1)
    (c : WaveVector → ComplexVelocity) :
    let G (v : ℕ → ℕ → ℕ → PacketTriple → ℂ) := periodicFloorLowLowSourceTest M test.shells N E test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound v c
    G (fun a b c z => ∑ i ∈ J, (σ i : ℂ) * w i a b c z) = ∑ i ∈ J, (σ i : ℂ) • G (w i) := by
  intro G
  let D := retainedRegistryInputModes N E
  let low := (D.filter (fun n => frequencyMagnitude n ≤ M)).product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E test.zeroNotMem test.mask test.maskMeasurable test.maskBound d
  let F := periodicSolenoidalSectionLinear E test.zeroNotMem
  let w₁ (i : ι) (a b c : ℕ) (z : PacketTriple) := (σ i : ℂ) * w i a b c z
  let W (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, w₁ i a b c z
  let H (w' : ℕ → ℕ → ℕ → PacketTriple → ℂ) := periodicSectionSourceKernel test.shells F F v w'
  have hsum (z : PeriodicSourceIndex) : H W z = ∑ i ∈ J, (σ i : ℂ) * H (w i) z := by
    dsimp only [H, periodicSectionSourceKernel]
    rw [periodicDyadicConvectionAnalysisSum_sum_selectors J _ _ w₁
      (fun i hi a b c => measurable_const.mul (hw i hi a b c)) (fun i hi a b c z => ?_)]
    · exact Finset.sum_congr rfl fun i _ => periodicDyadicConvectionAnalysisSum_const_mul _ _ _ _
    · rw [show ‖w₁ i a b c z‖ = ‖(σ i : ℂ)‖ * ‖w i a b c z‖ from norm_mul _ _, Complex.norm_real]
      exact mul_le_one₀ (hσ i hi) (norm_nonneg _) (hw₁ i hi a b c z)
  change finitePeriodicSourceTest 1 (low.product low) (H W) =
    ∑ i ∈ J, (σ i : ℂ) • finitePeriodicSourceTest 1 (low.product low) (H (w i))
  simp only [finitePeriodicSourceTest_one_eq_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := J)]
  refine Finset.sum_congr rfl fun z _ => ?_
  let d := (frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)
  change ((starRingEnd ℂ) (H W z) / d) • physicalPeriodicSourceBasis z =
    ∑ i ∈ J, (σ i : ℂ) • (((starRingEnd ℂ) (H (w i) z) / d) • physicalPeriodicSourceBasis z)
  rw [hsum, map_sum, Finset.sum_div, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul, Complex.conj_ofReal, mul_div_assoc, smul_smul]

set_option maxHeartbeats 3000000 in
/-- One physical receiver cap controls the sum of absolute two-low works
    of the disjoint first-placement cells, even with different endpoints. -/
theorem exists_sum_abs_cell_floorLowLowWork_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (active : Register) (S : Finset ℕ) (hS : S ⊆ Finset.range ret.cutoff)
      {M η stop : ℝ}, 0 < ν → 0 ≤ r → r ≤ stop → stop < T → 1 ≤ M → 0 < η →
      (∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) →
      (∀ t ∈ Icc r stop, periodicFloorReceiverEnergy M u t ≤ η ^ 2) →
      ∀ (J : Finset CellLabel) (q : CellLabel → ℝ), (∀ i ∈ J, i.1 = false) → (∀ i ∈ J, q i ∈ Icc r stop) →
        ν * (∑ i ∈ J, |(ret.cellTest active S hS i).floorLowLowWork hu M r (q i)|) ≤
          C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r stop)).toReal := by
  classical
  obtain ⟨C, hC, hsource⟩ := exists_norm_floorLowLowBandSourceTest_le_inputEnergy
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret active S hS M η stop hν hr hrs hs hM hη hKM henergy J q hside hq
  let test := ret.cellTest active S hS (false, 0, 0, 0)
  let st := ret.stage active S hS
  let U (i : CellLabel) (a b c : ℕ) := periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable
    st.exteriorMeasurable i a b c
  let w (i : CellLabel) (a b c : ℕ) := (U i a b c).indicator (fun _ => (1 : ℂ))
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let G (v : ℕ → ℕ → ℕ → PacketTriple → ℂ) (t : ℝ) := periodicFloorLowLowSourceTest M test.shells
    ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound v (c t)
  let F (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
  let work (i : CellLabel) (t : ℝ) := (⟪G (w i) t, F t⟫_ℂ).re
  let bound := C * (M ^ 3 * Real.sqrt M) * η
  have hw (i : CellLabel) (a b c : ℕ) : Measurable (w i a b c) := measurable_const.indicator
    (measurableSet_periodicTransitionCell ret.width st.core st.exterior st.coreMeasurable st.exteriorMeasurable i a b c)
  have hw₁ (i : CellLabel) (a b c : ℕ) (z : PacketTriple) : ‖w i a b c z‖ ≤ 1 := by
    change ‖(U i a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
    rw [Set.indicator_apply]; split <;> simp
  have hpoint (t : ℝ) (ht : t ∈ Icc r stop) :
      ν * (∑ i ∈ J, |work i t|) ≤ bound * dissipationDensity T ν 0 u t := by
    let σ (i : CellLabel) : ℝ := if 0 ≤ work i t then 1 else -1
    let w₁ (i : CellLabel) (a b c : ℕ) (z : PacketTriple) := (σ i : ℂ) * w i a b c z
    let W (a b c : ℕ) (z : PacketTriple) := ∑ i ∈ J, w₁ i a b c z
    have hσ (i : CellLabel) : |σ i| = 1 := by dsimp only [σ]; split <;> norm_num
    have hw₁' (i : CellLabel) (a b c : ℕ) (z : PacketTriple) : ‖w₁ i a b c z‖ ≤ 1 := by
      rw [show ‖w₁ i a b c z‖ = ‖(σ i : ℂ)‖ * ‖w i a b c z‖ from norm_mul _ _, Complex.norm_real,
        Real.norm_eq_abs, hσ i, one_mul]
      exact hw₁ i a b c z
    have hW (a b c : ℕ) : Measurable (W a b c) := by
      simpa only [W, Finset.sum_apply] using Finset.measurable_sum J (fun i _ => measurable_const.mul (hw i a b c))
    have hW₁ (a b c : ℕ) (z : PacketTriple) : ‖W a b c z‖ ≤ 1 := by
      classical
      by_cases hz : z ∈ ⋃ i ∈ J, U i a b c
      · obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp hz
        have hzero (j : CellLabel) (hj : j ∈ J) (hji : j ≠ i) : w₁ j a b c z = 0 := by
          have hn : z ∉ U j a b c := fun hzj =>
            hji (Prod.ext ((hside j hj).trans (hside i hi).symm) (hzj.2.symm.trans hzi.2))
          simp only [w₁, w, Set.indicator_of_notMem hn, mul_zero]
        rw [show W a b c z = w₁ i a b c z from Finset.sum_eq_single_of_mem i hi hzero]
        exact hw₁' i a b c z
      · have hzero (i : CellLabel) (hi : i ∈ J) : w₁ i a b c z = 0 := by
          have hn : z ∉ U i a b c := fun hzi => hz (mem_iUnion₂.mpr ⟨i, hi, hzi⟩)
          simp only [w₁, w, Set.indicator_of_notMem hn, mul_zero]
        simp only [W, Finset.sum_eq_zero hzero, norm_zero, zero_le_one]
    have hG : ‖G W t‖ ≤ bound := by
      dsimp only [G]
      rw [periodicFloorLowLowSourceTest_eq_bandSourceTest M ret.shells hKM test.shells ret.taylorCutoff
          ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.maskSupported W hW₁,
        periodicFloorLowLowBandSourceTest_eq_cutReceiver M ret.shells hKM test.shells ret.taylorCutoff
          ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.maskSupported W]
      have h := hsource M hM ret.shells test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.sectionCovered
        test.mask test.maskMeasurable test.maskBound test.maskSupported W hW hW₁ (c t)
      have hcap := (test.floorReceiverEnergy_le_physical u t).trans (henergy t ht)
      exact h.trans (mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hcap).trans_eq (Real.sqrt_sq hη.le)) (by positivity))
    have hreal : (⟪G W t, F t⟫_ℂ).re = ∑ i ∈ J, |work i t| := by
      have h := floorLowLowSourceTest_weighted_selectors (M := M) test J w σ
        (fun i _ => hw i) (fun i _ => hw₁ i) (fun i _ => (hσ i).le) (c t)
      change G W t = _ at h
      rw [h, sum_inner, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
      change σ i * work i t = |work i t|
      dsimp only [σ]
      split_ifs with hi
      · rw [one_mul, abs_of_nonneg hi]
      · rw [neg_one_mul, abs_of_neg (lt_of_not_ge hi)]
    have ht' : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have htime : physicalTime 1 0 t = t := by simp [physicalTime]
    have hνF : ν * ‖F t‖ = dissipationDensity T ν 0 u t := by
      dsimp only [F]
      rw [normalizedFourierSourceAt, dif_pos (show physicalTime 1 0 t ∈ Ico 0 T by rwa [htime]),
        norm_normalizedFourierSource _ _ zero_lt_one 0, inv_one, one_mul, htime,
        dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht']
    rw [← hreal]
    exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hG (norm_nonneg _)))) hν.le).trans_eq (by rw [mul_left_comm, hνF])
  have hF : ContinuousOn F (Icc r stop) := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
  have hwork (i : CellLabel) : ContinuousOn (work i) (Icc r stop) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_periodicFloorLowLowSourceTest M test.shells ret.taylorCutoff
      ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound (w i) (hw i) (hw₁ i) c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))).inner hF)
  have hIabs (i : CellLabel) (_ : i ∈ J) : IntervalIntegrable (fun t => |work i t|) volume r stop :=
    ((hwork i).intervalIntegrable_of_Icc hrs).abs
  have hsumI : IntervalIntegrable (fun t => ∑ i ∈ J, |work i t|) volume r stop := by
    rw [show (fun t => ∑ i ∈ J, |work i t|) = ∑ i ∈ J, (fun t => |work i t|) from
      funext fun t => (Finset.sum_apply t J (fun i t => |work i t|)).symm]
    exact IntervalIntegrable.sum J hIabs
  have hdiss : IntervalIntegrable (dissipationDensity T ν 0 u) volume r stop :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn hu.velocitySmooth hs 0).mono_set fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  change ν * (∑ i ∈ J, |∫ t in r..q i, work i t|) ≤ _
  calc
    _ ≤ ν * ∑ i ∈ J, ∫ t in r..stop, |work i t| := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi => ?_) hν.le
      have hqi := hq i hi
      have habs : |∫ t in r..q i, work i t| ≤ ∫ t in r..q i, |work i t| := by
        simpa only [Real.norm_eq_abs] using (intervalIntegral.norm_integral_le_integral_norm (f := work i) hqi.1)
      exact habs.trans (intervalIntegral.integral_mono_interval le_rfl hqi.1 hqi.2
        (Filter.Eventually.of_forall fun t => abs_nonneg (work i t)) (hIabs i hi))
    _ = ∫ t in r..stop, ν * ∑ i ∈ J, |work i t| := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finset_sum hIabs]
    _ ≤ ∫ t in r..stop, bound * dissipationDensity T ν 0 u t :=
      intervalIntegral.integral_mono_on hrs (hsumI.const_mul ν) (hdiss.const_mul bound) hpoint
    _ = _ := by rw [intervalIntegral.integral_const_mul, dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs 0]

set_option maxHeartbeats 1500000 in
/-- Allocate each cell its peak two-low work on the prefix. Summing these
    allowances still uses one receiver bound for the whole family. -/
theorem exists_cell_floorLowLow_peak_allowance :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (active : Register) (S : Finset ℕ) (hS : S ⊆ Finset.range ret.cutoff)
      {M η stop : ℝ}, 0 < ν → 0 ≤ r → r ≤ stop → stop < T → 1 ≤ M → 0 < η →
      (∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) →
      (∀ t ∈ Icc r stop, periodicFloorReceiverEnergy M u t ≤ η ^ 2) →
      ∃ allowance : CellLabel → ℝ, (∀ i, 0 ≤ allowance i) ∧
        (∀ i ∈ ret.cells, ∀ t ∈ Icc r stop,
          |if i.1 then 0 else (ret.cellTest active S hS i).floorLowLowWork hu M r t| ≤ allowance i) ∧
        ν * (∑ i ∈ ret.cells, allowance i) ≤
          C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r stop)).toReal := by
  classical
  obtain ⟨C, hC, hbound⟩ := exists_sum_abs_cell_floorLowLowWork_bound
  refine ⟨C, hC, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret active S hS M η stop hν hr hrs hs hM hη hKM henergy
  let work (i : CellLabel) := (ret.cellTest active S hS i).floorLowLowWork hu M r
  have hcont (i : CellLabel) : ContinuousOn (fun t => |work i t|) (Icc r stop) := by
    let test := ret.cellTest active S hS i
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let G (t : ℝ) := periodicFloorLowLowSourceTest M test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem
      test.mask test.maskMeasurable test.maskBound test.selector (c t)
    have hG : ContinuousOn G (Icc r stop) := continuousOn_periodicFloorLowLowSourceTest M test.shells
      ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound
      test.selector test.selectorMeasurable test.selectorBound c
      (fun n => (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr))
    have hF := (hu.continuousOn_physicalPeriodicSource hs).mono (Icc_subset_Icc_left hr)
    have hpair := Complex.continuous_re.comp_continuousOn (hG.inner hF)
    apply ContinuousOn.abs
    simpa only [uIcc_of_le hrs] using intervalIntegral.continuousOn_primitive_interval'
      (hpair.intervalIntegrable_of_Icc (μ := volume) hrs) (left_mem_uIcc : r ∈ uIcc r stop)
  have hmax (i : CellLabel) : ∃ q ∈ Icc r stop, ∀ t ∈ Icc r stop, |work i t| ≤ |work i q| :=
    isCompact_Icc.exists_isMaxOn ⟨r, le_rfl, hrs⟩ (hcont i)
  choose q hq hqmax using hmax
  let allowance (i : CellLabel) := if i.1 then 0 else |work i (q i)|
  refine ⟨allowance, fun i => ?_, ?_, ?_⟩
  · dsimp only [allowance]; split <;> positivity
  · intro i _ t ht
    cases hi : i.1 with
    | false => simpa only [allowance, hi, Bool.false_eq_true, if_false] using hqmax i t ht
    | true => simp only [allowance, hi, if_true, abs_zero, le_rfl]
  · let J := ret.cells.filter (fun i => i.1 = false)
    have heq : (∑ i ∈ ret.cells, allowance i) = ∑ i ∈ J, |work i (q i)| := by
      dsimp only [J]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hi : i.1 <;> simp [allowance, hi]
    rw [heq]
    exact hbound ret active S hS hν hr hrs hs hM hη hKM henergy J q
      (fun i hi => (Finset.mem_filter.mp hi).2) (fun i _ => hq i)

/-- The least hit is along the signed work of the current hull. -/
def FirstCrossing (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (i : CellLabel) (q : ℝ) : Prop :=
  ∃ stop ∈ Ioc r s, q ∈ Ioo r stop ∧
    (∃ j ∈ ret.cells, ret.tolerance < |ret.run S hS active j stop|) ∧
    |ret.run S hS active i q| = ret.tolerance ∧
      ∀ j ∈ ret.cells, ∀ t ∈ Ico r q, |ret.run S hS active j t| < ret.tolerance

theorem FirstCrossing.time_eq {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active : Register} {i j : CellLabel} {q t : ℝ}
    (hi : i ∈ ret.cells) (hj : j ∈ ret.cells) (hq : ret.FirstCrossing S hS active i q)
    (ht : ret.FirstCrossing S hS active j t) : q = t := by
  obtain ⟨_, _, hqRange, _, hqHit, hqFirst⟩ := hq
  obtain ⟨_, _, htRange, _, htHit, htFirst⟩ := ht
  apply le_antisymm
  · exact le_of_not_gt (fun h => (hqFirst j hj t ⟨htRange.1.le, h⟩).ne htHit)
  · exact le_of_not_gt (fun h => (htFirst i hi q ⟨hqRange.1.le, h⟩).ne hqHit)

theorem continuousOn_run (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (i : CellLabel)
    (hr : 0 ≤ r) {q : ℝ} (hrq : r ≤ q) (hq : q < T) : ContinuousOn (ret.run S hS active i) (Icc r q) := by
  let st := ret.stage active (S active) (hS active)
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r q) :=
    (hu.continuousOn_velocityFourierCoeff hq n).mono (Icc_subset_Icc_left hr)
  exact continuousOn_periodicTransitionCellRun hrq st.shells _ _
    (continuousOn_periodicSolenoidalSectionSignal ret.sectionModes ret.zero_notMem_sectionModes c hc)
    (continuousOn_periodicLerayLocalizedSectionSignal ret.sectionModes ret.zero_notMem_sectionModes
      st.mask st.maskMeasurable st.maskBound c hc)
    st.core st.exterior st.coreMeasurable st.exteriorMeasurable i

noncomputable def totalWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (t : ℝ) : ℝ :=
  scale * ∑ i ∈ ret.cells, |ret.run S hS active i t|

theorem continuousOn_totalWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) : ContinuousOn (ret.totalWork S hS active) (Icc r s) :=
  continuousOn_const.mul (continuousOn_finset_sum _ fun i _ => (ret.continuousOn_run S hS active i hr hrs hs).abs)

@[simp] theorem totalWork_reset (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) : ret.totalWork S hS active r = 0 := by
  have hzero : ∑ i ∈ ret.cells, |ret.run S hS active i r| = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [show ret.run S hS active i r = 0 from intervalIntegral.integral_same, abs_zero]
  rw [totalWork, hzero, mul_zero]

/-- At a least hit, other cells may tie the tolerance. No cell exceeds it
    anywhere in the closed prefix of that hit. -/
theorem FirstCrossing.all_le_on_prefix {ret : RegeneratedRetest regs basePoint}
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hr : 0 ≤ r) (hs : s < T) :
    ∀ t ∈ Icc r q, ∀ j ∈ ret.cells, |ret.run S hS active j t| ≤ ret.tolerance := by
  obtain ⟨stop, hstop, hq, _, _, hfirst⟩ := h
  intro t ht j hj
  by_cases hbefore : t < q
  · exact (hfirst j hj t ⟨ht.1, hbefore⟩).le
  have heq : t = q := ht.2.antisymm (le_of_not_gt hbefore)
  subst t
  apply le_of_not_gt
  intro hbad
  have hc := (ret.continuousOn_run S hS active j hr hq.1.le ((hq.2.trans_le hstop.2).trans hs)).abs
  obtain ⟨a, ha, hhit, _⟩ := exists_first_crossing hq.1.le hc (hfirst j hj r ⟨le_rfl, hq.1⟩) hbad.le
  have haq : a < q := ha.2.lt_of_ne (fun h => hbad.ne' (h ▸ hhit))
  exact (hfirst j hj a ⟨ha.1.le, haq⟩).ne hhit

noncomputable def taylorReceiver (ret : RegeneratedRetest regs basePoint) (active : Register) (t : ℝ) :
    Fin 3 → PeriodicMeanZeroL2 :=
  let d (n : WaveVector) := if n ∈ retainedRegistryInputModes ret.taylorCutoff ret.sectionModes then
    velocityFourierCoeff (fun x => u (x, t)) n else 0
  periodicLerayLocalizedSectionSignal ret.sectionModes ret.zero_notMem_sectionModes (ret.mask active)
    (ret.mask_measurable active) (ret.mask_bound active) d

noncomputable def sectionMaskEnergy (ret : RegeneratedRetest regs basePoint) (active : Register) (t : ℝ) : ℝ :=
  let f (j : Fin 3) := periodicModeSynthesis ret.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, t)) n j)
  let Q := periodicDyadicAmbientAntiWick (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
  ∑ j : Fin 3, (⟪Q (f j), f j⟫_ℂ).re

theorem sectionMaskEnergy_eq_projected (ret : RegeneratedRetest regs basePoint) (active : Register) {t : ℝ}
    (ht : t ∈ Ico 0 T) :
  let f := periodicSolenoidalSectionSignal ret.sectionModes ret.zero_notMem_sectionModes
    (velocityFourierCoeff (fun x => u (x, t)))
  let Q := periodicDyadicAmbientAntiWick (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
  ret.sectionMaskEnergy active t = ∑ j : Fin 3, (⟪Q (f j), (f j : PeriodicSignalL2)⟫_ℂ).re := by
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have hsol (n : WaveVector) := lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hreg n)
  simp only [sectionMaskEnergy, periodicSolenoidalSectionSignal, hsol]

noncomputable def localizedMaskEnergy (ret : RegeneratedRetest regs basePoint) (active : Register) (t : ℝ) : ℝ :=
  let f (i : Fin 3) := periodicModeSynthesis ret.localizedModes (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  let Q := periodicDyadicAmbientAntiWick (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
  ∑ i : Fin 3, (⟪Q (f i), f i⟫_ℂ).re

theorem sectionMaskEnergy_eq_localized (ret : RegeneratedRetest regs basePoint) (active : Register) (t : ℝ) :
    ret.sectionMaskEnergy active t = ret.localizedMaskEnergy active t := by
  unfold sectionMaskEnergy localizedMaskEnergy
  refine Finset.sum_congr rfl fun i _ => ?_
  exact congrArg Complex.re (periodicDyadicAmbientAntiWick_quadratic_synthesis_padding ret.shells
    ret.localizedModes ret.sectionModes Finset.subset_union_left ret.zero_notMem_localizedModes ret.zero_notMem_sectionModes
    ret.band_subset_localizedModes (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
    (fun _ hk _ => if_neg hk) _).symm

set_option maxHeartbeats 3000000 in
private theorem annularEnergy_le_of_maskDeficit (ret : RegeneratedRetest regs basePoint)
    (O : Finset WaveVector) (hO : O ⊆ ret.sectionModes) (hν : 0 ≤ ν) (active : Register) {ε : ℝ}
    (hε : 0 ≤ ε) (hDeficit : periodicFourierModesDeficit (ret.mask active) O ≤ ε) {t : ℝ} (ht : t ∈ Ico 0 T) :
    (∑ n ∈ O, velocityModeEnergy (fun x => u (x, t)) n) ≤
      2 * ret.localizedMaskEnergy active t + 2 * ε * cellEnergy 0 u₀ := by
  let w (x : Space) := u (x, t)
  let c := velocityFourierCoeff w
  let f := periodicSolenoidalSectionSignal ret.sectionModes ret.zero_notMem_sectionModes c
  let Q := periodicDyadicAmbientAntiWick (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
  have hMask₀ (z : PeriodicFramePhase) : 0 ≤ ret.mask active z :=
    (periodicPairedSoftUnionMask_bounds ret.shells (ret.hull active) ret.collar
      (L := ret.width) ret.amplitude_nonneg z).1
  have hSmooth := hu.smoothPeriodicSolenoidal_slice ht
  have hSol (n : WaveVector) : lerayMode n (c n) = c n :=
    lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hSmooth n)
  have hEnergy : (∑ i : Fin 3, ‖f i‖ ^ 2) ≤ cellEnergy 0 u₀ := by
    have hNorm (i : Fin 3) : ‖f i‖ ^ 2 = ∑ n ∈ ret.sectionModes, ‖c n i‖ ^ 2 := by
      change ‖periodicModeSynthesis ret.sectionModes (fun n => lerayMode n (c n) i)‖ ^ 2 = _
      simpa only [hSol] using norm_sq_periodicModeSynthesis ret.sectionModes (fun n => c n i)
    simp only [hNorm]
    rw [Finset.sum_comm]
    have hSum := velocityModeEnergy_hasSum hSmooth.1.continuous hSmooth.2.1 0
    exact ((hSum.summable.sum_le_tsum ret.sectionModes (fun n _ => velocityModeEnergy_nonneg w n)).trans_eq
      hSum.tsum_eq).trans (cellEnergy_le_initial hu hν ht 0)
  have hPoint (i : Fin 3) : (∑ n ∈ O, ‖c n i‖ ^ 2) ≤
      2 * (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re + 2 * ε * ‖f i‖ ^ 2 := by
    have h := sum_sq_periodicModeFunctional_le_of_mask_deficit (ret.mask active)
      (ret.mask_measurable active) (ret.mask_bound active) hMask₀ O
      (fun hz => ret.zero_notMem_sectionModes (hO hz)) (f i) hDeficit
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro n hn
    change ‖c n i‖ ^ 2 = ‖UnitAddTorus.mFourierCoeff
      (periodicModeSynthesis ret.sectionModes (fun k => lerayMode k (c k) i)) n‖ ^ 2
    rw [mFourierCoeff_periodicModeSynthesis, if_pos (hO hn), hSol n]
  have hEq : (∑ i : Fin 3, (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re) =
      ret.localizedMaskEnergy active t :=
    (ret.sectionMaskEnergy_eq_projected active ht).symm.trans (ret.sectionMaskEnergy_eq_localized active t)
  calc
    _ = ∑ i : Fin 3, ∑ n ∈ O, ‖c n i‖ ^ 2 := Finset.sum_comm
    _ ≤ ∑ i : Fin 3, (2 * (⟪Q (f i), (f i : PeriodicSignalL2)⟫_ℂ).re + 2 * ε * ‖f i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ => hPoint i
    _ = 2 * ret.localizedMaskEnergy active t + 2 * ε * ∑ i : Fin 3, ‖f i‖ ^ 2 := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hEq]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left hEnergy (by positivity : 0 ≤ 2 * ε)) _

set_option maxHeartbeats 3000000 in
/-- When the active hull has a trace on every band of the preprojected
    annulus, a single amplitude bounds its full energy by the actual
    static mask energy throughout the block. -/
theorem exists_annularEnergy_le_of_hullCoverage (ret : RegeneratedRetest regs basePoint)
    (O : Finset WaveVector) (hO : O ⊆ ret.sectionModes) (hν : 0 ≤ ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ (A₀ : ℝ) (hA₀ : 0 ≤ A₀), ∀ (A : ℝ) (hA : A₀ ≤ A),
      let adjusted : RegeneratedRetest regs basePoint :=
        { ret with amplitude := A, amplitude_nonneg := hA₀.trans hA }
      ∀ active ⊆ ret.events,
      (∀ n ∈ O, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ ret.shells ∧ (ret.hull active k).Nonempty) →
      ∀ t ∈ Ico 0 T, (∑ n ∈ O, velocityModeEnergy (fun x => u (x, t)) n) ≤
        2 * adjusted.localizedMaskEnergy active t + 2 * ε * cellEnergy 0 u₀ := by
  classical
  let Covered (active : Register) := ∀ n ∈ O, ∀ k, n ∈ periodicDyadicBandModes k →
    k ∈ ret.shells ∧ (ret.hull active k).Nonempty
  let modes (active : Register) := if Covered active then O else ∅
  have hCover (active : Register) (_ : active ∈ ret.events.powerset) (n : WaveVector)
      (hn : n ∈ modes active) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ ret.shells ∧ (ret.hull active k).Nonempty := by
    by_cases h : Covered active
    · exact h n (by simpa only [modes, if_pos h] using hn) k hk
    · simp [modes, h] at hn
  have hModes (active : Register) (_ : active ∈ ret.events.powerset) : modes active ⊆ ret.sectionModes := by
    by_cases h : Covered active <;> simp [modes, h, hO]
  obtain ⟨A₀, hA₀, hKeep⟩ := exists_pairedSoftUnion_amplitude_retains_markedModes
    ret.events.powerset ret.shells ret.sectionModes ret.zero_notMem_sectionModes ret.hull modes ret.collar ret.width
    (fun active _ k hk j hj => ret.collar_measurable active k hk j hj) hModes hCover hε
  refine ⟨A₀, hA₀, ?_⟩
  intro A hA adjusted active hActive hCovered t ht
  apply adjusted.annularEnergy_le_of_maskDeficit O hO hν active hε.le _ ht
  have hCovered' : Covered active := hCovered
  change periodicFourierModesDeficit
    (periodicPairedSoftUnionMask ret.shells (ret.hull active) ret.collar A ret.width) O ≤ ε
  simpa only [modes, if_pos hCovered'] using hKeep A hA active (Finset.mem_powerset.mpr hActive)

/-- The scale-normalized energy on the fixed Fourier seeds is controlled by
    the same static mask used to form the signed first crossings. -/
def SeedEnergyBound (ret : RegeneratedRetest regs basePoint) (terminal : ℝ) : Prop :=
  ∀ active ⊆ ret.events, ∀ t ∈ Ico 0 T,
    scale * (∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, t)) n) ≤
      2 * (scale * ret.localizedMaskEnergy active t) + terminal / 4

noncomputable def localizedMaskDissipation (ret : RegeneratedRetest regs basePoint) (active : Register) (t : ℝ) : ℝ :=
  let f (i : Fin 3) (v : ℝ) := periodicModeSynthesis ret.localizedModes (fun n => velocityFourierCoeff (fun x => u (x, v)) n i)
  let Q := periodicDyadicAmbientAntiWick (ret.mask active) (ret.mask_measurable active) (ret.mask_bound active)
  let D := periodicSpectralDerivative ret.localizedModes
  ∫ v in r..t, ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (D j (f i v)), D j (f i v)⟫_ℂ).re

/-- The endpoint retains the detector, and the first total-work crossing has
    a normalized energy and dissipation bound on its whole prefix. -/
def HasTotalWorkCrossing (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (terminal : ℝ) : Prop :=
  terminal / 4 ≤ scale * ret.localizedMaskEnergy active s ∧
    ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
      (∀ t ∈ Ico r q, ret.totalWork S hS active t < terminal / 32) ∧
      (∀ t ∈ Icc r q, scale * (ret.localizedMaskEnergy active t + ν * ret.localizedMaskDissipation active t) ≤ terminal / 4) ∧
      ∀ i ∈ ret.cells, ∀ t, ret.FirstCrossing S hS active i t → t < q

theorem taylorReceiver_le_sqrt_of_sectionMaskEnergy_le (ret : RegeneratedRetest regs basePoint)
    (active : Register) {t cap : ℝ} (ht : t ∈ Ico 0 T) (hcap : ret.sectionMaskEnergy active t ≤ cap) (j : Fin 3) :
    ‖ret.taylorReceiver active t j‖ ≤ Real.sqrt cap := by
  let test := ret.cellTest active ∅ (Finset.empty_subset _) (false, 0, 0, 0)
  exact hu.retainedTransition_receiver_le_sqrt_of_maskEnergy_le ht test ret.shell_subset_taylorInput hcap j

/-- The signed energy estimate bounds the receiver used by Taylor replay
    before any cell passes its tolerance. -/
def PrefixReceiverBound (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (terminal : ℝ) : Prop :=
  ∀ (active : Register) (t : ℝ), t ∈ Icc r s →
    (∀ i ∈ ret.cells, |ret.run S hS active i t| ≤ ret.tolerance) →
    ∀ j, ‖ret.taylorReceiver active t j‖ ≤ Real.sqrt (terminal / scale)

theorem FirstCrossing.taylorReceiver_le {ret : RegeneratedRetest regs basePoint}
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q terminal : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hbound : ret.PrefixReceiverBound S hS terminal) (hr : 0 ≤ r) (hs : s < T) :
    ∀ t ∈ Icc r q, ∀ j, ‖ret.taylorReceiver active t j‖ ≤ Real.sqrt (terminal / scale) := by
  have hqs : q ≤ s := by
    obtain ⟨stop, hstop, hq, _⟩ := h
    exact hq.2.le.trans hstop.2
  exact fun t ht => hbound active t ⟨ht.1, ht.2.trans hqs⟩ (h.all_le_on_prefix hr hs t ht)
/-- If the other signed contributions fit their allocations at the first
    hit, the same cell supplies the endpoint for Taylor transposition. -/
theorem FirstCrossing.floorLowLow_work_exceeds_debits {ret : RegeneratedRetest regs basePoint}
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q M debit : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hr : 0 ≤ r) (hs : s < T) (hM : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) (hdebit : 0 ≤ debit) :
    let test := ret.cellTest active (S active) (hS active) i
    debit + |test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q| < ret.tolerance →
    test.second = false ∧ debit < |test.floorLowLowWork hu M r q| := by
  intro test hbudget
  obtain ⟨stop, hstop, hq, _, hhit, _⟩ := h
  have hsplit := hu.retainedTransitionWork_eq_high_add_floor_terms hr hq.1.le
    ((hq.2.trans_le hstop.2).trans hs) hM test
  have htol : |test.runningWork u r q| = ret.tolerance :=
    (congrArg abs (ret.cellTest_runningWork S hS active i q)).trans hhit
  have hbound : ret.tolerance ≤ |test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q| +
      |if test.second then 0 else test.floorLowLowWork hu M r q| := by
    rw [← htol, hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  cases hsecond : test.second
  · simp only [hsecond, Bool.false_eq_true, if_false] at hbound
    exact ⟨rfl, by linarith only [hbound, hbudget]⟩
  · simp only [hsecond, if_true, abs_zero, add_zero] at hbound
    exact (not_lt_of_ge hbound (by linarith only [hbudget, hdebit])).elim

/-- The Taylor packet universe is common to all cells and active hulls.
    Once the other contributions fit their allocations, the actual signed
    first hit selects an earlier unmarked Taylor input from this universe. -/
theorem exists_cellTaylorRegistry (ret : RegeneratedRetest regs basePoint)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) {M radius minCharge : ℝ} (hM : 1 ≤ M)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) (hmin : 0 < minCharge) :
    ∃ frontier > (0 : ℝ), ∃ J : Finset OwnershipSpatialSourceIndex,
      let labels := ownershipRegistryInputLabels J
      ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
      (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
        (active : Register) (i : CellLabel) (q : ℝ), ret.FirstCrossing S hS active i q →
        ∀ (chart : FloorTaylorChart r s radius) (τ : ℝ), minCharge ≤ τ →
        let test := ret.cellTest active (S active) (hS active) i
        let marked := floorTaylorQueueMarks active
        let spent := test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r
        τ + test.floorTaylorDebits M u chart.center chart.cutoff r q + |spent q| +
          |test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q| < ret.tolerance →
        let run (z : ℝ) := periodicFloorTaylorRunningWork M test.shells ret.taylorCutoff ret.sectionModes
          test.zeroNotMem test.mask test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff r z - spent z
        ∃ t ∈ Ioo r q, |run t| = τ ∧ (∀ a ∈ Ico r t, |run a| < τ) ∧
          ∃ P ⊆ labels, P.Nonempty ∧
            (∀ j ∈ P, j ∉ marked ∧ (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ a ∈ Ioo r t, (P, a) ∈ records) := by
  obtain ⟨frontier, hfrontier, J, records, hcard, hrecords, hregistry⟩ :=
    hu.exists_retainedTransition_floorTaylor_unmarked_registry (radius := radius) hν hr
      (e.time_mem.1.trans e.time_mem.2) hs hmin hM ret.taylorCutoff
  refine ⟨frontier, hfrontier, J, records, hcard, hrecords, ?_⟩
  intro S hS active i q hfirst chart τ hτ test marked spent hbudget run
  let debit := τ + test.floorTaylorDebits M u chart.center chart.cutoff r q + |spent q|
  have hdebit : 0 ≤ debit := by
    have hτ₀ := (hmin.trans_le hτ).le
    dsimp only [debit, PeriodicRetainedTransitionTest.floorTaylorDebits]
    positivity
  obtain ⟨_, hcharge⟩ := hfirst.floorLowLow_work_exceeds_debits hr hs hfloor hdebit hbudget
  have hq : q ∈ Ioc r s := by
    obtain ⟨stop, hstop, hq, _⟩ := hfirst
    exact ⟨hq.1, hq.2.le.trans hstop.2⟩
  exact hregistry test chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous chart.cutoffCompact
    chart.cutoffBound chart.cutoffRadius marked hq hτ hcharge

/-- The two packet registers for the Taylor split share the receiver cutoff. -/
structure FloorWorkRegistries (ret : RegeneratedRetest regs basePoint) (M radius τ : ℝ) where
  taylor : RetainedFloorTaylorRegistry hu r s M radius τ ret.taylorCutoff
  chart : RetainedFloorChartRegistry hu r s M radius τ ret.taylorCutoff

variable {ret : RegeneratedRetest regs basePoint} {M radius τ : ℝ}

noncomputable def FloorWorkRegistries.events (queue : ret.FloorWorkRegistries M radius τ) : Register :=
  queue.chart.events ∪ queue.taylor.events

/-- Signed work still exposed to the queue, with `none` denoting Taylor work. -/
noncomputable def FloorWorkRegistries.work (queue : ret.FloorWorkRegistries M radius τ)
    (chart : FloorTaylorChart r s radius) {E : Finset WaveVector} (test : PeriodicRetainedTransitionTest ret.shells
      ret.taylorCutoff E ret.width) (active : Register)
    (part : Option FloorChartContribution) (q : ℝ) : ℝ :=
  match part with
  | none => test.floorTaylorUnmarkedWork (M := M) hu chart queue.taylor.packets (floorTaylorQueueMarks active) q
  | some part => test.floorChartUnmarkedWork hu part M chart.center chart.cutoff queue.chart.packets
      (floorTaylorQueueMarks active) r q

private theorem FloorWorkRegistries.work_reset (queue : ret.FloorWorkRegistries M radius τ)
    (chart : FloorTaylorChart r s radius) (test : PeriodicRetainedTransitionTest ret.shells
      ret.taylorCutoff ret.sectionModes ret.width) (active : Register) (part : Option FloorChartContribution) :
    queue.work chart test active part r = 0 := by
  cases part <;> simp [work, PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork,
    PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork, periodicFloorTaylorRunningWork,
    PeriodicRetainedTransitionTest.floorTaylorMarkedWork, ownershipMarkedPacketWork]

private theorem FloorWorkRegistries.work_crossing_inserts (queue : ret.FloorWorkRegistries M radius τ)
    (chart : FloorTaylorChart r s radius) (test : PeriodicRetainedTransitionTest ret.shells
      ret.taylorCutoff ret.sectionModes ret.width) (active : Register) (part : Option FloorChartContribution)
    {q : ℝ} (hq : q ∈ Ioc r s) (hbad : τ < |queue.work chart test active part q|) :
    ∃ t ∈ Ioo r q, |queue.work chart test active part t| = τ ∧
      (∀ v ∈ Ico r t, |queue.work chart test active part v| < τ) ∧
      ∃ x ∈ queue.events, x ∉ active ∧ x.1.Nonempty ∧
        (∀ j ∈ x.1, j ∉ floorTaylorQueueMarks active ∧
          (ownershipInputPacketModes j ∩ annularCutoffModes M).Nonempty) ∧
        (x.2 = r ∨ x.2 ∈ Ioo r t) := by
  cases part with
  | none =>
    obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ :=
      queue.taylor.crossing_inserts test chart active hq hbad
    exact ⟨t, ht, hhit, hfirst, x, Finset.mem_union_right _ hx, hfresh, hne, hcontact, hwhen⟩
  | some part =>
    obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ :=
      queue.chart.crossing_inserts test part chart active hq hbad
    exact ⟨t, ht, hhit, hfirst, x, Finset.mem_union_left _ hx, hfresh, hne, hcontact, hwhen⟩

/-- Each insertion is caused by a first crossing of the work in an actual
    retained cell. The queue records the fresh input strictly before that crossing. -/
def FloorWorkRegistries.Inserts (queue : ret.FloorWorkRegistries M radius τ)
    (chart : FloorTaylorChart r s radius) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (q : ℝ)
    (marked next : Register) : Prop :=
  ∃ j ∈ ret.cells, ∃ part : Option FloorChartContribution, ∃ t ∈ Ioo r q,
    let test := ret.cellTest active (S active) (hS active) j
    |queue.work chart test marked part t| = τ ∧
      (∀ v ∈ Ico r t, |queue.work chart test marked part v| < τ) ∧
      ∃ x ∈ queue.events, x ∉ marked ∧ x.1.Nonempty ∧
        (∀ k ∈ x.1, k ∉ floorTaylorQueueMarks marked ∧
          (ownershipInputPacketModes k ∩ annularCutoffModes M).Nonempty) ∧
        (x.2 = r ∨ x.2 ∈ Ioo r t) ∧ next = insert x marked

theorem exists_floorWorkRegistries (ret : RegeneratedRetest regs basePoint)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 0 ≤ M) (hR : 0 ≤ radius) (hτ : 0 < τ) :
    Nonempty (ret.FloorWorkRegistries M radius τ) := by
  have hrs := e.time_mem.1.trans e.time_mem.2
  obtain ⟨taylor⟩ := hu.exists_retainedTransition_floorTaylor_registry hν hr hrs hs hτ hM ret.taylorCutoff
  obtain ⟨chart⟩ := hu.exists_retainedFloorChartRegistry hν hr hrs hs hM hR hτ ret.taylorCutoff
  exact ⟨⟨taylor, chart⟩⟩

/-- Saturate the chart work on the closed prefix of the exact signed retest.
    The marks are shared by all cells, with the tested spectral mask fixed. -/
theorem FirstCrossing.exists_floorWork_saturation
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    (queue : ret.FloorWorkRegistries M radius τ) (chart : FloorTaylorChart r s radius) (hτ : 0 < τ) :
    ∃ history : List Register,
      let final := (active :: history).getLast (by simp)
      (active :: history).IsChain (queue.Inserts chart S hS active q) ∧
      (∀ marked ∈ active :: history, marked ⊆ active ∪ queue.events) ∧
      history.length ≤ (active ∪ queue.events).card - active.card ∧
      ∀ j ∈ ret.cells, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
        |queue.work chart (ret.cellTest active (S active) (hS active) j) final part t| ≤ τ := by
  classical
  obtain ⟨stop, hstop, hq, _⟩ := h
  let events := active ∪ queue.events
  let valid (marked : Register) := marked ⊆ events
  let done (marked : Register) := ∀ j ∈ ret.cells, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
    |queue.work chart (ret.cellTest active (S active) (hS active) j) marked part t| ≤ τ
  let step := queue.Inserts chart S hS active q
  have advance (marked : Register) (hmarked : valid marked) :
      done marked ∨ ∃ next, step marked next ∧ valid next ∧ marked.card < next.card := by
    by_cases hd : done marked
    · exact Or.inl hd
    dsimp only [done] at hd
    push Not at hd
    obtain ⟨j, hj, part, a, ha, hbad⟩ := hd
    let test := ret.cellTest active (S active) (hS active) j
    have hra : r < a := ha.1.lt_of_ne (fun heq => by
      change τ < |queue.work chart test marked part a| at hbad
      rw [← heq, queue.work_reset, abs_zero] at hbad
      exact hτ.not_gt hbad)
    have has : a ∈ Ioc r s := ⟨hra, ha.2.trans (hq.2.le.trans hstop.2)⟩
    obtain ⟨t, ht, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen⟩ :=
      queue.work_crossing_inserts chart test marked part has hbad
    exact Or.inr ⟨insert x marked,
      ⟨j, hj, part, t, ⟨ht.1, ht.2.trans_le ha.2⟩, hhit, hfirst, x, hx, hfresh, hne, hcontact, hwhen, rfl⟩,
      Finset.insert_subset (Finset.mem_union_right _ hx) hmarked, Finset.card_lt_card (Finset.ssubset_insert hfresh)⟩
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card events.card
    valid done step (fun _ => Finset.card_le_card) advance active (Finset.subset_union_left)
  exact ⟨history, hchain, hvalid, hlength, hdone⟩

set_option maxHeartbeats 1800000 in
/-- The complete affine debit and the marked Taylor debit use the same
    prefix receiver cap. Their root-scaled bound is independent of the
    enlarged hull, the frequency cutoffs, and the chosen sign cell. -/
theorem exists_cell_affine_markedTaylor_decay_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
      {terminal M : ℝ}, 0 < ν → 0 ≤ r → s < T → 0 < terminal → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) →
      ret.PrefixReceiverBound S hS terminal →
      ∀ {active : Register} {i : CellLabel} {q : ℝ}, ret.FirstCrossing S hS active i q →
      ∀ (chart : FloorTaylorChart r s scale⁻¹) (J : Finset OwnershipSpatialSourceIndex)
        (marked : Finset OwnershipInputPacketIndex),
        let test := ret.cellTest active (S active) (hS active) i
        ν * (|test.floorChartWork .affine M u chart.center chart.cutoff r q| +
          |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r q|) ≤
          C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨Cₐ, hCₐ, hAffine⟩ := exists_norm_floorAffineSourceTest_le_floor_power
  obtain ⟨Cₜ, hCₜ, hTaylor⟩ := exists_norm_floorTaylorSourceTest_le_floor_power
  refine ⟨Cₐ + 8 * Cₜ, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret S hS terminal M hν hr hs hterminal hM hMscale hreceiver active i q hfirst chart J marked test
  let R := scale⁻¹
  let V := Real.sqrt (terminal / scale)
  let cost := Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ))
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hR : 0 < R := inv_pos.mpr hscale
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hq : q ∈ Ioc r s := by
    obtain ⟨stop, hstop, hq, _⟩ := hfirst
    exact ⟨hq.1, hq.2.le.trans hstop.2⟩
  have hMle : M ≤ scale := hMscale.trans
    ((Real.rpow_le_rpow_of_exponent_le e.scale_ge_one (by norm_num : (5 / 9 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _))
  have hMR : M * R ≤ 1 := (mul_le_mul_of_nonneg_right hMle hR.le).trans_eq (mul_inv_cancel₀ hscale.ne')
  have hTaylorPower : M ^ 7 * R ^ 5 ≤ M ^ 6 * R ^ 4 := calc
    _ = (M ^ 6 * R ^ 4) * (M * R) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) hMR
  have hpow : M ^ (6 : ℕ) ≤ scale ^ (10 / 3 : ℝ) := by
    refine (pow_le_pow_left₀ hM₀ hMscale 6).trans_eq ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul hscale.le]
    norm_num
  have hpoly : M ^ 6 * R ^ 4 * V ≤ cost := calc
    _ ≤ scale ^ (10 / 3 : ℝ) * R ^ 4 * V :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow (pow_nonneg hR.le _)) hV
    _ = cost := by
      have hpowR : R ^ (4 : ℕ) = scale ^ (-(4 : ℝ)) := by
        dsimp only [R]
        rw [← Real.rpow_natCast, Real.inv_rpow hscale.le]
        exact (Real.rpow_neg hscale.le _).symm
      have hinvSqrt : (Real.sqrt scale)⁻¹ = scale ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_neg hscale.le]
      dsimp only [V, cost]
      rw [Real.sqrt_div hterminal.le, div_eq_mul_inv (Real.sqrt terminal) (Real.sqrt scale), hpowR, hinvSqrt]
      calc
        _ = Real.sqrt terminal * ((scale ^ (10 / 3 : ℝ) * scale ^ (-(4 : ℝ))) * scale ^ (-(1 / 2 : ℝ))) := by ring
        _ = _ := by rw [← Real.rpow_add hscale, ← Real.rpow_add hscale]; norm_num
  have hχ (t : ℝ) (ht : t ∈ Icc r s) : Continuous (fun x => chart.cutoff (t, x)) :=
    continuousOn_univ.mp (chart.cutoffContinuous.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩))
  have hv (t : ℝ) (ht : t ∈ Icc r q) := hfirst.taylorReceiver_le hreceiver hr hs t ht
  let μ := (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hₐ : ν * |test.floorChartWork .affine M u chart.center chart.cutoff r q| ≤ Cₐ * cost * μ := by
    refine test.mul_abs_floorChartWork_le_dissipation hu .affine chart hν hr le_rfl hq.1.le hq.2 hs ?_
    intro t ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    calc
      _ ≤ Cₐ * M ^ 6 * R ^ 4 * V :=
        hAffine M hM test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound
          test.selector test.selectorMeasurable test.selectorBound _ V hV (hv t ht) R hR.le
          (chart.center t) (fun x => chart.cutoff (t, x)) (hχ t ht') (chart.cutoffBound t ht') (chart.cutoffRadius t ht')
      _ = Cₐ * (M ^ 6 * R ^ 4 * V) := by ring
      _ ≤ Cₐ * cost := mul_le_mul_of_nonneg_left hpoly hCₐ.le
  have hₜ : ν * |test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marked r q| ≤
      (8 * Cₜ) * cost * μ := by
    refine test.mul_abs_floorTaylorMarkedWork_le_dissipation hu chart J marked
      hν hr le_rfl hq.1.le hq.2 hs (show 0 < (8 * Cₜ) * cost by dsimp only [cost]; positivity) ?_
    intro t ht
    have ht' : t ∈ Icc r s := ⟨ht.1, ht.2.trans hq.2⟩
    calc
      _ ≤ Cₜ * M ^ 7 * (R ^ 2 * min 1 ((2 * |R|) ^ 3)) * V :=
        hTaylor M hM test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask test.maskMeasurable test.maskBound
          test.selector test.selectorMeasurable test.selectorBound _ V hV (hv t ht) R
          (chart.center t) (fun x => chart.cutoff (t, x)) (hχ t ht') (chart.cutoffBound t ht') (chart.cutoffRadius t ht')
      _ ≤ Cₜ * M ^ 7 * (R ^ 2 * (2 * R) ^ 3) * V := by
        rw [abs_of_pos hR]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (min_le_right _ _) (sq_nonneg R)) (by positivity)) hV
      _ = (8 * Cₜ) * ((M ^ 7 * R ^ 5) * V) := by ring
      _ ≤ (8 * Cₜ) * cost := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right hTaylorPower hV).trans hpoly) (by positivity)
  rw [mul_add]
  exact (add_le_add hₐ hₜ).trans_eq (by dsimp only [cost, μ]; ring)

/-- Recombine the marked work on the chart register. The two Taylor marks
    account for the difference between the two packet lists. -/
theorem FloorWorkRegistries.abs_floorLowLowWork_sub_marked_le
    (queue : ret.FloorWorkRegistries M radius τ) (chart : FloorTaylorChart r s radius)
    (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width)
    (marked : Register) (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) (hM : 1 ≤ M)
    {q : ℝ} (hq : q ∈ Icc r s) (hwork : ∀ part, |queue.work chart test marked part q| ≤ τ) :
    let marks := floorTaylorQueueMarks marked
    let spent (J : Finset OwnershipSpatialSourceIndex) := test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marks r q
    |test.floorLowLowWork hu M r q - test.floorLowLowMarkedWork hu M queue.chart.packets marks r q| ≤
      (3 * τ + |spent queue.taylor.packets|) + |spent queue.chart.packets| := by
  intro marks spent
  obtain ⟨_, hsplit⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν hr
    (hq.1.trans hq.2) hs M hM test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem test.mask
    test.maskMeasurable test.maskBound test.selector test.selectorMeasurable test.selectorBound
    chart.center chart.centerContinuous chart.cutoff chart.cutoffContinuous
  rw [test.floorLowLowMarkedWork_eq_chartSum hu chart queue.chart.packets marks hr le_rfl hq.1 hq.2 hs]
  let remainder := queue.work chart test marked none q + queue.work chart test marked (some .affine) q +
    queue.work chart test marked (some .exterior) q
  have heq : test.floorLowLowWork hu M r q -
        (test.floorChartMarkedWork hu .affine M chart.center chart.cutoff queue.chart.packets marks r q +
          spent queue.chart.packets +
          test.floorChartMarkedWork hu .exterior M chart.center chart.cutoff queue.chart.packets marks r q) =
      (remainder + spent queue.taylor.packets) - spent queue.chart.packets := by
    have hworkSplit : test.floorLowLowWork hu M r q =
        test.floorChartWork .affine M u chart.center chart.cutoff r q +
          periodicFloorTaylorRunningWork M test.shells ret.taylorCutoff ret.sectionModes test.zeroNotMem
            test.mask test.maskMeasurable test.maskBound test.selector u chart.center chart.cutoff r q +
          test.floorChartWork .exterior M u chart.center chart.cutoff r q := hsplit q hq
    rw [hworkSplit]
    dsimp only [remainder, work, spent, marks, PeriodicRetainedTransitionTest.floorChartUnmarkedWork,
      PeriodicRetainedTransitionTest.floorTaylorUnmarkedWork, PeriodicRetainedTransitionTest.floorTaylorUnmarkedIntervalWork]
    ring
  rw [heq]
  have hrem : |remainder| ≤ 3 * τ :=
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (hwork none) (hwork (some .affine))))
      (hwork (some .exterior)))).trans_eq (by ring)
  rw [sub_eq_add_neg]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  exact add_le_add ((abs_add_le _ _).trans (add_le_add hrem le_rfl)) le_rfl

set_option maxHeartbeats 1900000 in
/-- At the exact signed crossing, the two-low work differs from its marked
    part by three queue tolerances and a decaying Taylor contribution. -/
theorem exists_cell_floorLowLow_debit_bound :
    ∃ C > (0 : ℝ), ∀ {T ν r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ} {hS : ∀ a, S a ⊆ Finset.range ret.cutoff}
      {terminal M τ : ℝ}, 0 < ν → 0 ≤ r → s < T → 0 < terminal → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) →
      0 < τ → ret.PrefixReceiverBound S hS terminal →
      ∀ {active : Register} {i : CellLabel} {q : ℝ}, i ∈ ret.cells → ret.FirstCrossing S hS active i q →
        ∀ (chart : FloorTaylorChart r s scale⁻¹) (queue : ret.FloorWorkRegistries M scale⁻¹ τ),
        ∃ history : List Register,
          let final := (active :: history).getLast (by simp)
          let test := ret.cellTest active (S active) (hS active) i
          (active :: history).IsChain (queue.Inserts chart S hS active q) ∧
          (∀ marked ∈ active :: history, marked ⊆ active ∪ queue.events) ∧
          history.length ≤ (active ∪ queue.events).card - active.card ∧
          (∀ j ∈ ret.cells, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (ret.cellTest active (S active) (hS active) j) final part t| ≤ τ) ∧
          ν * |test.floorLowLowWork hu M r q - test.floorLowLowMarkedWork hu M queue.chart.packets
            (floorTaylorQueueMarks final) r q| ≤ 3 * ν * τ +
              C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨C, hC, hdecay⟩ := exists_cell_affine_markedTaylor_decay_bound
  refine ⟨2 * C, by positivity, ?_⟩
  intro T ν r s scale B floor charge detector testConstant aboveTestConstant b payment u₀ u p hu seeds e regs basePoint
    ret S hS terminal M τ hν hr hs hterminal hM hscale hτ hcap active i q hi hfirst chart queue
  obtain ⟨history, hchain, hvalid, hlength, hwork⟩ := hfirst.exists_floorWork_saturation queue chart hτ
  refine ⟨history, hchain, hvalid, hlength, hwork, ?_⟩
  let final := (active :: history).getLast (by simp)
  let marks := floorTaylorQueueMarks final
  let test := ret.cellTest active (S active) (hS active) i
  let spent (J : Finset OwnershipSpatialSourceIndex) := test.floorTaylorMarkedWork hu M chart.center chart.cutoff J marks r q
  let cost := C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal
  have hq : q ∈ Icc r s := by
    obtain ⟨stop, hstop, hq, _⟩ := hfirst
    exact ⟨hq.1.le, hq.2.le.trans hstop.2⟩
  have hspent (J : Finset OwnershipSpatialSourceIndex) : ν * |spent J| ≤ cost :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (abs_nonneg (test.floorChartWork .affine M u
      chart.center chart.cutoff r q))) hν.le).trans
      (hdecay ret S hS hν hr hs hterminal hM hscale hcap hfirst chart J marks)
  have hdebit := queue.abs_floorLowLowWork_sub_marked_le chart test final hν.le hr hs hM hq
    (fun part => hwork i hi part q ⟨hq.1, le_rfl⟩)
  calc
    _ ≤ ν * ((3 * τ + |spent queue.taylor.packets|) + |spent queue.chart.packets|) :=
      mul_le_mul_of_nonneg_left hdebit hν.le
    _ = 3 * ν * τ + ν * |spent queue.taylor.packets| + ν * |spent queue.chart.packets| := by ring
    _ ≤ 3 * ν * τ + cost + cost := add_le_add (add_le_add le_rfl (hspent _)) (hspent _)
    _ = _ := by dsimp only [cost]; ring

/-- A retest crossing with a strict budget for the unmarked error and other
    sources forces a crossing in the marked two-low work. -/
theorem FirstCrossing.floorLowLow_marked_work_exceeds_debits
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q debit error : ℝ} (h : ret.FirstCrossing S hS active i q)
    (J : Finset OwnershipSpatialSourceIndex) (marks : Finset OwnershipInputPacketIndex)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hM : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k)
    (hdebit : 0 ≤ debit) :
    let test := ret.cellTest active (S active) (hS active) i
    let full := test.floorLowLowWork hu M r q
    let marked := test.floorLowLowMarkedWork hu M J marks r q
    ν * |full - marked| ≤ error →
    debit + error + ν * (|test.highInputWork hu M r q| + |test.floorTransportResidualWork M u r q|) < ν * ret.tolerance →
    test.second = false ∧ debit < ν * |marked| := by
  intro test full marked herror hbudget
  have herror₀ : 0 ≤ error := (mul_nonneg hν.le (abs_nonneg _)).trans herror
  have hbud : (debit + error) / ν + |test.highInputWork hu M r q| +
      |test.floorTransportResidualWork M u r q| < ret.tolerance := by
    refine lt_of_mul_lt_mul_left ?_ hν.le
    rw [mul_add, mul_add, mul_div_cancel₀ _ hν.ne']
    rw [mul_add] at hbudget
    linarith only [hbudget]
  obtain ⟨hfirst, hfull⟩ := h.floorLowLow_work_exceeds_debits hr hs hM (div_nonneg (add_nonneg hdebit herror₀) hν.le) hbud
  have hfullUpper : ν * |full| ≤ error + ν * |marked| := calc
    _ = ν * |(full - marked) + marked| := by rw [sub_add_cancel]
    _ ≤ ν * (|full - marked| + |marked|) := mul_le_mul_of_nonneg_left (abs_add_le _ _) hν.le
    _ ≤ _ := by rw [mul_add]; exact add_le_add herror le_rfl
  have hfullLower : debit + error < ν * |full| := by
    exact (div_lt_iff₀ hν).mp hfull |>.trans_eq (mul_comm _ _)
  exact ⟨hfirst, by linarith only [hfullLower, hfullUpper]⟩

/-- Both the above-floor and transport tests have a finite register of
    earlier high inputs. The transport test uses its full signed residual. -/
noncomputable def highWork (ret : RegeneratedRetest regs basePoint) (M : ℝ) (transport : Bool)
    (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width) (q : ℝ) : ℝ :=
  if transport then test.floorTransportResidualWork M u r q else test.highInputWork hu M r q

structure HighWorkRegistry (ret : RegeneratedRetest regs basePoint) (M τ : ℝ) (transport : Bool) where
  gap : ℝ
  gap_pos : 0 < gap
  frontier : ℝ
  frontier_pos : 0 < frontier
  packets : Finset OwnershipSpatialSourceIndex
  records : Register
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ x ∈ records, x.1 ⊆ ownershipRegistryInputLabels packets ∧ x.2 ∈ Ioc r s ∧
    hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
    ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier
  record_of : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ a ∈ Ioc r s,
    hu.ownershipInputClusterPower P r < frontier → frontier ≤ hu.ownershipInputClusterPower P a →
    ∃ v ∈ Ioc r a, (P, v) ∈ records
  heatInputs : TransportHeatInputRegistry hu r s (16 * periodicDyadicScale (ret.taylorCutoff : ℤ))
    (Real.sqrt frontier / (16 * periodicDyadicScale (ret.taylorCutoff : ℤ))) payment
  first_crossing : ∀ (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width),
    (∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) →
    ∀ {q}, q ∈ Ioc r s → τ < |ret.highWork M transport test q| →
      ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
        (∀ v ∈ Ico r t, |ret.highWork M transport test v| < τ) ∧
        ∃ P ⊆ ownershipRegistryInputLabels packets, P.Nonempty ∧
          (∀ j ∈ P, (ownershipInputPacketModes j ∩
            ((retainedRegistryInputModes ret.taylorCutoff ret.sectionModes).filter
              (fun n => M < frequencyMagnitude n))).Nonempty) ∧
          ∃ a ∈ Ioc r (t - gap), 2 * frontier ≤ hu.ownershipInputClusterPower P a

theorem exists_highWorkRegistry (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T) (hτ : 0 < τ) (hpayment : 0 < payment) (transport : Bool) :
    Nonempty (ret.HighWorkRegistry M τ transport) := by
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hheat (frontier : ℝ) (hf : 0 < frontier) := hu.exists_transportHeatInputRegistry
    (R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ))
    (A := Real.sqrt frontier / (16 * periodicDyadicScale (ret.taylorCutoff : ℤ))) hν hr hrs hs
    (div_pos (Real.sqrt_pos.mpr hf) (mul_pos (by norm_num : (0 : ℝ) < 16) (periodicDyadicScale_pos _))) hpayment
  cases transport with
  | false =>
    obtain ⟨_, _, hregistry⟩ := hu.exists_retainedTransition_aboveFloor_registry hν.le
    obtain ⟨registry, _⟩ := hregistry (M := M) hr hrs hs hτ ret.taylorCutoff
    obtain ⟨heat⟩ := hheat registry.frontier registry.frontier_pos
    refine ⟨⟨registry.input_gap, registry.input_gap_pos, registry.frontier, registry.frontier_pos,
      registry.packets, registry.records, registry.records_card, registry.records_first, registry.record_of, heat, ?_⟩⟩
    intro test _ q hq hbad
    obtain ⟨t, ht, hhit, hfirst, _, _, _, P, hP, hne, hcontact, hpower, _⟩ := registry.first_crossing test hq hbad
    exact ⟨t, ht, hhit, hfirst, P, hP, hne, (fun j hj => (hcontact j hj).2), hpower⟩
  | true =>
    obtain ⟨registry⟩ := hu.exists_retainedFloorTransportRegistry hν.le hr hrs hs hτ ret.taylorCutoff
    obtain ⟨heat⟩ := hheat registry.frontier registry.frontier_pos
    refine ⟨⟨registry.gap, registry.gap_pos, registry.frontier, registry.frontier_pos,
      registry.packets, registry.records, registry.records_card, registry.records_first, registry.record_of, heat, ?_⟩⟩
    intro test hfloor q hq hbad
    obtain ⟨t, ht, hhit, hfirst, _, _, _, _, P, hP, hne, hcontact, ⟨a, ha, hpower⟩, _⟩ :=
      registry.first_crossing test hfloor hq hbad
    simp only [test.floorTransportUnmarkedWork_empty] at hhit hfirst
    exact ⟨t, ht, hhit, hfirst, P, hP, hne, (fun j hj => (hcontact j hj).1), a, ha,
      (by linarith only [registry.frontier_pos, hpower])⟩

private theorem HighWorkRegistry.input_record_at_or_before {transport : Bool}
    (queue : ret.HighWorkRegistry M τ transport) {P : Finset OwnershipInputPacketIndex}
    {a b : ℝ} (hP : P ⊆ ownershipRegistryInputLabels queue.packets) (ha : a ∈ Ioc r s)
    (hab : a ≤ b) (hpower : queue.frontier ≤ hu.ownershipInputClusterPower P a) :
    ∃ v ∈ Icc r b, (v = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, v) ∈ queue.records := by
  by_cases hreset : queue.frontier ≤ hu.ownershipInputClusterPower P r
  · exact ⟨r, ⟨le_rfl, ha.1.le.trans hab⟩, Or.inl ⟨rfl, hreset⟩⟩
  · obtain ⟨v, hv, hrecord⟩ := queue.record_of P hP a ha (lt_of_not_ge hreset) hpower
    exact ⟨v, ⟨hv.1.le, hv.2.trans hab⟩, Or.inr hrecord⟩

private theorem highWork_packetBand {P : Finset OwnershipInputPacketIndex}
    (hM : 0 ≤ M) (hcontact : ∀ j ∈ P, (ownershipInputPacketModes j ∩
      ((retainedRegistryInputModes ret.taylorCutoff ret.sectionModes).filter (fun n => M < frequencyMagnitude n))).Nonempty)
    (k : WaveVector) (hk : k ∈ ownershipInputClusterModes P) :
    M / 4 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 16 * periodicDyadicScale (ret.taylorCutoff : ℤ) := by
  obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
  obtain ⟨n, hn⟩ := hcontact j hj
  obtain ⟨hnj, hnD⟩ := Finset.mem_inter.mp hn
  obtain ⟨hnret, hnM⟩ := Finset.mem_filter.mp hnD
  refine ⟨quarter_floor_le_frequencyMagnitude_of_high_packet hM ⟨n, hnj, hnM⟩ hkj, ?_⟩
  have hnR := retainedRegistryInputModes_subset_cutoff ret.taylorCutoff ret.sectionModes ret.zero_notMem_sectionModes hnret
  exact (ownershipInputPacket_frequency_le_of_cutoff_overlap ⟨n, Finset.mem_inter.mpr ⟨hnj, hnR⟩⟩ hkj).trans_eq (by ring)

private theorem HighWorkRegistry.velocityParent_of_input_record {transport : Bool}
    (queue : ret.HighWorkRegistry M τ transport) {P : Finset OwnershipInputPacketIndex} {a cutoff : ℝ}
    (hr : 0 ≤ r) (hra : r ≤ a) (haT : a < T) (hcutoff : 0 < cutoff)
    (hband : ∀ k ∈ ownershipInputClusterModes P, frequencyMagnitude k ≤ 4 * cutoff)
    (hwhen : (a = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ queue.records) :
    HeatInputVelocityParent u r a cutoff queue.frontier P := by
  have hpower : queue.frontier ≤ hu.ownershipInputClusterPower P a := by
    rcases hwhen with ⟨rfl, hp⟩ | hrecord
    · exact hp
    · exact (queue.records_first _ hrecord).2.2.1.ge
  have hprior (v : ℝ) (hv : v ∈ Ico r a) : hu.ownershipInputClusterPower P v < hu.ownershipInputClusterPower P a := by
    rcases hwhen with ⟨heq, _⟩ | hrecord
    · exact ((heq ▸ hv.2).not_ge hv.1).elim
    · obtain ⟨_, _, hp, hf⟩ := queue.records_first _ hrecord
      exact (hf v hv).trans_eq hp.symm
  have hR : 0 < 4 * cutoff := mul_pos (by norm_num) hcutoff
  obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing hr hra haT
    (queue.frontier_pos.trans_le hpower) hR P hband rfl hprior
  exact ⟨hband, hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans hra, haT⟩ P),
    v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) hR.le).trans hhit, hfirst⟩

/-- The earlier input is tested on its complete band. A positive-time
    record either inherits a reset coefficient or supplies a heat-window input. -/
def HighWorkRegistry.HasEarlierParent {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (t : ℝ) (lower : ℝ := M / 4) : Prop :=
  ∃ P ⊆ ownershipRegistryInputLabels queue.packets, P.Nonempty ∧ ∃ a ∈ Icc r (t - queue.gap),
    let cutoff := 4 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let A := Real.sqrt queue.frontier / R
    let D := ownershipInputClusterModes P
    (∀ k ∈ D, lower ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R) ∧
    HeatInputVelocityParent u r a cutoff queue.frontier P ∧
    ((a = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ queue.records ∧
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))).re ∧
        ((A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (a - r) k • v k)
          (velocityFourierCoeff (fun x => u (x, r)))‖) ∨
          hu.HasTransportHeatPackets D v lower R A r a ∧
            hu.HasTransportHighInputRecord D lower R A r a payment (queue.heatInputs.packets : Set OwnershipSpatialSourceIndex) ∧
            ∃ x ∈ queue.heatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r a ∧
              (∀ k ∈ ownershipInputClusterModes x.1, lower / 16 ≤ frequencyMagnitude k) ∧
              HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
                (transportHeatInputLevel ν (T - r) R A payment) x.1))

set_option maxHeartbeats 1800000 in
private theorem HighWorkRegistry.hasEarlierParent_of_input_record {transport : Bool}
    (queue : ret.HighWorkRegistry M τ transport) {P : Finset OwnershipInputPacketIndex} {a t lower : ℝ}
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hα : 0 < lower)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hts : t ≤ s) (hP : P ⊆ ownershipRegistryInputLabels queue.packets) (hne : P.Nonempty)
    (ha : a ∈ Icc r (t - queue.gap))
    (hwhen : (a = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ queue.records)
    (hband : ∀ k ∈ ownershipInputClusterModes P,
      lower ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)) :
    queue.HasEarlierParent t lower := by
  let cutoff := 4 * periodicDyadicScale (ret.taylorCutoff : ℤ)
  let R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)
  let A := Real.sqrt queue.frontier / R
  let D := ownershipInputClusterModes P
  have hR : 0 < R := mul_pos (by norm_num) (periodicDyadicScale_pos _)
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr queue.frontier_pos) hR
  have hRcut : R = 4 * cutoff := by dsimp only [R, cutoff]; ring
  have has : a ≤ s := (ha.2.trans (sub_le_self _ queue.gap_pos.le)).trans hts
  have haT := has.trans_lt hs
  have hvelocity := queue.velocityParent_of_input_record hr ha.1 haT
    (show 0 < cutoff from mul_pos (by norm_num) (periodicDyadicScale_pos _))
    (fun k hk => (hband k hk).2.trans_eq hRcut) hwhen
  refine ⟨P, hP, hne, a, ha, hband, hvelocity, ?_⟩
  rcases hwhen with hreset | hrecord
  · exact Or.inl hreset
  obtain ⟨_, _, v, hv, hsol, hunit, hvhit, _⟩ := hvelocity
  have hvhit' : A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, a)))).re := by
    simpa only [A, hRcut] using hvhit
  refine Or.inr ⟨hrecord, v, hv, hsol, hunit, hvhit', ?_⟩
  by_cases hreset : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (a - r) k • v k)
      (velocityFourierCoeff (fun x => u (x, r)))‖
  · exact Or.inl hreset
  have hra := (queue.records_first _ hrecord).2.1.1
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hr hra haT hA hα hR D
    (fun k hk => (hband k hk).1) (fun k hk => (hband k hk).2) v (fun k _ => hsol k) hunit (le_of_not_gt hreset) hvhit'
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  rcases hpackets.payment_or_highInputRecord_in_registry hν hmean hα hA hr haT hpayment hband
    (fun k _ => hsol k) hunit (fun hlo hhi => queue.heatInputs.extracts hlo hhi has) with hpay | hinput
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have hsub : Ioc (ownershipHeatWindowStart ν lower A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r a) a ⊆ Ioo r T :=
      fun _ hz => ⟨hpackets.1.trans_lt hz.1, hz.2.trans_lt haT⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · obtain ⟨x, hx, hxne, htime, hlow, hparent⟩ := SolvesOn.HasTransportHighInputRecord.exists_queueParentBefore
      queue.heatInputs hinput hν hA hpayment hr has hs
    exact Or.inr ⟨hpackets, hinput, x, hx, hxne, htime, hlow, hparent⟩

theorem HighWorkRegistry.crossing_hasEarlierParent {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    {q : ℝ} (hq : q ∈ Ioc r s) (hbad : τ < |ret.highWork M transport test q|) :
    ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
      (∀ v ∈ Ico r t, |ret.highWork M transport test v| < τ) ∧ queue.HasEarlierParent t := by
  obtain ⟨t, ht, hhit, hfirst, P, hP, hne, hcontact, a, ha, hpower⟩ := queue.first_crossing test hfloor hq hbad
  have hts := ht.2.le.trans hq.2
  obtain ⟨v, hv, hrecord⟩ := queue.input_record_at_or_before hP
    ⟨ha.1, ha.2.trans ((sub_le_self _ queue.gap_pos.le).trans hts)⟩ ha.2 (by linarith only [queue.frontier_pos, hpower])
  exact ⟨t, ht, hhit, hfirst, queue.hasEarlierParent_of_input_record hν hmean hr hs (by positivity : 0 < M / 4)
    htail hts hP hne hv hrecord (highWork_packetBand hM.le hcontact)⟩

/-- The low side uses the same detector after projecting the velocity to
    the cutoff of the recurrent low-frequency chart. -/
def HighWorkRegistry.HasLowFrequencyParent {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (t : ℝ) : Prop :=
  ∃ P ⊆ ownershipRegistryInputLabels queue.packets, P.Nonempty ∧ ∃ a ∈ Icc r (t - queue.gap),
    ((a = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower P r) ∨ (P, a) ∈ queue.records) ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor) (fun x => u (x, z.2)) z.1)
        r a (2 * floor) queue.frontier P

def HighWorkRegistry.HasOneSidedParent {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (t : ℝ) : Prop :=
  queue.HasLowFrequencyParent t ∨ queue.HasEarlierParent t (16 * heatInputFloor scale)

/-- At the manuscript's recurrent floor the entire lower input band lies
    within the low-frequency chart cutoff. -/
theorem eight_mul_heatInputFloor_le_recurrent_floor (hscale : 1 ≤ scale) :
    8 * heatInputFloor scale ≤ scale ^ (5 / 9 : ℝ) / 4 := by
  have hroot : Real.sqrt scale ≤ scale ^ (5 / 9 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hscale (by norm_num)
  dsimp only [heatInputFloor]
  linarith only [Real.sqrt_nonneg scale, hroot]

set_option maxHeartbeats 1800000 in
/-- Split the cluster at the witnessed double frontier. One side retains
    the frontier before the original time gap, with an unchanged first hit
    in the assigned register for that side. -/
theorem HighWorkRegistry.crossing_hasOneSidedParent {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) (hchart : 8 * heatInputFloor scale ≤ floor)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    {q : ℝ} (hq : q ∈ Ioc r s) (hbad : τ < |ret.highWork M transport test q|) :
    ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
      (∀ v ∈ Ico r t, |ret.highWork M transport test v| < τ) ∧ queue.HasOneSidedParent t := by
  classical
  obtain ⟨t, ht, hhit, hfirst, P, hP, _, hcontact, a, ha, hpower⟩ := queue.first_crossing test hfloor hq hbad
  refine ⟨t, ht, hhit, hfirst, ?_⟩
  let α := 16 * heatInputFloor scale
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hα : 0 < α := by dsimp only [α, heatInputFloor]; positivity
  have hfloor₀ : 0 < floor := (show 0 < 8 * heatInputFloor scale by dsimp only [heatInputFloor]; positivity).trans_le hchart
  let high := P.filter fun j => ∀ k ∈ ownershipInputPacketModes j, α ≤ frequencyMagnitude k
  let low := P \ high
  have hhighP : high ⊆ P := Finset.filter_subset _ _
  have hlowP : low ⊆ P := Finset.sdiff_subset
  have hsplit : hu.ownershipInputClusterPower low a + hu.ownershipInputClusterPower high a =
      hu.ownershipInputClusterPower P a := Finset.sum_sdiff hhighP
  have hts := ht.2.le.trans hq.2
  have haBlock : a ∈ Ioc r s := ⟨ha.1, ha.2.trans ((sub_le_self _ queue.gap_pos.le).trans hts)⟩
  have hrecord (U : Finset OwnershipInputPacketIndex) (hU : U ⊆ P)
      (hcharge : queue.frontier ≤ hu.ownershipInputClusterPower U a) :
      U.Nonempty ∧ ∃ b ∈ Icc r (t - queue.gap),
        (b = r ∧ queue.frontier ≤ hu.ownershipInputClusterPower U r) ∨ (U, b) ∈ queue.records := by
    refine ⟨?_, queue.input_record_at_or_before (hU.trans hP) haBlock ha.2 hcharge⟩
    by_contra! he
    rw [he, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hcharge
    exact queue.frontier_pos.not_ge hcharge
  by_cases hhigh : queue.frontier ≤ hu.ownershipInputClusterPower high a
  · obtain ⟨hne, b, hb, hwhen⟩ := hrecord high hhighP hhigh
    refine Or.inr (queue.hasEarlierParent_of_input_record hν hmean hr hs hα htail hts (hhighP.trans hP) hne hb hwhen ?_)
    intro k hk
    obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
    exact ⟨(Finset.mem_filter.mp hj).2 k hkj,
      (highWork_packetBand hM.le hcontact k (Finset.mem_biUnion.mpr ⟨j, hhighP hj, hkj⟩)).2⟩
  · have hlow : queue.frontier ≤ hu.ownershipInputClusterPower low a := by
      linarith only [hpower, hsplit, lt_of_not_ge hhigh]
    obtain ⟨hne, b, hb, hwhen⟩ := hrecord low hlowP hlow
    have hband (k : WaveVector) (hk : k ∈ ownershipInputClusterModes low) : frequencyMagnitude k ≤ 4 * (2 * floor) := by
      obtain ⟨j, hj, hkj⟩ := Finset.mem_biUnion.mp hk
      have hbad : ¬ ∀ n ∈ ownershipInputPacketModes j, α ≤ frequencyMagnitude n := fun hn =>
        (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hlowP hj, hn⟩)
      push Not at hbad
      obtain ⟨n, hn, hnα⟩ := hbad
      have hbelow := (highWork_packetBand hM.le hcontact n (Finset.mem_biUnion.mpr ⟨j, hlowP hj, hn⟩)).1
      have hn₀ : n ≠ 0 := fun he => (show 0 < M / 4 by positivity).not_ge (by simpa [he, frequencyMagnitude] using hbelow)
      have hcut : (ownershipInputPacketModes j ∩ annularCutoffModes α).Nonempty :=
        ⟨n, Finset.mem_inter.mpr ⟨hn, mem_annularCutoffModes.mpr ⟨hn₀, hnα.le⟩⟩⟩
      exact (ownershipInputPacket_frequency_le_of_cutoff_overlap hcut hkj).trans (by dsimp only [α]; linarith only [hchart])
    have hbT : b < T := ((hb.2.trans_lt (sub_lt_self _ queue.gap_pos)).trans_le hts).trans hs
    have hvelocity := queue.velocityParent_of_input_record hr hb.1 hbT (show 0 < 2 * floor by positivity) hband hwhen
    have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes low := by
      intro hz
      obtain ⟨j, hj, hj₀⟩ := Finset.mem_biUnion.mp hz
      have hbelow := (highWork_packetBand hM.le hcontact 0 (Finset.mem_biUnion.mpr ⟨j, hlowP hj, hj₀⟩)).1
      exact (show 0 < M / 4 by positivity).not_ge (by simpa [frequencyMagnitude] using hbelow)
    exact Or.inl ⟨low, hlowP.trans hP, hne, b, hb, hwhen,
      hvelocity.lowFrequencyVelocity (hu := hu) hr hb.1 hbT (by linarith only [] : 4 * (2 * floor) ≤ 8 * floor) hzero⟩

private theorem FirstCrossing.highWork_within_tolerance_or_parent
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    {transport : Bool} {parent : ℝ → Prop} (hτ : 0 < τ) :
    let test := ret.cellTest active (S active) (hS active) i
    let work := ret.highWork M transport test
    (∀ {stop : ℝ}, stop ∈ Ioc r s → τ < |work stop| →
      ∃ t ∈ Ioo r stop, |work t| = τ ∧ (∀ v ∈ Ico r t, |work v| < τ) ∧ parent t) →
    (∀ t ∈ Icc r q, |work t| ≤ τ) ∨
      ∃ t ∈ Ioo r q, |work t| = τ ∧ (∀ v ∈ Ico r t, |work v| < τ) ∧ parent t := by
  intro test work hcross
  by_cases hbad : ∃ stop ∈ Icc r q, τ < |work stop|
  · obtain ⟨stop, hstop, hbad⟩ := hbad
    have hreset : work r = 0 := by
      cases transport <;> simp [work, highWork, PeriodicRetainedTransitionTest.highInputWork,
        PeriodicRetainedTransitionTest.floorTransportResidualWork]
    have hstop₀ : r < stop := hstop.1.lt_of_ne fun heq => by
      rw [← heq, hreset, abs_zero] at hbad
      exact hτ.not_gt hbad
    have hqs : q ≤ s := by
      obtain ⟨v, hv, hq, _⟩ := h
      exact hq.2.le.trans hv.2
    obtain ⟨t, ht, hhit, hfirst, hparent⟩ := hcross ⟨hstop₀, hstop.2.trans hqs⟩ hbad
    exact Or.inr ⟨t, ⟨ht.1, ht.2.trans_le hstop.2⟩, hhit, hfirst, hparent⟩
  · exact Or.inl (fun t ht => le_of_not_gt fun he => hbad ⟨t, ht, he⟩)

/-- On the actual signed retest prefix, each high-work test either fits
    its tolerance throughout the prefix or gives an earlier heat parent. -/
theorem FirstCrossing.highWork_within_tolerance_or_earlierParent
    {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    {transport : Bool} (queue : ret.HighWorkRegistry M τ transport)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M) (hτ : 0 < τ)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    let test := ret.cellTest active (S active) (hS active) i
    let work := ret.highWork M transport test
    (∀ t ∈ Icc r q, |work t| ≤ τ) ∨
      ∃ t ∈ Ioo r q, |work t| = τ ∧ (∀ v ∈ Ico r t, |work v| < τ) ∧ queue.HasEarlierParent t :=
  h.highWork_within_tolerance_or_parent hτ
    (queue.crossing_hasEarlierParent (ret.cellTest active (S active) (hS active) i) hν hmean hr hs hM hfloor htail)

/-- A sufficiently small reset tail rules out both inherited alternatives.
    The surviving heat record lies strictly before the input crossing. -/
theorem HighWorkRegistry.HasEarlierParent.exists_heat_record_of_small_tail {transport : Bool}
    {queue : ret.HighWorkRegistry M τ transport} {t lower : ℝ} (h : queue.HasEarlierParent t lower)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (ht : t < T) (hα : 0 ≤ lower) :
    let R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let A := Real.sqrt queue.frontier / R
    highVelocityEnergy (fun x => u (x, r)) lower ≤ (A / 2) ^ 2 →
    ∃ x ∈ queue.heatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r (t - queue.gap) ∧
      (∀ k ∈ ownershipInputClusterModes x.1, lower / 16 ≤ frequencyMagnitude k) ∧
      HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
        (transportHeatInputLevel ν (T - r) R A payment) x.1 := by
  intro R A hreset
  obtain ⟨P, _, _, a, ha, hband, hparent, hroute⟩ := h
  let D := ownershipInputClusterModes P
  let c := velocityFourierCoeff (fun x => u (x, r))
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr queue.frontier_pos) (mul_pos (by norm_num) (periodicDyadicScale_pos _))
  have har : a < t := ha.2.trans_lt (sub_lt_self _ queue.gap_pos)
  have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, ha.1.trans_lt (har.trans ht)⟩)
  have henergy : Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c k i‖ ^ 2) ≤ A / 2 := by
    rw [← Real.sqrt_sq (half_pos hA).le]
    exact Real.sqrt_le_sqrt ((velocityModeEnergy_sum_le_highVelocityEnergy hreg.1.continuous hreg.2.1 D
      (fun k hk => (hband k hk).1)).trans hreset)
  have hsmall (v : WaveVector → ComplexVelocity) (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1) :
      ‖periodicBandPairing D (fun k => heatFactor ν (a - r) k • v k) c‖ ≤ A / 2 := by
    have hbound := norm_periodicBandPairing_heat_le hν (sub_nonneg.mpr ha.1) hα
      D (fun k hk => (hband k hk).1) v c
    have hexp : Real.exp (-(ν * lower ^ 2) * (a - r)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_nonneg hν (sq_nonneg _))) (sub_nonneg.mpr ha.1)
    rw [hunit, Real.sqrt_one, mul_one] at hbound
    exact hbound.trans ((mul_le_of_le_one_left (Real.sqrt_nonneg _) hexp).trans henergy)
  rcases hroute with ⟨har₀, _⟩ | ⟨_, v, _, _, hunit, _, hinherited | hheat⟩
  · obtain ⟨_, _, v, _, _, hunit, hhit, _⟩ := hparent
    have hRcut : 4 * (4 * periodicDyadicScale (ret.taylorCutoff : ℤ)) = R := by dsimp only [R]; ring
    rw [hRcut, har₀] at hhit
    have hv := hsmall v hunit
    rw [har₀, sub_self] at hv
    simp only [heatFactor, mul_zero, Real.exp_zero] at hv
    rw [show (fun k => (1 : ℝ) • v k) = v from funext fun k => one_smul ℝ (v k)] at hv
    have hle : A ≤ A / 2 := hhit.trans ((Complex.re_le_norm _).trans hv)
    exact (not_le_of_gt (by linarith only [hA] : A / 2 < A) hle).elim
  · exact ((hsmall v hunit).not_gt hinherited).elim
  · obtain ⟨_, _, x, hx, hne, htime, hlow, hvelocity⟩ := hheat
    exact ⟨x, hx, hne, ⟨htime.1, htime.2.trans_le ha.2⟩, hlow, hvelocity⟩

theorem HighWorkRegistry.HasEarlierParent.exists_heat_record_of_small_reset {transport : Bool}
    {queue : ret.HighWorkRegistry M τ transport} {t : ℝ} (h : queue.HasEarlierParent t)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (ht : t < T) (hM : 0 < M) :
    let R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let A := Real.sqrt queue.frontier / R
    highVelocityEnergy (fun x => u (x, r)) (M / 4) ≤ (A / 2) ^ 2 →
    ∃ x ∈ queue.heatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r (t - queue.gap) ∧
      (∀ k ∈ ownershipInputClusterModes x.1, M / 64 ≤ frequencyMagnitude k) ∧
      HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
        (transportHeatInputLevel ν (T - r) R A payment) x.1 := by
  simpa only [div_div, show (4 : ℝ) * 16 = 64 by norm_num] using
    h.exists_heat_record_of_small_tail hν hr ht (div_nonneg hM.le (by norm_num))

noncomputable def HighWorkRegistry.admittedHeatEvents {transport : Bool}
    (queue : ret.HighWorkRegistry M τ transport) : Register := by
  classical
  exact queue.heatInputs.queueEvents.filter fun x =>
    ∀ k ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude k

/-- Every mode in the regenerated heat record clears the spectral reset floor. -/
theorem HighWorkRegistry.HasEarlierParent.exists_admitted_heat_record {transport : Bool}
    {queue : ret.HighWorkRegistry M τ transport} {t : ℝ} (h : queue.HasEarlierParent t (16 * heatInputFloor scale))
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (ht : t < T) :
    let R := 16 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let A := Real.sqrt queue.frontier / R
    highVelocityEnergy (fun x => u (x, r)) (16 * heatInputFloor scale) ≤ (A / 2) ^ 2 →
    ∃ x ∈ queue.admittedHeatEvents, x.1.Nonempty ∧ x.2 ∈ Ico r (t - queue.gap) ∧
      HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
        (transportHeatInputLevel ν (T - r) R A payment) x.1 := by
  classical
  intro R A hreset
  have hα : 0 ≤ 16 * heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  obtain ⟨x, hx, hne, htime, hband, hparent⟩ := h.exists_heat_record_of_small_tail hν hr ht hα hreset
  have hband' (k : WaveVector) (hk : k ∈ ownershipInputClusterModes x.1) :
      heatInputFloor scale ≤ frequencyMagnitude k := by
    simpa only [mul_div_cancel_left₀ _ (by norm_num : (16 : ℝ) ≠ 0)] using hband k hk
  exact ⟨x, Finset.mem_filter.mpr ⟨hx, hband'⟩, hne, htime, hparent⟩

private theorem exists_floorWork_routes_of_crossing (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hr : 0 ≤ r) (hs : s < T)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k)
    (hpayment : 0 < payment)
    (parent : ∀ {transport : Bool}, ret.HighWorkRegistry M (ret.tolerance / 4) transport → ℝ → Prop)
    (hcross : ∀ {transport : Bool} (queue : ret.HighWorkRegistry M (ret.tolerance / 4) transport)
      (test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width)
      {stop : ℝ}, stop ∈ Ioc r s → ret.tolerance / 4 < |ret.highWork M transport test stop| →
      ∃ t ∈ Ioo r stop, |ret.highWork M transport test t| = ret.tolerance / 4 ∧
        (∀ a ∈ Ico r t, |ret.highWork M transport test a| < ret.tolerance / 4) ∧ parent queue t) :
    let τ := ret.tolerance / 4
    ∃ registries : ∀ transport : Bool, ret.HighWorkRegistry M τ transport,
      ∀ {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
        {active : Register} {i : CellLabel} {q : ℝ}, ret.FirstCrossing S hS active i q →
        let test := ret.cellTest active (S active) (hS active) i
        (test.second = false ∧ τ < |test.floorLowLowWork hu M r q|) ∨
          ∃ transport : Bool, ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
            (∀ a ∈ Ico r t, |ret.highWork M transport test a| < τ) ∧ parent (registries transport) t := by
  classical
  intro τ
  have hτ : 0 < τ := div_pos ret.tolerance_pos (by norm_num)
  let registries (transport : Bool) := Classical.choice (ret.exists_highWorkRegistry (M := M) hν hr hs hτ hpayment transport)
  refine ⟨registries, ?_⟩
  intro S hS active i q hfirst test
  have hq : q ∈ Icc r q := by
    obtain ⟨_, _, hq, _⟩ := hfirst
    exact ⟨hq.1.le, le_rfl⟩
  rcases hfirst.highWork_within_tolerance_or_parent hτ (hcross (registries false) test) with
    hhigh | ⟨t, ht, hhit, hbefore, hparent⟩
  · rcases hfirst.highWork_within_tolerance_or_parent hτ (hcross (registries true) test) with
      htransport | ⟨t, ht, hhit, hbefore, hparent⟩
    · refine Or.inl (hfirst.floorLowLow_work_exceeds_debits hr hs hfloor hτ.le ?_)
      have ha : |test.highInputWork hu M r q| ≤ τ := hhigh q hq
      have hb : |test.floorTransportResidualWork M u r q| ≤ τ := htransport q hq
      dsimp only [τ] at ha hb ⊢
      linarith only [ha, hb, ret.tolerance_pos]
    · exact Or.inr ⟨true, t, ht, hhit, hbefore, hparent⟩
  · exact Or.inr ⟨false, t, ht, hhit, hbefore, hparent⟩

/-- Fix both high-input registries before testing the hull. At the signed
    first hit, either an earlier high-input parent accounts for a crossed
    allocation or the two-low work exceeds its allocation. -/
theorem exists_floorWork_routes (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    let τ := ret.tolerance / 4
    ∃ registries : ∀ transport : Bool, ret.HighWorkRegistry M τ transport,
      ∀ {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
        {active : Register} {i : CellLabel} {q : ℝ}, ret.FirstCrossing S hS active i q →
        let test := ret.cellTest active (S active) (hS active) i
        (test.second = false ∧ τ < |test.floorLowLowWork hu M r q|) ∨
          ∃ transport : Bool, ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
            (∀ a ∈ Ico r t, |ret.highWork M transport test a| < τ) ∧ (registries transport).HasEarlierParent t :=
  ret.exists_floorWork_routes_of_crossing hν hr hs hfloor (ENNReal.toReal_nonneg.trans_lt htail)
    (fun {_transport} queue t => queue.HasEarlierParent t)
    (fun queue test => queue.crossing_hasEarlierParent test hν hmean hr hs hM hfloor htail)

/-- The two high-work allocations now return the one-sided parents at the
    same signed first crossing, with the same spectral and chart cutoffs. -/
theorem exists_floorWork_oneSided_routes (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T) (hM : 0 < M)
    (hfloor : ∀ k ∈ ret.shells, M ≤ periodicDyadicScale k) (hchart : 8 * heatInputFloor scale ≤ floor)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    let τ := ret.tolerance / 4
    ∃ registries : ∀ transport : Bool, ret.HighWorkRegistry M τ transport,
      ∀ {S : Register → Finset ℕ} {hS : ∀ active, S active ⊆ Finset.range ret.cutoff}
        {active : Register} {i : CellLabel} {q : ℝ}, ret.FirstCrossing S hS active i q →
        let test := ret.cellTest active (S active) (hS active) i
        (test.second = false ∧ τ < |test.floorLowLowWork hu M r q|) ∨
          ∃ transport : Bool, ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
            (∀ a ∈ Ico r t, |ret.highWork M transport test a| < τ) ∧ (registries transport).HasOneSidedParent t :=
  ret.exists_floorWork_routes_of_crossing hν hr hs hfloor (ENNReal.toReal_nonneg.trans_lt htail)
    (fun {_transport} queue t => queue.HasOneSidedParent t)
    (fun queue test => queue.crossing_hasOneSidedParent test hν hmean hr hs hM hfloor hchart htail)

/-- The work cutoff lies below the enlarged hull's shells. The low-frequency
    parent in this alternative still uses the recurrent chart cutoff. -/
def HasOneSidedFloorWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (i : CellLabel) (q : ℝ) : Prop :=
  let M := min floor (heatInputFloor scale / 4) / 2
  let τ := ret.tolerance / 4
  let test := ret.cellTest active (S active) (hS active) i
  (test.second = false ∧ τ < |test.floorLowLowWork hu M r q|) ∨
    ∃ transport : Bool, ∃ queue : ret.HighWorkRegistry M τ transport,
      ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
        (∀ a ∈ Ico r t, |ret.highWork M transport test a| < τ) ∧ queue.HasOneSidedParent t

theorem FirstCrossing.hasOneSidedFloorWork
    {S : Register → Finset ℕ} {hS : ∀ a, S a ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (hchart : 8 * heatInputFloor scale ≤ floor)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) : ret.HasOneSidedFloorWork S hS active i q := by
  let M := min floor (heatInputFloor scale / 4) / 2
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hheat : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hfloor : 0 < floor := (mul_pos (by norm_num : (0 : ℝ) < 8) hheat).trans_le hchart
  have hM : 0 < M := div_pos (lt_min hfloor (div_pos hheat (by norm_num))) (by norm_num)
  obtain ⟨registries, hroute⟩ := ret.exists_floorWork_oneSided_routes hν hmean hr hs hM
    (fun _ hk => ret.shell_scale_ge hk) hchart htail
  rcases hroute h with hlow | ⟨transport, t, ht, hhit, hfirst, hparent⟩
  · exact Or.inl hlow
  · exact Or.inr ⟨transport, registries transport, t, ht, hhit, hfirst, hparent⟩

/-- The receiver threshold and its first heat window are fixed before the
    active hull and its signed cell are tested. -/
def HasFloorReceiverRoute (ret : RegeneratedRetest regs basePoint) : Prop :=
  let M := min floor (heatInputFloor scale / 4) / 2
  let τ := ret.tolerance / 4
  let bounded (stop : ℝ) := ∀ (active : Register) (S : Finset ℕ) (hS : S ⊆ Finset.range ret.cutoff) (i : CellLabel),
    ∀ q ∈ Icc r stop, |(ret.cellTest active S hS i).floorLowLowWork hu M r q| ≤ τ
  ∃ η > (0 : ℝ), (η / 2) ^ 2 < periodicFloorReceiverEnergy M u r ∨
    bounded s ∨ ∃ t ∈ Ioo r s, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
      (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧ bounded t ∧
      hu.HasFloorReceiverHeatPackets M η r t ∧ hu.HasFloorReceiverInputRecord M η r t payment

set_option maxHeartbeats 1800000 in
theorem exists_floorReceiver_route (ret : RegeneratedRetest regs basePoint)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (hM : 1 ≤ min floor (heatInputFloor scale / 4) / 2)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) : ret.HasFloorReceiverRoute := by
  obtain ⟨C, hC, hreceiver⟩ := hu.exists_floorReceiver_heat_before_excess_work hν hmean
  let M := min floor (heatInputFloor scale / 4) / 2
  let τ := ret.tolerance / 4
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioc r s)).toReal
  let coefficient := C * (M ^ 3 * Real.sqrt M)
  let η := ν * τ / (coefficient * (1 + budget))
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hτ : 0 < τ := div_pos ret.tolerance_pos (by norm_num)
  have hcoef : 0 < coefficient := by dsimp only [coefficient]; positivity
  have hbudget₀ : 0 ≤ budget := ENNReal.toReal_nonneg
  have hdenom : 0 < coefficient * (1 + budget) := by positivity
  have hη := div_pos (mul_pos hν hτ) hdenom
  refine ⟨η, hη, ?_⟩
  by_cases hreset : periodicFloorReceiverEnergy M u r ≤ (η / 2) ^ 2
  · have hbudget : coefficient * η * budget ≤ ν * τ := calc
      _ ≤ coefficient * η * (1 + budget) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
      _ = η * (coefficient * (1 + budget)) := by ring
      _ = _ := div_mul_cancel₀ _ hdenom.ne'
    have hrs := (e.time_mem.1.trans e.time_mem.2).le
    have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
    rcases hreceiver hr hrs hs hM hη hpayment hreset hbudget with
      hbounded | ⟨t, ht, hhit, hfirst, hbounded, hheat, hpay | hinput⟩
    · exact Or.inr (Or.inl fun active S hS i => hbounded (ret.cellTest active S hS i) (fun _ hk => ret.shell_scale_ge hk))
    · let δ := Real.sqrt M * η
      let a := ownershipHeatWindowStart ν 1 δ δ M r t
      have hsub : Ioc a t ⊆ Ioo r T := fun _ hv => ⟨hheat.1.trans_lt hv.1, hv.2.trans_lt (ht.2.trans hs)⟩
      exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
    · exact Or.inr (Or.inr ⟨t, ht, hhit, hfirst,
        fun active S hS i => hbounded (ret.cellTest active S hS i) (fun _ hk => ret.shell_scale_ge hk), hheat, hinput⟩)
  · exact Or.inl (lt_of_not_ge hreset)

/-- An excess two-low pairing has a physical receiver hit strictly before
    the signed crossing, provided the calibrated receiver cap holds at reset. -/
theorem FirstCrossing.receiver_before_twoLow_work
    {S : Register → Finset ℕ} {hS : ∀ a, S a ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hroute : ret.HasFloorReceiverRoute) :
    let M := min floor (heatInputFloor scale / 4) / 2
    let test := ret.cellTest active (S active) (hS active) i
    ret.tolerance / 4 < |test.floorLowLowWork hu M r q| →
    ∃ η > (0 : ℝ), (η / 2) ^ 2 < periodicFloorReceiverEnergy M u r ∨
      ∃ t ∈ Ioo r q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
        (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
        hu.HasFloorReceiverHeatPackets M η r t ∧ hu.HasFloorReceiverInputRecord M η r t payment := by
  intro M test hexcess
  obtain ⟨stop, hstop, hq, _⟩ := h
  obtain ⟨η, hη, hreset | hbounded | ⟨t, ht, hhit, hfirst, hbounded, hheat, hinput⟩⟩ := hroute
  · exact ⟨η, hη, Or.inl hreset⟩
  · exact ((hbounded active (S active) (hS active) i q ⟨hq.1.le, hq.2.le.trans hstop.2⟩).not_gt hexcess).elim
  · have htq : t < q := lt_of_not_ge fun hqt =>
      (hbounded active (S active) (hS active) i q ⟨hq.1.le, hqt⟩).not_gt hexcess
    exact ⟨η, hη, Or.inr ⟨t, ⟨ht.1, htq⟩, hhit, hfirst, hheat, hinput⟩⟩

/-- The signed retest now routes the two-low outcome through the same
    physical receiver first hit for every active hull. -/
theorem FirstCrossing.oneSided_parent_or_receiver
    {S : Register → Finset ℕ} {hS : ∀ a, S a ⊆ Finset.range ret.cutoff}
    {active : Register} {i : CellLabel} {q : ℝ} (h : ret.FirstCrossing S hS active i q)
    (hwork : ret.HasOneSidedFloorWork S hS active i q) (hroute : ret.HasFloorReceiverRoute) :
    let M := min floor (heatInputFloor scale / 4) / 2
    let τ := ret.tolerance / 4
    let test := ret.cellTest active (S active) (hS active) i
    (∃ transport : Bool, ∃ queue : ret.HighWorkRegistry M τ transport,
      ∃ t ∈ Ioo r q, |ret.highWork M transport test t| = τ ∧
        (∀ a ∈ Ico r t, |ret.highWork M transport test a| < τ) ∧ queue.HasOneSidedParent t) ∨
    ∃ η > (0 : ℝ), (η / 2) ^ 2 < periodicFloorReceiverEnergy M u r ∨
      ∃ t ∈ Ioo r q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
        (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
        hu.HasFloorReceiverHeatPackets M η r t ∧ hu.HasFloorReceiverInputRecord M η r t payment := by
  rcases hwork with ⟨_, hlow⟩ | hparent
  · exact Or.inr (h.receiver_before_twoLow_work hroute hlow)
  · exact Or.inl hparent

theorem one_le_floorReceiver_cutoff_of_large_scale
    (hscale : (2048 : ℝ) ^ 2 ≤ scale) (hchart : 8 * heatInputFloor scale ≤ floor) :
    1 ≤ min floor (heatInputFloor scale / 4) / 2 := by
  have hroot := Real.sqrt_le_sqrt hscale
  rw [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2048)] at hroot
  have hheat : 8 ≤ heatInputFloor scale := by dsimp only [heatInputFloor]; linarith only [hroot]
  have hcut : 2 ≤ heatInputFloor scale / 4 := by linarith only [hheat]
  have hfloor : 2 ≤ floor := by linarith only [hheat, hchart]
  exact (le_div_iff₀ (by norm_num)).mpr (by simpa only [one_mul] using le_min hfloor hcut)

set_option maxHeartbeats 2000000 in
/-- A receiver cap of amplitude `M⁻⁶` makes the summed peak allowance
    small at root scale, uniformly in the number of cells and the section. -/
theorem exists_scaleThreshold_for_floorLowLow_peak_allowance
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r) {ε : ℝ} (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (active : Register) (S : Finset ℕ) (hS : S ⊆ Finset.range ret.cutoff),
      s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor →
      let M := min floor (heatInputFloor scale / 4) / 2
      (∀ t ∈ Icc r s, periodicFloorReceiverEnergy M u t ≤ ((M ^ 6)⁻¹) ^ 2) →
      ∃ allowance : CellLabel → ℝ, (∀ i, 0 ≤ allowance i) ∧
        (∀ i ∈ ret.cells, ∀ t ∈ Icc r s,
          |if i.1 then 0 else (ret.cellTest active S hS i).floorLowLowWork hu M r t| ≤ allowance i) ∧
        scale * (∑ i ∈ ret.cells, allowance i) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := exists_cell_floorLowLow_peak_allowance
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := C * (2048 : ℝ) ^ (5 / 2 : ℝ) * budget
  have hlim : Tendsto (fun x : ℝ => coefficient * x ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul coefficient
  obtain ⟨L, hL⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ν * ε) (mul_pos hν hε))
  refine ⟨max ((2048 : ℝ) ^ 2) L, (by norm_num : (1 : ℝ) ≤ 2048 ^ 2).trans (le_max_left _ _), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret active S hS
    hs hlarge hchart M hcap
  have hscale₀ := zero_lt_one.trans_le e.scale_ge_one
  have hM : 1 ≤ M := one_le_floorReceiver_cutoff_of_large_scale ((le_max_left _ _).trans hlarge) hchart
  have hM₀ := zero_lt_one.trans_le hM
  let η := (M ^ 6)⁻¹
  have hη : 0 < η := inv_pos.mpr (pow_pos hM₀ _)
  have hrs := (e.time_mem.1.trans e.time_mem.2).le
  obtain ⟨allowance, hnonneg, hallow, hcost⟩ := hbound ret active S hS hν hr hrs hs hM hη
    (fun _ hk => ret.shell_scale_ge hk) hcap
  refine ⟨allowance, hnonneg, hallow, ?_⟩
  have hheat : 0 ≤ heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hMeq : M = Real.sqrt scale / 2048 := by
    dsimp only [M]
    rw [min_eq_right (by linarith only [hchart, hheat])]
    dsimp only [heatInputFloor]
    ring
  have hpowM : M ^ 3 * Real.sqrt M * η = M ^ (-(5 / 2 : ℝ)) := by
    dsimp only [η]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast M 3, ← Real.rpow_natCast M 6, ← Real.rpow_neg hM₀.le,
      ← Real.rpow_add hM₀, ← Real.rpow_add hM₀]
    norm_num
  have hscaleM : scale * M ^ (-(5 / 2 : ℝ)) = (2048 : ℝ) ^ (5 / 2 : ℝ) * scale ^ (-(1 / 4 : ℝ)) := by
    rw [hMeq, Real.sqrt_eq_rpow, Real.div_rpow (Real.rpow_nonneg hscale₀.le _) (by norm_num),
      ← Real.rpow_mul hscale₀.le, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2048), div_inv_eq_mul]
    have hpow : scale * scale ^ ((1 / 2 : ℝ) * -(5 / 2 : ℝ)) = scale ^ (-(1 / 4 : ℝ)) := by
      nth_rw 1 [← Real.rpow_one scale]
      rw [← Real.rpow_add hscale₀]
      norm_num
    rw [← hpow]
    ring
  have hdiss : (μ (Ioc r s)).toReal ≤ budget :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ ht => ⟨ht.1, ht.2.trans_lt hs⟩)
  apply le_of_mul_le_mul_left _ hν
  rw [mul_left_comm ν scale]
  calc
    _ ≤ scale * (C * (M ^ 3 * Real.sqrt M) * η * (μ (Ioc r s)).toReal) := mul_le_mul_of_nonneg_left hcost hscale₀.le
    _ ≤ scale * (C * (M ^ 3 * Real.sqrt M) * η * budget) := by gcongr
    _ = C * budget * (scale * (M ^ 3 * Real.sqrt M * η)) := by ring
    _ = coefficient * scale ^ (-(1 / 4 : ℝ)) := by rw [hpowM, hscaleM]; dsimp only [coefficient]; ring
    _ ≤ ν * ε := (hL scale ((le_max_right _ _).trans hlarge)).le

set_option maxHeartbeats 2000000 in
/-- At large root scale the two-low remainder fits any positive root-scaled
    stage tolerance on the signed crossing, uniformly over both packet lists. -/
theorem exists_scaleThreshold_for_cell_floorLowLow_debit
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : 0 ≤ r)
    {terminal ε : ℝ} (hterminal : 0 < terminal) (hε : 0 < ε) :
    ∃ Λ > (0 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space} {ret : RegeneratedRetest regs basePoint}
      {S : Register → Finset ℕ} {hS : ∀ a, S a ⊆ Finset.range ret.cutoff} {M : ℝ},
      s < T → Λ ≤ scale → 1 ≤ M → M ≤ scale ^ (5 / 9 : ℝ) → ret.PrefixReceiverBound S hS terminal →
      ∀ {active : Register} {i : CellLabel} {q : ℝ}, i ∈ ret.cells → ret.FirstCrossing S hS active i q →
      ∀ chart : FloorTaylorChart r s scale⁻¹,
        ∃ τ > (0 : ℝ), ∃ queue : ret.FloorWorkRegistries M scale⁻¹ τ, ∃ history : List Register,
          let final := (active :: history).getLast (by simp)
          let test := ret.cellTest active (S active) (hS active) i
          (active :: history).IsChain (queue.Inserts chart S hS active q) ∧
          (∀ marked ∈ active :: history, marked ⊆ active ∪ queue.events) ∧
          history.length ≤ (active ∪ queue.events).card - active.card ∧
          (∀ j ∈ ret.cells, ∀ part : Option FloorChartContribution, ∀ t ∈ Icc r q,
            |queue.work chart (ret.cellTest active (S active) (hS active) j) final part t| ≤ τ) ∧
          scale * (ν * |test.floorLowLowWork hu M r q - test.floorLowLowMarkedWork hu M queue.chart.packets
            (floorTaylorQueueMarks final) r q|) ≤ ε := by
  obtain ⟨C, hC, hbound⟩ := exists_cell_floorLowLow_debit_bound
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  let budget := (μ (Ioo r T)).toReal
  let coefficient := C * Real.sqrt terminal * budget
  have hlim : Tendsto (fun root : ℝ => coefficient * root ^ (-(1 / 6 : ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 6)).const_mul coefficient
  obtain ⟨Λ, hΛ⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 (ε / 2) (half_pos hε))
  refine ⟨max 1 Λ, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret S hS M
    hs hscale hM hMscale hcap active i q hi hfirst chart
  have hscale₀ : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  let τ := ε / (6 * scale * ν)
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  obtain ⟨queue⟩ := ret.exists_floorWorkRegistries hν.le hr hs (zero_le_one.trans hM) (inv_nonneg.mpr hscale₀.le) hτ
  obtain ⟨history, hchain, hvalid, hlength, hwork, hdebit⟩ :=
    hbound hν hr hs hterminal hM hMscale hτ hcap hi hfirst chart queue
  refine ⟨τ, hτ, queue, history, hchain, hvalid, hlength, hwork, ?_⟩
  have hqT : q < T := by
    obtain ⟨stop, hstop, hq, _⟩ := hfirst
    exact (hq.2.trans_le hstop.2).trans hs
  have hpay : (μ (Ioc r q)).toReal ≤ budget :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ ht => ⟨ht.1, ht.2.trans_lt hqT⟩)
  have hτCost : scale * (3 * ν * τ) = ε / 2 := by
    dsimp only [τ]
    field_simp [hscale₀.ne', hν.ne']; ring
  have hpow : scale * scale ^ (-(7 / 6 : ℝ)) = scale ^ (-(1 / 6 : ℝ)) := by
    nth_rw 1 [← Real.rpow_one scale]
    rw [← Real.rpow_add hscale₀, show (1 : ℝ) + -(7 / 6 : ℝ) = -(1 / 6 : ℝ) by norm_num]
  calc
    _ ≤ scale * (3 * ν * τ + C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * (μ (Ioc r q)).toReal) :=
      mul_le_mul_of_nonneg_left hdebit hscale₀.le
    _ ≤ scale * (3 * ν * τ + C * Real.sqrt terminal * scale ^ (-(7 / 6 : ℝ)) * budget) := by
      gcongr
    _ = ε / 2 + coefficient * scale ^ (-(1 / 6 : ℝ)) := by
      rw [mul_add, hτCost]
      dsimp only [coefficient]
      calc
        _ = ε / 2 + C * Real.sqrt terminal * budget * (scale * scale ^ (-(7 / 6 : ℝ))) := by ring
        _ = _ := by rw [hpow]
    _ ≤ ε / 2 + ε / 2 := add_le_add le_rfl (hΛ scale ((le_max_right _ _).trans hscale)).le
    _ = ε := by ring

def InputCluster (ret : RegeneratedRetest regs basePoint) (active : Register) (q : ℝ)
    (P : Finset OwnershipInputPacketIndex) : Prop :=
  P ⊆ ret.labels ∧ P.Nonempty ∧
    (∀ j ∈ P, j ∉ floorTaylorQueueMarks active ∧
      (ownershipInputPacketModes j ∩ retainedRegistryInputModes ret.cutoff ret.sectionModes).Nonempty) ∧
    (ret.frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ ret.records)

def OutsideInputCluster (ret : RegeneratedRetest regs basePoint) (active : Register) (q : ℝ)
    (P : Finset OwnershipInputPacketIndex) : Prop :=
  ret.InputCluster active q P ∧ ∀ j ∈ P, j ∉ ret.admitted

def Pays (ret : RegeneratedRetest regs basePoint) (q : ℝ) : Prop :=
  ν * (ret.tolerance / 2) / ret.bound ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal

/-- An unadmitted label that meets the test section has a genuine
    nonzero center missing from the fixed analysis set. -/
theorem InputCluster.missing_center_of_notMem {ret : RegeneratedRetest regs basePoint} {active : Register} {q : ℝ}
    {P : Finset OwnershipInputPacketIndex} (hP : ret.InputCluster active q P)
    {j : OwnershipInputPacketIndex} (hj : j ∈ P) (hnot : j ∉ ret.admitted) :
    ∃ d : PeriodicDiscretePhase periodicDyadicGridSize,
      j.1 = Sum.inr d ∧ 0 < d.1 ∧ d.1.toNat ∉ ret.analysisShells := by
  classical
  obtain ⟨n, hn⟩ := (hP.2.2.1 j hj).2
  have hnmode := (Finset.mem_inter.mp hn).1
  have hnE : n ∈ ret.sectionModes := Finset.filter_subset _ _ (Finset.mem_inter.mp hn).2
  cases hlabel : j.1 with
  | inl d =>
    have hn₀ : n = 0 := by simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inl, Finset.mem_singleton] using hnmode
    exact (ret.zero_notMem_sectionModes (hn₀ ▸ hnE)).elim
  | inr d =>
    have hband : n ∈ periodicDyadicBandModes d.1 := by
      simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hnmode
    have hd : 0 < d.1 := lt_of_not_ge fun h => by
      rw [periodicDyadicBandModes_eq_empty_of_nonpos h] at hband
      exact Finset.notMem_empty _ hband
    refine ⟨d, rfl, hd, fun h => hnot (Finset.mem_filter.mpr ⟨hP.1 hj, ?_⟩)⟩
    simpa only [hlabel, Sum.elim_inr] using And.intro hd.le h

theorem InputCluster.exists_missing_center {ret : RegeneratedRetest regs basePoint} {active : Register} {q : ℝ}
    {P : Finset OwnershipInputPacketIndex} (hP : ret.InputCluster active q P) (hout : ¬ P ⊆ ret.admitted) :
    ∃ j ∈ P, ∃ d : PeriodicDiscretePhase periodicDyadicGridSize,
      j.1 = Sum.inr d ∧ 0 < d.1 ∧ d.1.toNat ∉ ret.analysisShells := by
  obtain ⟨j, hj, hnot⟩ : ∃ j ∈ P, j ∉ ret.admitted := by
    by_contra! h
    exact hout h
  exact ⟨j, hj, hP.missing_center_of_notMem hj hnot⟩

/-- After charging the covered labels, every label in the surviving
    cluster has a center outside the original contiguous shell range. -/
theorem OutsideInputCluster.earlierOutsideRootBandInputEvent {ret : RegeneratedRetest regs basePoint}
    {active : Register} {q : ℝ} {P : Finset OwnershipInputPacketIndex} (h : ret.OutsideInputCluster active q P) :
    EarlierOutsideRootBandInputEvent P ret.records (fun S => hu.ownershipInputClusterPower S r)
      (retainedRegistryInputModes ret.cutoff ret.sectionModes) r ret.frontier floor (B * scale) q := by
  obtain ⟨hP, hout⟩ := h
  refine ⟨P, Finset.Subset.rfl, hP.2.1, fun j hj => (hP.2.2.1 j hj).2, hP.2.2.2, ?_⟩
  intro j hj
  obtain ⟨d, hlabel, hd, hmissing⟩ := hP.missing_center_of_notMem hj (hout j hj)
  obtain ⟨n, hn⟩ := (hP.2.2.1 j hj).2
  obtain ⟨hnmode, hnE⟩ := Finset.mem_inter.mp hn
  have hn' : n ∈ periodicDyadicBandModes d.1 := by
    simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hnmode
  have houtside : d.1 ∉ e.shells := fun hk => hmissing
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem Int.toNat hk)))
  refine ⟨n, Finset.mem_inter.mpr ⟨hnE, hnmode⟩, d.1, hn', ?_⟩
  by_cases hlow : periodicDyadicScale d.1 < floor
  · exact Or.inl hlow
  · exact Or.inr (lt_of_not_ge fun hhigh => houtside ((e.shell_range d.1).mpr ⟨hd, le_of_not_gt hlow, hhigh⟩))

/-- The half-frontier descendant is carried by one side of the original
    shell range. Its velocity detector uses that same cluster and time. -/
def HasOneSidedParent (ret : RegeneratedRetest regs basePoint) (q : ℝ)
    (source : Finset OwnershipInputPacketIndex) : Prop :=
  ∃ P ⊆ source, P.Nonempty ∧ ∃ cutoff > (0 : ℝ),
    let D := ownershipInputClusterModes P
    ((cutoff = 2 * floor ∧ ∀ k ∈ D, frequencyMagnitude k < 8 * floor) ∨
      (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ ∀ k ∈ D, B * scale < 8 * frequencyMagnitude k)) ∧
    (∀ k ∈ D, 1 ≤ frequencyMagnitude k) ∧
    ∃ t ∈ Ico r q, (t = r ∨ (P, t) ∈ ret.sideRecords) ∧
      HeatInputVelocityParent u r t cutoff (ret.frontier / 2) P

set_option maxHeartbeats 1200000 in
theorem OutsideInputCluster.exists_oneSidedParent {ret : RegeneratedRetest regs basePoint}
    {active : Register} {q : ℝ} {P : Finset OwnershipInputPacketIndex} (h : ret.OutsideInputCluster active q P)
    (hr : 0 ≤ r) (hq : q ∈ Ioo r s) (hs : s < T) : ret.HasOneSidedParent q P := by
  have hqT := hq.2.trans hs
  obtain ⟨S, hS, hne, hcontact, hside, htime⟩ := hu.exists_oneSided_input_cluster_of_band_exit hr hq.1 hqT
    ret.frontier_pos (fun x hx => (ret.records_first x hx).2.2.1) h.earlierOutsideRootBandInputEvent
  let D := ownershipInputClusterModes S
  have hnonzeroBand (k : WaveVector) (hk : k ∈ D) : 1 ≤ frequencyMagnitude k := by
    obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
    cases hlabel : j.1 with
    | inl d =>
      obtain ⟨n, hn⟩ := hcontact j hj
      have hnE : n ∈ ret.sectionModes := Finset.filter_subset _ _ (Finset.mem_inter.mp hn).2
      have hn₀ : n = 0 := by
        simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inl, Finset.mem_singleton] using (Finset.mem_inter.mp hn).1
      exact (ret.zero_notMem_sectionModes (hn₀ ▸ hnE)).elim
    | inr d =>
      have hband : k ∈ periodicDyadicBandModes d.1 := by
        simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hk
      have hd : 0 ≤ d.1 := le_of_not_gt fun h => by
        rw [periodicDyadicBandModes_eq_empty_of_nonpos h.le] at hband
        exact Finset.notMem_empty _ hband
      have hscale : 1 ≤ periodicDyadicScale d.1 := by
        simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hd
      exact hscale.trans (mem_periodicDyadicBandModes.mp hband).1.le
  obtain ⟨t, ht, hrecord, hpower, hprior⟩ : ∃ t ∈ Ico r q, (t = r ∨ (S, t) ∈ ret.sideRecords) ∧
      ret.frontier / 2 ≤ hu.ownershipInputClusterPower S t ∧
        ∀ a ∈ Ico r t, hu.ownershipInputClusterPower S a < hu.ownershipInputClusterPower S t := by
    rcases htime with hreset | ⟨t, ht, hhit, hfirst⟩
    · exact ⟨r, ⟨le_rfl, hq.1⟩, Or.inl rfl, hreset, fun _ ha => (ha.1.not_gt ha.2).elim⟩
    · obtain ⟨z, hz, hrec⟩ := ret.sideRecord_of S (hS.trans h.1.1) t ⟨ht.1, ht.2.le.trans hq.2.le⟩
        (hfirst r ⟨le_rfl, ht.1⟩) hhit.ge
      have hzt : z = t := le_antisymm hz.2 (le_of_not_gt fun hlt =>
        (ret.sideRecords_first (S, z) hrec).2.2.1.not_lt (hfirst z ⟨hz.1.le, hlt⟩))
      exact ⟨t, ⟨ht.1.le, ht.2⟩, Or.inr (hzt ▸ hrec), hhit.ge, fun a ha => (hfirst a ha).trans_eq hhit.symm⟩
  obtain ⟨cutoff, hcutoff, hside', hband⟩ : ∃ cutoff > (0 : ℝ),
      ((cutoff = 2 * floor ∧ ∀ k ∈ D, frequencyMagnitude k < 8 * floor) ∨
        (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ ∀ k ∈ D, B * scale < 8 * frequencyMagnitude k)) ∧
      ∀ k ∈ D, frequencyMagnitude k ≤ 4 * cutoff := by
    rcases hside with hlow | hhigh
    · obtain ⟨j, hj⟩ := hne
      obtain ⟨n, hn⟩ := hcontact j hj
      have hf := (frequencyMagnitude_nonneg n).trans_lt (hlow j hj n (Finset.mem_inter.mp hn).1)
      have hD (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k < 8 * floor := by
        obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
        exact hlow j hj k hk
      exact ⟨2 * floor, by linarith only [hf], Or.inl ⟨rfl, hD⟩, fun k hk => by linarith only [hD k hk]⟩
    · let cutoff := 4 * periodicDyadicScale (ret.cutoff : ℤ)
      have hD (k : WaveVector) (hk : k ∈ D) : B * scale < 8 * frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * cutoff := by
        obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨n, hn⟩ := hcontact j hj
        have hoverlap : (ownershipInputPacketModes j ∩ annularCutoffModes cutoff).Nonempty :=
          ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1,
            retainedRegistryInputModes_subset_cutoff ret.cutoff ret.sectionModes ret.zero_notMem_sectionModes
              (Finset.mem_inter.mp hn).2⟩⟩
        exact ⟨hhigh j hj k hk, ownershipInputPacket_frequency_le_of_cutoff_overlap hoverlap hk⟩
      exact ⟨cutoff, mul_pos (by norm_num) (periodicDyadicScale_pos _),
        Or.inr ⟨rfl, fun k hk => (hD k hk).1⟩, fun k hk => (hD k hk).2⟩
  have htT := ht.2.trans hqT
  obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
    hr ht.1 htT ((half_pos ret.frontier_pos).trans_le hpower) (mul_pos (by norm_num) hcutoff) S hband rfl hprior
  exact ⟨S, hS, hne, cutoff, hcutoff, hside', hnonzeroBand, t, ht, hrecord, hband,
    hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans ht.1, htT⟩ S),
    v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) (by positivity)).trans hhit, hfirst⟩

/-- A positive-time side record gives a clipped heat window at every
    earlier reset where the inherited coefficient is at most half the hit.
    If the tail budget excludes payment, the window supplies a new input record. -/
theorem HasOneSidedParent.reset_or_heatInputRecord {ret : RegeneratedRetest regs basePoint}
    {q : ℝ} {source : Finset OwnershipInputPacketIndex} (h : ret.HasOneSidedParent q source)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hq : q < T) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    ∃ P ⊆ source, ∃ t ∈ Ico r q, ∃ α cutoff : ℝ, 0 < α ∧ 0 < cutoff ∧
      let D := ownershipInputClusterModes P
      let A := Real.sqrt (ret.frontier / 2) / (4 * cutoff)
      (∀ k ∈ D, α ≤ frequencyMagnitude k) ∧
      ((cutoff = 2 * floor ∧ α = 1 ∧ ∀ k ∈ D, frequencyMagnitude k < 8 * floor) ∨
        (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ α = max 1 (B * scale / 8) ∧
          ∀ k ∈ D, B * scale < 8 * frequencyMagnitude k)) ∧
      HeatInputVelocityParent u r t cutoff (ret.frontier / 2) P ∧
      (t = r ∨ (P, t) ∈ ret.sideRecords ∧ ∃ v : WaveVector → ComplexVelocity,
        (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
        ∀ reset ∈ Ico r t,
          A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
            (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
          hu.HasTransportHeatPackets D v α (4 * cutoff) A reset t ∧
            hu.HasTransportHighInputRecord D α (4 * cutoff) A reset t payment) := by
  obtain ⟨P, hP, _, cutoff, hcutoff, hside, hone, t, ht, hrecord, hparent⟩ := h
  let D := ownershipInputClusterModes P
  let A := Real.sqrt (ret.frontier / 2) / (4 * cutoff)
  obtain ⟨α, hα, hlo, hside'⟩ : ∃ α : ℝ, 0 < α ∧ (∀ k ∈ D, α ≤ frequencyMagnitude k) ∧
      ((cutoff = 2 * floor ∧ α = 1 ∧ ∀ k ∈ D, frequencyMagnitude k < 8 * floor) ∨
        (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ α = max 1 (B * scale / 8) ∧
          ∀ k ∈ D, B * scale < 8 * frequencyMagnitude k)) := by
    rcases hside with ⟨heq, hlow⟩ | ⟨heq, hhigh⟩
    · exact ⟨1, zero_lt_one, hone, Or.inl ⟨heq, rfl, hlow⟩⟩
    · refine ⟨max 1 (B * scale / 8), zero_lt_one.trans_le (le_max_left _ _), ?_, Or.inr ⟨heq, rfl, hhigh⟩⟩
      intro k hk
      exact max_le (hone k hk) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
        ((hhigh k hk).le.trans_eq (mul_comm _ _)))
  refine ⟨P, hP, t, ht, α, cutoff, hα, hcutoff, hlo, hside', hparent, ?_⟩
  rcases hrecord with heq | hrecord
  · exact Or.inl heq
  obtain ⟨hhi, _, v, hv, hsol, hunit, hhit, _⟩ := hparent
  refine Or.inr ⟨hrecord, v, hv, hsol, hunit, hhit, fun reset hreset => ?_⟩
  by_cases hlarge : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
      (velocityFourierCoeff (fun x => u (x, reset)))‖
  · exact Or.inl hlarge
  have hR : 0 < 4 * cutoff := mul_pos (by norm_num) hcutoff
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (half_pos ret.frontier_pos)) hR
  have htT := ht.2.trans hq
  have hb := hr.trans hreset.1
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hb
    hreset.2 htT hA hα hR D hlo hhi v (fun k _ => hsol k) hunit (le_of_not_gt hlarge) hhit
  refine Or.inr ⟨hpackets, ?_⟩
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  rcases hpackets.payment_or_highInputRecord hν hmean hα hA hb htT hpayment
    (fun k hk => ⟨hlo k hk, hhi k hk⟩) (fun k _ => hsol k) hunit with hpay | hinput
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 reset t
    have hstart : reset ≤ a := hpackets.1
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hx => ⟨(hreset.1.trans hstart).trans_lt hx.1, hx.2.trans_lt htT⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · exact hinput

/-- Every reset before a normalized band test either carries the test
    linearly or supplies heat-window packets and a high-input record. -/
theorem IsFourierBandVelocityTest.reset_or_heatInputRecord
    {D : Finset WaveVector} {level R t : ℝ} {v : WaveVector → ComplexVelocity}
    (test : IsFourierBandVelocityTest D u r t level R v)
    (hzero : (0 : WaveVector) ∉ D) (hband : ∀ n ∈ D, frequencyMagnitude n ≤ R)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (ht : t < T)
    (hR : 0 < R) (hlevel : 0 < level)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    let A := Real.sqrt level / R
    ∀ reset ∈ Ico r t,
      A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
        (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
      hu.HasTransportHeatPackets D v 1 R A reset t ∧
        hu.HasTransportHighInputRecord D 1 R A reset t payment := by
  let A := Real.sqrt level / R
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hlevel) hR
  have hlo (n : WaveVector) (hn : n ∈ D) : 1 ≤ frequencyMagnitude n := by
    have hn₀ : n ≠ 0 := fun he => hzero (he ▸ hn)
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn₀ (funext h)
    have hi₁ : (1 : ℤ) ≤ |n i| := by
      have hpos := abs_pos.mpr hi
      omega
    have hmag : (1 : ℝ) ≤ Real.sqrt (waveLengthSq n) :=
      (by exact_mod_cast hi₁ : (1 : ℝ) ≤ |(n i : ℝ)|).trans (wave_coordinate_le n i)
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    exact hπ.trans (by simpa only [frequencyMagnitude, mul_one] using
      mul_le_mul_of_nonneg_left hmag (show 0 ≤ 2 * Real.pi by positivity))
  obtain ⟨_, hsol, hunit, hhit, _⟩ := test
  intro _ reset hreset
  by_cases hlarge : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
      (velocityFourierCoeff (fun x => u (x, reset)))‖
  · exact Or.inl hlarge
  have hb := hr.trans hreset.1
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hb hreset.2 ht hA
    zero_lt_one hR D hlo hband v (fun k _ => hsol k) hunit (le_of_not_gt hlarge) hhit
  refine Or.inr ⟨hpackets, ?_⟩
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  rcases hpackets.payment_or_highInputRecord hν hmean zero_lt_one hA hb ht hpayment
    (fun k hk => ⟨hlo k hk, hband k hk⟩) (fun k _ => hsol k) hunit with hpay | hrecord
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 reset t
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hx => ⟨(hreset.1.trans hpackets.1).trans_lt hx.1, hx.2.trans_lt ht⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · exact hrecord

/-- A low-band first hit is inherited from an earlier reset or produces
    heat-window source packets with a high-input record. -/
theorem HeatInputVelocityParent.reset_or_heatInputRecord
    {cutoff level t : ℝ} {P : Finset OwnershipInputPacketIndex}
    (parent : HeatInputVelocityParent u r t cutoff level P)
    (hzero : (0 : WaveVector) ∉ ownershipInputClusterModes P)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (ht : t < T)
    (hcutoff : 0 < cutoff) (hlevel : 0 < level)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) :
    let D := ownershipInputClusterModes P
    let A := Real.sqrt level / (4 * cutoff)
    ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
      (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
      A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
      ∀ reset ∈ Ico r t,
        A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
          (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
        hu.HasTransportHeatPackets D v 1 (4 * cutoff) A reset t ∧
          hu.HasTransportHighInputRecord D 1 (4 * cutoff) A reset t payment := by
  let D := ownershipInputClusterModes P
  let A := Real.sqrt level / (4 * cutoff)
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hlevel) (mul_pos (by norm_num) hcutoff)
  have hR : 0 < 4 * cutoff := mul_pos (by norm_num) hcutoff
  have hlo (n : WaveVector) (hn : n ∈ D) : 1 ≤ frequencyMagnitude n := by
    have hn₀ : n ≠ 0 := fun he => hzero (he ▸ hn)
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn₀ (funext h)
    have hi₁ : (1 : ℤ) ≤ |n i| := by
      have hpos := abs_pos.mpr hi
      omega
    have hmag : (1 : ℝ) ≤ Real.sqrt (waveLengthSq n) :=
      (by exact_mod_cast hi₁ : (1 : ℝ) ≤ |(n i : ℝ)|).trans (wave_coordinate_le n i)
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    exact hπ.trans (by simpa only [frequencyMagnitude, mul_one] using
      mul_le_mul_of_nonneg_left hmag (show 0 ≤ 2 * Real.pi by positivity))
  obtain ⟨hband, _, v, hv, hsol, hunit, hhit, _⟩ := parent
  refine ⟨v, hv, hsol, hunit, hhit, ?_⟩
  intro reset hreset
  by_cases hlarge : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
      (velocityFourierCoeff (fun x => u (x, reset)))‖
  · exact Or.inl hlarge
  have hb := hr.trans hreset.1
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hb hreset.2 ht hA
    zero_lt_one hR D hlo hband v (fun k _ => hsol k) hunit (le_of_not_gt hlarge) hhit
  refine Or.inr ⟨hpackets, ?_⟩
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  rcases hpackets.payment_or_highInputRecord hν hmean zero_lt_one hA hb ht hpayment
    (fun k hk => ⟨hlo k hk, hband k hk⟩) (fun k _ => hsol k) hunit with hpay | hrecord
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 reset t
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hx => ⟨(hreset.1.trans hpackets.1).trans_lt hx.1, hx.2.trans_lt ht⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · exact hrecord

/-- A low-band heat source uses a registry fixed before its velocity test.
    Unless the test is inherited at the block reset, its charged input has
    an earlier first hit in that registry's finite queue. -/
theorem HeatInputVelocityParent.reset_or_registeredHeatInput
    {cutoff level t : ℝ} {P : Finset OwnershipInputPacketIndex}
    (parent : HeatInputVelocityParent u r t cutoff level P)
    (hzero : (0 : WaveVector) ∉ ownershipInputClusterModes P)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r)
    (ht : t ≤ s) (hs : s < T) (hcutoff : 0 < cutoff) (hlevel : 0 < level)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (registry : TransportHeatInputRegistry hu r s (4 * cutoff)
      (Real.sqrt level / (4 * cutoff)) payment) :
    let D := ownershipInputClusterModes P
    let A := Real.sqrt level / (4 * cutoff)
    ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
      (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
      A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
      (∀ reset ∈ Ico r t,
        A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
          (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
        hu.HasTransportHeatPackets D v 1 (4 * cutoff) A reset t ∧
          hu.HasTransportHighInputRecord D 1 (4 * cutoff) A reset t payment) ∧
      (t ≤ r ∨ A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k)
          (velocityFourierCoeff (fun x => u (x, r)))‖ ∨
        hu.HasTransportHeatPackets D v 1 (4 * cutoff) A r t ∧
          hu.HasTransportHighInputRecord D 1 (4 * cutoff) A r t payment
            (registry.packets : Set OwnershipSpatialSourceIndex) ∧
          ∃ x ∈ registry.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r t ∧
            (∀ k ∈ ownershipInputClusterModes x.1, (1 : ℝ) / 16 ≤ frequencyMagnitude k) ∧
            HeatInputVelocityParent u r x.2
              (transportHeatInputCutoff ν (4 * cutoff) A payment)
              (transportHeatInputLevel ν (T - r) (4 * cutoff) A payment) x.1) := by
  let D := ownershipInputClusterModes P
  let A := Real.sqrt level / (4 * cutoff)
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hlevel) (mul_pos (by norm_num) hcutoff)
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  have htT : t < T := ht.trans_lt hs
  have hlo (n : WaveVector) (hn : n ∈ D) : 1 ≤ frequencyMagnitude n := by
    have hn₀ : n ≠ 0 := fun he => hzero (he ▸ hn)
    obtain ⟨i, hi⟩ : ∃ i, n i ≠ 0 := by
      by_contra! h
      exact hn₀ (funext h)
    have hi₁ : (1 : ℤ) ≤ |n i| := by
      have hpos := abs_pos.mpr hi
      omega
    have hmag : (1 : ℝ) ≤ Real.sqrt (waveLengthSq n) :=
      (by exact_mod_cast hi₁ : (1 : ℝ) ≤ |(n i : ℝ)|).trans (wave_coordinate_le n i)
    have hπ : (1 : ℝ) ≤ 2 * Real.pi := by linarith only [Real.pi_gt_three]
    exact hπ.trans (by simpa only [frequencyMagnitude, mul_one] using
      mul_le_mul_of_nonneg_left hmag (show 0 ≤ 2 * Real.pi by positivity))
  obtain ⟨v, hv, hsol, hunit, hhit, hreset⟩ :=
    HeatInputVelocityParent.reset_or_heatInputRecord (hu := hu) parent hzero hν hmean hr htT hcutoff hlevel htail
  refine ⟨v, hv, hsol, hunit, hhit, hreset, ?_⟩
  by_cases hrt : r < t
  · rcases hreset r ⟨le_rfl, hrt⟩ with hinherited | ⟨hpackets, _⟩
    · exact Or.inr (Or.inl hinherited)
    rcases hpackets.payment_or_highInputRecord_in_registry hν hmean zero_lt_one hA hr htT hpayment
        (fun k hk => ⟨hlo k hk, parent.1 k hk⟩) (fun k _ => hsol k) hunit
        (fun ha hat => registry.extracts ha hat ht) with hpay | hrecord
    · let μ := dissipationMeasure T ν 0 u
      letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
      let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
      have hsub : Ioc a t ⊆ Ioo r T := fun _ hx => ⟨hpackets.1.trans_lt hx.1, hx.2.trans_lt htT⟩
      exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
    · exact Or.inr (Or.inr ⟨hpackets, hrecord,
        SolvesOn.HasTransportHighInputRecord.exists_queueParentBefore
          registry hrecord hν hA hpayment hr ht hs⟩)
  · exact Or.inl (le_of_not_gt hrt)

/-- The heat source uses its assigned registry at the common block reset.
    A small inherited coefficient yields an event in the fixed heat queue. -/
def HasHeatQueueParent (ret : RegeneratedRetest regs basePoint) (q : ℝ)
    (source : Finset OwnershipInputPacketIndex) (uses : Option FloorTaylorEvent → Prop := fun _ => True) : Prop :=
  ∃ P ⊆ source, ∃ t ∈ Ico r q, ∃ cutoff > (0 : ℝ), HeatInputVelocityParent u r t cutoff (ret.frontier / 2) P ∧
    ((t = r ∧ uses none) ∨ (P, t) ∈ ret.sideRecords ∧ ∃ R, ∃ hR : R ∈ retestHeatRadii floor ret.cutoff, ∃ α > (0 : ℝ),
      let D := ownershipInputClusterModes P
      let A := Real.sqrt (ret.frontier / 2) / R
      R = max 1 (4 * cutoff) ∧
      ((cutoff = 2 * floor ∧ α = 1) ∨
        (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ α = max 1 (B * scale / 8))) ∧
      (∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R) ∧
      ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
        (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
        A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
        ((A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k)
          (velocityFourierCoeff (fun x => u (x, r)))‖ ∧ uses none) ∨
          hu.HasTransportHeatPackets D v α R A r t ∧
            hu.HasTransportHighInputRecord D α R A r t payment ((ret.heatInputs R hR).packets : Set OwnershipSpatialSourceIndex) ∧
            ∃ x ∈ ret.heatEvents, uses (some x) ∧ x ∈ (ret.heatInputs R hR).queueEvents ∧ x.1.Nonempty ∧ x.2 ∈ Ico r t ∧
              (∀ k ∈ ownershipInputClusterModes x.1, α / 16 ≤ frequencyMagnitude k) ∧
              HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν R A payment)
                (transportHeatInputLevel ν (T - r) R A payment) x.1))

theorem HasOneSidedParent.exists_heatQueueParent {ret : RegeneratedRetest regs basePoint}
    {q : ℝ} {source : Finset OwnershipInputPacketIndex} (h : ret.HasOneSidedParent q source)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hq : q ≤ s) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) : ret.HasHeatQueueParent q source := by
  classical
  obtain ⟨P, hP, _, cutoff, hcutoff, hside, hone, t, ht, hrecord, hparent⟩ := h
  refine ⟨P, hP, t, ht, cutoff, hcutoff, hparent, ?_⟩
  rcases hrecord with heq | hrecord
  · exact Or.inl ⟨heq, trivial⟩
  have hr₀ : r < t := (ret.sideRecords_first (P, t) hrecord).2.1.1
  let R := max 1 (4 * cutoff)
  have hRmem : R ∈ retestHeatRadii floor ret.cutoff := by
    rcases hside with ⟨heq, _⟩ | ⟨heq, _⟩ <;> simp [R, heq, retestHeatRadii]
  let D := ownershipInputClusterModes P
  let A := Real.sqrt (ret.frontier / 2) / R
  obtain ⟨α, hα, hside', hlo⟩ : ∃ α : ℝ, 0 < α ∧
      ((cutoff = 2 * floor ∧ α = 1) ∨
        (cutoff = 4 * periodicDyadicScale (ret.cutoff : ℤ) ∧ α = max 1 (B * scale / 8))) ∧
      ∀ k ∈ D, α ≤ frequencyMagnitude k := by
    rcases hside with ⟨heq, _⟩ | ⟨heq, hhigh⟩
    · exact ⟨1, zero_lt_one, Or.inl ⟨heq, rfl⟩, hone⟩
    · refine ⟨max 1 (B * scale / 8), zero_lt_one.trans_le (le_max_left _ _), Or.inr ⟨heq, rfl⟩, fun k hk => ?_⟩
      exact max_le (hone k hk) ((div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr
        ((hhigh k hk).le.trans_eq (mul_comm _ _)))
  obtain ⟨hhi, _, v, hv, hsol, hunit, hpair, _⟩ := hparent
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (half_pos ret.frontier_pos)) hR
  have hband (k : WaveVector) (hk : k ∈ D) : α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R :=
    ⟨hlo k hk, (hhi k hk).trans (le_max_right _ _)⟩
  have hhit : A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re :=
    (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (mul_pos (by norm_num) hcutoff) (le_max_right _ _)).trans hpair
  refine Or.inr ⟨hrecord, R, hRmem, α, hα, rfl, hside', hband, v, hv, hsol, hunit, hhit, ?_⟩
  by_cases hlarge : A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k)
    (velocityFourierCoeff (fun x => u (x, r)))‖
  · exact Or.inl ⟨hlarge, trivial⟩
  have hts := ht.2.le.trans hq
  have htT := hts.trans_lt hs
  have hpackets := hu.hasTransportHeatPackets_of_small_reset_pairing hν hmean hr hr₀ htT hA hα hR D hlo
    (fun k hk => (hband k hk).2) v (fun k _ => hsol k) hunit (le_of_not_gt hlarge) hhit
  refine Or.inr ⟨hpackets, ?_⟩
  let registry := ret.heatInputs R hRmem
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  rcases hpackets.payment_or_highInputRecord_in_registry hν hmean hα hA hr htT hpayment hband
    (fun k _ => hsol k) hunit (fun ha hat => registry.extracts ha hat hts) with hpay | hinput
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
    have hstart : r ≤ a := hpackets.1
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hx => ⟨hstart.trans_lt hx.1, hx.2.trans_lt htT⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · obtain ⟨x, hx, hne, htime, hlow, hvelocity⟩ :=
      SolvesOn.HasTransportHighInputRecord.exists_queueParentBefore registry hinput hν hA hpayment hr hts hs
    exact ⟨hinput, x, Finset.mem_biUnion.mpr ⟨⟨R, hRmem⟩, Finset.mem_attach _ _, hx⟩, trivial, hx, hne, htime, hlow,
      hvelocity⟩

theorem HasHeatQueueParent.event_before {ret : RegeneratedRetest regs basePoint} {q : ℝ}
    {P : Finset OwnershipInputPacketIndex} {x : FloorTaylorEvent}
    (h : ret.HasHeatQueueParent q P (· = some x)) : x.2 ∈ Ico r q := by
  obtain ⟨_, _, t, ht, _, _, _, hreset | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hlarge | hinput⟩⟩ := h
  · have hnone : (none : Option FloorTaylorEvent) = some x := hreset.2
    cases hnone
  · have hnone : (none : Option FloorTaylorEvent) = some x := hlarge.2
    cases hnone
  · obtain ⟨_, _, y, _, heq, _, _, hy, _, _⟩ := hinput
    rw [Option.some.inj heq] at hy
    exact ⟨hy.1, hy.2.trans ht.2⟩

/-- The upper-side heat test forces every recovered input mode above the
    reset floor. A record outside the spectral hull therefore comes from
    the lower-side detector. -/
theorem HasHeatQueueParent.admitted_or_low_velocityParent {ret : RegeneratedRetest regs basePoint} {q : ℝ}
    {P : Finset OwnershipInputPacketIndex} {x : FloorTaylorEvent}
    (h : ret.HasHeatQueueParent q P (· = some x)) (hB : 1 ≤ B) :
    x ∈ ret.admittedHeatEvents ∨ ∃ S ⊆ P, ∃ t ∈ Ioo r q, x.2 ∈ Ico r t ∧
      (0 : WaveVector) ∉ ownershipInputClusterModes S ∧
      HeatInputVelocityParent u r t (2 * floor) (ret.frontier / 2) S := by
  classical
  obtain ⟨S, hS, t, ht, cutoff, _, hvelocity, hreset | hpositive⟩ := h
  · have hnone : (none : Option FloorTaylorEvent) = some x := hreset.2
    cases hnone
  obtain ⟨_, _, _, α, hα₀, _, hside, hdetectorBand, _, _, _, _, _, hwork⟩ := hpositive
  rcases hwork with hlarge | hinput
  · have hnone : (none : Option FloorTaylorEvent) = some x := hlarge.2
    cases hnone
  obtain ⟨_, _, y, hy, heq, _, _, htime, hband, _⟩ := hinput
  have heq' : y = x := Option.some.inj heq
  subst y
  rcases hside with hlow | hhigh
  · have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes S := fun h =>
      hα₀.not_ge (by simpa [frequencyMagnitude] using (hdetectorBand 0 h).1)
    exact Or.inr ⟨S, hS, t, ⟨htime.1.trans_lt htime.2, ht.2⟩, htime, hzero, hlow.1 ▸ hvelocity⟩
  have hscale := zero_le_one.trans e.scale_ge_one
  have hroot : Real.sqrt scale ≤ scale := by
    refine Real.sqrt_le_iff.mpr ⟨hscale, ?_⟩
    simpa only [pow_two] using le_mul_of_one_le_right hscale e.scale_ge_one
  have hprod := le_mul_of_one_le_left hscale hB
  have hα : B * scale / 8 ≤ α := by rw [hhigh.2]; exact le_max_right _ _
  have hfloor : heatInputFloor scale ≤ α / 16 := by
    dsimp only [heatInputFloor]
    linarith only [hscale, hroot, hprod, hα]
  exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hy, fun n hn => hfloor.trans (hband n hn)⟩)

/-- A heat step uses an earlier event from the very bundle recovered by
    the replay, within the fixed spectral floor and fresh in the register. -/
def CanInsertHeat (ret : RegeneratedRetest regs basePoint) (active : Register) (q : ℝ) (x : FloorTaylorEvent) : Prop :=
  x ∈ ret.admittedHeatEvents ∧ x ∉ active ∧
    ∃ P, ret.OutsideInputCluster active q P ∧ ret.HasHeatQueueParent q P (· = some x)

def Inserts (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active next : Register) : Prop :=
  ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS active i q ∧ ∃ x, next = insert x active ∧
    ((x ∈ ret.admittedEvents ∧ ret.InputCluster active q x.1 ∧ x ∉ active ∧ (x.2 = r ∨ x.2 ∈ Ioo r q)) ∨
      ret.CanInsertHeat active q x)

theorem Inserts.fresh_record {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active next : Register} (h : ret.Inserts S hS active next) :
    ∃ record ∈ ret.events, record ∉ active ∧ next = insert record active := by
  obtain ⟨_, _, _, _, record, hnext, hlocal | hheat⟩ := h
  · exact ⟨record, Finset.mem_union_left _ (Finset.mem_union_right _ hlocal.1), hlocal.2.2.1, hnext⟩
  · exact ⟨record, Finset.mem_union_right _ hheat.1, hheat.2.1, hnext⟩

private theorem insert_interaction_core (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) {record : FloorTaylorEvent}
    (hrecord : record ∈ ret.events) :
    ∀ {j k l : ℕ}, j ∈ ret.analysisShells → k ∈ ret.analysisShells → l ∈ ret.analysisShells →
      ∀ {x y z : PacketPoint}, z ∈ floorTaylorEventPacketSeed record l →
        periodicDyadicConvectionPhaseDistance j k l x y z < ret.width →
        let next := insert record active
        let core := (ret.stage next (S next) (hS next)).core
        ((j : ℤ), x) ∈ core ∧ ((k : ℤ), y) ∈ core ∧ ((l : ℤ), z) ∈ core := by
  classical
  intro j k l hj hk hl x y z hz hnear
  exact floorTaylorQueueHull_canonical_interaction_core ret.shells ret.analysisShells ret.width ret.seedBase
    (fun _ n => {(torusPoint basePoint, n)}) floorTaylorEventPacketSeed ret.events (insert record active)
    hrecord (Finset.mem_insert_self _ _) (fun _ hd _ h₁ h₂ => ret.adjacent_mem_shells hd h₁ h₂) hj hk hl hz hnear ret.width_pos.le

/-- Both kinds of insertions add the complete near interaction to the core
    of the same signed retest that produced the crossing. -/
theorem Inserts.interaction_core {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {active next : Register} (h : ret.Inserts S hS active next) :
    ∃ q, ∃ record ∈ ret.events, next = insert record active ∧ record.2 ∈ Ico r q ∧
      ∀ {j k l : ℕ}, j ∈ ret.analysisShells → k ∈ ret.analysisShells → l ∈ ret.analysisShells →
      ∀ {x y z : PacketPoint}, z ∈ floorTaylorEventPacketSeed record l →
        periodicDyadicConvectionPhaseDistance j k l x y z < ret.width →
        let core := (ret.stage next (S next) (hS next)).core
        ((j : ℤ), x) ∈ core ∧ ((k : ℤ), y) ∈ core ∧ ((l : ℤ), z) ∈ core := by
  classical
  obtain ⟨i, hi, q, hq, record, rfl, hinsert⟩ := h
  have hrq : r < q := by
    obtain ⟨_, _, hq, _⟩ := hq
    exact hq.1
  have ⟨hrecord, htime⟩ : record ∈ ret.events ∧ record.2 ∈ Ico r q := by
    rcases hinsert with ⟨he, _, _, heq | htime⟩ | ⟨he, _, _, _, hheat⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ he), by rw [heq]; exact ⟨le_rfl, hrq⟩⟩
    · exact ⟨Finset.mem_union_left _ (Finset.mem_union_right _ he), ⟨htime.1.le, htime.2⟩⟩
    · exact ⟨Finset.mem_union_right _ he, hheat.event_before⟩
  exact ⟨q, record, hrecord, rfl, htime, ret.insert_interaction_core S hS active hrecord⟩

def StrainRecordsCover (r : ℝ) (hit : ℝ → Prop) (source : ℝ → FloorTaylorEvent → Prop) (active : Register) : Prop :=
  ∀ t, hit t → ∃ record ∈ active, record.2 ∈ Ioo r t ∧ source t record

def InsertsWithStrain (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (hit : ℝ → Prop) (source : ℝ → FloorTaylorEvent → Prop)
    (active next : Register) : Prop :=
  ret.Inserts S hS active next ∨
    (∃ t, hit t ∧ (¬ ∃ record ∈ active, record.2 ∈ Ioo r t ∧ source t record) ∧
      ∃ record ∈ ret.events, record.2 ∈ Ioo r t ∧ source t record ∧ record ∉ active ∧ next = insert record active) ∨
    ∃ q, ∃ record ∈ ret.sourceEvents, record ∈ ret.events ∧ record.2 ∈ Ico r q ∧
      record ∉ active ∧ next = insert record active

theorem InsertsWithStrain.interaction_core {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {hit : ℝ → Prop} {source : ℝ → FloorTaylorEvent → Prop}
    {active next : Register} (h : ret.InsertsWithStrain S hS hit source active next) :
    ∃ q, ∃ record ∈ ret.events, next = insert record active ∧ record.2 ∈ Ico r q ∧
      ∀ {j k l : ℕ}, j ∈ ret.analysisShells → k ∈ ret.analysisShells → l ∈ ret.analysisShells →
      ∀ {x y z : PacketPoint}, z ∈ floorTaylorEventPacketSeed record l →
        periodicDyadicConvectionPhaseDistance j k l x y z < ret.width →
        let core := (ret.stage next (S next) (hS next)).core
        ((j : ℤ), x) ∈ core ∧ ((k : ℤ), y) ∈ core ∧ ((l : ℤ), z) ∈ core := by
  rcases h with h | ⟨t, _, _, record, hmem, hbefore, _, _, rfl⟩ | ⟨q, record, _, hmem, hbefore, _, rfl⟩
  · exact h.interaction_core
  · exact ⟨t, record, hmem, rfl, ⟨hbefore.1.le, hbefore.2⟩, ret.insert_interaction_core S hS active hmem⟩
  · exact ⟨q, record, hmem, rfl, hbefore, ret.insert_interaction_core S hS active hmem⟩

/-- A terminal crossing either pays, or supplies an outside source after
    exhausting the eligible fresh heat records at that crossing. -/
def DoneAt (ret : RegeneratedRetest regs basePoint) (active : Register) (q : ℝ) : Prop :=
  ret.Pays q ∨ (∀ x, ¬ ret.CanInsertHeat active q x) ∧
    ∃ P, ret.OutsideInputCluster active q P ∧ ret.HasOneSidedParent q P ∧ ret.HasHeatQueueParent q P

theorem DoneAt.heatEvent_active_or_low_velocityParent {ret : RegeneratedRetest regs basePoint}
    {active : Register} {q : ℝ} {P : Finset OwnershipInputPacketIndex} {x : FloorTaylorEvent}
    (h : ret.DoneAt active q) (hpay : ¬ ret.Pays q) (hB : 1 ≤ B)
    (hsource : ret.OutsideInputCluster active q P) (hinput : ret.HasHeatQueueParent q P (· = some x)) :
    x ∈ active ∨ ∃ S ⊆ P, ∃ t ∈ Ioo r q, x.2 ∈ Ico r t ∧
      (0 : WaveVector) ∉ ownershipInputClusterModes S ∧
      HeatInputVelocityParent u r t (2 * floor) (ret.frontier / 2) S := by
  by_cases hx : x ∈ active
  · exact Or.inl hx
  exact Or.inr ((hinput.admitted_or_low_velocityParent hB).resolve_left fun ha =>
    (h.resolve_left hpay).1 x ⟨ha, hx, P, hsource, hinput⟩)

/-- The lower-side branch crosses on the low-frequency drift used by the
    retest chart, at its original frontier and time. -/
theorem DoneAt.heatEvent_active_or_lowFrequencyParent {ret : RegeneratedRetest regs basePoint}
    {active : Register} {q : ℝ} {P : Finset OwnershipInputPacketIndex} {x : FloorTaylorEvent}
    (h : ret.DoneAt active q) (hpay : ¬ ret.Pays q) (hB : 1 ≤ B) (hr : 0 ≤ r) (hq : q < T)
    (hsource : ret.OutsideInputCluster active q P) (hinput : ret.HasHeatQueueParent q P (· = some x)) :
    x ∈ active ∨ ∃ S ⊆ P, ∃ t ∈ Ioo r q, x.2 ∈ Ico r t ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor) (fun a => u (a, z.2)) z.1)
        r t (2 * floor) (ret.frontier / 2) S := by
  rcases h.heatEvent_active_or_low_velocityParent hpay hB hsource hinput with hx | ⟨S, hS, t, ht, htime, hzero, hparent⟩
  · exact Or.inl hx
  exact Or.inr ⟨S, hS, t, ht, htime, hparent.lowFrequencyVelocity (hu := hu) hr ht.1.le (ht.2.trans hq)
    (by linarith only []) hzero⟩

theorem exists_retest_trace (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (initial : Register) (hinit : initial ⊆ ret.events)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hfind : ∀ active ⊆ ret.events, ∀ excluded : Finset OwnershipInputPacketIndex, ∀ stop ∈ Ioc r s,
      (∃ i ∈ ret.cells, ret.tolerance < |ret.run S hS active i stop|) →
      ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS active i q ∧
        (ret.Pays q ∨ ∃ P, ret.InputCluster active q P ∧ ∀ j ∈ P, j ∉ excluded))
    (hterminal : ∀ active ⊆ ret.events, (∀ i ∈ ret.cells, ∀ q ∈ Icc r s, |ret.run S hS active i q| ≤ ret.tolerance) → False) :
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (ret.Inserts S hS) ∧
        (∀ active ∈ initial :: history, active ⊆ ret.events) ∧ history.length ≤ ret.events.card - initial.card ∧
        ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS final i q ∧ ret.DoneAt final q := by
  classical
  let valid (active : Register) := active ⊆ ret.events
  let done (active : Register) := ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS active i q ∧ ret.DoneAt active q
  have advance (active : Register) (hactive : valid active) :
      done active ∨ ∃ next, ret.Inserts S hS active next ∧ valid next ∧ active.card < next.card := by
    by_cases hexcess : ∃ stop ∈ Icc r s, ∃ j ∈ ret.cells, ret.tolerance < |ret.run S hS active j stop|
    · obtain ⟨stop, hstop, j, hj, hbad⟩ := hexcess
      have hstop₀ : r < stop := hstop.1.lt_of_ne fun heq => by
        simp only [← heq, show ret.run S hS active j r = 0 from intervalIntegral.integral_same, abs_zero] at hbad
        exact ret.tolerance_pos.not_gt hbad
      obtain ⟨i, hi, q, hcross, hpay | ⟨P, hP, _⟩⟩ := hfind active hactive ∅ stop ⟨hstop₀, hstop.2⟩ ⟨j, hj, hbad⟩
      · exact Or.inl ⟨i, hi, q, hcross, Or.inl hpay⟩
      by_cases hadmit : P ⊆ ret.admitted
      · have hne := hP.2.1
        have hnew := hP.2.2.1
        have htime : ∃ t : ℝ, (P, t) ∈ ret.admittedEvents ∧ (t = r ∨ t ∈ Ioo r q) := by
          rcases hP.2.2.2 with hreset | ⟨t, htq, ht⟩
          · exact ⟨r, Finset.mem_union_right _ (Finset.mem_image.mpr
              ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hadmit, hreset⟩, rfl⟩), Or.inl rfl⟩
          · exact ⟨t, Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ht, hadmit⟩), Or.inr htq⟩
        obtain ⟨t, ht, hbefore⟩ := htime
        have hfresh : (P, t) ∉ active := by
          intro hx
          obtain ⟨j, hj⟩ := hne
          exact (hnew j hj).1 (Finset.mem_biUnion.mpr ⟨(P, t), hx, hj⟩)
        refine Or.inr ⟨insert (P, t) active, ⟨i, hi, q, hcross, (P, t), rfl, Or.inl ⟨ht, hP, hfresh, hbefore⟩⟩,
          Finset.insert_subset (Finset.mem_union_left _ (Finset.mem_union_right _ ht)) hactive, ?_⟩
        rw [Finset.card_insert_of_notMem hfresh]
        exact Nat.lt_succ_self _
      · obtain ⟨i', hi', q', hcross', hresult⟩ := hfind active hactive ret.admitted stop ⟨hstop₀, hstop.2⟩ ⟨j, hj, hbad⟩
        have hsame : q' = q := hcross'.time_eq hi' hi hcross
        subst q'
        rcases hresult with hpay | ⟨P', hP', houtside⟩
        · exact Or.inl ⟨i', hi', q, hcross', Or.inl hpay⟩
        by_cases hheat : ∃ x, ret.CanInsertHeat active q x
        · obtain ⟨x, hx⟩ := hheat
          refine Or.inr ⟨insert x active, ⟨i', hi', q, hcross', x, rfl, Or.inr hx⟩,
            Finset.insert_subset (Finset.mem_union_right _ hx.1) hactive, ?_⟩
          rw [Finset.card_insert_of_notMem hx.2.1]
          exact Nat.lt_succ_self _
        have hp : ret.OutsideInputCluster active q P' := ⟨hP', houtside⟩
        obtain ⟨stop', hstop', hq, _, _, _⟩ := hcross
        have hparent := hp.exists_oneSidedParent hr ⟨hq.1, hq.2.trans_le hstop'.2⟩ hs
        exact Or.inl ⟨i', hi', q, hcross', Or.inr ⟨fun x hx => hheat ⟨x, hx⟩, P', hp, hparent,
          hparent.exists_heatQueueParent hν hmean hr (hq.2.le.trans hstop'.2) hs htail⟩⟩
    · exact (hterminal active hactive fun i hi q hq => le_of_not_gt fun h => hexcess ⟨q, hq, i, hi, h⟩).elim
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card ret.events.card
    valid done (ret.Inserts S hS) (fun _ ha => Finset.card_le_card ha) advance initial hinit
  exact ⟨history, hchain, hvalid, hlength, hdone⟩

end RegeneratedRetest

namespace RegeneratedRetest

/-- A small total allowance for two-low work leaves a crossing in at least
    one of the high-input or transport tests. -/
def HasFloorResidualExcess (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (terminal : ℝ) : Prop :=
  let M := min floor (heatInputFloor scale / 4) / 2
  ∀ (active : Register) (allowance : CellLabel → ℝ),
    (∀ i ∈ ret.cells, ∀ t ∈ Icc r s,
      |if i.1 then 0 else (ret.cellTest active (S active) (hS active) i).floorLowLowWork hu M r t| ≤ allowance i) →
    scale * (∑ i ∈ ret.cells, allowance i) ≤ terminal / 32 →
    ∃ i ∈ ret.cells, ∃ t ∈ Icc r s, ∃ transport : Bool,
      ret.tolerance / 2 < |ret.highWork M transport (ret.cellTest active (S active) (hS active) i) t|

set_option maxHeartbeats 2000000 in
/-- Quiet receiver bands leave enough room in the full signed energy
    budget to force a high-input or transport first hit in the same hull. -/
theorem exists_scaleThreshold_for_residual_crossing_of_receiver_cap
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) {terminal : ℝ} (hterminal : 0 < terminal) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff),
      s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment → ret.HasFloorResidualExcess S hS terminal →
      let M := min floor (heatInputFloor scale / 4) / 2
      (∀ t ∈ Icc r s, periodicFloorReceiverEnergy M u t ≤ ((M ^ 6)⁻¹) ^ 2) →
      let τ := ret.tolerance / 2
      ∃ registries : ∀ transport : Bool, ret.HighWorkRegistry M τ transport,
        ∀ active : Register, ∃ i ∈ ret.cells, ∃ transport : Bool, ∃ t ∈ Ioo r s,
          let work := ret.highWork M transport (ret.cellTest active (S active) (hS active) i)
          |work t| = τ ∧ (∀ v ∈ Ico r t, |work v| < τ) ∧ (registries transport).HasOneSidedParent t := by
  classical
  obtain ⟨L, hL, hallowance⟩ := exists_scaleThreshold_for_floorLowLow_peak_allowance hu hν hr
    (show 0 < terminal / 32 by positivity)
  refine ⟨max L ((2048 : ℝ) ^ 2), hL.trans (le_max_left _ _), ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret S hS
    hs hlarge hchart htail hbulk M hcap τ
  have hM : 1 ≤ M := one_le_floorReceiver_cutoff_of_large_scale ((le_max_right _ _).trans hlarge) hchart
  have hτ : 0 < τ := half_pos ret.tolerance_pos
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  let registries (transport : Bool) := Classical.choice (ret.exists_highWorkRegistry (M := M) hν hr hs hτ hpayment transport)
  refine ⟨registries, fun active => ?_⟩
  obtain ⟨allowance, _, hallow, hcost⟩ := hallowance ret active (S active) (hS active) hs
    ((le_max_left _ _).trans hlarge) hchart hcap
  obtain ⟨i, hi, stop, hstop, transport, hbad⟩ := hbulk active allowance hallow hcost
  let test := ret.cellTest active (S active) (hS active) i
  let work := ret.highWork M transport test
  have hreset : work r = 0 := by
    cases transport <;> simp [work, highWork, PeriodicRetainedTransitionTest.highInputWork,
      PeriodicRetainedTransitionTest.floorTransportResidualWork]
  have hstop₀ : r < stop := hstop.1.lt_of_ne fun heq => by
    change τ < |work stop| at hbad
    rw [← heq, hreset, abs_zero] at hbad
    exact hτ.not_gt hbad
  obtain ⟨t, ht, hhit, hfirst, hparent⟩ := (registries transport).crossing_hasOneSidedParent test hν hmean hr hs
    (zero_lt_one.trans_le hM) (fun _ hk => ret.shell_scale_ge hk) hchart htail ⟨hstop₀, hstop.2⟩ hbad
  exact ⟨i, hi, transport, t, ⟨ht.1, ht.2.trans_le hstop.2⟩, hhit, hfirst, hparent⟩

/-- The additional finite queue uses centers in the existing shell set. -/
noncomputable def admittedReceiverEvents (ret : RegeneratedRetest regs basePoint)
    (U : Finset OwnershipInputPacketIndex) (D : Finset WaveVector) (events : Register) : Register := by
  classical
  exact events.filter fun x => x.1 ⊆ bandAdmittedLabels U ret.shells D

noncomputable def receiverHull (ret : RegeneratedRetest regs basePoint) (extra active : Register) :
    ℤ → Finset (WaveVector ⊕ FloorTaylorEvent) :=
  floorTaylorCanonicalHull (ret.shells.image Int.toNat) ret.width ret.seedBase floorTaylorEventPacketSeed
    (ret.events ∪ extra) active

def receiverTraces (ret : RegeneratedRetest regs basePoint) : ℤ → (WaveVector ⊕ FloorTaylorEvent) → Set PacketPoint :=
  floorTaylorCanonicalTraceSets (ret.shells.image Int.toNat) ret.width
    (fun _ n => {(torusPoint basePoint, n)}) floorTaylorEventPacketSeed

private theorem analysisShells_subset_receiver_centers (ret : RegeneratedRetest regs basePoint) :
    ret.analysisShells ⊆ ret.shells.image Int.toNat := by
  intro k hk
  exact Finset.mem_image.mpr ⟨(k : ℤ), ret.adjacent_mem_shells hk (by omega) (by omega), Int.toNat_natCast k⟩

theorem trace_subset_receiverTrace (ret : RegeneratedRetest regs basePoint) (k : ℤ) (j : WaveVector ⊕ FloorTaylorEvent) :
    ret.traces k j ⊆ ret.receiverTraces k j := by
  cases j with
  | inl n => exact Set.Subset.rfl
  | inr x =>
    have hcenters := ret.analysisShells_subset_receiver_centers
    rintro p (⟨c, hc, h₁, h₂, hp⟩ | ⟨a, ha, b, hb, c, hc, x₁, x₂, z, hz, hnear, hp⟩)
    · exact Or.inl ⟨c, hcenters hc, h₁, h₂, hp⟩
    · exact Or.inr ⟨a, hcenters ha, b, hcenters hb, c, hcenters hc, x₁, x₂, z, hz, hnear, hp⟩

private theorem receiverHull_event_mem_of_trace (ret : RegeneratedRetest regs basePoint) {extra active : Register}
    {x : FloorTaylorEvent} (hx : x ∈ ret.events ∪ extra) (ha : x ∈ active) {k : ℤ}
    (htrace : (ret.receiverTraces k (Sum.inr x)).Nonempty) : Sum.inr x ∈ ret.receiverHull extra active k := by
  refine floorTaylorQueueHull_retains_event (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags (ret.shells.image Int.toNat) ret.width floorTaylorEventPacketSeed)
    (ret.events ∪ extra) active hx ha k ?_
  change (periodicCanonicalTrace (ret.shells.image Int.toNat) ret.width (floorTaylorEventPacketSeed x) k).Nonempty at htrace
  simp only [floorTaylorCanonicalTraceTags, if_pos htrace, Finset.mem_singleton]

theorem hull_subset_receiverHull (ret : RegeneratedRetest regs basePoint) (extra active : Register) (k : ℤ) :
    ret.hull active k ⊆ ret.receiverHull extra active k := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  intro j hj
  rcases Finset.mem_union.mp hj with hseed | htrace
  · exact Finset.mem_union_left _ hseed
  · obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp htrace
    obtain ⟨hactive, horiginal⟩ := Finset.mem_inter.mp hx
    by_cases hnonempty : (periodicCanonicalTrace ret.analysisShells ret.width (floorTaylorEventPacketSeed x) k).Nonempty
    · have heq : j = Sum.inr x := by
        simpa only [floorTaylorCanonicalTraceTags, if_pos hnonempty, Finset.mem_singleton] using hjx
      rw [heq]
      exact ret.receiverHull_event_mem_of_trace (Finset.mem_union_left _ horiginal) hactive
        (hnonempty.mono (ret.trace_subset_receiverTrace k (Sum.inr x)))
    · simp only [floorTaylorCanonicalTraceTags, if_neg hnonempty, Finset.notMem_empty] at hjx

theorem receiverHull_trace_nonempty (ret : RegeneratedRetest regs basePoint) (extra active : Register)
    (k : ℤ) (hk : k ∈ ret.shells) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ ret.receiverHull extra active k) :
    (ret.receiverTraces k j).Nonempty :=
  floorTaylorCanonicalTraceSets_nonempty ret.shells (ret.shells.image Int.toNat) ret.width ret.seedBase
    (fun _ n => {(torusPoint basePoint, n)}) (fun _ _ _ _ => Set.singleton_nonempty _)
    floorTaylorEventPacketSeed (ret.events ∪ extra) active k hk j hj

/-- The activated record itself supplies the trace of every contacted
    input mode, on each band of the retained shell set containing it. -/
theorem receiverHull_inputBand (ret : RegeneratedRetest regs basePoint) {U : Finset OwnershipInputPacketIndex}
    {D : Finset WaveVector} (hD : (0 : WaveVector) ∉ D) {events active : Register}
    {x : FloorTaylorEvent} (hx : x ∈ ret.admittedReceiverEvents U D events) (ha : x ∈ active)
    {j : OwnershipInputPacketIndex} (hj : j ∈ x.1) {n : WaveVector} (hn : n ∈ D ∩ ownershipInputPacketModes j)
    {k : ℤ} (hk : n ∈ periodicDyadicBandModes k) :
    k ∈ ret.shells ∧ Sum.inr x ∈ ret.receiverHull (ret.admittedReceiverEvents U D events) active k := by
  classical
  have hadmitted := (Finset.mem_filter.mp ((Finset.mem_filter.mp hx).2 hj)).2
  obtain ⟨hnD, hnj⟩ := Finset.mem_inter.mp hn
  have hn₀ : n ≠ 0 := fun h => hD (h ▸ hnD)
  obtain ⟨d, _, p, hp, hpd, hseed⟩ := floorTaylorEventPacketSeed_of_annular_hit hj
    (show (ownershipInputPacketModes j ∩ annularCutoffModes (frequencyMagnitude n)).Nonempty from
      ⟨n, Finset.mem_inter.mpr ⟨hnj, mem_annularCutoffModes.mpr ⟨hn₀, le_rfl⟩⟩⟩)
  have hnd : n ∈ periodicDyadicBandModes (d : ℤ) := by
    simpa only [ownershipInputPacketModes, hp, Sum.elim_inr, hpd] using hnj
  have hd := Finset.mem_image.mpr ⟨(d : ℤ), hadmitted n hn _ hnd, Int.toNat_natCast d⟩
  have h₁ : (d : ℤ) ≤ k + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show k + 2 ≤ (d : ℤ) by omega)) hk hnd
  have h₂ : k ≤ (d : ℤ) + 1 := by
    by_contra! h
    exact Finset.disjoint_left.mp (periodicDyadicBandModes_disjoint_of_gap (show (d : ℤ) + 2 ≤ k by omega)) hnd hk
  exact ⟨hadmitted n hn k hk, ret.receiverHull_event_mem_of_trace (Finset.mem_union_right _ hx) ha
    ⟨_, Or.inl ⟨d, hd, h₁, h₂, hseed⟩⟩⟩

/-- For a retained near interaction, the record's trace includes the
    output and both incident inputs on their adjacent slices. -/
theorem receiverHull_incident_traces (ret : RegeneratedRetest regs basePoint) {extra active : Register}
    {event : FloorTaylorEvent} (hevent : event ∈ extra) (hactive : event ∈ active)
    {a b c : ℕ} (ha : (a : ℤ) ∈ ret.shells) (hb : (b : ℤ) ∈ ret.shells) (hc : (c : ℤ) ∈ ret.shells)
    {x y z : PacketPoint} (hz : z ∈ floorTaylorEventPacketSeed event c)
    (hnear : periodicDyadicConvectionPhaseDistance a b c x y z < ret.width) :
    let onTrace (d : ℕ) (w : PacketPoint) := ∀ k : ℤ, (d : ℤ) ≤ k + 1 → k ≤ (d : ℤ) + 1 →
      w ∈ ret.receiverTraces k (Sum.inr event) ∧ Sum.inr event ∈ ret.receiverHull extra active k
    onTrace a x ∧ onTrace b y ∧ onTrace c z := by
  intro onTrace
  have ha' := Finset.mem_image.mpr ⟨(a : ℤ), ha, Int.toNat_natCast a⟩
  have hb' := Finset.mem_image.mpr ⟨(b : ℤ), hb, Int.toNat_natCast b⟩
  have hc' := Finset.mem_image.mpr ⟨(c : ℤ), hc, Int.toNat_natCast c⟩
  have htag {k : ℤ} {w : PacketPoint} (hw : w ∈ ret.receiverTraces k (Sum.inr event)) :
      w ∈ ret.receiverTraces k (Sum.inr event) ∧ Sum.inr event ∈ ret.receiverHull extra active k :=
    ⟨hw, ret.receiverHull_event_mem_of_trace (Finset.mem_union_right _ hevent) hactive ⟨w, hw⟩⟩
  exact ⟨fun _ h₁ h₂ => htag (Or.inr ⟨a, ha', b, hb', c, hc', x, y, z, hz, hnear, Or.inl ⟨rfl, h₁, h₂⟩⟩),
    fun _ h₁ h₂ => htag (Or.inr ⟨a, ha', b, hb', c, hc', x, y, z, hz, hnear, Or.inr ⟨rfl, h₁, h₂⟩⟩),
    fun _ h₁ h₂ => htag (Or.inl ⟨c, hc', h₁, h₂, hz⟩)⟩

theorem receiverEvent_mark_or_insert (ret : RegeneratedRetest regs basePoint) {extra active : Register}
    {x : FloorTaylorEvent} (hx : x ∈ extra) (ha : active ⊆ ret.events ∪ extra) :
    x.1 ⊆ floorTaylorQueueMarks active ∨
      insert x active ⊆ ret.events ∪ extra ∧ active.card < (insert x active).card ∧
        (floorTaylorQueueMarks active).card < (floorTaylorQueueMarks (insert x active)).card := by
  classical
  by_cases hmarked : x.1 ⊆ floorTaylorQueueMarks active
  · exact Or.inl hmarked
  · have hnot : ¬ ∀ j ∈ x.1, j ∈ floorTaylorQueueMarks active := hmarked
    push Not at hnot
    obtain ⟨j, hj, hjnew⟩ := hnot
    have hnew : x ∉ active := fun h => hjnew (Finset.mem_biUnion.mpr ⟨x, h, hj⟩)
    refine Or.inr ⟨Finset.insert_subset (Finset.mem_union_right _ hx) ha,
      Finset.card_lt_card (Finset.ssubset_insert hnew), ?_⟩
    unfold floorTaylorQueueMarks
    rw [Finset.biUnion_insert]
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, ?_⟩
    intro heq
    have hj' : j ∈ x.1 ∪ active.biUnion Prod.fst := Finset.mem_union_left _ hj
    rw [← heq] at hj'
    exact hjnew hj'

noncomputable def receiverCollar (ret : RegeneratedRetest regs basePoint) : ℤ → (WaveVector ⊕ FloorTaylorEvent) → PacketPoint → ℝ :=
  periodicDyadicTraceCollar ret.width_pos ret.receiverTraces

private theorem receiverCollar_measurable (ret : RegeneratedRetest regs basePoint) (extra active : Register)
    (k : ℤ) (hk : k ∈ ret.shells) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ ret.receiverHull extra active k) :
    Measurable (ret.receiverCollar k j) :=
  periodicTraceCollar_measurable (periodicDyadicScale_pos k) ret.width_pos
    (ret.receiverHull_trace_nonempty extra active k hk j hj)

private theorem receiverHull_extra_mono (ret : RegeneratedRetest regs basePoint) {extra extra' : Register}
    (h : extra ⊆ extra') (active : Register) (k : ℤ) :
    ret.receiverHull extra active k ⊆ ret.receiverHull extra' active k := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  intro j hj
  rcases Finset.mem_union.mp hj with hseed | htrace
  · exact Finset.mem_union_left _ hseed
  · obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp htrace
    obtain ⟨ha, he⟩ := Finset.mem_inter.mp hx
    have he' : x ∈ ret.events ∪ extra' := (Finset.mem_union.mp he).elim
      (Finset.mem_union_left _) (fun hx => Finset.mem_union_right _ (h hx))
    exact floorTaylorQueueHull_retains_event (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
      (floorTaylorCanonicalTraceTags (ret.shells.image Int.toNat) ret.width floorTaylorEventPacketSeed)
      (ret.events ∪ extra') active he' ha k hjx

def ReceiverMaskRetains (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (D : Finset WaveVector) (events more active : Register) (A : ℝ) (terminal deficit : ℝ) : Prop :=
  let receiverEvents := ret.admittedReceiverEvents U D events
  let mask := periodicPairedSoftUnionMask ret.shells (ret.receiverHull (receiverEvents ∪ more) active) ret.receiverCollar A ret.width
  ∃ ha : Measurable mask, ∃ ha₁ : ∀ z, |mask z| ≤ 1,
    (∀ j ∈ floorTaylorQueueMarks (active ∩ receiverEvents),
      let f := periodicSolenoidalSectionSignal ret.sectionModes ret.zero_notMem_sectionModes (ownershipInverseGradientPacket D j)
      16 * (∑ i : Fin 3, ∫ z, (1 - mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) ∧
    let f (i : Fin 3) := periodicModeSynthesis ret.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, s)) n i)
    terminal / 4 ≤ scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick mask ha ha₁ (f i), f i⟫_ℂ).re

/-- One amplitude retains the marked receiver inputs in the original
    section and the terminal detector throughout the finite augmented queue. -/
def ReceiverHullRetention (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (D : Finset WaveVector) (events : Register) (terminal deficit : ℝ) (more : Register := ∅) : Prop :=
  let extra := ret.admittedReceiverEvents U D events ∪ more
  ∃ A₀ ≥ (0 : ℝ), ∀ A ≥ A₀, ∀ active ⊆ ret.events ∪ extra,
    ret.ReceiverMaskRetains U D events more active A terminal deficit

set_option maxHeartbeats 2000000 in
theorem exists_receiverHull_retention (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (D : Finset WaveVector) (events : Register) (hD : (0 : WaveVector) ∉ D) (hr : 0 ≤ r) (hs : s < T)
    {terminal deficit : ℝ} (hterminal : 0 < terminal) (hdeficit : 0 < deficit)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n) (more : Register := ∅) :
    ret.ReceiverHullRetention U D events terminal deficit more := by
  classical
  let receiverEvents := ret.admittedReceiverEvents U D events
  let extra := receiverEvents ∪ more
  let allEvents := ret.events ∪ extra
  let marked (active : Register) := floorTaylorQueueMarks (active ∩ receiverEvents)
  let D' := D ∩ ret.sectionModes
  have hsection (active : Register) (j : OwnershipInputPacketIndex) (hj : j ∈ marked active)
      (n : WaveVector) (hn : n ∈ D ∩ ownershipInputPacketModes j) : n ∈ ret.sectionModes := by
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hnD, hnj⟩ := Finset.mem_inter.mp hn
    obtain ⟨k, _, d, hd, hdk, _⟩ := floorTaylorEventPacketSeed_of_annular_hit hjx
      (show (ownershipInputPacketModes j ∩ annularCutoffModes (frequencyMagnitude n)).Nonempty from
        ⟨n, Finset.mem_inter.mpr ⟨hnj, mem_annularCutoffModes.mpr ⟨fun h => hD (h ▸ hnD), le_rfl⟩⟩⟩)
    have hnk : n ∈ periodicDyadicBandModes (k : ℤ) := by
      simpa only [ownershipInputPacketModes, hd, Sum.elim_inr, hdk] using hnj
    have hk := (ret.receiverHull_inputBand hD (Finset.mem_inter.mp hx).2 (Finset.mem_inter.mp hx).1 hjx hn hnk).1
    exact Finset.mem_union_left _ (ret.band_subset_localizedModes _ hk hnk)
  have hprofile (active : Register) (j : OwnershipInputPacketIndex) (hj : j ∈ marked active) :
      ownershipInverseGradientPacket D' j = ownershipInverseGradientPacket D j := by
    funext n
    by_cases hnD : n ∈ D
    · by_cases hnj : n ∈ ownershipInputPacketModes j
      · have hnE := hsection active j hj n (Finset.mem_inter.mpr ⟨hnD, hnj⟩)
        have hn' : n ∈ D' := Finset.mem_inter.mpr ⟨hnD, hnE⟩
        unfold ownershipInverseGradientPacket
        rw [if_pos hn', if_pos hnD]
      · ext i
        by_cases hn' : n ∈ D'
        · simp only [ownershipInverseGradientPacket, if_pos hn', if_pos hnD]
        · simp only [ownershipInverseGradientPacket, if_neg hn', if_pos hnD, Pi.zero_apply,
            ownershipInputPacketFourier_eq_zero_of_notMem j n i hnj, zero_div]
    · have hn' : n ∉ D' := fun h => hnD (Finset.mem_inter.mp h).1
      simp only [ownershipInverseGradientPacket, if_neg hn', if_neg hnD]
  have hcover (active : Register) (_ : active ∈ allEvents.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ marked active) (n : WaveVector) (hn : n ∈ D' ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ ret.shells ∧ (ret.receiverHull extra active k).Nonempty := by
    obtain ⟨x, hx, hjx⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨hactive, hextra⟩ := Finset.mem_inter.mp hx
    have hnD : n ∈ D ∩ ownershipInputPacketModes j :=
      Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hn).1).1, (Finset.mem_inter.mp hn).2⟩
    obtain ⟨hk', htag⟩ := ret.receiverHull_inputBand hD hextra hactive hjx hnD hk
    exact ⟨hk', ⟨Sum.inr x, ret.receiverHull_extra_mono Finset.subset_union_left active k htag⟩⟩
  obtain ⟨Ain, hAin, hretain⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets allEvents.powerset
    ret.shells ret.sectionModes D' ret.zero_notMem_sectionModes Finset.inter_subset_right (ret.receiverHull extra)
    marked ret.receiverCollar ret.width (fun active _ => ret.receiverCollar_measurable extra active) hcover hdeficit
  let cover := ret.shells.filter fun k => (ret.seedBase k).Nonempty
  have hseedCover (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ (e.seed_shells n hn k hk)),
      n, Finset.mem_filter.mpr ⟨hn, hk⟩⟩
  have hbase (active : Register) (k : ℤ) (hk : k ∈ cover) : (ret.receiverHull extra active k).Nonempty := by
    letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
    letI : DecidableEq FloorTaylorEvent := Classical.decEq _
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨Sum.inl n, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, hn, rfl⟩)⟩
  have hreg := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.trans (e.time_mem.1.trans e.time_mem.2).le, hs⟩)
  have hseedE : seeds ⊆ ret.sectionModes := e.seeds_in_section.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨Aseed, hAseed, hkeep⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover
    hreg.1.continuous hreg.2.1 seeds (fun h => ret.zero_notMem_sectionModes (hseedE h))
    (zero_lt_one.trans_le e.scale_ge_one) hterminal hseed cover hseedCover (ret.receiverHull extra ∅) ret.receiverCollar ret.width
    (fun k hk => ret.receiverCollar_measurable extra ∅ k (Finset.mem_filter.mp hk).1) (hbase ∅)
  refine ⟨max Ain Aseed, hAin.trans (le_max_left _ _), fun A hA active ha => ?_⟩
  have ha₀ := hAin.trans ((le_max_left _ _).trans hA)
  refine ⟨periodicPairedSoftUnionMask_measurable _ _ _ _ _ (ret.receiverCollar_measurable extra active),
    periodicPairedSoftUnionMask_abs_le_one _ _ _ (L := ret.width) ha₀, ?_, ?_⟩
  · intro j hj
    have h := hretain A ((le_max_left _ _).trans hA) active (Finset.mem_powerset.mpr ha) j hj
    simpa only [hprofile active j hj] using h
  · refine hkeep ret.shells (Finset.filter_subset _ _) (ret.receiverHull extra active) (fun k _ => ?_)
      (ret.receiverCollar_measurable extra active) A ((le_max_right _ _).trans hA) ret.sectionModes
      hseedE ret.zero_notMem_sectionModes
    exact floorTaylorQueueHull_mono (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
      (floorTaylorCanonicalTraceTags (ret.shells.image Int.toNat) ret.width floorTaylorEventPacketSeed)
      allEvents (Finset.empty_subset _) k

/-- The registered receiver input has its own trace after activation.
    A new input strictly grows both the event set and the marked set. -/
def ReceiverQueueInsertion (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (D : Finset WaveVector) (events : Register) (x : FloorTaylorEvent) (terminal : ℝ) : Prop :=
  let extra := ret.admittedReceiverEvents U D events
  x ∈ extra ∧
  (∀ active ⊆ ret.events ∪ extra,
    (x.1 ⊆ floorTaylorQueueMarks active ∨
      insert x active ⊆ ret.events ∪ extra ∧ active.card < (insert x active).card ∧
        (floorTaylorQueueMarks active).card < (floorTaylorQueueMarks (insert x active)).card) ∧
    ∀ j ∈ x.1, ∀ n ∈ D ∩ ownershipInputPacketModes j, ∀ k, n ∈ periodicDyadicBandModes k →
      k ∈ ret.shells ∧ Sum.inr x ∈ ret.receiverHull extra (insert x active) k) ∧
  ∀ deficit > (0 : ℝ), ret.ReceiverHullRetention U D events terminal deficit

theorem receiverQueueInsertion_of_admitted (ret : RegeneratedRetest regs basePoint)
    {U : Finset OwnershipInputPacketIndex} {D : Finset WaveVector} {events : Register} {x : FloorTaylorEvent}
    (hx : x ∈ ret.admittedReceiverEvents U D events) (hD : (0 : WaveVector) ∉ D) (hr : 0 ≤ r) (hs : s < T)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n) :
    ret.ReceiverQueueInsertion U D events x terminal := by
  classical
  refine ⟨hx, fun active ha => ⟨ret.receiverEvent_mark_or_insert hx ha, ?_⟩, ?_⟩
  · exact fun _ hj _ hn _ hk => ret.receiverHull_inputBand hD hx (Finset.mem_insert_self _ _) hj hn hk
  · exact fun _ hdeficit => ret.exists_receiverHull_retention U D events hD hr hs hterminal hdeficit hseed

noncomputable def widenReceiverTraces (ret : RegeneratedRetest regs basePoint) (L : ℝ)
    (hL : ret.width ≤ L) : RegeneratedRetest regs basePoint :=
  { ret with width := L, width_ge_one := ret.width_ge_one.trans hL, width_ge_old := ret.width_ge_old.trans hL }

theorem sectionModes_reflect (ret : RegeneratedRetest regs basePoint) (n : WaveVector) :
    -n ∈ ret.sectionModes ↔ n ∈ ret.sectionModes := by
  have hband (k : ℕ) : -n ∈ periodicDyadicBandModes (k : ℤ) ↔ n ∈ periodicDyadicBandModes (k : ℤ) := by
    simp only [mem_periodicDyadicBandModes, frequencyMagnitude_neg]
  simp only [sectionModes, Finset.mem_union, Finset.mem_biUnion, ret.localizedModes_reflect n, hband]

noncomputable def receiverSignedSection (ret : RegeneratedRetest regs basePoint) (N : ℕ) : Finset WaveVector :=
  ret.sectionModes ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))

theorem zero_notMem_receiverSignedSection (ret : RegeneratedRetest regs basePoint) (N : ℕ) :
    (0 : WaveVector) ∉ ret.receiverSignedSection N := by
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact ret.zero_notMem_sectionModes hz
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
    exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk

theorem band_subset_sectionModes (ret : RegeneratedRetest regs basePoint) (k : ℤ) (hk : k ∈ ret.shells) :
    periodicDyadicBandModes k ⊆ ret.sectionModes :=
  (ret.band_subset_localizedModes k hk).trans Finset.subset_union_left

noncomputable def receiverSignedCount (ret : RegeneratedRetest regs basePoint) (extra : Register) : ℕ :=
  ret.shells.sup fun k => ((ret.receiverHull extra (ret.events ∪ extra) k).product (Finset.univ : Finset Bool)).card

theorem receiverSigned_card_le_count (ret : RegeneratedRetest regs basePoint) (extra active : Register)
    (k : ℤ) (hk : k ∈ ret.shells) :
    ((ret.receiverHull extra active k).product (Finset.univ : Finset Bool)).card ≤ ret.receiverSignedCount extra :=
  floorTaylorQueueHull_card_le ret.shells (fun l => (ret.seedBase l).map ⟨Sum.inl, Sum.inl_injective⟩)
    (floorTaylorCanonicalTraceTags (ret.shells.image Int.toNat) ret.width floorTaylorEventPacketSeed)
    (ret.events ∪ extra) active k hk

noncomputable def receiverSignedStage (ret : RegeneratedRetest regs basePoint) (extra active : Register)
    (A : ℝ) (hA : 0 ≤ A) (N : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range N) :
    PeriodicSignedTransitionStage ret.shells N (ret.receiverSignedSection N) where
  shells := S
  shellsBelow := fun _ hk => Finset.mem_range.mp (hS hk)
  shellsCovered := fun k hk _ hn => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hS hk, hn⟩)
  mask := periodicPairedSoftUnionMask ret.shells (ret.receiverHull extra active) ret.receiverCollar A ret.width
  maskMeasurable := periodicPairedSoftUnionMask_measurable _ _ _ _ _ (ret.receiverCollar_measurable extra active)
  maskBound := periodicPairedSoftUnionMask_abs_le_one _ _ _ (L := ret.width) hA
  maskSupported := fun _ hk _ => if_neg hk
  core := periodicTraceCore ret.shells (ret.receiverHull extra active) ret.receiverTraces ret.width
  exterior := periodicTraceExterior ret.shells (ret.receiverHull extra active) ret.receiverTraces
    ((A + Real.log (2 + A * (ret.receiverSignedCount extra : ℝ)) + 4) * ret.width)
  coreMeasurable := measurableSet_periodicTraceCore (ret.receiverHull_trace_nonempty extra active) _
  exteriorMeasurable := measurableSet_periodicTraceExterior (ret.receiverHull_trace_nonempty extra active) _

private def receiverSignedSaturation (original receiver sources records : Register)
    (labels admitted : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (power : Finset OwnershipInputPacketIndex → ℝ) (cells : Finset CellLabel) (run : Register → CellLabel → ℝ → ℝ)
    (r s τ frontier : ℝ) (pays outside : ℝ → Prop) : Prop :=
  let allEvents := original ∪ (receiver ∪ sources)
  let first (active : Register) (i : CellLabel) (q : ℝ) :=
    q ∈ Ioo r s ∧ |run active i q| = τ ∧ ∀ j ∈ cells, ∀ t ∈ Ico r q, |run active j t| < τ
  let step (active next : Register) :=
    ∃ i ∈ cells, ∃ q, first active i q ∧ ∃ x ∈ sources, x.1.Nonempty ∧
      (∀ j ∈ x.1, j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ inputs).Nonempty) ∧
      (x.2 = r ∨ x.2 ∈ Ioo r q) ∧ next = insert x active
  let done (active : Register) :=
    ∃ i ∈ cells, ∃ q, first active i q ∧
      (pays q ∨ EarlierUnadmittedInputEvent labels admitted records power inputs r frontier q ∧ outside q)
  ∀ initial ⊆ original, ∀ x ∈ receiver, ∃ history : List Register,
    let start := insert x initial
    let final := (start :: history).getLast (by simp)
    (start :: history).IsChain step ∧
      (∀ active ∈ start :: history, active ⊆ allEvents ∧ x ∈ active) ∧
      history.length ≤ allEvents.card - start.card ∧ done final

open scoped Classical in
private theorem exists_receiverSignedSaturation (original receiver records : Register)
    (labels admitted : Finset OwnershipInputPacketIndex) (inputs : Finset WaveVector)
    (power : Finset OwnershipInputPacketIndex → ℝ) (cells : Finset CellLabel) (run : Register → CellLabel → ℝ → ℝ)
    (r s τ frontier : ℝ) (pays outside : ℝ → Prop)
    (normalize : ∀ q ∈ Ioo r s, EarlierUnadmittedInputEvent labels admitted records power inputs r frontier q → outside q) :
    let sources := (floorTaylorQueueEvents labels records r frontier power).filter (fun x => x.1 ⊆ admitted)
    (∀ active ⊆ original ∪ (receiver ∪ sources), ∀ excluded : Finset OwnershipInputPacketIndex,
      ∃ i ∈ cells, ∃ q ∈ Ioo r s, |run active i q| = τ ∧ (∀ j ∈ cells, ∀ t ∈ Ico r q, |run active j t| < τ) ∧
        (pays q ∨ ∃ P ⊆ labels, P.Nonempty ∧
          (∀ j ∈ P, j ∉ floorTaylorQueueMarks active ∪ excluded ∧ (ownershipInputPacketModes j ∩ inputs).Nonempty) ∧
          (frontier ≤ power P ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records))) →
    receiverSignedSaturation original receiver sources records labels admitted inputs power cells run r s τ frontier pays outside := by
  classical
  intro sources hcross
  unfold receiverSignedSaturation
  intro allEvents first step done initial hinit x hx
  let start := insert x initial
  let valid (active : Register) := active ⊆ allEvents ∧ x ∈ active
  have hstart : valid start :=
    ⟨Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_left _ hx))
      (hinit.trans Finset.subset_union_left), Finset.mem_insert_self _ _⟩
  have advance (active : Register) (ha : valid active) :
      done active ∨ ∃ next, step active next ∧ valid next ∧ active.card < next.card := by
    obtain ⟨i, hi, q, hq, hhit, hfirst, hpays | ⟨P, hP, hne, hfresh, hrecord⟩⟩ := hcross active ha.1 ∅
    · exact Or.inl ⟨i, hi, q, ⟨hq, hhit, hfirst⟩, Or.inl hpays⟩
    have hnew (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
        j ∉ floorTaylorQueueMarks active ∧ (ownershipInputPacketModes j ∩ inputs).Nonempty :=
      ⟨fun h => (hfresh j hj).1 (Finset.mem_union_left _ h), (hfresh j hj).2⟩
    by_cases hadmit : P ⊆ admitted
    · have hevent : ∃ t : ℝ, (P, t) ∈ sources ∧ (t = r ∨ t ∈ Ioo r q) := by
        rcases hrecord with hreset | ⟨t, ht, hrec⟩
        · exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (Finset.mem_image.mpr
            ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset⟩, rfl⟩), hadmit⟩, Or.inl rfl⟩
        · exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hrec, hadmit⟩, Or.inr ht⟩
      obtain ⟨t, ht, hbefore⟩ := hevent
      have hnot : (P, t) ∉ active := fun h => by
        obtain ⟨j, hj⟩ := hne
        exact (hnew j hj).1 (Finset.mem_biUnion.mpr ⟨(P, t), h, hj⟩)
      exact Or.inr ⟨insert (P, t) active, ⟨i, hi, q, ⟨hq, hhit, hfirst⟩, (P, t), ht, hne, hnew, hbefore, rfl⟩,
        ⟨Finset.insert_subset (Finset.mem_union_right _ (Finset.mem_union_right _ ht)) ha.1,
          Finset.mem_insert_of_mem ha.2⟩, Finset.card_lt_card (Finset.ssubset_insert hnot)⟩
    · obtain ⟨i', hi', q', hq', hhit', hfirst', hpays' | ⟨P', hP', hne', hmarked', hrecord'⟩⟩ :=
        hcross active ha.1 admitted
      · exact Or.inl ⟨i', hi', q', ⟨hq', hhit', hfirst'⟩, Or.inl hpays'⟩
      · have houtside : EarlierUnadmittedInputEvent labels admitted records power inputs r frontier q' :=
          ⟨P', hP', hne', (fun j hj => (hmarked' j hj).2), hrecord',
            fun j hj hj' => (hmarked' j hj).1 (Finset.mem_union_right _ hj')⟩
        exact Or.inl ⟨i', hi', q', ⟨hq', hhit', hfirst'⟩, Or.inr ⟨houtside, normalize q' hq' houtside⟩⟩
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card allEvents.card
    valid done step (fun _ ha => Finset.card_le_card ha.1) advance start hstart
  exact ⟨history, hchain, hvalid, hlength, hdone⟩

/-- A retest on the enlarged active set. The stage keeps the inserted receiver
    inputs and the terminal energy, and uses the signed crossings of that mask. -/
def HasAugmentedReceiverStage (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (D : Finset WaveVector) (events : Register) (terminal deficit : ℝ) : Prop :=
  ∃ L : ℝ, ∃ hL : ret.width ≤ L, ∃ N : ℕ, ∃ A : ℝ, ∃ hA : 0 ≤ A,
  ∃ τ > (0 : ℝ), ∃ bound > (0 : ℝ), ∃ frontier > (0 : ℝ),
  ∃ labels : Finset OwnershipInputPacketIndex, ∃ records : Register,
    let wide := ret.widenReceiverTraces L hL
    let Ereg := wide.receiverSignedSection N
    let inputs := retainedRegistryInputModes N Ereg
    let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
    let sourceEvents := floorTaylorQueueEvents labels records r frontier power
    let receiver := wide.admittedReceiverEvents U D events
    let more := wide.admittedReceiverEvents labels inputs sourceEvents
    let extra := receiver ∪ more
    ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range N,
      let cells := periodicTransitionLabels L N
      let run (active : Register) :=
        (wide.receiverSignedStage extra active A hA N (S active) (hS active)).run
          (wide.zero_notMem_receiverSignedSection N) u r L
      (∀ active ⊆ wide.events ∪ extra,
        wide.ReceiverMaskRetains U D events more active A terminal deficit ∧
        wide.ReceiverMaskRetains labels inputs sourceEvents receiver active A terminal deficit ∧
        ∃ i ∈ cells, τ < |run active i s|) ∧
      receiverSignedSaturation wide.events receiver more records labels
        (bandAdmittedLabels labels wide.shells inputs) inputs power cells run r s τ frontier
        (fun q => ν * (τ / 2) / bound ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal)
        (fun q => OneSidedInputVelocityTest labels u r q frontier floor (B * scale) (4 * periodicDyadicScale (N : ℤ)))

set_option maxHeartbeats 5000000 in
theorem exists_augmentedReceiverStage (ret : RegeneratedRetest regs basePoint)
    (U : Finset OwnershipInputPacketIndex) (D : Finset WaveVector) (events : Register)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hD : (0 : WaveVector) ∉ D) (hr : 0 ≤ r) (hs : s < T) {terminal deficit : ℝ}
    (hterminal : 0 < terminal) (hdeficit : 0 < deficit)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) : ret.HasAugmentedReceiverStage U D events terminal deficit := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  let ε := terminal / (64 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 32 := by
    dsimp only [ε]
    rw [show scale * (terminal / (64 * scale)) = terminal / 64 by field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, _, Cdiff, _, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := WaveVector ⊕ FloorTaylorEvent) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  obtain ⟨L, _, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ ret.width)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  have hL := (le_max_right L₀ ret.width).trans hLmin
  let wide := ret.widenReceiverTraces L hL
  obtain ⟨τ, hτ, Aenergy, hAenergy, hsmall⟩ := hsmall N
  obtain ⟨bound, hbound, frontier, hfrontier, packets, records, _, hrecords, hfind⟩ :=
    hu.exists_signedTransition_crossing_registry hν hr hrs hs hτ N
  let labels := ownershipRegistryInputLabels packets
  let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
  let inputs := retainedRegistryInputModes N (wide.receiverSignedSection N)
  let sourceEvents := floorTaylorQueueEvents labels records r frontier power
  let receiver := wide.admittedReceiverEvents U D events
  let more := wide.admittedReceiverEvents labels inputs sourceEvents
  let extra := receiver ∪ more
  have hinputs : (0 : WaveVector) ∉ inputs := fun h =>
    wide.zero_notMem_receiverSignedSection N (Finset.mem_filter.mp h).1
  obtain ⟨Aretain, _, hretain⟩ := wide.exists_receiverHull_retention U D events hD hr hs hterminal hdeficit hseed more
  obtain ⟨Asource, _, hsource⟩ :=
    wide.exists_receiverHull_retention labels inputs sourceEvents hinputs hr hs hterminal hdeficit hseed receiver
  let A := max (max Aretain Asource) Aenergy
  have hA : 0 ≤ A := hAenergy.trans (le_max_right _ _)
  have hstate (active : Register) := hbudget wide.shells wide.sectionModes wide.zero_notMem_sectionModes
    wide.sectionModes_reflect wide.band_subset_sectionModes (wide.receiverHull extra active) wide.receiverTraces
    (wide.receiverHull_trace_nonempty extra active) (wide.receiverSignedCount extra) (wide.receiverSigned_card_le_count extra active)
    A L hA ((le_max_left L₀ ret.width).trans hLmin) basePoint (wide.zero_notMem_receiverSignedSection N)
  choose S hS henergy using hstate
  let cells := periodicTransitionLabels L N
  let stage (active : Register) := wide.receiverSignedStage extra active A hA N (S active) (hS active)
  let run (active : Register) := (stage active).run (wide.zero_notMem_receiverSignedSection N) u r L
  have hstates (active : Register) (hactive : active ⊆ wide.events ∪ extra) :
      wide.ReceiverMaskRetains U D events more active A terminal deficit ∧
      wide.ReceiverMaskRetains labels inputs sourceEvents receiver active A terminal deficit ∧
      ∃ i ∈ cells, τ < |run active i s| := by
    let F (i : Fin 3) (t : ℝ) :=
      periodicModeSynthesis wide.sectionModes (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
    let C := stage active
    let Q := periodicDyadicAmbientAntiWick C.mask C.maskMeasurable C.maskBound
    let energy (t : ℝ) := ∑ i : Fin 3, (⟪Q (F i t), F i t⟫_ℂ).re
    let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
      (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
    have hkept := hretain A ((le_max_left _ _).trans (le_max_left _ _)) active hactive
    have hsourceActive : active ⊆ wide.events ∪ (more ∪ receiver) := by
      rw [Finset.union_comm more receiver]
      exact hactive
    have hsourceKept := hsource A ((le_max_right _ _).trans (le_max_left _ _)) active hsourceActive
    refine ⟨hkept, hsourceKept, ?_⟩
    by_contra! hwithin
    have hmask z : 0 ≤ C.mask z :=
      (periodicPairedSoftUnionMask_bounds wide.shells (wide.receiverHull extra active) wide.receiverCollar
        (L := L) hA z).1
    have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
    have her : scale * energy r ≤ terminal / 8 :=
      (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor
        hreg.1.continuous hreg.2.1 _ wide.sectionModes wide.zero_notMem_sectionModes wide.shells
        (fun _ hk => wide.shell_scale_ge hk) C.mask C.maskMeasurable hmask C.maskBound C.maskSupported)
        hscale.le).trans hreset
    have hes : terminal / 4 ≤ scale * energy s := by
      obtain ⟨_, _, _, ht⟩ := hkept
      exact ht
    have hsmall' : scale * (error + ∑ _ ∈ cells, τ) < terminal / 32 := by
      simpa only [error, cells, mul_one, one_mul] using hsmall A (le_max_right _ _)
    let diff := periodicSpectralDerivative wide.sectionModes
    let diss := ∫ t in r..s, ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (diff j (F i t)), diff j (F i t)⟫_ℂ).re
    have hdiss : 0 ≤ diss := intervalIntegral.integral_nonneg_of_forall hrs.le (fun t =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg C.mask C.maskMeasurable
          C.maskBound hmask wide.sectionModes j (F i t))
    have hupper : energy s + ν * diss ≤ energy r + 2 * (error + ∑ _ ∈ cells, τ) :=
      ((henergy active (fun _ => τ)).1 s ⟨hrs.le, le_rfl⟩ hwithin).2
    have hupper' := mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_right (mul_nonneg hν.le hdiss)).trans hupper) hscale.le
    rw [mul_add, ← mul_assoc, mul_comm scale 2, mul_assoc] at hupper'
    linarith only [her, hes, hsmall', hupper', hterminal]
  refine ⟨L, hL, N, A, hA, τ, hτ, bound, hbound, frontier, hfrontier, labels, records, S, hS, hstates, ?_⟩
  refine exists_receiverSignedSaturation wide.events _ records labels _ inputs power cells run r s τ frontier _ _ ?_ ?_
  · rintro q hq ⟨P, hP, hne, hcontact, hrecord, hout⟩
    have hsub : bandAdmittedLabels labels e.shells inputs ⊆ bandAdmittedLabels labels wide.shells inputs := by
      intro j hj
      obtain ⟨hj', hbands⟩ := Finset.mem_filter.mp hj
      exact Finset.mem_filter.mpr ⟨hj', fun n hn k hk =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (hbands n hn k hk))⟩
    have hmissing : EarlierUnadmittedInputEvent labels (bandAdmittedLabels labels e.shells inputs)
        records power inputs r frontier q :=
      ⟨P, hP, hne, hcontact, hrecord, fun j hj hj' => hout j hj (hsub hj')⟩
    exact hu.exists_oneSided_velocity_test_of_band_exit hr hq.1 (hq.2.trans hs) hfrontier
      (mul_pos (by norm_num) (periodicDyadicScale_pos _))
      (retainedRegistryInputModes_subset_cutoff N _ (wide.zero_notMem_receiverSignedSection N))
      (fun x hx => (hrecords x hx).2.2.1) (hmissing.outside_root_band e.shell_range)
  · intro active hactive excluded
    let C := stage active
    exact hfind wide.shells C.shells C.shellsBelow _ (wide.zero_notMem_receiverSignedSection N)
      (fun k hk => (wide.band_subset_sectionModes k hk).trans Finset.subset_union_left) C.shellsCovered
      C.mask C.maskMeasurable C.maskBound C.maskSupported L C.core C.exterior C.coreMeasurable
      C.exteriorMeasurable (fun _ => τ) (fun _ _ => le_rfl) (floorTaylorQueueMarks active ∪ excluded)
      ⟨hrs, le_rfl⟩ (hstates active hactive).2.2

private noncomputable def rootReceiverHeatRadii (floor cutoff : ℝ) : Finset ℝ :=
  {8 * floor, 4 * cutoff}

private theorem rootReceiverHeatRadius_le {B scale floor cutoff R : ℝ}
    (hscale : 1 ≤ scale) (hfloor : 4 * floor ≤ scale)
    (hcutoff : cutoff ≤ 64 * max 1 B * (scale * Real.sqrt scale))
    (hR : R ∈ rootReceiverHeatRadii floor cutoff) :
    R ≤ 256 * max 1 B * scale ^ 2 := by
  have hscale₀ := zero_le_one.trans hscale
  have hsquare : scale ≤ scale ^ 2 := by
    nlinarith only [mul_nonneg hscale₀ (sub_nonneg.mpr hscale)]
  rcases Finset.mem_insert.mp hR with h | h
  · rw [h]
    have hcoeff : (2 : ℝ) ≤ 256 * max 1 B := by
      have h := le_max_left 1 B
      linarith only [h]
    exact (show 8 * floor ≤ 2 * scale by linarith only [hfloor]).trans
      ((mul_le_mul_of_nonneg_left hsquare (by norm_num)).trans
        (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)))
  · rw [Finset.mem_singleton.mp h]
    have hsqrt : Real.sqrt scale ≤ scale := (Real.sqrt_le_left hscale₀).mpr hsquare
    calc
      _ ≤ 4 * (64 * max 1 B * (scale * Real.sqrt scale)) := mul_le_mul_of_nonneg_left hcutoff (by norm_num)
      _ ≤ 4 * (64 * max 1 B * (scale * scale)) := by gcongr
      _ = _ := by ring

private noncomputable def rootReceiverHeatCharge (duration frontier R : ℝ) : ℝ :=
  ((Real.sqrt (frontier / 4) / R / 2) / 2 /
    (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt duration))) / Real.sqrt 2

private noncomputable def rootReceiverMarkedGradientLevel (duration frontier R budget : ℝ) : ℝ :=
  (rootReceiverHeatCharge duration frontier R ^ 2 / 8 / 2) / (2 * budget)

private theorem rootReceiverMarkedGradientLevel_eq_charge (duration frontier R budget : ℝ) :
    rootReceiverMarkedGradientLevel duration frontier R budget =
      rootReceiverHeatCharge duration frontier R ^ 2 / (32 * budget) := by
  simp only [rootReceiverMarkedGradientLevel, div_div]
  congr 1
  ring

private theorem rootReceiverMarkedGradientLevel_eq_transportHalfSplit (duration level R ν payment : ℝ) :
    rootReceiverMarkedGradientLevel duration (4 * level) R (1 + payment / ν) =
      transportHeatInputLevel ν duration R (Real.sqrt level / R) payment / 8 / 2 := by
  rw [rootReceiverMarkedGradientLevel_eq_charge, rootReceiverHeatCharge, transportHeatInputLevel,
    show 4 * level / 4 = level by ring,
    show 32 * (1 + payment / ν) = 2 * (1 + payment / ν) * 8 * 2 by ring]
  simp only [div_div]

private noncomputable def rootReceiverMarkedHeatRadius (ν frontier R payment : ℝ) : ℝ :=
  4 * transportHeatInputCutoff ν R (Real.sqrt (frontier / 4) / R) payment

private theorem rootReceiverMarkedHeatRadius_pos (ν frontier R payment : ℝ) :
    0 < rootReceiverMarkedHeatRadius ν frontier R payment := by
  unfold rootReceiverMarkedHeatRadius
  have h : 0 < 2 * max 1 R := mul_pos (by norm_num) (zero_lt_one.trans_le (le_max_left _ _))
  exact mul_pos (by norm_num) (h.trans_le (le_max_left _ _))

private noncomputable def rootReceiverFrontierFactor (B duration charge testConstant budget : ℝ) : ℝ :=
  charge ^ 2 / (256 * (testConstant * (16 * max 1 B) ^ 5) ^ 2 * duration * (charge / 4 + budget))

private theorem SolvesOn.rootReceiverFrontier_ge
    {T ν r s B scale charge testConstant payment : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (hscale : 1 ≤ scale) (hcharge : 0 < charge) (htest : 0 < testConstant) (hpay : 0 < payment)
    (hbudget : (dissipationMeasure T ν 0 u (Ioc r s)).toReal ≤ payment)
    (cut : ℕ) (hcut : 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ 64 * max 1 B * (scale * Real.sqrt scale)) :
    rootReceiverFrontierFactor B (T - r) charge testConstant (payment / ν) / scale ^ 22 ≤
      recurrentInputRegistryFrontier u r s (charge / 4 / scale)
        (testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 := by
  let M := testConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5
  let M₀ := testConstant * (16 * max 1 B) ^ 5
  let minimum := charge / 4 / scale
  let budget := payment / ν
  have hscale₀ := zero_lt_one.trans_le hscale
  have hM : 0 < M := mul_pos htest (pow_pos (periodicDyadicScale_pos _) 5)
  have hmin : 0 < minimum := by dsimp only [minimum]; positivity
  have hbudget₀ : 0 < budget := div_pos hpay hν
  have hlen := sub_pos.mpr hrs
  have hlenT := sub_pos.mpr (hrs.trans hs)
  have hsqrt : Real.sqrt scale ≤ scale := (Real.sqrt_le_left hscale₀.le).mpr (by
    nlinarith only [mul_nonneg hscale₀.le (sub_nonneg.mpr hscale)])
  have hcut' : periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ≤ (16 * max 1 B) * scale ^ 2 := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt hscale₀.le)
      (show 0 ≤ 64 * max 1 B by positivity)
    nlinarith only [hcut.trans h]
  have hMcap : M ≤ M₀ * scale ^ 10 := calc
    _ ≤ testConstant * ((16 * max 1 B) * scale ^ 2) ^ 5 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (periodicDyadicScale_pos _).le hcut' 5) htest.le
    _ = _ := by dsimp only [M₀]; ring
  have hminle : minimum ≤ charge / 4 := div_le_self (by positivity) hscale
  have hden : 256 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + budget) ≤
      256 * M₀ ^ 2 * (T - r) * (charge / 4 + budget) * scale ^ 22 := calc
    _ ≤ 256 * scale ^ 2 * (M₀ * scale ^ 10) ^ 2 * (T - r) * (charge / 4 + budget) := by
      have hlen' := sub_le_sub_right hs.le r
      gcongr
    _ = _ := by ring
  have hraw := div_le_div_of_nonneg_right
    (hu.le_recurrentInputRegistryFrontier_of_dissipation_le hν hr hrs.le hs hmin M hbudget) (by norm_num : (0 : ℝ) ≤ 2)
  have heq : (minimum / (2 * M * Real.sqrt (s - r))) ^ 2 / (2 * (minimum + budget)) / 2 =
      charge ^ 2 / (256 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + budget)) := by
    have hsum : 0 < minimum + budget := add_pos hmin hbudget₀
    rw [div_pow, mul_pow, Real.sq_sqrt hlen.le]
    dsimp only [minimum]
    field_simp [hscale₀.ne', hM.ne', hlen.ne', hsum.ne']
    ring
  rw [heq] at hraw
  calc
    _ = charge ^ 2 / (256 * M₀ ^ 2 * (T - r) * (charge / 4 + budget) * scale ^ 22) := by
      rw [rootReceiverFrontierFactor, div_div]
    _ ≤ charge ^ 2 / (256 * scale ^ 2 * M ^ 2 * (s - r) * (minimum + budget)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
    _ ≤ _ := hraw

private noncomputable def rootReceiverHeatAmplitudeFloor (M frontierFloor : ℝ) : ℝ :=
  Real.sqrt (frontierFloor / 4) / M

private noncomputable def rootReceiverHeatCutoffFactor (M frontierFloor ν payment : ℝ) : ℝ :=
  4 * max (2 * M) (Real.sqrt (payment * (288 * M * (5 * M) ^ 2) /
    (ν * (rootReceiverHeatAmplitudeFloor M frontierFloor / 2))))

/-- A polynomial lower bound on the receiver frontier controls the whole
    Fourier support of its regenerated heat test. -/
private theorem rootReceiverHeatCutoff_le {M frontierFloor frontier scale ν R payment : ℝ}
    (hM : 1 ≤ M) (hscale : 1 ≤ scale) (hFloor : 0 < frontierFloor)
    (hfrontier : frontierFloor / scale ^ 22 ≤ frontier) (hν : 0 < ν)
    (hR : 0 < R) (hRcap : R ≤ M * scale ^ 2) (hpay : 0 < payment) :
    4 * transportHeatInputCutoff ν R (Real.sqrt (frontier / 4) / R) payment ≤
      rootReceiverHeatCutoffFactor M frontierFloor ν payment * scale ^ 10 := by
  let X := max 1 R
  let A := Real.sqrt (frontier / 4) / R
  let a₀ := rootReceiverHeatAmplitudeFloor M frontierFloor
  let C := payment * (288 * M * (5 * M) ^ 2) / (ν * (a₀ / 2))
  have hX := le_max_left 1 R
  have hM₀ := zero_lt_one.trans_le hM
  have hscale₀ := zero_lt_one.trans_le hscale
  have hXa : X ≤ M * scale ^ 2 :=
    max_le (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hscale)) hRcap
  have ha₀ : 0 < a₀ := by dsimp only [a₀, rootReceiverHeatAmplitudeFloor]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hroot : Real.sqrt (frontierFloor / 4) / scale ^ 11 ≤ Real.sqrt (frontier / 4) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    have hfrontier₀ : 0 < frontier := (div_pos hFloor (by positivity)).trans_le hfrontier
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ frontierFloor / 4),
      Real.sq_sqrt (by positivity : 0 ≤ frontier / 4), ← pow_mul]
    change (frontierFloor / 4) / scale ^ 22 ≤ frontier / 4
    calc
      _ = (frontierFloor / scale ^ 22) / 4 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right hfrontier (by norm_num)
  have hA : a₀ / scale ^ 13 ≤ A := calc
    _ = (Real.sqrt (frontierFloor / 4) / scale ^ 11) / (M * scale ^ 2) := by
      dsimp only [a₀, rootReceiverHeatAmplitudeFloor]
      simp only [div_div]
      ring
    _ ≤ (Real.sqrt (frontierFloor / 4) / scale ^ 11) / R :=
      div_le_div_of_nonneg_left (by positivity) hR hRcap
    _ ≤ _ := div_le_div_of_nonneg_right hroot hR.le
  have hX₅ : 1 ≤ 5 * X := by linarith only [hX]
  have hXroot : Real.sqrt ((5 * X) ^ 3) ≤ (5 * X) ^ 2 := by
    apply (Real.sqrt_le_left (sq_nonneg _)).mpr
    rw [← pow_mul]
    exact pow_le_pow_right₀ hX₅ (by norm_num)
  have hbound : payment * (288 * X * Real.sqrt ((5 * X) ^ 3)) / (ν * (A / 2)) ≤ C * scale ^ 20 := calc
    _ ≤ payment * (288 * (M * scale ^ 2) * ((5 * M) * scale ^ 2) ^ 2) /
          (ν * ((a₀ / scale ^ 13) / 2)) := by
      have hX' : 5 * X ≤ (5 * M) * scale ^ 2 := by linarith only [hXa]
      have hXroot' := hXroot.trans (pow_le_pow_left₀ (by positivity : 0 ≤ 5 * X) hX' 2)
      have hpos : 0 < ν * ((a₀ / scale ^ 13) / 2) := by positivity
      gcongr
    _ = C * scale ^ 19 := by dsimp only [C]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hscale (by norm_num)) hC
  have hsqrt : Real.sqrt (payment * (288 * X * Real.sqrt ((5 * X) ^ 3)) / (ν * (A / 2))) ≤
      Real.sqrt C * scale ^ 10 := calc
    _ ≤ Real.sqrt (C * scale ^ 20) := Real.sqrt_le_sqrt hbound
    _ = _ := by rw [Real.sqrt_mul hC, show (20 : ℕ) = 10 * 2 by decide, pow_mul, Real.sqrt_sq (by positivity)]
  have hlinear : 2 * X ≤ 2 * M * scale ^ 10 := calc
    _ ≤ 2 * (M * scale ^ 2) := mul_le_mul_of_nonneg_left hXa (by norm_num)
    _ = 2 * M * scale ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hscale (by norm_num)) (by positivity)
  change 4 * max (2 * X) _ ≤ 4 * max (2 * M) (Real.sqrt C) * scale ^ 10
  rw [mul_assoc (4 : ℝ) (max (2 * M) (Real.sqrt C))]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (by norm_num : (0 : ℝ) ≤ 4)
  · exact hlinear.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact hsqrt.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

private theorem rootReceiverMarkedGradientLevel_eq {duration frontier R budget : ℝ}
    (hfrontier : 0 < frontier) (hR : 0 < R) (hduration : 0 < duration) (hbudget : 0 < budget) :
    rootReceiverMarkedGradientLevel duration frontier R budget =
      frontier / (5898240 * R ^ 2 * max 1 R * duration * budget) := by
  have hmaxR₀ : 0 < max 1 R := zero_lt_one.trans_le (le_max_left _ _)
  dsimp only [rootReceiverMarkedGradientLevel, rootReceiverHeatCharge]
  simp only [div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 360 * max 1 R),
    Real.sq_sqrt hduration.le, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    Real.sq_sqrt (by positivity : 0 ≤ frontier / 4)]
  field_simp [hR.ne', hmaxR₀.ne', hduration.ne', hbudget.ne']
  ring

/-- The omitted-gradient frontier loses at most eight powers of the root
    scale relative to the receiver frontier. -/
private theorem rootReceiverMarkedGradientLevel_ge {scale frontier R M duration budget : ℝ}
    (hscale : 64 ≤ scale) (hfrontier : 0 < frontier) (hM : 1 ≤ M)
    (hR : 0 < R) (hRcap : R ≤ M * scale ^ 2) (hduration : 0 < duration) (hbudget : 0 < budget)
    (hinputScale : 256 * 360 * M ^ 3 * duration * (1 + budget) ≤ scale) :
    frontier / scale ^ 8 ≤ rootReceiverMarkedGradientLevel duration frontier R budget := by
  have hscale₁ : 1 ≤ scale := (by norm_num : (1 : ℝ) ≤ 64).trans hscale
  have hmaxR : max 1 R ≤ M * scale ^ 2 :=
    max_le (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hscale₁)) hRcap
  let denominator := 5898240 * R ^ 2 * max 1 R * duration * budget
  have hden : denominator ≤ scale ^ 8 := calc
    _ ≤ 5898240 * (M * scale ^ 2) ^ 2 * (M * scale ^ 2) * duration * (1 + budget) := by
      dsimp only [denominator]
      have hbudget' : budget ≤ 1 + budget := le_add_of_nonneg_left zero_le_one
      gcongr
    _ = 64 * (256 * 360 * M ^ 3 * duration * (1 + budget)) * scale ^ 6 := by ring
    _ ≤ scale * scale * scale ^ 6 := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hscale hinputScale (by positivity) (zero_le_one.trans hscale₁)) (by positivity)
    _ = _ := by ring
  rw [rootReceiverMarkedGradientLevel_eq hfrontier hR hduration hbudget]
  exact div_le_div_of_nonneg_left hfrontier.le (by positivity) hden

/-- The radius and frontier bounds for the second heat test also give a
    lower bound for its retained-gradient threshold. -/
private theorem rootReceiverMarkedGradientLevel_ge_of_bounds
    {scale frontierFloor frontier R M duration budget : ℝ} {loss : ℕ}
    (hscale : 1 ≤ scale) (hM : 1 ≤ M) (hFloor : 0 < frontierFloor)
    (hfrontier : frontierFloor / scale ^ loss ≤ frontier) (hR : 0 < R) (hRcap : R ≤ M * scale ^ 10)
    (hduration : 0 < duration) (hbudget : 0 < budget) :
    frontierFloor / (5898240 * M ^ 3 * duration * budget) / scale ^ (loss + 30) ≤
      rootReceiverMarkedGradientLevel duration frontier R budget := by
  have hM₀ := zero_lt_one.trans_le hM
  have hscale₀ := zero_lt_one.trans_le hscale
  have hmaxR : max 1 R ≤ M * scale ^ 10 :=
    max_le (one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hscale)) hRcap
  let constant := 5898240 * M ^ 3 * duration * budget
  let denominator := 5898240 * R ^ 2 * max 1 R * duration * budget
  have hden : denominator ≤ constant * scale ^ 30 := calc
    _ ≤ 5898240 * (M * scale ^ 10) ^ 2 * (M * scale ^ 10) * duration * budget := by
      dsimp only [denominator]
      gcongr
    _ = _ := by dsimp only [constant]; ring
  have hf : 0 < frontier := (div_pos hFloor (pow_pos hscale₀ _)).trans_le hfrontier
  rw [rootReceiverMarkedGradientLevel_eq hf hR hduration hbudget]
  change frontierFloor / constant / scale ^ (loss + 30) ≤ frontier / denominator
  calc
    _ = (frontierFloor / scale ^ loss) / (constant * scale ^ 30) := by
      simp only [div_div, pow_add]
      congr 1
      ring
    _ ≤ frontier / (constant * scale ^ 30) := div_le_div_of_nonneg_right hfrontier (by positivity)
    _ ≤ _ := div_le_div_of_nonneg_left hf.le (by dsimp only [denominator]; positivity) hden

private abbrev RootReceiverHeatStages (hu : SolvesOn (before T) ν u₀ u p)
    (ledger s floor cutoff frontier payment : ℝ) :=
  ∀ R ∈ rootReceiverHeatRadii floor cutoff,
    TransportHeatInputRegistry hu ledger s R (Real.sqrt (frontier / 4) / R) payment

private abbrev RootReceiverMarkedHeatStages (hu : SolvesOn (before T) ν u₀ u p)
    (ledger s floor cutoff frontier payment : ℝ) :=
  ∀ R ∈ rootReceiverHeatRadii floor cutoff,
    let radius := rootReceiverMarkedHeatRadius ν frontier R payment
    let level := rootReceiverMarkedGradientLevel (T - ledger) frontier R (payment / ν)
    TransportHeatInputRegistry hu ledger s radius (Real.sqrt level / radius) payment

private def TransportHeatInputRegistry.HasEarlierHeatInput
    {ledger s R A payment : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (D : Finset WaveVector) (α t : ℝ) (accept : FloorTaylorEvent → Prop := fun _ => True) : Prop :=
  hu.HasTransportHighInputRecord D α R A ledger t payment (registry.packets : Set OwnershipSpatialSourceIndex) ∧
    ∃ child ∈ registry.records, child.1.Nonempty ∧ child.2 ∈ Ioo ledger t ∧
      (∀ n ∈ ownershipInputClusterModes child.1, α / 16 ≤ frequencyMagnitude n) ∧
      HeatInputVelocityParent u ledger child.2 (transportHeatInputCutoff ν R A payment)
        (transportHeatInputLevel ν (T - ledger) R A payment) child.1 ∧ accept child

/-- A subthreshold reset on the source band forces the earlier input to
    be a first crossing in the assigned registry. -/
private theorem SolvesOn.HasTransportHighInputRecord.exists_recordParentBefore
    {ledger s t α R A payment : ℝ} {D : Finset WaveVector}
    (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (hrecord : hu.HasTransportHighInputRecord D α R A ledger t payment
      (registry.packets : Set OwnershipSpatialSourceIndex))
    (hν : 0 < ν) (hA : 0 < A) (hpay : 0 < payment) (hledger : 0 ≤ ledger) (ht : t ≤ s) (hs : s < T)
    (hreset : ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, α / 16 ≤ frequencyMagnitude n) →
      (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
        velocityModeEnergy (fun x => u (x, ledger)) n) < transportHeatInputLevel ν (T - ledger) R A payment) :
    TransportHeatInputRegistry.HasEarlierHeatInput registry D α t := by
  obtain ⟨child, hmem, hne, htime, hband, hparent⟩ :=
    hrecord.exists_queueParentBefore registry hν hA hpay hledger ht hs
  rcases Finset.mem_union.mp hmem with hcrossing | hinherited
  · exact ⟨hrecord, child, hcrossing, hne, ⟨(registry.records_first child hcrossing).2.1.1, htime.2⟩,
      hband, hparent, trivial⟩
  · obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hinherited
    exact ((hreset P hband).not_ge hparent.2.1).elim

/-- A high-side velocity test with small inherited heat supplies a
    strictly earlier event in the assigned packet registry. -/
private theorem MarkedGradientVelocityTest.exists_heatChild
    {ledger t level R α : ℝ} {P : Finset OwnershipInputPacketIndex} {inputs : Finset WaveVector}
    (h : MarkedGradientVelocityTest P inputs u ledger t level R)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hrb : r ≤ ledger)
    (hbt : ledger < t) (ht : t ≤ s) (hs : s < T) (hlevel : 0 < level) (hα : 0 < α) (hR : 0 < R)
    (hpay : 0 < payment) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hband : ∀ n ∈ ownershipInputClusterModes P \ inputs, α ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ R)
    (hgrad : markedGradientTail P inputs u ledger ≤ level / scale ^ 24)
    (hrad : 4 * R ^ 2 ≤ α ^ 2 * (scale ^ 6) ^ 4)
    (hreset : ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, α / 16 ≤ frequencyMagnitude n) →
      (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
        velocityModeEnergy (fun x => u (x, ledger)) n) <
        transportHeatInputLevel ν (T - ledger) R (Real.sqrt level / R) payment)
    (registry : TransportHeatInputRegistry hu ledger s R (Real.sqrt level / R) payment) :
    TransportHeatInputRegistry.HasEarlierHeatInput registry (ownershipInputClusterModes P \ inputs) α t := by
  let D := ownershipInputClusterModes P \ inputs
  let A := Real.sqrt level / R
  obtain ⟨v, _, hsol, hunit, hhit, _⟩ := h
  have hb := hr.trans hrb
  have htT := ht.trans_lt hs
  have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hlevel) hR
  have hhalf : 2 * level / 2 = level := by ring
  have hpackets := hu.hasTransportHeatPackets_of_bandGradient_reset (frontier := 2 * level)
    hν hmean hb hbt htT (by positivity) hα hR hrad D
    (fun n hn => (hband n hn).1) (fun n hn => (hband n hn).2) v (fun n _ => hsol n) hunit
    (by rw [hhalf, ← pow_mul]; exact hgrad) (by rwa [hhalf])
  rw [hhalf] at hpackets
  rcases hpackets.payment_or_highInputRecord_in_registry hν hmean hα hA hb htT hpay hband
    (fun n _ => hsol n) hunit (fun hba hat => registry.extracts hba hat ht) with hpaid | hrecord
  · let μ := dissipationMeasure T ν 0 u
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger t
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hq => ⟨(hrb.trans hpackets.1).trans_lt hq.1, hq.2.trans_lt htT⟩
    exact (hpaid.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · exact SolvesOn.HasTransportHighInputRecord.exists_recordParentBefore registry hrecord hν hA hpay hb ht hs hreset

private def RootReceiverHeatFits (K : Finset ℤ) (event : FloorTaylorEvent) : Prop :=
  ∀ j ∈ event.1, ∀ n ∈ ownershipInputPacketModes j, ∀ k,
    n ∈ periodicDyadicBandModes k → k ∈ K

private noncomputable def RootReceiverMarkedHeatStages.admittedEvents
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment) (K : Finset ℤ) : Register := by
  classical
  exact ((rootReceiverHeatRadii floor cutoff).attach.biUnion fun R => (stages R R.property).records).filter
    (RootReceiverHeatFits K)

private theorem RootReceiverMarkedHeatStages.mem_admittedEvents
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment)
    {K : Finset ℤ} {R : ℝ} {hR : R ∈ rootReceiverHeatRadii floor cutoff} {event : FloorTaylorEvent}
    (hevent : event ∈ (stages R hR).records) (hfit : RootReceiverHeatFits K event) :
    event ∈ stages.admittedEvents K := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, hevent⟩, hfit⟩

private noncomputable def TransportHeatInputRegistry.splitInputCutoff
    {ledger s R A payment : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (cutoff : ℝ) : ℝ := by
  classical
  let frequencies := insert 0 ((ownershipInputClusterModes (ownershipRegistryInputLabels registry.packets)).image
    frequencyMagnitude)
  exact max (max cutoff (transportHeatInputCutoff ν R A payment))
    (frequencies.max' ⟨0, Finset.mem_insert_self _ _⟩)

private theorem TransportHeatInputRegistry.mem_splitInputCutoff
    {ledger s R A payment cutoff : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    {n : WaveVector} (hn₀ : n ≠ 0)
    (hn : n ∈ ownershipInputClusterModes (ownershipRegistryInputLabels registry.packets)) :
    n ∈ annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff) := by
  classical
  apply mem_annularCutoffModes.mpr
  refine ⟨hn₀, ?_⟩
  unfold TransportHeatInputRegistry.splitInputCutoff
  exact (Finset.le_max' _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem frequencyMagnitude hn))).trans
    (le_max_right _ _)

/-- Split admission examines the entire Fourier band of each registry label. -/
private theorem TransportHeatInputRegistry.splitEvents_fit
    {ledger s R A payment cutoff : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    {K : Finset ℤ} {event : FloorTaylorEvent}
    (hevent : event ∈ registry.splitEvents K
      (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff))) :
    RootReceiverHeatFits K event := by
  classical
  intro j hj n hnj k hk
  obtain ⟨hjLabel, hcover⟩ := Finset.mem_filter.mp (registry.splitEvents_subset_admitted hevent hj)
  have hn₀ : n ≠ 0 := fun h => periodicDyadicBandModes_zero_notMem k (h ▸ hk)
  have hn := TransportHeatInputRegistry.mem_splitInputCutoff registry (cutoff := cutoff) hn₀
    (Finset.mem_biUnion.mpr ⟨j, hjLabel, hnj⟩)
  exact hcover n (Finset.mem_inter.mpr ⟨hn, hnj⟩) k hk

/-- Signed work of the backward heat detector at the registry's input cutoff. -/
def TransportHeatSignedCutoffWork (T ν : ℝ) (u₀ : Space → Space) (u : Velocity)
    (D : Finset WaveVector) (w : WaveVector → ComplexVelocity) (α R A b t payment : ℝ) : Prop :=
  let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
  let radius := max 1 R
  let cutoff := transportHeatInputCutoff ν R A payment
  let G (τ : ℝ) (k : WaveVector) := heatFactor ν (t - physicalTime 1 t τ) k • w k
  let I := Ioc (normalizedTime 1 t a) (normalizedTime 1 t t)
  let budget := (144 * radius * Real.sqrt ((5 * radius) ^ 3) / cutoff ^ 2) *
    ((dissipationMeasure T ν 0 u (Ioc a t)).toReal / ν)
  ∃ phase : ℂ, ‖phase‖ = 1 ∧
    (phase * ∫ τ in I, normalizedConvectionPairing D 1 t u G τ).re =
      ‖∫ τ in I, normalizedConvectionPairing D 1 t u G τ‖ ∧
    A / 4 ≤ (phase * ∫ τ in I, normalizedLowInputPairing D 1 t cutoff u G τ).re ∧
    budget ≤ A / 4 ∧
    let shell := normalizedInputShellCharge D 1 t cutoff a t u G phase
    (∀ J : Finset ℕ, (∑ j ∈ J, ((2 : ℝ) ^ j) ^ 2 * shell j) ≤ budget) ∧
    Summable shell ∧ (∑' j, shell j) ≤ budget

theorem TransportHeatSignedCutoffWork.lowInputCharge
    {D : Finset WaveVector} {w : WaveVector → ComplexVelocity} {α R A b t payment : ℝ}
    (h : TransportHeatSignedCutoffWork T ν u₀ u D w α R A b t payment) :
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
    let cutoff := transportHeatInputCutoff ν R A payment
    (A / 2) / 2 ≤ ‖∫ τ in Ioc (normalizedTime 1 t a) (normalizedTime 1 t t),
      normalizedLowInputPairing D 1 t cutoff u (fun τ k => heatFactor ν (t - physicalTime 1 t τ) k • w k) τ‖ := by
  intro a cutoff
  obtain ⟨phase, hphase, _, hlow, _⟩ := h
  rw [show (A / 2) / 2 = A / 4 by ring]
  refine hlow.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq ?_))
  rw [norm_mul, hphase, one_mul]

set_option maxHeartbeats 2000000 in
theorem SolvesOn.HasTransportHeatPackets.signedCutoffWork
    {D : Finset WaveVector} {w : WaveVector → ComplexVelocity} {α R A b t payment : ℝ}
    (hpackets : hu.HasTransportHeatPackets D w α R A b t)
    (hν : 0 < ν) (hα : 0 < α) (hA : 0 < A) (hb : 0 ≤ b) (ht : t < T) (hp : 0 < payment)
    (hband : ∀ k ∈ D, α ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R)
    (hunit : (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) = 1)
    (hunpaid : let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 b t
      (dissipationMeasure T ν 0 u (Ioc a t)).toReal < payment) :
    TransportHeatSignedCutoffWork T ν u₀ u D w α R A b t payment := by
  unfold TransportHeatSignedCutoffWork
  intro a radius cutoff G I budget
  obtain ⟨hba, hat, _, hcharge, _⟩ := hpackets
  have ha : 0 ≤ a := hb.trans hba
  have hrs : a ≤ t := hat.le
  let K := Real.sqrt ((5 * radius) ^ 3)
  have hrad : 1 ≤ radius := le_max_left _ _
  have hradPos := zero_lt_one.trans_le hrad
  have hK : 0 < K := by dsimp only [K]; positivity
  have hsep : 2 * radius ≤ cutoff := le_max_left _ _
  have hcut : 0 < cutoff := (mul_pos (by norm_num : (0 : ℝ) < 2) hradPos).trans_le hsep
  have hD₀ : 0 ∉ D := by
    intro h
    have hz := (hband 0 h).1
    simp [frequencyMagnitude] at hz
    exact hα.not_ge hz
  have hDsub : D ⊆ annularCutoffModes radius := fun k hk =>
    mem_annularCutoffModes.mpr ⟨fun he => hD₀ (he ▸ hk), (hband k hk).2.trans (le_max_right 1 R)⟩
  have hD (k : WaveVector) (hk : k ∈ D) : frequencyMagnitude k ≤ radius * 1 := by
    rw [mul_one]
    exact (mem_annularCutoffModes.mp (hDsub hk)).2
  have hcard : (D.card : ℝ) ≤ (5 * radius) ^ 3 :=
    (show (D.card : ℝ) ≤ (annularCutoffModes radius).card from
      by exact_mod_cast Finset.card_le_card hDsub).trans (annularCutoffModes_card_le hrad)
  have hclock (τ : ℝ) (hτ : τ ≤ normalizedTime 1 t t) : physicalTime 1 t τ ≤ t :=
    (physicalTime_monotone 1 t hτ).trans_eq (physicalTime_normalizedTime one_ne_zero t t)
  have hcont (k : WaveVector) (_ : k ∈ D) :
      ContinuousOn (fun τ => G τ k) (Icc (normalizedTime 1 t a) (normalizedTime 1 t t)) := by
    have htime : Continuous (physicalTime 1 t) := by unfold physicalTime; fun_prop
    have hz : ContinuousOn (fun q => heatFactor ν (t - q) k • w k) (univ : Set ℝ) :=
      continuousOn_heat_weighted k continuousOn_const
    exact hz.comp htime.continuousOn (mapsTo_univ _ _)
  have hmass : ∀ᵐ τ ∂volume.restrict I, (∑ k ∈ D, ‖G τ k‖) ≤ K := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have hpower : (∑ k ∈ D, ‖G τ k‖ ^ 2) ≤ 1 := by
      rw [← hunit]
      exact sum_sq_norm_heatProfile_le_component_power hν.le (sub_nonneg.mpr (hclock τ hτ.2)) D w
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (D.card : ℝ) * (∑ k ∈ D, ‖G τ k‖ ^ 2) := by
        simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq D (fun k => ‖G τ k‖) (fun _ => (1 : ℝ))
      _ ≤ (5 * radius) ^ 3 * 1 := mul_le_mul hcard hpower (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = K ^ 2 := by rw [mul_one, Real.sq_sqrt (by positivity)]
  let F := normalizedConvectionPairing D 1 t u G
  have hpoint (q : ℝ) : F (normalizedTime 1 t q) = periodicBandPairing D (fun k => heatFactor ν (t - q) k • w k)
      (fullProjectedConvection (velocityFourierCoeff (fun x => u (x, q))) (velocityFourierCoeff (fun x => u (x, q)))) := by
    simp only [F, G, normalizedConvectionPairing, physicalTime_normalizedTime one_ne_zero]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hpull := integral_normalizedTime_pullback zero_lt_one hrs (origin := t) F
  have hfull : A / 2 ≤ ‖∫ τ in I, F τ‖ := by
    rw [show I = Ioc (normalizedTime 1 t a) (normalizedTime 1 t t) from rfl, ← hpull]
    simpa only [Complex.ofReal_one, one_pow, one_mul, hpoint] using hcharge
  let C := 288 * radius * K
  have hC : 0 < C := by dsimp only [C]; positivity
  have hcost : payment ≤ ν * (A / 2) * cutoff ^ 2 / C := by
    let target := payment * C / (ν * (A / 2))
    have htarget : 0 ≤ target := by dsimp only [target]; positivity
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg target)
      (show Real.sqrt target ≤ cutoff from le_max_right _ _) 2
    rw [Real.sq_sqrt htarget] at hsq
    apply (le_div_iff₀ hC).mpr
    exact ((div_le_iff₀ (mul_pos hν (half_pos hA))).mp hsq).trans_eq (by ring)
  have hbudget : budget ≤ A / 4 := by
    calc
      budget ≤ (144 * radius * K / cutoff ^ 2) * ((ν * (A / 2) * cutoff ^ 2 / C) / ν) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hunpaid.le.trans hcost) hν.le) (by positivity)
      _ = A / 4 := by dsimp only [C]; field_simp [hradPos.ne', hK.ne', hν.ne', hcut.ne']; ring
  have hhalf : A / 2 / 2 = A / 4 := by ring
  obtain ⟨phase, hphase, hnorming, hlowSigned, htailBudget⟩ := signedLowInputCharge_of_small_shell_payment
    (origin := t) hu hν zero_lt_one hcut hradPos.le hsep ha hrs ht 0 D hD G hcont hmass
    (half_pos hA) hfull (by simpa only [mul_one, hhalf] using hbudget)
  have hlow : A / 4 ≤ (phase * ∫ τ in I, normalizedLowInputPairing D 1 t cutoff u G τ).re := by
    simpa only [hhalf] using hlowSigned
  let shell := normalizedInputShellCharge D 1 t cutoff a t u G phase
  have htail : Summable shell ∧ (∑' j, shell j) ≤ budget := by
    simpa only [mul_one] using htailBudget
  refine ⟨phase, hphase, hnorming, hlow, hbudget, fun J => ?_, htail⟩
  simpa only [mul_one] using sum_weighted_normalizedInputShellCharge_le hu hν zero_lt_one hcut hradPos.le hsep
    ha hrs ht 0 D hD G phase hphase.le J hcont hmass

/-- The one-sided subcluster reaches its half frontier after the ledger
    and has a velocity detector supported on its complete bands. -/
private def ExteriorInputRoute
    (labels : Finset OwnershipInputPacketIndex) (ledger t frontier floor upper α radius : ℝ)
    (continueHigh : Finset OwnershipInputPacketIndex → ℝ → (WaveVector → ComplexVelocity) → Prop :=
      fun _ _ _ => True) : Prop :=
  let level := frontier / 2
  ∃ P ⊆ labels, P.Nonempty ∧ ∃ v ∈ Ioo ledger t,
    hu.ownershipInputClusterPower P v = level ∧
    (∀ z ∈ Ico ledger v, hu.ownershipInputClusterPower P z < level) ∧
    let D := ownershipInputClusterModes P
    ((∀ n ∈ D, frequencyMagnitude n < 8 * floor) ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor)
        (fun a => u (a, z.2)) z.1) ledger v (2 * floor) level P) ∨
    ((∀ n ∈ D, α ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ radius ∧ upper < 8 * frequencyMagnitude n) ∧
      ∃ w : WaveVector → ComplexVelocity, IsFourierBandVelocityTest D u ledger v level radius w ∧
        continueHigh P v w)

private abbrev ExteriorSourceHeatRoute
    (labels : Finset OwnershipInputPacketIndex) (ledger t frontier floor upper radius : ℝ)
    (follow : Finset OwnershipInputPacketIndex → ℝ → (WaveVector → ComplexVelocity) → Prop :=
      fun _ _ _ => True) : Prop :=
  ExteriorInputRoute (hu := hu) labels ledger t frontier floor upper (floor / 16) radius (fun P v w =>
    hu.HasTransportHeatPackets (ownershipInputClusterModes P) w (floor / 16) radius
      (Real.sqrt (frontier / 2) / radius) ledger v ∧ follow P v w)

private theorem SolvesOn.exteriorInputRoute_of_band_exit
    {labels : Finset OwnershipInputPacketIndex} {records : Register} {inputs : Finset WaveVector}
    {ledger t frontier lower upper α radius : ℝ}
    (hexit : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P ledger)
      inputs ledger frontier lower upper t)
    (hledger : 0 ≤ ledger) (hlt : ledger < t) (ht : t < T)
    (hfrontier : 0 < frontier) (hlower : 0 < lower) (hα : 0 < α) (hR : 0 < radius)
    (hrecords : ∀ x ∈ records, hu.ownershipInputClusterPower x.1 x.2 = frontier)
    (hband : ∀ n ∈ ownershipInputClusterModes labels, α ≤ frequencyMagnitude n ∧
      frequencyMagnitude n ≤ radius)
    (hreset : ∀ P ⊆ labels, hu.ownershipInputClusterPower P ledger < frontier / 2)
    {continueHigh : Finset OwnershipInputPacketIndex → ℝ → (WaveVector → ComplexVelocity) → Prop}
    (hcontinue : ∀ P ⊆ labels, ∀ v ∈ Ioo ledger t, ∀ w,
      (∀ n ∈ ownershipInputClusterModes P, α ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ radius) →
      IsFourierBandVelocityTest (ownershipInputClusterModes P) u ledger v (frontier / 2) radius w →
      continueHigh P v w) :
    ExteriorInputRoute (hu := hu) labels ledger t frontier lower upper α radius continueHigh := by
  obtain ⟨P, hP, hne, _, hside, hcrossing⟩ :=
    hu.exists_oneSided_input_cluster_of_band_exit hledger hlt ht hfrontier hrecords hexit
  have hlevel : 0 < frontier / 2 := half_pos hfrontier
  obtain ⟨v, hv, hhit, hfirst⟩ := hcrossing.resolve_left (not_le.mpr (hreset P hP))
  have hvT := hv.2.trans ht
  have hbandP (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
      α ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ radius := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact hband n (Finset.mem_biUnion.mpr ⟨j, hP hj, hnj⟩)
  refine ⟨P, hP, hne, v, hv, hhit, hfirst, ?_⟩
  rcases hside with hlow | hhigh
  · have hlowBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
        frequencyMagnitude n < 8 * lower := by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact hlow j hj n hnj
    have hband' (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
        frequencyMagnitude n ≤ 4 * (2 * lower) :=
      (hlowBand n hn).le.trans_eq (by ring)
    obtain ⟨w, hw⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing hledger hv.1.le hvT hlevel
      (show 0 < 4 * (2 * lower) by positivity) P hband' hhit hfirst
    have henergy := hu.ownershipInputClusterPower_le_bandGradient ⟨hledger.trans hv.1.le, hvT⟩ P
    have hparent : HeatInputVelocityParent u ledger v (2 * lower) (frontier / 2) P :=
      ⟨hband', hhit.ge.trans henergy, w, hw⟩
    have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes P := by
      intro h
      have hmin := (hbandP 0 h).1
      rw [show frequencyMagnitude (0 : WaveVector) = 0 by simp [frequencyMagnitude]] at hmin
      exact hα.not_ge hmin
    exact Or.inl ⟨hlowBand, HeatInputVelocityParent.lowFrequencyVelocity (hu := hu) hparent hledger hv.1.le hvT
      (show 4 * (2 * lower) ≤ 8 * lower by rw [show 4 * (2 * lower) = 8 * lower by ring]) hzero⟩
  · obtain ⟨w, hw⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing hledger hv.1.le hvT hlevel
      hR P (fun n hn => (hbandP n hn).2) hhit hfirst
    have htest : IsFourierBandVelocityTest (ownershipInputClusterModes P) u ledger v (frontier / 2) radius w := hw
    refine Or.inr ⟨fun n hn => ⟨(hbandP n hn).1, (hbandP n hn).2, ?_⟩,
      w, htest, hcontinue P hP v hv w hbandP htest⟩
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact hhigh j hj n hnj

private theorem SolvesOn.exteriorSourceHeatRoute_of_band_exit
    {labels : Finset OwnershipInputPacketIndex} {records : Register} {inputs : Finset WaveVector}
    {ledger t frontier lower upper radius heatScale : ℝ}
    (hexit : EarlierOutsideRootBandInputEvent labels records (fun P => hu.ownershipInputClusterPower P ledger)
      inputs ledger frontier lower upper t)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hledger : 0 ≤ ledger) (hlt : ledger < t) (ht : t < T)
    (hfrontier : 0 < frontier) (hlower : 0 < lower) (hR : 0 < radius) (hscale : 1 ≤ heatScale)
    (hrad : 4 * radius ^ 2 ≤ (lower / 16) ^ 2 * heatScale ^ 4)
    (hrecords : ∀ x ∈ records, hu.ownershipInputClusterPower x.1 x.2 = frontier)
    (hband : ∀ n ∈ ownershipInputClusterModes labels, lower / 16 ≤ frequencyMagnitude n ∧
      frequencyMagnitude n ≤ radius)
    (hreset : ∀ P ⊆ labels, (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
      velocityModeEnergy (fun x => u (x, ledger)) n) < (frontier / 2) / heatScale ^ 4) :
    ExteriorSourceHeatRoute (hu := hu) labels ledger t frontier lower upper radius := by
  have hα : 0 < lower / 16 := div_pos hlower (by norm_num)
  refine SolvesOn.exteriorInputRoute_of_band_exit hexit hledger hlt ht hfrontier hlower hα hR hrecords hband
    (fun P hP => (hu.ownershipInputClusterPower_le_bandGradient ⟨hledger, hlt.trans ht⟩ P).trans_lt
      ((hreset P hP).trans_le (div_le_self (half_pos hfrontier).le (one_le_pow₀ hscale)))) ?_
  exact fun P hP _ hv _ hbandP htest => ⟨htest.hasTransportHeatPackets hu hν hmean hledger hv.1
    (hv.2.trans ht) (half_pos hfrontier) hα hR hrad hbandP (hreset P hP).le, trivial⟩

open scoped Classical in
/-- A split record preserves the charge of a subcluster of the recovered
    input. A settled subcluster is covered by the marks or supplies an
    exterior test on one side of the root band. -/
private def TransportHeatInputRegistry.SettledSourceSplit
    {ledger s R A payment : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (K : Finset ℤ) (floor upper cutoff t : ℝ) (marked : Finset OwnershipInputPacketIndex)
    (child : FloorTaylorEvent) (describeExterior : Finset OwnershipInputPacketIndex → Prop) : Prop :=
  let labels := ownershipRegistryInputLabels registry.packets
  let splitCutoff := TransportHeatInputRegistry.splitInputCutoff registry cutoff
  let D := annularCutoffModes splitCutoff
  let frontier := transportHeatInputLevel ν (T - ledger) R A payment / 8
  let admitted := bandAdmittedLabels labels K D
  let inside := child.1 ∩ admitted
  ∃ x ∈ registry.splitRecords, x.1.Nonempty ∧ x.1 ⊆ child.1 ∧ x.2 ∈ Ioc ledger child.2 ∧
    hu.ownershipInputClusterPower (inside \ (inside ∩ marked)) child.2 < frontier ∧
    ((RootReceiverHeatFits K x ∧ x.1 ⊆ marked ∧
        hu.ownershipInputClusterPower (child.1 \ inside) child.2 < frontier) ∨
      (∀ j ∈ x.1, j ∉ admitted) ∧
        EarlierOutsideRootBandInputEvent x.1 registry.splitRecords
          (fun P => hu.ownershipInputClusterPower P ledger) D ledger frontier floor upper t ∧
         describeExterior x.1)

private abbrev TransportHeatInputRegistry.SettledSourceHeatSplit
    {ledger s R A payment : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (K : Finset ℤ) (floor upper cutoff t : ℝ) (marked : Finset OwnershipInputPacketIndex)
    (child : FloorTaylorEvent)
    (follow : Finset OwnershipInputPacketIndex → ℝ → (WaveVector → ComplexVelocity) → Prop :=
      fun _ _ _ => True) : Prop :=
  TransportHeatInputRegistry.SettledSourceSplit registry K floor upper cutoff t marked child (fun labels =>
    ExteriorSourceHeatRoute (hu := hu) labels ledger t (transportHeatInputLevel ν (T - ledger) R A payment / 8)
      floor upper (4 * transportHeatInputCutoff ν R A payment) follow)

private abbrev TransportHeatInputRegistry.SettledSourceVelocitySplit
    {ledger s R A payment : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (K : Finset ℤ) (floor upper cutoff t α : ℝ) (marked : Finset OwnershipInputPacketIndex)
    (child : FloorTaylorEvent) : Prop :=
  TransportHeatInputRegistry.SettledSourceSplit registry K floor upper cutoff t marked child (fun labels =>
    ExteriorInputRoute (hu := hu) labels ledger t (transportHeatInputLevel ν (T - ledger) R A payment / 8)
      floor upper α (4 * transportHeatInputCutoff ν R A payment))

/-- Partition the actual input power at its recorded hit. A subcluster
    carrying the split frontier has its own earlier record and is either
    covered, newly admissible, or wholly exterior. -/
private theorem TransportHeatInputRegistry.splitRecordedSourceCrossing
    {ledger s R A payment t : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (K : Finset ℤ) (floor upper cutoff : ℝ) (active : Register)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (hlevel : 0 < transportHeatInputLevel ν (T - ledger) R A payment) {child : FloorTaylorEvent}
    (hchild : child ∈ registry.records) (htime : child.2 ∈ Ioo ledger t)
    (hresetPower : ∀ P ⊆ child.1, hu.ownershipInputClusterPower P ledger <
      transportHeatInputLevel ν (T - ledger) R A payment / 8)
    {describeExterior : Finset OwnershipInputPacketIndex → Prop}
    (hdescribe : ∀ P ⊆ child.1, EarlierOutsideRootBandInputEvent P registry.splitRecords
      (fun Q => hu.ownershipInputClusterPower Q ledger)
      (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)) ledger
      (transportHeatInputLevel ν (T - ledger) R A payment / 8) floor upper t → describeExterior P) :
    TransportHeatInputRegistry.SettledSourceSplit registry K floor upper cutoff t
      (floorTaylorQueueMarks active) child describeExterior ∨
    ∃ x ∈ registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)),
      x ∉ active ∧ x.2 ∈ Ioc ledger child.2 := by
  classical
  let labels := ownershipRegistryInputLabels registry.packets
  let splitCutoff := TransportHeatInputRegistry.splitInputCutoff registry cutoff
  let D := annularCutoffModes splitCutoff
  let admitted := bandAdmittedLabels labels K D
  let frontier := transportHeatInputLevel ν (T - ledger) R A payment / 8
  let marked := floorTaylorQueueMarks active
  let inside := child.1 ∩ admitted
  let covered := inside ∩ marked
  let fresh := inside \ covered
  let outside := child.1 \ inside
  let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P child.2
  have hfrontier : 0 < frontier := div_pos hlevel (by norm_num)
  obtain ⟨hlabels, hchildTime, hpower, _⟩ := registry.records_first child hchild
  have hinside : inside ⊆ child.1 := Finset.inter_subset_left
  have hcovered : covered ⊆ inside := Finset.inter_subset_left
  have hfresh : fresh ⊆ inside := Finset.sdiff_subset
  have houtside : outside ⊆ child.1 := Finset.sdiff_subset
  have hsplit : power outside + power inside = power child.1 := Finset.sum_sdiff hinside
  have hmarks : power fresh + power covered = power inside := Finset.sum_sdiff hcovered
  have hevent {P : Finset OwnershipInputPacketIndex} (hP : P ⊆ child.1) (hcharge : frontier ≤ power P) :
      P.Nonempty ∧ ∃ v ∈ Ioc ledger child.2, (P, v) ∈ registry.splitRecords := by
    refine ⟨?_, registry.splitRecord_of P (hP.trans hlabels) child.2 hchildTime (hresetPower P hP) hcharge⟩
    by_contra! h
    change frontier ≤ hu.ownershipInputClusterPower P child.2 at hcharge
    rw [h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hcharge
    exact hfrontier.not_ge hcharge
  have hqueue {P : Finset OwnershipInputPacketIndex} {v : ℝ}
      (hP : P ⊆ inside) (hv : (P, v) ∈ registry.splitRecords) :
      (P, v) ∈ registry.splitEvents K D :=
    Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, hP.trans Finset.inter_subset_right⟩)
  by_cases hfreshPower : frontier ≤ power fresh
  · obtain ⟨hne, v, hv, hrec⟩ := hevent (hfresh.trans hinside) hfreshPower
    refine Or.inr ⟨(fresh, v), hqueue hfresh hrec, ?_, hv⟩
    intro hactive
    obtain ⟨j, hj⟩ := hne
    exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr
      ⟨hfresh hj, Finset.mem_biUnion.mpr ⟨(fresh, v), hactive, hj⟩⟩)
  · by_cases houtsidePower : frontier ≤ power outside
    · obtain ⟨hne, v, hv, hrec⟩ := hevent houtside houtsidePower
      have hnotAdmitted {j : OwnershipInputPacketIndex} (hj : j ∈ outside) : j ∉ admitted :=
        fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mpr ⟨houtside hj, h⟩)
      have hcontact (j : OwnershipInputPacketIndex) (hj : j ∈ outside) :
          (ownershipInputPacketModes j ∩ D).Nonempty := by
        by_contra h
        apply hnotAdmitted hj
        refine Finset.mem_filter.mpr ⟨hlabels (houtside hj), ?_⟩
        intro n hn
        exact (h ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).2, (Finset.mem_inter.mp hn).1⟩⟩).elim
      have hmissing : EarlierUnadmittedInputEvent outside (bandAdmittedLabels outside K D) registry.splitRecords
          (fun P => hu.ownershipInputClusterPower P ledger) D ledger frontier t := by
        refine ⟨outside, Finset.Subset.rfl, hne, hcontact,
          Or.inr ⟨v, ⟨hv.1, hv.2.trans_lt htime.2⟩, hrec⟩, ?_⟩
        intro j hj hjAdmitted
        exact hnotAdmitted hj (Finset.mem_filter.mpr ⟨hlabels (houtside hj), (Finset.mem_filter.mp hjAdmitted).2⟩)
      have hexit := hmissing.outside_root_band hK
      exact Or.inl ⟨(outside, v), hrec, hne, houtside, hv, lt_of_not_ge hfreshPower,
        Or.inr ⟨fun _ hj => hnotAdmitted hj, hexit, hdescribe outside houtside hexit⟩⟩
    · have hcoveredPower : frontier ≤ power covered := by
        have htotal : power child.1 = 8 * frontier := by
          dsimp only [power, frontier]
          rw [hpower]
          ring
        linarith only [htotal, hsplit, hmarks, hfrontier, lt_of_not_ge houtsidePower, lt_of_not_ge hfreshPower]
      obtain ⟨hne, v, hv, hrec⟩ := hevent (hcovered.trans hinside) hcoveredPower
      exact Or.inl ⟨(covered, v), hrec, hne, hcovered.trans hinside, hv, lt_of_not_ge hfreshPower, Or.inl
        ⟨TransportHeatInputRegistry.splitEvents_fit registry (hqueue hcovered hrec),
          Finset.inter_subset_right, lt_of_not_ge houtsidePower⟩⟩

private theorem TransportHeatInputRegistry.splitSourceCrossing
    {ledger s R A payment t : ℝ} (registry : TransportHeatInputRegistry hu ledger s R A payment)
    (K : Finset ℤ) (floor upper cutoff : ℝ) (active : Register)
    (hK : ∀ k : ℤ, k ∈ K ↔ 0 < k ∧ floor ≤ periodicDyadicScale k ∧ 4 * periodicDyadicScale k ≤ upper)
    (hfloor : 0 < floor) (hlevel : 0 < transportHeatInputLevel ν (T - ledger) R A payment)
    (hledger : 0 ≤ ledger) (ht : t ≤ s) (hs : s < T) {child : FloorTaylorEvent}
    (hchild : child ∈ registry.records) (htime : child.2 ∈ Ioo ledger t)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) {heatScale : ℝ} (hscale : 1 ≤ heatScale)
    (hR : 0 < 4 * transportHeatInputCutoff ν R A payment)
    (hrad : 4 * (4 * transportHeatInputCutoff ν R A payment) ^ 2 ≤ (floor / 16) ^ 2 * heatScale ^ 4)
    (hband : ∀ n ∈ ownershipInputClusterModes child.1, floor / 16 ≤ frequencyMagnitude n ∧
      frequencyMagnitude n ≤ 4 * transportHeatInputCutoff ν R A payment)
    (hreset : ∀ P ⊆ child.1, (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
      velocityModeEnergy (fun x => u (x, ledger)) n) <
      (transportHeatInputLevel ν (T - ledger) R A payment / 8 / 2) / heatScale ^ 4) :
    TransportHeatInputRegistry.SettledSourceHeatSplit registry K floor upper cutoff t
      (floorTaylorQueueMarks active) child ∨
    ∃ x ∈ registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)),
      x ∉ active ∧ x.2 ∈ Ioc ledger child.2 := by
  have hfrontier := div_pos hlevel (show (0 : ℝ) < 8 by norm_num)
  have hlt := htime.1.trans htime.2
  have htT := ht.trans_lt hs
  refine TransportHeatInputRegistry.splitRecordedSourceCrossing registry K floor upper cutoff active hK hlevel
    hchild htime (fun P hP => (hu.ownershipInputClusterPower_le_bandGradient ⟨hledger, hlt.trans htT⟩ P).trans_lt
      ((hreset P hP).trans_le ((div_le_self (half_pos hfrontier).le (one_le_pow₀ hscale)).trans
        (half_le_self hfrontier.le)))) ?_
  intro P hP hexit
  refine SolvesOn.exteriorSourceHeatRoute_of_band_exit hexit hν hmean hledger hlt htT hfrontier hfloor hR hscale hrad
    (fun y hy => (registry.splitRecords_first y hy).2.2.1) ?_ (fun Q hQ => hreset Q (hQ.trans hP))
  intro n hn
  obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
  exact hband n (Finset.mem_biUnion.mpr ⟨j, hP hj, hnj⟩)

/-- The retained hit and its backward heat bundle use the same unit test.
    An exterior heat route keeps the signed work of its own unit test. -/
private def PeriodicRetainedTransitionTest.HasEarlierMaskHeatInput
    {ledger s a t α R level payment : ℝ} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (test : PeriodicRetainedTransitionTest K N E L) (cutoff : ℝ) (marked : Finset OwnershipInputPacketIndex) : Prop :=
  let D := K.biUnion periodicDyadicBandModes
  let A := Real.sqrt level / R
  let exteriorRadius := 4 * transportHeatInputCutoff ν R A payment
  let exteriorLevel := transportHeatInputLevel ν (T - ledger) R A payment / 8 / 2
  ∃ q ∈ Ioo a t, level < test.maskGradientPower u q ∧
    ∃ v ∈ Ioo ledger q, test.maskGradientPower u v = level ∧
      (∀ z ∈ Ico ledger v, test.maskGradientPower u z < level) ∧
      ∃ w : WaveVector → ComplexVelocity, IsFourierBandVelocityTest D u ledger v level R w ∧
        hu.HasTransportHeatPackets D w α R A ledger v ∧
        ∃ registry : TransportHeatInputRegistry hu ledger s R A payment,
          ∃ exteriorRegistry : TransportHeatInputRegistry hu ledger s exteriorRadius
            (Real.sqrt exteriorLevel / exteriorRadius) payment,
          TransportHeatInputRegistry.HasEarlierHeatInput registry D α v (fun child =>
            TransportHeatInputRegistry.SettledSourceHeatSplit registry K α R cutoff v marked child (fun P y z =>
              TransportHeatSignedCutoffWork T ν u₀ u (ownershipInputClusterModes P) z (α / 16) exteriorRadius
                (Real.sqrt exteriorLevel / exteriorRadius) ledger y payment ∧
              TransportHeatInputRegistry.HasEarlierHeatInput exteriorRegistry (ownershipInputClusterModes P)
                (α / 16) y (TransportHeatInputRegistry.SettledSourceVelocitySplit exteriorRegistry K α R cutoff y
                  ((α / 16) / 16) marked)))

private noncomputable def RootReceiverMarkedHeatStages.splitEvents
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment) (K : Finset ℤ) : Register := by
  classical
  exact (rootReceiverHeatRadii floor cutoff).attach.biUnion fun R =>
    let registry := stages R R.property
    registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff))

private theorem RootReceiverMarkedHeatStages.splitEvents_fit
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment) {K : Finset ℤ}
    {event : FloorTaylorEvent} (hevent : event ∈ stages.splitEvents K) : RootReceiverHeatFits K event := by
  classical
  obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp hevent
  exact TransportHeatInputRegistry.splitEvents_fit (stages R R.property) hR

private noncomputable def RootReceiverHeatStages.admittedRecords
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment) (K : Finset ℤ) : Register := by
  classical
  exact ((rootReceiverHeatRadii floor cutoff).attach.biUnion fun R => (stages R R.property).records).filter
    (RootReceiverHeatFits K)

private theorem RootReceiverHeatStages.mem_admittedRecords
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment)
    {K : Finset ℤ} {R : ℝ} {hR : R ∈ rootReceiverHeatRadii floor cutoff} {event : FloorTaylorEvent}
    (hevent : event ∈ (stages R hR).records) (hfit : RootReceiverHeatFits K event) :
    event ∈ stages.admittedRecords K := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, hevent⟩, hfit⟩

private noncomputable def RootReceiverHeatStages.spatialPairs
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment) : Finset OwnershipSpatialSourceIndex := by
  classical
  exact (rootReceiverHeatRadii floor cutoff).attach.biUnion fun R => (stages R R.property).packets

private noncomputable def RootReceiverHeatStages.splitEvents
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment) (K : Finset ℤ) : Register := by
  classical
  exact (rootReceiverHeatRadii floor cutoff).attach.biUnion fun R =>
    let registry := stages R R.property
    registry.splitEvents K
      (annularCutoffModes (max cutoff (transportHeatInputCutoff ν R (Real.sqrt (frontier / 4) / R) payment))) ∪
    registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff))

private theorem RootReceiverHeatStages.splitEvents_cover
    {ledger s floor cutoff frontier payment : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment) {K : Finset ℤ} {y : FloorTaylorEvent}
    (hy : y ∈ stages.splitEvents K) {j : OwnershipInputPacketIndex} (hj : j ∈ y.1)
    {n : WaveVector} (hn : n ∈ annularCutoffModes cutoff) (hnj : n ∈ ownershipInputPacketModes j)
    {k : ℤ} (hk : n ∈ periodicDyadicBandModes k) : k ∈ K := by
  classical
  obtain ⟨R, _, hR⟩ := Finset.mem_biUnion.mp hy
  rcases Finset.mem_union.mp hR with hpartial | hcomplete
  · obtain ⟨hzero, hfreq⟩ := mem_annularCutoffModes.mp hn
    exact (Finset.mem_filter.mp ((stages R R.property).splitEvents_subset_admitted hpartial hj)).2
      n (Finset.mem_inter.mpr ⟨mem_annularCutoffModes.mpr ⟨hzero, hfreq.trans (le_max_left _ _)⟩, hnj⟩) k hk
  · exact TransportHeatInputRegistry.splitEvents_fit (stages R R.property) hcomplete j hj n hnj k hk

open scoped Classical in
private def TransportHeatInputRegistry.SplitResolution
    {ledger s R A payment : ℝ} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (registry : TransportHeatInputRegistry hu ledger s R A payment) (α floor upper cutoff t : ℝ)
    (D : Finset WaveVector) (marked : Finset OwnershipInputPacketIndex)
    (test : PeriodicRetainedTransitionTest K N E L) (inputs : Finset WaveVector) (cap : ℝ) : Prop :=
  let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger t
  let heatCutoff := transportHeatInputCutoff ν R A payment
  let splitCutoff := TransportHeatInputRegistry.splitInputCutoff registry cutoff
  let labels := ownershipRegistryInputLabels registry.packets
  let level := transportHeatInputLevel ν (T - ledger) R A payment / 8
  let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt (T - ledger)))) / Real.sqrt 2
  (∃ Q : Finset OwnershipInteractionPacketIndex,
    let charged := ownershipRegistryInputLabels (Q.image Prod.snd)
    (∀ z ∈ Q, z.2 ∈ ownershipMarkedInputPairs registry.packets marked ∧
      z.2.MeetsConvectionSupport (annularCutoffModes heatCutoff) D) ∧
    d ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
      normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2 ∧
    d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower charged q ^ 2) ∧
    ownershipInputClusterModes charged ⊆ inputs ∧
    d ^ 2 / 4 ≤ cap * (2 * test.maskDissipation u a t) ∧
    PeriodicRetainedTransitionTest.HasEarlierMaskHeatInput (hu := hu) (ledger := ledger) (s := s) (a := a) (t := t)
      (α := floor) (R := upper) (level := d ^ 2 / (32 * (payment / ν))) (payment := payment) test cutoff marked ∧
    ν * d ^ 2 / (8 * cap) ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal) ∨
  EarlierOutsideRootBandInputEvent labels registry.splitRecords (fun P => hu.ownershipInputClusterPower P ledger)
    (annularCutoffModes splitCutoff) ledger level floor upper t ∧
  OneSidedInputVelocityTest labels u ledger t level floor upper splitCutoff

open scoped Classical in
/-- A marked heat bundle gives masked dissipation and an earlier source
    from the retained gradient, or an earlier crossing of the omitted gradient.
    A split bundle gives a detector on one side of the root band. -/
def RootReceiverHeatStages.MarkedChargeOrOutside
    {ledger s floor cutoff frontier payment : ℝ} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment)
    (next : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment) {R : ℝ}
    (hR : R ∈ rootReceiverHeatRadii floor cutoff) (α upper t : ℝ) (D : Finset WaveVector)
    (marked : Finset OwnershipInputPacketIndex) (test : PeriodicRetainedTransitionTest K N E L)
    (inputs : Finset WaveVector) (cap scale : ℝ) : Prop :=
  let A := Real.sqrt (frontier / 4) / R
  let stage := stages R hR
  let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger t
  let heatCutoff := transportHeatInputCutoff ν R A payment
  let splitCutoff := max cutoff heatCutoff
  let labels := ownershipRegistryInputLabels stage.packets
  let threshold := transportHeatInputLevel ν (T - ledger) R A payment / 8
  let d := rootReceiverHeatCharge (T - ledger) frontier R
  (∃ Q : Finset OwnershipInteractionPacketIndex,
    let chargedInputs := ownershipRegistryInputLabels (Q.image Prod.snd)
    (∀ z ∈ Q, z.2 ∈ ownershipMarkedInputPairs stage.packets marked ∧
      z.2.MeetsConvectionSupport (annularCutoffModes heatCutoff) D) ∧
    d ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
      normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2 ∧
    d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower chargedInputs q ^ 2) ∧
    d ^ 2 / 4 ≤ cap * (2 * test.maskDissipation u a t) +
      (∫ q in Ioc a t, hu.ownershipInputClusterPower chargedInputs q * markedGradientTail chargedInputs inputs u q) ∧
    ((d ^ 2 / 8 ≤ cap * (2 * test.maskDissipation u a t) ∧
        PeriodicRetainedTransitionTest.HasEarlierMaskHeatInput (hu := hu) (ledger := ledger) (s := s) (a := a) (t := t)
          (α := floor) (R := upper) (level := d ^ 2 / (32 * (payment / ν))) (payment := payment) test cutoff marked) ∨
      (∀ n ∈ ownershipInputClusterModes chargedInputs \ inputs, ∀ k ∈ K, n ∉ periodicDyadicBandModes k) ∧
      ∃ low : Bool,
        let sideCut := markedGradientSideCut labels inputs floor low
        let radius := if low then 4 * floor else rootReceiverMarkedHeatRadius ν frontier R payment
        let level := rootReceiverMarkedGradientLevel (T - ledger) frontier R (payment / ν)
        let modes := ownershipInputClusterModes chargedInputs \ sideCut
        modes ⊆ annularCutoffModes radius ∧
        (∀ n ∈ modes, if low then frequencyMagnitude n < 4 * floor else upper < 4 * frequencyMagnitude n) ∧
        (low = false → markedGradientTail chargedInputs sideCut u ledger < level / scale ^ 24) ∧
        ∃ v ∈ Ico ledger t,
          ((low = true ∧ v = ledger ∧ level ≤ markedGradientTail chargedInputs sideCut u ledger) ∨
            (chargedInputs, v) ∈ markedGradientCrossingRecords labels sideCut u ledger s level) ∧
          MarkedGradientVelocityTest chargedInputs sideCut
            (if low then fun z => periodicLowFrequencyVelocity radius (fun x => u (x, z.2)) z.1 else u)
            ledger v level radius ∧
          (low = false →
            let registry := next R hR
            TransportHeatInputRegistry.HasEarlierHeatInput registry modes (upper / 4) v (fun child =>
              (RootReceiverHeatFits K child ∧ child.1 ⊆ marked) ∨
              (¬ RootReceiverHeatFits K child ∧
                TransportHeatInputRegistry.SplitResolution registry (upper / 4) floor upper cutoff v
                  modes marked test inputs cap))))) ∨
  EarlierOutsideRootBandInputEvent labels stage.splitRecords (fun P => hu.ownershipInputClusterPower P ledger)
    (annularCutoffModes splitCutoff) ledger threshold floor upper t ∧
  OneSidedInputVelocityTest labels u ledger t threshold floor upper splitCutoff

/-- A settled heat test also supplies a split that marks only complete
    packet bands. Its exterior and marked outcomes retain their charges. -/
private def RootReceiverHeatStages.CompleteResolution
    {ledger s floor cutoff frontier payment : ℝ} {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
    (stages : RootReceiverHeatStages hu ledger s floor cutoff frontier payment)
    (next : RootReceiverMarkedHeatStages hu ledger s floor cutoff frontier payment) {R : ℝ}
    (hR : R ∈ rootReceiverHeatRadii floor cutoff) (α upper t : ℝ) (D : Finset WaveVector)
    (marked : Finset OwnershipInputPacketIndex) (test : PeriodicRetainedTransitionTest K N E L)
    (inputs : Finset WaveVector) (cap scale : ℝ) : Prop :=
  stages.MarkedChargeOrOutside next hR α upper t D marked test inputs cap scale ∧
  TransportHeatInputRegistry.SplitResolution (stages R hR) α floor upper cutoff t D marked test inputs cap

/-- The high detector uses the registry assigned to its radius before the
    active set changes. The low detector stays in the drift. -/
def RootReceiverOrderedParent (_ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (frontier cutoff q : ℝ) (stages : RootReceiverHeatStages hu (max b r) s floor cutoff frontier payment)
    (accept : ∀ R ∈ rootReceiverHeatRadii floor cutoff, ℝ → Finset WaveVector → FloorTaylorEvent → Prop) : Prop :=
  let α := Real.sqrt scale / 16
  let ledger := max b r
  ∃ P ⊆ U, P.Nonempty ∧ ∃ t ∈ Ico r q,
    let level := frontier / 4
    let D := ownershipInputClusterModes P
    ((t = r ∨ hu.ownershipInputClusterPower P t = level ∧
        ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < level) ∧
      HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor) (fun a => u (a, z.2)) z.1)
        r t α level P) ∨
    (ledger < t ∧ hu.ownershipInputClusterPower P t = level ∧
      (∀ a ∈ Ico ledger t, hu.ownershipInputClusterPower P a < level) ∧
      ∃ R > (0 : ℝ), ∃ hR : R ∈ rootReceiverHeatRadii floor cutoff,
        (∀ n ∈ D, α ≤ frequencyMagnitude n) ∧ HeatInputVelocityParent u r t (R / 4) level P ∧
        let A := Real.sqrt level / R
        let inputCutoff := transportHeatInputCutoff ν R A payment
        let inputLevel := transportHeatInputLevel ν (T - ledger) R A payment
        ∃ event ∈ (stages R hR).records, event.1.Nonempty ∧ event.2 ∈ Ioo ledger t ∧
          (∀ n ∈ ownershipInputClusterModes event.1, α / 16 ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u ledger event.2 inputCutoff inputLevel event.1 ∧
          hu.HasTransportHighInputRecord D α R A ledger t payment ((stages R hR).packets : Set OwnershipSpatialSourceIndex) ∧
          accept R hR t D event)

/-- An outside parent is retained in the low drift, or crosses after the
    ledger with a reset gradient small enough for its heat test. -/
def RootReceiverDatedParent (_ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex)
    (frontier cutoff q : ℝ) : Prop :=
  let α := Real.sqrt scale / 16
  let ledger := max b r
  ∃ P ⊆ U, P.Nonempty ∧
    ∃ t ∈ Ico r q,
      let level := frontier / 4
      let D := ownershipInputClusterModes P
      ((t = r ∨ hu.ownershipInputClusterPower P t = level ∧
          ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < level) ∧
        HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (8 * floor) (fun a => u (a, z.2)) z.1)
          r t α level P) ∨
      (ledger < t ∧ hu.ownershipInputClusterPower P t = level ∧
        (∀ a ∈ Ico ledger t, hu.ownershipInputClusterPower P a < level) ∧
        ∃ R > (0 : ℝ), R ∈ rootReceiverHeatRadii floor cutoff ∧ R ≤ 256 * max 1 B * scale ^ 2 ∧
          (∀ n ∈ D, α ≤ frequencyMagnitude n) ∧ HeatInputVelocityParent u r t (R / 4) level P ∧
          ∀ modes : Finset WaveVector, (∀ n ∈ modes, α / 16 ≤ frequencyMagnitude n) →
            (∑ n ∈ modes, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun a => u (a, ledger)) n) <
              level / scale ^ 7)

open scoped Classical in
/-- The total-work crossing returns an input outside the original root band.
    Its mask retains the receiver packet through the crossing. -/
def RootReceiverTotalWorkExit (ret : RegeneratedRetest regs basePoint) (D : Finset WaveVector)
    (hD : (0 : WaveVector) ∉ D) (x : FloorTaylorEvent) (terminal deficit calibration q : ℝ) : Prop :=
    ∃ U : Finset OwnershipInputPacketIndex, ∃ frontier > (0 : ℝ), ∃ cut : ℕ,
      let cutoff := 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ)
      B * scale ≤ cutoff ∧ cutoff ≤ 64 * max 1 B * (scale * Real.sqrt scale) ∧
      frontier = recurrentInputRegistryFrontier u r s (terminal / 64 / 4 / scale)
        (calibration * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 ∧
      (∃ records : Register, ∃ inputs : Finset WaveVector,
        inputs ⊆ annularCutoffModes cutoff ∧
        (∀ event ∈ records, hu.ownershipInputClusterPower event.1 event.2 = frontier) ∧
        EarlierOutsideRootBandInputEvent U records (fun P => hu.ownershipInputClusterPower P r)
          inputs r frontier floor (B * scale) q) ∧
      OneSidedInputVelocityTest U u r q frontier floor (B * scale) cutoff ∧
      ∃ E : Finset WaveVector, ∃ L : ℝ, ∃ A ≥ (0 : ℝ),
      ∃ test : PeriodicRetainedTransitionTest e.shells (cut + 3) E L,
        terminal / 64 / 4 / scale ≤ test.runningWork u r q ∧
        test.CoreDeficitAt (Real.exp (-(A * Real.exp (-3)))) ∧
        (∀ t ∈ Icc r q, scale * (test.maskEnergy u t + ν * test.maskDissipation u r t) ≤ terminal / 4) ∧
        (∀ j ∈ x.1, let f := periodicSolenoidalSectionSignal D hD (ownershipInverseGradientPacket D j)
          16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
            ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) ∧
        ∃ stages : RootReceiverHeatStages hu (max b r) s floor cutoff frontier payment,
        ∃ nextStages : RootReceiverMarkedHeatStages hu (max b r) s floor cutoff frontier payment,
        ∃ gradientCap > (0 : ℝ),
        ∃ residualConstant > (0 : ℝ), ∃ residualGap > (0 : ℝ), ∃ residualPairs : Finset OwnershipSpatialSourceIndex,
        ∃ residualFrontier > (0 : ℝ),
        residualFrontier = recurrentInputRegistryFrontier u r s (terminal / 64 / 4 / scale / 2 / 2)
          (residualConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 ∧
        ∃ residualRecords : Register,
        (∀ e ∈ residualRecords, e.1 ⊆ ownershipRegistryInputLabels residualPairs ∧ e.2 ∈ Ioc r s ∧
          hu.ownershipInputClusterPower e.1 e.2 = residualFrontier ∧
          ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < residualFrontier) ∧
        ∃ residualStages : RootReceiverHeatStages hu (max b r) s floor cutoff residualFrontier payment,
        ∃ nextResidualStages : RootReceiverMarkedHeatStages hu (max b r) s floor cutoff residualFrontier payment,
        let pairs := stages.spatialPairs ∪ residualStages.spatialPairs ∪ residualPairs
        ret.RootReceiverOrderedParent U frontier cutoff q stages (fun _ hR time modes event =>
          ¬ RootReceiverHeatFits e.shells event ∨
          ownershipInputClusterModes event.1 ⊆ retainedRegistryInputModes (cut + 3) E ∧
          ∃ marked : Finset OwnershipInputPacketIndex, event.1 ⊆ marked ∧
            test.RetainsResidualInputs deficit marked ∧
            stages.CompleteResolution nextStages hR (Real.sqrt scale / 16) (B * scale) time modes marked test
              (retainedRegistryInputModes (cut + 3) E) gradientCap scale ∧
            |test.markedResidualWork hu pairs marked r q| ≤ terminal / 64 / 4 / scale / 2 ∧
            terminal / 64 / 4 / scale / 2 ≤ test.unmarkedResidualWork hu pairs marked r q ∧
            ∃ v ∈ Ioo r q,
              test.unmarkedResidualWork hu pairs marked r v = terminal / 64 / 4 / scale / 2 / 2 ∧
              (∀ t ∈ Ico r v, test.unmarkedResidualWork hu pairs marked r t < terminal / 64 / 4 / scale / 2 / 2) ∧
              v - residualGap ∈ Ioo r v ∧
              terminal / 64 / 4 / scale / 2 / 2 / 2 ≤ test.unmarkedResidualWork hu pairs marked r (v - residualGap) ∧
              EarlierOutsideRootBandInputEvent (ownershipRegistryInputLabels residualPairs) residualRecords
                (fun P => hu.ownershipInputClusterPower P r) (retainedRegistryInputModes (cut + 3) E)
                r residualFrontier floor (B * scale) (v - residualGap) ∧
              OneSidedInputVelocityTest (ownershipRegistryInputLabels residualPairs) u r (v - residualGap)
                residualFrontier floor (B * scale) cutoff ∧
              ret.RootReceiverOrderedParent (ownershipRegistryInputLabels residualPairs) residualFrontier cutoff
                (v - residualGap) residualStages (fun _ hR time modes parent =>
                  ¬ RootReceiverHeatFits e.shells parent ∨ parent.1 ⊆ marked ∧
                    residualStages.CompleteResolution nextResidualStages hR
                      (Real.sqrt scale / 16) (B * scale) time modes marked test
                      (retainedRegistryInputModes (cut + 3) E) gradientCap scale))

/-- A charged outside cluster splits into a detector supported in the low
    drift or a detector whose complete packet bands clear the heat floor. -/
private theorem exists_rootReceiver_inputCrossing
    {frontier α cutoff q : ℝ} {U : Finset OwnershipInputPacketIndex} {records : Register} {inputs : Finset WaveVector}
    (hr : 0 ≤ r) (hrq : r < q) (hq : q < T) (hfrontier : 0 < frontier) (hα : 0 < α) (hcutoff : 0 < cutoff)
    (hinputs : inputs ⊆ annularCutoffModes cutoff)
    (hrecords : ∀ event ∈ records, hu.ownershipInputClusterPower event.1 event.2 = frontier)
    (hexit : EarlierOutsideRootBandInputEvent U records (fun P => hu.ownershipInputClusterPower P r)
      inputs r frontier floor (B * scale) q) :
    ∃ P ⊆ U, P.Nonempty ∧ ∃ t ∈ Ico r q,
      (t = r ∨ hu.ownershipInputClusterPower P t = frontier / 4 ∧
        ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < frontier / 4) ∧
      (let D := ownershipInputClusterModes P
       ((0 : WaveVector) ∉ D ∧ HeatInputVelocityParent u r t α (frontier / 4) P) ∨
         ∃ R > (0 : ℝ), (R = 8 * floor ∨ R = 4 * cutoff) ∧
           (∀ n ∈ D, α ≤ frequencyMagnitude n) ∧ HeatInputVelocityParent u r t (R / 4) (frontier / 4) P) := by
  classical
  obtain ⟨P, hP, _, hcontact, hside, htime⟩ :=
    hu.exists_oneSided_input_cluster_of_band_exit hr hrq hq hfrontier hrecords hexit
  obtain ⟨t₀, ht₀, hpower₀⟩ : ∃ t ∈ Ico r q, frontier / 2 ≤ hu.ownershipInputClusterPower P t := by
    rcases htime with hreset | ⟨t, ht, hhit, _⟩
    · exact ⟨r, ⟨le_rfl, hrq⟩, hreset⟩
    · exact ⟨t, ⟨ht.1.le, ht.2⟩, hhit.ge⟩
  let high := P.filter fun j => ∀ n ∈ ownershipInputPacketModes j, α ≤ frequencyMagnitude n
  let low := P \ high
  have hhigh : high ⊆ P := Finset.filter_subset _ _
  have hlow : low ⊆ P := Finset.sdiff_subset
  have hcut (j : OwnershipInputPacketIndex) (hj : j ∈ P) :
      (ownershipInputPacketModes j ∩ annularCutoffModes cutoff).Nonempty := by
    obtain ⟨n, hn⟩ := hcontact j hj
    exact ⟨n, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hn).1, hinputs (Finset.mem_inter.mp hn).2⟩⟩
  have hnonzero (j : OwnershipInputPacketIndex) (hj : j ∈ P) : (0 : WaveVector) ∉ ownershipInputPacketModes j := by
    obtain ⟨n, hn⟩ := hcut j hj
    rcases j with ⟨z | d, i⟩
    · have hn₀ : n = 0 := Finset.mem_singleton.mp (Finset.mem_inter.mp hn).1
      exact ((mem_annularCutoffModes.mp (Finset.mem_inter.mp hn).2).1 hn₀).elim
    · exact periodicDyadicBandModes_zero_notMem d.1
  have hcontrol (j : OwnershipInputPacketIndex) (hj : j ∈ low) (n : WaveVector) (hn : n ∈ ownershipInputPacketModes j) :
      frequencyMagnitude n ≤ 4 * α := by
    have hnot : ¬ ∀ m ∈ ownershipInputPacketModes j, α ≤ frequencyMagnitude m :=
      fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hlow hj, h⟩)
    push Not at hnot
    obtain ⟨m, hm, hlt⟩ := hnot
    exact ownershipInputPacket_frequency_le_of_cutoff_overlap
      ⟨m, Finset.mem_inter.mpr ⟨hm, mem_annularCutoffModes.mpr ⟨fun he => hnonzero j (hlow hj) (he ▸ hm), hlt.le⟩⟩⟩ hn
  have hcross (S : Finset OwnershipInputPacketIndex)
      (hmass : frontier / 4 ≤ hu.ownershipInputClusterPower S t₀)
      (R : ℝ) (hR : 0 < R) (hband : ∀ n ∈ ownershipInputClusterModes S, frequencyMagnitude n ≤ 4 * R) :
      ∃ t ∈ Ico r q, S.Nonempty ∧
        (t = r ∨ hu.ownershipInputClusterPower S t = frontier / 4 ∧
          ∀ a ∈ Ico r t, hu.ownershipInputClusterPower S a < frontier / 4) ∧
        HeatInputVelocityParent u r t R (frontier / 4) S := by
    have hlevel : 0 < frontier / 4 := by positivity
    have hne : S.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hmass
      exact hlevel.not_ge hmass
    obtain ⟨t, ht, htime, hpower, hprior⟩ : ∃ t ∈ Ico r q,
        (t = r ∨ hu.ownershipInputClusterPower S t = frontier / 4 ∧
          ∀ a ∈ Ico r t, hu.ownershipInputClusterPower S a < frontier / 4) ∧
        frontier / 4 ≤ hu.ownershipInputClusterPower S t ∧
        ∀ a ∈ Ico r t, hu.ownershipInputClusterPower S a < hu.ownershipInputClusterPower S t := by
      by_cases hreset : frontier / 4 ≤ hu.ownershipInputClusterPower S r
      · exact ⟨r, ⟨le_rfl, hrq⟩, Or.inl rfl, hreset, fun _ h => (h.1.not_gt h.2).elim⟩
      have hcont := (hu.continuousOn_ownershipInputClusterPower hq S).mono (Icc_subset_Icc hr ht₀.2.le)
      obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing ht₀.1 hcont (lt_of_not_ge hreset) hmass
      exact ⟨t, ⟨ht.1.le, ht.2.trans_lt ht₀.2⟩, Or.inr ⟨hhit, hfirst⟩, hhit.ge,
        fun a ha => (hfirst a ha).trans_eq hhit.symm⟩
    have htT := ht.2.trans hq
    obtain ⟨v, hv, hsol, hunit, hhit, hfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
      hr ht.1 htT (hlevel.trans_le hpower) (mul_pos (by norm_num) hR) S hband rfl hprior
    exact ⟨t, ht, hne, htime, hband,
      hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans ht.1, htT⟩ S),
      v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) (by positivity)).trans hhit, hfirst⟩
  by_cases hlowMass : frontier / 4 ≤ hu.ownershipInputClusterPower low t₀
  · obtain ⟨t, ht, hne, htime, hparent⟩ := hcross low hlowMass α hα (by
      intro n hn
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact hcontrol j hj n hnj)
    refine ⟨low, hlow.trans hP, hne, t, ht, htime, Or.inl ⟨?_, hparent⟩⟩
    intro hzero
    obtain ⟨j, hj, hz⟩ := Finset.mem_biUnion.mp hzero
    exact hnonzero j (hlow hj) hz
  · have hsum : hu.ownershipInputClusterPower low t₀ + hu.ownershipInputClusterPower high t₀ =
        hu.ownershipInputClusterPower P t₀ := by
      unfold SolvesOn.ownershipInputClusterPower
      exact Finset.sum_sdiff hhigh
    have hmass : frontier / 4 ≤ hu.ownershipInputClusterPower high t₀ := by
      linarith only [hsum, hpower₀, lt_of_not_ge hlowMass]
    obtain ⟨R, hR, hsideR, hband⟩ : ∃ R > (0 : ℝ), (R = 8 * floor ∨ R = 4 * cutoff) ∧
        ∀ n ∈ ownershipInputClusterModes high, frequencyMagnitude n ≤ R := by
      rcases hside with hLo | _
      · have hne := (show 0 < frontier / 4 by positivity).trans_le hmass
        have hPn : high.Nonempty := by
          by_contra h
          rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hne
          exact (lt_irrefl _ hne)
        obtain ⟨j, hj⟩ := hPn
        obtain ⟨n, hn⟩ := hcontact j (hhigh hj)
        refine ⟨8 * floor, (frequencyMagnitude_nonneg n).trans_lt
          (hLo j (hhigh hj) n (Finset.mem_inter.mp hn).1), Or.inl rfl, ?_⟩
        intro n hn
        obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
        exact (hLo j (hhigh hj) n hnj).le
      · refine ⟨4 * cutoff, by positivity, Or.inr rfl, ?_⟩
        intro n hn
        obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
        exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcut j (hhigh hj)) hnj
    obtain ⟨t, ht, hne, htime, hparent⟩ := hcross high hmass (R / 4) (by positivity) (by
      intro n hn
      simpa only [mul_div_cancel₀ _ (by norm_num : (4 : ℝ) ≠ 0)] using hband n hn)
    refine ⟨high, hhigh.trans hP, hne, t, ht, htime, Or.inr ⟨R, hR, hsideR, ?_, hparent⟩⟩
    intro n hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    exact (Finset.mem_filter.mp hj).2 n hnj

set_option maxHeartbeats 2600000 in
theorem exists_scaleThreshold_for_rootReceiverDatedParent
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hb : b < T)
    {terminal calibration : ℝ} (hterminal : 0 < terminal) (hcalibration : 0 < calibration) :
    ∃ Λ ≥ (2 : ℝ), ∀ {s scale floor charge detector testConstant aboveTestConstant payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) {U : Finset OwnershipInputPacketIndex} {records : Register}
      {inputs : Finset WaveVector} {frontier q : ℝ} (cut : ℕ),
      let cutoff := 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ)
      s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor → 4 * floor ≤ scale →
      q ∈ Ioo r s → 0 < frontier → cutoff ≤ 64 * max 1 B * (scale * Real.sqrt scale) →
      frontier = recurrentInputRegistryFrontier u r s (terminal / 64 / 4 / scale)
        (calibration * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 →
      inputs ⊆ annularCutoffModes cutoff →
      (∀ event ∈ records, hu.ownershipInputClusterPower event.1 event.2 = frontier) →
      EarlierOutsideRootBandInputEvent U records (fun P => hu.ownershipInputClusterPower P r)
        inputs r frontier floor (B * scale) q →
      ret.RootReceiverDatedParent U frontier cutoff q := by
  let ledger := max b r
  let ρ : ℝ := (1 / 16) / 16
  obtain ⟨Λ, _, hlate⟩ := hu.exists_scale_bandGradient_after_prefix_with_loss (B := B)
    (charge := terminal / 64) (testConstant := calibration) (ρ := ρ) hν hr
    (max_lt hb hr.2) (by positivity) hcalibration (by norm_num [ρ]) 8
  refine ⟨max 2 Λ, le_max_left _ _, ?_⟩
  intro s scale floor charge detector testConstant aboveTestConstant payment seeds e regs basePoint
    ret U records inputs frontier q cut cutoff hs hscale hfloor hfloorUpper hq hfrontier hcutHi hfrontierEq hcut hrecords hraw
  let α := Real.sqrt scale / 16
  let level := frontier / 4
  have hα : 0 < α := div_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) (by norm_num)
  obtain ⟨P, hP, hne, t, ht, htime, hlow | ⟨R, hR, hside, hband, hparent⟩⟩ :=
    exists_rootReceiver_inputCrossing hr.1 hq.1 (hq.2.trans hs) hfrontier hα
      (mul_pos (by norm_num) (periodicDyadicScale_pos _)) hcut hrecords hraw
  · have hcutoff : 4 * α ≤ 8 * floor := by
      dsimp only [α, heatInputFloor] at hfloor ⊢
      linarith only [hfloor]
    exact ⟨P, hP, hne, t, ht, Or.inl ⟨htime,
      hlow.2.lowFrequencyVelocity (hu := hu) hr.1 ht.1 (ht.2.trans (hq.2.trans hs)) hcutoff hlow.1⟩⟩
  · have hscale₂ := (le_max_left 2 Λ).trans hscale
    have hpow : (frontier / 2) / scale ^ 8 ≤ level / scale ^ 7 := calc
      _ = (frontier / 2 / scale) / scale ^ 7 := by
        rw [show 8 = 1 + 7 by decide]
        simp only [pow_add, pow_one, div_eq_mul_inv, mul_inv_rev]
        ring
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (show 0 < scale by linarith only [hscale₂])).mpr
        (by dsimp only [level]; nlinarith only [hfrontier, hscale₂,
          mul_nonneg (sub_nonneg.mpr hscale₂) hfrontier.le])) (by positivity)
    have hhrs := e.time_mem.1.trans e.time_mem.2
    have hAfter {z : ℝ} (hz : r ≤ z) (modes : Finset WaveVector)
        (hmodes : ∀ n ∈ modes, α / 16 ≤ frequencyMagnitude n)
        (hgrad : level / scale ^ 7 ≤ ∑ n ∈ modes, frequencyMagnitude n ^ 2 *
          velocityModeEnergy (fun a => u (a, z)) n) : ledger < z :=
      hlate hhrs hs ((le_max_right _ _).trans hscale) hz cut hcutHi hfrontierEq modes
        (fun n hn => by
          rw [show ρ * Real.sqrt scale = α / 16 by dsimp only [ρ, α]; ring]
          exact hmodes n hn)
        (hpow.trans hgrad)
    have htAfter := hAfter ht.1 (ownershipInputClusterModes P)
      (fun n hn => (div_le_self hα.le (by norm_num)).trans (hband n hn))
      ((div_le_self (div_nonneg hfrontier.le (by norm_num)) (one_le_pow₀ e.scale_ge_one)).trans hparent.2.1)
    obtain ⟨hpower, hfirst⟩ := htime.resolve_left (ne_of_gt ((le_max_right b r).trans_lt htAfter))
    have hRmem : R ∈ rootReceiverHeatRadii floor cutoff :=
      hside.elim (fun h => Finset.mem_insert.mpr (Or.inl h))
        (fun h => Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    have hbound := rootReceiverHeatRadius_le e.scale_ge_one hfloorUpper hcutHi hRmem
    exact ⟨P, hP, hne, t, ht, Or.inr ⟨htAfter, hpower,
      (fun a ha => hfirst a ⟨(le_max_right b r).trans ha.1, ha.2⟩), R, hR, hRmem, hbound, hband, hparent,
      fun modes hmodes => lt_of_not_ge fun h =>
        (lt_irrefl ledger) (hAfter (le_max_right b r) modes hmodes h)⟩⟩

set_option maxHeartbeats 2800000 in
theorem RootReceiverDatedParent.exists_orderedParent
    {ret : RegeneratedRetest regs basePoint} {U : Finset OwnershipInputPacketIndex} {frontier cutoff q : ℝ}
    (h : ret.RootReceiverDatedParent U frontier cutoff q) (hfrontier : 0 < frontier)
    (stages : RootReceiverHeatStages hu (max b r) s floor cutoff frontier payment)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : r ∈ Ico 0 T) (hb : b < T)
    (hq : q ∈ Ioo r s) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hheat : 4 * (256 * max 1 B) ^ 2 / (1 / 16 : ℝ) ^ 2 ≤ scale)
    (hscale : 256 * 360 * (max 1 (256 * max 1 B)) ^ 3 * (T - max b r) * (1 + payment / ν) ≤ scale) :
    ret.RootReceiverOrderedParent U frontier cutoff q stages (fun _ _ _ _ _ => True) := by
  classical
  obtain ⟨P, hP, hne, t, ht, hlow | ⟨hAfter, hhit, hfirst, R, hR, hRmem, hRbound, hlo, hparent, hprefix⟩⟩ := h
  · exact ⟨P, hP, hne, t, ht, Or.inl hlow⟩
  · let ρ : ℝ := 1 / 16
    let α := Real.sqrt scale / 16
    let ledger := max b r
    let level := frontier / 4
    let A := Real.sqrt level / R
    let D := ownershipInputClusterModes P
    have hα : 0 < α := div_pos (Real.sqrt_pos.mpr (zero_lt_one.trans_le e.scale_ge_one)) (by norm_num)
    have hlevel : 0 < level := by dsimp only [level]; positivity
    have hA : 0 < A := div_pos (Real.sqrt_pos.mpr hlevel) hR
    have hledger : ledger ∈ Ico 0 T := ⟨hr.1.trans (le_max_right b r), max_lt hb hr.2⟩
    have hts := ht.2.trans hq.2
    have htT := hts.trans hs
    have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
    have hscale₀ := zero_lt_one.trans_le e.scale_ge_one
    have hrad : 4 * R ^ 2 ≤ α ^ 2 * scale ^ 4 := calc
      _ ≤ 4 * (256 * max 1 B * scale ^ 2) ^ 2 := by gcongr
      _ = (4 * (256 * max 1 B) ^ 2) * scale ^ 4 := by ring
      _ ≤ ((1 / 16 : ℝ) ^ 2 * scale) * scale ^ 4 := mul_le_mul_of_nonneg_right
        (((div_le_iff₀ (by norm_num)).mp hheat).trans_eq (mul_comm _ _)) (by positivity)
      _ = _ := by
        rw [show α ^ 2 = scale / 16 ^ 2 by dsimp only [α]; rw [div_pow, Real.sq_sqrt hscale₀.le]]
        ring
    have hpow : scale ^ 4 ≤ scale ^ 7 := by
      exact pow_le_pow_right₀ e.scale_ge_one (by norm_num)
    have hgrad : (∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun a => u (a, ledger)) n) ≤
        level / scale ^ 4 :=
      (hprefix D (fun n hn => (div_le_self hα.le (by norm_num)).trans (hlo n hn))).le.trans
        (div_le_div_of_nonneg_left hlevel.le (by positivity) hpow)
    have hparent' := hparent
    obtain ⟨hhi, _, v, _, hsol, hunit, hv, _⟩ := hparent'
    have hhi' (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ R :=
      (hhi n hn).trans_eq (by ring)
    have hv' : A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun a => u (a, t)))).re :=
      (show A = Real.sqrt level / (4 * (R / 4)) by dsimp only [A]; ring).le.trans hv
    have hhalf : (frontier / 2) / 2 = level := by dsimp only [level]; ring
    have hpackets := hu.hasTransportHeatPackets_of_bandGradient_reset hν hmean hledger.1 hAfter htT
      (half_pos hfrontier) hα hR hrad D hlo hhi' v (fun n _ => hsol n) hunit
      (by rw [hhalf]; exact hgrad) (by rw [hhalf]; exact hv')
    rw [hhalf] at hpackets
    let stage := stages R hRmem
    have hinput : hu.HasTransportHighInputRecord D α R A ledger t payment (stage.packets : Set OwnershipSpatialSourceIndex) := by
      rcases hpackets.payment_or_highInputRecord_in_registry hν hmean hα hA hledger.1 htT hpayment
        (fun n hn => ⟨hlo n hn, hhi' n hn⟩) (fun n _ => hsol n) hunit
        (fun hba hat => stage.extracts hba hat hts.le) with hpaid | hinput
      · let μ := dissipationMeasure T ν 0 u
        letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
        have hsub : Ioc (ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger t) t
            ⊆ Ioo r T := fun _ hz =>
          ⟨((le_max_right b r).trans hpackets.1).trans_lt hz.1, hz.2.trans_lt htT⟩
        exact (hpaid.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
      · exact hinput
    have hαρ : ρ * Real.sqrt scale = α := by dsimp only [ρ, α]; ring
    obtain ⟨S, hS, hSn, z, hz, hzhit, hzfirst, hparentBand, hvelocity⟩ :=
      hu.transportVelocityParent_with_crossing_of_reset_gradient (ρ := ρ) (upperFactor := 256 * max 1 B) hν
        hledger htT hpayment e.scale_ge_one hscale (half_pos hfrontier) hR hRbound
        (by
          rw [hhalf]
          intro modes hm
          apply hprefix modes
          intro n hn
          have heq : α / 16 = ρ / 16 * Real.sqrt scale := by dsimp only [α, ρ]; ring
          rw [heq]
          exact hm n hn)
        D stage.packets (by rw [hαρ, hhalf]; exact hinput)
    have hmem := stage.mem_records_of_first_crossing S hS ⟨hz.1, hz.2.le.trans hts.le⟩
      (by rw [hhalf] at hzhit; exact hzhit) (by rw [hhalf] at hzfirst; exact hzfirst)
    rw [hhalf] at hvelocity
    rw [hαρ] at hparentBand
    exact ⟨P, hP, hne, t, ht, Or.inr ⟨hAfter, hhit, hfirst, R, hR, hRmem, hlo,
      hparent, (S, z), hmem, hSn, hz, hparentBand, hvelocity, hinput, trivial⟩⟩

/-- A physical payment records its actual window inside the root prefix. -/
def RootReceiverPhysicalPayment (T ν : ℝ) (u : Velocity) (r q physical : ℝ) : Prop :=
  ∃ a t : ℝ, r ≤ a ∧ a < t ∧ t ≤ q ∧
    physical ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal

theorem RootReceiverPhysicalPayment.le_prefix
    {T ν r q physical : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (h : RootReceiverPhysicalPayment T ν u r q physical) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) : physical ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by
  obtain ⟨a, t, ha, _, ht, hpay⟩ := h
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν 0
  have hsub : Ioc a t ⊆ Ioc r q := fun _ hz => ⟨ha.trans_lt hz.1, hz.2.trans ht⟩
  exact hpay.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))

/-- Successive root prefixes give disjoint paid heat windows. The
    dissipation bound counts the actual windows selected by the retest. -/
theorem RootReceiverPhysicalPayment.chronological_prefix_bound
    {T ν physical : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) {r q : ℕ → ℝ}
    (hchrono : ∀ i, q i ≤ r (i + 1))
    (hpaid : ∀ i, RootReceiverPhysicalPayment T ν u (r i) (q i) physical) (N : ℕ) :
    (N : ℝ) * physical ≤ cellEnergy 0 u₀ / 2 := by
  classical
  have hpaid' := hpaid
  unfold RootReceiverPhysicalPayment at hpaid'
  choose a t ha hat ht hwindow using hpaid'
  let owned (i : ℕ) := Ioc (a i) (t i)
  have hbefore (i : ℕ) : t i ≤ a (i + 1) := (ht i).trans ((hchrono i).trans (ha (i + 1)))
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun i => (hat i).trans_le (hbefore i)
  have hoverlap (x : ℝ) : {i | i < N ∧ x ∈ owned i}.ncard ≤ 1 := by
    have hfinite : {i | i < N ∧ x ∈ owned i}.Finite := (finite_Iio N).subset fun _ hx => hx.1
    apply (ncard_le_one hfinite).mpr
    intro i hi j hj
    have hnot {k l : ℕ} (hkl : k < l) (hk : x ∈ owned k) (hl : x ∈ owned l) : False :=
      hl.1.not_ge (hk.2.trans ((hbefore k).trans (hmono.monotone (Nat.succ_le_of_lt hkl))))
    exact le_antisymm (le_of_not_gt (fun h => hnot h hj.2 hi.2))
      (le_of_not_gt (fun h => hnot h hi.2 hj.2))
  calc
    _ = ∑ _ ∈ Finset.range N, physical := by simp [nsmul_eq_mul]
    _ ≤ ∑ i ∈ Finset.range N, (dissipationMeasure T ν 0 u (owned i)).toReal :=
      Finset.sum_le_sum fun i _ => hwindow i
    _ ≤ _ := by
      simpa only [Nat.cast_one, one_mul] using
        dissipation_ownership_prefix_le hu hν 0 owned (fun _ => measurableSet_Ioc) N 1 hoverlap

theorem RootReceiverPhysicalPayment.no_infinite_chronological_payments
    {T ν physical : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hphysical : 0 < physical)
    {r q : ℕ → ℝ} (hchrono : ∀ i, q i ≤ r (i + 1)) :
    ¬ ∀ i, RootReceiverPhysicalPayment T ν u (r i) (q i) physical := by
  intro hpaid
  obtain ⟨N, hN⟩ := exists_nat_gt (cellEnergy 0 u₀ / 2 / physical)
  exact ((div_lt_iff₀ hphysical).mp hN).not_ge (chronological_prefix_bound hu hν hchrono hpaid N)

/-- The retained part of the total work uses the original signed cells,
    with inputs restricted by the cutoff for their output shell. -/
def HasRetainedLowInputWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (root cut : ℕ) (q terminal : ℝ) : Prop :=
  let stage := ret.stage active (S active) (hS active)
  ∃ test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width,
    test.shells = stage.shells ∧ test.mask = stage.mask ∧ test.core = stage.core ∧ test.exterior = stage.exterior ∧
    (∀ j k l z, test.selector j k l z ≠ 0 → max j k ≤ periodicInputCutoffAtOutput root cut l + 2) ∧
    terminal / 128 ≤ scale * test.runningWork u r q

def HasLowInputWorkAtTotalCrossing (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (active : Register) (terminal : ℝ) : Prop :=
  ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
    scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) ∧
    ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
      (∀ t ∈ Ico r q, ret.totalWork S hS active t < terminal / 32) ∧
      ret.HasRetainedLowInputWork S hS active root cut q terminal

open scoped Classical in
/-- One finite source registry covers every retained low-input test of the
    stage. Its input crossing precedes the total-work crossing. -/
def HasLowInputSourceRegistry (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (terminal : ℝ) : Prop :=
  ∃ frontier > (0 : ℝ), ∃ pairs : Finset OwnershipSpatialSourceIndex,
    let labels := ownershipRegistryInputLabels pairs
    ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
      (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r) ⊆ ret.sourceEvents ∧
      (∀ P ⊆ labels, ∀ t ∈ Ico r s,
        (t = r ∧ frontier / 2 ≤ hu.ownershipInputClusterPower P r ∨
          hu.ownershipInputClusterPower P t = frontier / 2 ∧
            ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < frontier / 2) →
        (P, t) ∈ ret.sourceEvents) ∧
      frontier = ret.sourceHeatFrontier ∧ ret.sourceHeatInputs.queueEvents ⊆ ret.sourceEvents ∧
      ret.sourceHeatSplitEvents ⊆ ret.sourceEvents ∧
      ret.sourceGradientEvents ⊆ ret.sourceEvents ∧
      (ret.sourceMarkedParents.queueEvents ⊆ ret.sourceEvents ∧
        ret.sourceMarkedParents.heatInputs.queueEvents ⊆ ret.sourceEvents ∧
        ret.sourceMarkedParents.sideEvents ⊆ ret.sourceEvents) ∧
      (∃ cap > (0 : ℝ), (∀ q ∈ Icc 0 s, cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ cap) ∧
        ∀ active ⊆ ret.events, periodicFourierModesDeficit (ret.mask active)
          (ownershipInputClusterModes (floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents)) ∩ ret.sectionModes) ≤
          ret.sourceHeatCharge ^ 2 / (8 * cap * (payment / ν))) ∧
      ∀ active, ret.HasLowInputWorkAtTotalCrossing S hS active terminal →
        ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
          ∃ P ⊆ labels, (∀ j ∈ P, (ownershipInputPacketModes j ∩
            retainedRegistryInputModes ret.cutoff ret.sectionModes).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records)

theorem HasLowInputSourceRegistry.sourceGradient_subset
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal) :
    ret.sourceGradientEvents ⊆ ret.sourceEvents := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hgradient, _, _, _⟩ := hregistry
  exact hgradient

theorem HasLowInputSourceRegistry.sourceMarkedParent_subsets
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal) :
    ret.sourceMarkedParents.queueEvents ⊆ ret.sourceEvents ∧
      ret.sourceMarkedParents.heatInputs.queueEvents ⊆ ret.sourceEvents ∧
      ret.sourceMarkedParents.sideEvents ⊆ ret.sourceEvents := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hparent, _, _⟩ := hregistry
  exact hparent

/-- A single source registry is selected from the test cutoff before the
    retest mask, its amplitude, and its active set are chosen. -/
theorem exists_lowInputSourceRegistry_before_retest (basePoint : Space) (N : ℕ)
    (hν : 0 ≤ ν) (hr : 0 ≤ r) (hs : s < T) {terminal : ℝ} (hterminal : 0 < terminal) :
    ∃ frontier > (0 : ℝ), ∃ pairs : Finset OwnershipSpatialSourceIndex,
    let labels := ownershipRegistryInputLabels pairs
    ∃ records : Register, records.card ≤ 2 ^ labels.card ∧
      (∀ x ∈ records, x.1 ⊆ labels ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ (ret : RegeneratedRetest regs basePoint), ret.cutoff = N →
        ∀ (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) active,
        ret.HasLowInputWorkAtTotalCrossing S hS active terminal →
        ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
          ∃ P ⊆ labels, (∀ j ∈ P, (ownershipInputPacketModes j ∩
            retainedRegistryInputModes N ret.sectionModes).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  have hrs : r < s := e.time_mem.1.trans e.time_mem.2
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  let minimum := terminal / 128 / scale
  have hminimum : 0 < minimum := by dsimp only [minimum]; positivity
  obtain ⟨frontier, hfrontier, pairs, records, hcard, hrecords, hfind⟩ :=
    hu.exists_lowMixedRegistry_input_crossing_registry hν hr hrs hs hminimum N
  refine ⟨frontier, hfrontier, pairs, records, hcard, hrecords, ?_⟩
  intro ret hcut S hS active hlow
  obtain ⟨root, cut, _, _, _, _, _, q, hq, hhit, _, test, htestShells, _, _, _, _, hwork⟩ := hlow
  have htestBelow : ∀ k ∈ test.shells, k < N := by
    intro k hk
    rw [← hcut]
    apply Finset.mem_range.mp
    exact hS active (by simpa only [htestShells, RegeneratedRetest.stage] using hk)
  have hcharge : minimum ≤ |test.runningWork u r q| := by
    apply le_trans ((div_le_iff₀ hscale).mpr ?_) (le_abs_self _)
    simpa only [minimum, div_mul_cancel₀ _ hscale.ne', mul_comm] using hwork
  obtain ⟨P, hP, hcontact, hsource⟩ := hfind ret.shells test.shells htestBelow
    ret.sectionModes test.zeroNotMem test.sectionCovered test.shellsCovered test.mask test.maskMeasurable
    test.maskBound test.maskSupported test.second test.selector test.selectorMeasurable test.selectorBound
    ⟨hq.1, hq.2.le⟩ le_rfl hcharge
  exact ⟨q, hq, hhit, P, hP, hcontact, hsource⟩

/-- A retained source selects a nonempty event in one finite universe.
    At the reset the event has time `r`; otherwise its recorded crossing
    is strictly earlier than the total-work crossing. -/
theorem HasLowInputSourceRegistry.exists_queueEvent
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal) :
    ∃ events : Register, events ⊆ ret.sourceEvents ∧ ∀ active, ret.HasLowInputWorkAtTotalCrossing S hS active terminal →
      ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
        ∃ event ∈ events, event.1.Nonempty ∧
          (∀ j ∈ event.1, (ownershipInputPacketModes j ∩
            retainedRegistryInputModes ret.cutoff ret.sectionModes).Nonempty) ∧
          (event.2 = r ∨ event.2 ∈ Ioo r q) ∧
          (event ∈ ret.events ∨ ∃ n ∈ ownershipInputClusterModes event.1, frequencyMagnitude n < heatInputFloor scale) ∧
          (event ∈ active ∨ event ∉ active ∧ (insert event active).card = active.card + 1) := by
  classical
  obtain ⟨frontier, hfrontier, pairs, records, _, hrecords, hadmit, _, _, _, _, _, _, _, hfind⟩ := hregistry
  let labels := ownershipRegistryInputLabels pairs
  let events := floorTaylorQueueEvents labels records r frontier (fun P => hu.ownershipInputClusterPower P r)
  have hfloor (event : FloorTaylorEvent) (hevent : event ∈ events) :
      event ∈ ret.events ∨ ∃ n ∈ ownershipInputClusterModes event.1, frequencyMagnitude n < heatInputFloor scale := by
    by_cases h : ∀ n ∈ ownershipInputClusterModes event.1, heatInputFloor scale ≤ frequencyMagnitude n
    · exact Or.inl (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ (hadmit hevent), h⟩))
    · push Not at h
      exact Or.inr h
  refine ⟨events, hadmit, ?_⟩
  intro active hlow
  obtain ⟨q, hq, hhit, P, hP, hcontact, hreset | ⟨t, ht, hrecord⟩⟩ := hfind active hlow
  · have hne : P.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hreset
      exact (not_le_of_gt hfrontier) hreset
    have hevent : (P, r) ∈ events := Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hreset⟩, rfl⟩)
    refine ⟨q, hq, hhit, (P, r), hevent, hne, hcontact, Or.inl rfl, hfloor _ hevent, ?_⟩
    by_cases ha : (P, r) ∈ active
    · exact Or.inl ha
    · exact Or.inr ⟨ha, Finset.card_insert_of_notMem ha⟩
  · have hne : P.Nonempty := by
      have hpower := (hrecords (P, t) hrecord).2.2.1
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hpower
      exact hfrontier.ne' hpower.symm
    have hevent : (P, t) ∈ events := Finset.mem_union_left _ hrecord
    refine ⟨q, hq, hhit, (P, t), hevent, hne, hcontact, Or.inr ht, hfloor _ hevent, ?_⟩
    by_cases ha : (P, t) ∈ active
    · exact Or.inl ha
    · exact Or.inr ⟨ha, Finset.card_insert_of_notMem ha⟩

set_option maxHeartbeats 1800000 in
/-- Split the charged source cluster at the reset floor. One side retains
    half its frontier at a first crossing before the total-work hit. -/
theorem HasLowInputSourceRegistry.exists_floorSplit
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal) (hr : 0 ≤ r) (hs : s < T) :
    ∃ frontier > (0 : ℝ), frontier = ret.sourceHeatFrontier ∧
      ret.sourceHeatInputs.queueEvents ⊆ ret.sourceEvents ∧ ret.sourceHeatSplitEvents ⊆ ret.sourceEvents ∧
      ∀ active, ret.HasLowInputWorkAtTotalCrossing S hS active terminal →
      ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
        ∃ P : Finset OwnershipInputPacketIndex, P.Nonempty ∧ ∃ t ∈ Ico r q, (P, t) ∈ ret.sourceEvents ∧
          (t = r ∨ hu.ownershipInputClusterPower P t = frontier / 2 ∧
            ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < frontier / 2) ∧
          ((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
              HeatInputVelocityParent u r t (heatInputFloor scale) (frontier / 2) P ∧
              HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * heatInputFloor scale)
                (fun x => u (x, z.2)) z.1) r t (heatInputFloor scale) (frontier / 2) P ∨
            (∀ n ∈ ownershipInputClusterModes P, heatInputFloor scale ≤ frequencyMagnitude n) ∧
              HeatInputVelocityParent u r t (4 * periodicDyadicScale (ret.cutoff : ℤ)) (frontier / 2) P) := by
  classical
  obtain ⟨frontier, hfrontier, pairs, records, _, hrecords, _, hsideRecord, hfrontierEq, hqueue, hsplitQueue, _, _, _, hfind⟩ := hregistry
  refine ⟨frontier, hfrontier, hfrontierEq, hqueue, hsplitQueue, ?_⟩
  intro active hlow
  obtain ⟨q, hq, hhit, P, hP, hcontact, hreset | ⟨t₀, ht₀, hrecord⟩⟩ := hfind active hlow
  all_goals
    have hqT : q < T := hq.2.trans hs
    have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
    have hα : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
    have hcutoff : 0 < 4 * periodicDyadicScale (ret.cutoff : ℤ) :=
      mul_pos (by norm_num) (periodicDyadicScale_pos _)
    let D := retainedRegistryInputModes ret.cutoff ret.sectionModes
    have hD : D ⊆ annularCutoffModes (4 * periodicDyadicScale (ret.cutoff : ℤ)) :=
      retainedRegistryInputModes_subset_cutoff _ _ ret.zero_notMem_sectionModes
    have hnonzero (j : OwnershipInputPacketIndex) (hj : j ∈ P) : (0 : WaveVector) ∉ ownershipInputPacketModes j := by
      obtain ⟨n, hn⟩ := hcontact j hj
      have hcut := hD (Finset.mem_inter.mp hn).2
      rcases j with ⟨z | d, i⟩
      · have hn₀ : n = 0 := Finset.mem_singleton.mp (Finset.mem_inter.mp hn).1
        exact ((mem_annularCutoffModes.mp hcut).1 hn₀).elim
      · exact periodicDyadicBandModes_zero_notMem d.1
    have hbound (j : OwnershipInputPacketIndex) (hj : j ∈ P) (n : WaveVector) (hn : n ∈ ownershipInputPacketModes j) :
        frequencyMagnitude n ≤ 4 * (4 * periodicDyadicScale (ret.cutoff : ℤ)) := by
      obtain ⟨m, hm⟩ := hcontact j hj
      exact ownershipInputPacket_frequency_le_of_cutoff_overlap
        ⟨m, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hm).1, hD (Finset.mem_inter.mp hm).2⟩⟩ hn
    let high := P.filter fun j => ∀ n ∈ ownershipInputPacketModes j, heatInputFloor scale ≤ frequencyMagnitude n
    let low := P \ high
    have hhigh : high ⊆ P := Finset.filter_subset _ _
    have hlowP : low ⊆ P := Finset.sdiff_subset
    have hlowBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes low) :
        frequencyMagnitude n ≤ 4 * heatInputFloor scale := by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      have hnot : ¬ ∀ m ∈ ownershipInputPacketModes j, heatInputFloor scale ≤ frequencyMagnitude m :=
        fun h => (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨hlowP hj, h⟩)
      push Not at hnot
      obtain ⟨m, hm, hlt⟩ := hnot
      exact ownershipInputPacket_frequency_le_of_cutoff_overlap
        ⟨m, Finset.mem_inter.mpr ⟨hm, mem_annularCutoffModes.mpr
          ⟨fun he => hnonzero j (hlowP hj) (he ▸ hm), hlt.le⟩⟩⟩ hnj
    have hhighBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes high) :
        heatInputFloor scale ≤ frequencyMagnitude n ∧
          frequencyMagnitude n ≤ 4 * (4 * periodicDyadicScale (ret.cutoff : ℤ)) := by
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      exact ⟨(Finset.mem_filter.mp hj).2 n hnj, hbound j (hhigh hj) n hnj⟩
    have hcross (Q : Finset OwnershipInputPacketIndex) (hQP : Q ⊆ P) (t₀ : ℝ) (ht₀ : t₀ ∈ Ico r q)
        (hmass : frontier / 2 ≤ hu.ownershipInputClusterPower Q t₀) (R : ℝ) (hR : 0 < R)
        (hband : ∀ n ∈ ownershipInputClusterModes Q, frequencyMagnitude n ≤ 4 * R) :
        Q.Nonempty ∧ ∃ t ∈ Ico r q, (Q, t) ∈ ret.sourceEvents ∧
          (t = r ∨ hu.ownershipInputClusterPower Q t = frontier / 2 ∧
            ∀ a ∈ Ico r t, hu.ownershipInputClusterPower Q a < frontier / 2) ∧
          HeatInputVelocityParent u r t R (frontier / 2) Q := by
      have hlevel : 0 < frontier / 2 := half_pos hfrontier
      have hne : Q.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty.mp h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hmass
        exact hlevel.not_ge hmass
      obtain ⟨t, ht, htime, hpower, hprior⟩ : ∃ t ∈ Ico r q,
          (t = r ∨ hu.ownershipInputClusterPower Q t = frontier / 2 ∧
            ∀ a ∈ Ico r t, hu.ownershipInputClusterPower Q a < frontier / 2) ∧
          frontier / 2 ≤ hu.ownershipInputClusterPower Q t ∧
          ∀ a ∈ Ico r t, hu.ownershipInputClusterPower Q a < hu.ownershipInputClusterPower Q t := by
        by_cases hreset : frontier / 2 ≤ hu.ownershipInputClusterPower Q r
        · exact ⟨r, ⟨le_rfl, hq.1⟩, Or.inl rfl, hreset, fun _ h => (h.1.not_gt h.2).elim⟩
        have hcont := (hu.continuousOn_ownershipInputClusterPower hqT Q).mono (Icc_subset_Icc hr ht₀.2.le)
        obtain ⟨t, ht, hhit, hfirst⟩ := exists_first_crossing ht₀.1 hcont (lt_of_not_ge hreset) hmass
        exact ⟨t, ⟨ht.1.le, ht.2.trans_lt ht₀.2⟩, Or.inr ⟨hhit, hfirst⟩, hhit.ge,
          fun a ha => (hfirst a ha).trans_eq hhit.symm⟩
      obtain ⟨v, hv, hsol, hunit, hvhit, hvfirst⟩ := hu.exists_velocity_test_at_input_cluster_first_crossing
        hr ht.1 (ht.2.trans hqT) (hlevel.trans_le hpower) (mul_pos (by norm_num) hR) Q hband rfl hprior
      have hevent : (Q, t) ∈ ret.sourceEvents := hsideRecord Q (hQP.trans hP) t
        ⟨ht.1, ht.2.trans hq.2⟩ (htime.elim (fun he => Or.inl ⟨he, he ▸ hpower⟩) Or.inr)
      exact ⟨hne, t, ht, hevent, htime, hband,
        hpower.trans (hu.ownershipInputClusterPower_le_bandGradient ⟨hr.trans ht.1, ht.2.trans hqT⟩ Q),
        v, hv, hsol, hunit, (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hpower) (by positivity)).trans hvhit, hvfirst⟩
    have hsplit (t : ℝ) : hu.ownershipInputClusterPower low t + hu.ownershipInputClusterPower high t =
        hu.ownershipInputClusterPower P t := Finset.sum_sdiff hhigh
    have hchoose (t : ℝ) (ht : t ∈ Ico r q) (hpower : frontier ≤ hu.ownershipInputClusterPower P t) :
        ∃ Q : Finset OwnershipInputPacketIndex, Q.Nonempty ∧ ∃ v ∈ Ico r q, (Q, v) ∈ ret.sourceEvents ∧
          (v = r ∨ hu.ownershipInputClusterPower Q v = frontier / 2 ∧
            ∀ a ∈ Ico r v, hu.ownershipInputClusterPower Q a < frontier / 2) ∧
          ((0 : WaveVector) ∉ ownershipInputClusterModes Q ∧
              HeatInputVelocityParent u r v (heatInputFloor scale) (frontier / 2) Q ∧
              HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * heatInputFloor scale)
                (fun x => u (x, z.2)) z.1) r v (heatInputFloor scale) (frontier / 2) Q ∨
            (∀ n ∈ ownershipInputClusterModes Q, heatInputFloor scale ≤ frequencyMagnitude n) ∧
              HeatInputVelocityParent u r v (4 * periodicDyadicScale (ret.cutoff : ℤ)) (frontier / 2) Q) := by
      by_cases hl : frontier / 2 ≤ hu.ownershipInputClusterPower low t
      · obtain ⟨hne, v, hv, hevent, hwhen, hparent⟩ := hcross low hlowP t ht hl _ hα hlowBand
        have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes low := by
          intro hz
          obtain ⟨j, hj, hzj⟩ := Finset.mem_biUnion.mp hz
          exact hnonzero j (hlowP hj) hzj
        exact ⟨low, hne, v, hv, hevent, hwhen, Or.inl ⟨hzero, hparent,
          hparent.lowFrequencyVelocity (hu := hu) hr hv.1 (hv.2.trans hqT) le_rfl hzero⟩⟩
      · have hh : frontier / 2 ≤ hu.ownershipInputClusterPower high t := by
          linarith only [hsplit t, hpower, lt_of_not_ge hl]
        obtain ⟨hne, v, hv, hevent, hwhen, hparent⟩ := hcross high hhigh t ht hh _ hcutoff
          (fun n hn => (hhighBand n hn).2)
        exact ⟨high, hne, v, hv, hevent, hwhen, Or.inr ⟨fun n hn => (hhighBand n hn).1, hparent⟩⟩
  · exact ⟨q, hq, hhit, hchoose r ⟨le_rfl, hq.1⟩ hreset⟩
  · exact ⟨q, hq, hhit, hchoose t₀ ⟨ht₀.1.le, ht₀.2⟩ ((hrecords (P, t₀) hrecord).2.2.1.ge)⟩

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- A marked low-source heat charge gives an earlier retained-gradient hit
    or a charged contribution from frequencies omitted by the section. -/
private theorem HasLowInputSourceRegistry.markedHeat_gradient_or_tail
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal)
    {active : Register} (hactive : active ⊆ ret.events) {D : Finset WaveVector} {t : ℝ}
    (hmarked : ret.HasMarkedSourceHeatCharge D t (active ∩ ret.admittedHeatEvents))
    (hν : 0 < ν) (hr : 0 ≤ r) (ht : t ≤ s) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hat : ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t < t) :
    let a := ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
    let d := ret.sourceHeatCharge
    let test := ret.cellTest active (S active) (hS active) (false, 0, 0, 0)
    ∃ P ⊆ floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents),
      P.Nonempty ∧ P ⊆ ownershipRegistryInputLabels ret.sourceHeatInputs.packets ∧
      (∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * ret.sourceHeatInputCutoff) ∧
      d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) ∧
      ((∃ q ∈ Ioo a t, d ^ 2 / (32 * (payment / ν)) < test.maskGradientPower u q) ∨
        ∃ low : Bool, d ^ 2 / 16 ≤ ∫ q in Ioc a t,
          hu.ownershipInputClusterPower P q * markedGradientTail P
            (markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) ret.sectionModes floor low) u q ∧
          let sideCut := markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) ret.sectionModes floor low
          let level := d ^ 2 / (32 * (payment / ν))
          level ≤ markedGradientTail P sideCut u r ∨
            ∃ v ∈ Ioo r t, (P, v) ∈ markedGradientCrossingRecords
              (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) sideCut u r s level) := by
  obtain ⟨frontier, hfrontier, _, _, _, _, _, _, hfrontierEq, _, _, _, _, ⟨cap, hcap, hgradient, hretain⟩, _⟩ := hregistry
  have hfrontier' : 0 < ret.sourceHeatFrontier := hfrontierEq ▸ hfrontier
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hfloor : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  have hbudget : 0 < payment / ν := div_pos hpayment hν
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)
  let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  let d := ret.sourceHeatCharge
  let test := ret.cellTest active (S active) (hS active) (false, 0, 0, 0)
  have ha : 0 ≤ a := hr.trans (le_max_left _ _)
  have htT : t < T := ht.trans_lt hs
  have hd : 0 < d := by
    have hlen : 0 < T - r := sub_pos.mpr ((le_max_left _ _).trans_lt (hat.trans htT))
    dsimp only [d, sourceHeatCharge]
    positivity
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have hsub : Ioc a t ⊆ Ioo r T := fun _ hq => ⟨(le_max_left _ _).trans_lt hq.1, hq.2.trans_lt htT⟩
  have hwindow : (μ (Ioc a t)).toReal ≤ payment :=
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail).le
  have hG : (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ≤ payment / ν := by
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le ha hat.le htT 0]
    exact hwindow
  have hgradWindow (q : ℝ) (hq : q ∈ Icc a t) :
      cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ cap :=
    hgradient q ⟨ha.trans hq.1, hq.2.trans ht⟩
  have hret : periodicFourierModesDeficit test.mask
      (ownershipInputClusterModes (floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents)) ∩ ret.sectionModes) ≤
      d ^ 2 / (8 * cap * (payment / ν)) := hretain active hactive
  have hε : 0 ≤ d ^ 2 / (8 * cap * (payment / ν)) := by positivity
  obtain ⟨P, hP, hPlabels, hband, hmass, hweighted, hbound⟩ :=
    HasMarkedSourceHeatCharge.weighted_gradient ret hmarked test ret.sectionModes hr htT Subset.rfl hε
      hat hgradWindow hret
  have hPne : P.Nonempty := by
    by_contra hempty
    have hPempty : P = ∅ := Finset.not_nonempty_iff_eq_empty.mp hempty
    change d ^ 2 / 2 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2 at hmass
    rw [hPempty] at hmass
    simp only [SolvesOn.ownershipInputClusterPower, Finset.sum_empty, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
      integral_zero] at hmass
    exact (div_pos (sq_pos_of_pos hd) (by norm_num)).not_ge hmass
  have hleak : cap * (2 * (d ^ 2 / (8 * cap * (payment / ν))) *
      (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))))) ≤ d ^ 2 / 4 := calc
    _ ≤ cap * (2 * (d ^ 2 / (8 * cap * (payment / ν))) * (payment / ν)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG (by positivity)) hcap.le
    _ = _ := by field_simp [hcap.ne', hbudget.ne']; ring
  change d ^ 2 / 2 ≤ 2 * (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q) +
    cap * (2 * (d ^ 2 / (8 * cap * (payment / ν))) *
      (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q))))) +
    ∫ q in Ioc a t, hu.ownershipInputClusterPower P q * markedGradientTail P ret.sectionModes u q at hbound
  have hsplit : d ^ 2 / 4 ≤ 2 * (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q) +
      ∫ q in Ioc a t, hu.ownershipInputClusterPower P q * markedGradientTail P ret.sectionModes u q := by
    linarith only [hbound, hleak]
  have hPbudget : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ payment / ν :=
    (hu.integral_ownershipInputClusterPower_le_gradient ha htT P 0).trans hG
  refine ⟨P, hP, hPne, hPlabels, hband, hmass, ?_⟩
  by_cases hmask : d ^ 2 / 8 ≤ 2 * (∫ q in Ioc a t, hu.ownershipInputClusterPower P q * test.maskGradientPower u q)
  · exact Or.inl (test.exists_earlier_maskGradientPower hu ha htT hd hbudget P hPbudget hmask)
  · have htailCharge : d ^ 2 / 8 ≤ ∫ q in Ioc a t,
        hu.ownershipInputClusterPower P q * markedGradientTail P ret.sectionModes u q := by
      linarith only [hsplit, lt_of_not_ge hmask]
    obtain ⟨low, hside⟩ := hu.exists_markedGradientSide_of_weighted_integral (floor := floor)
      ha htT hPlabels ret.sectionModes htailCharge
    have hside' : d ^ 2 / 16 ≤ ∫ q in Ioc a t, hu.ownershipInputClusterPower P q *
        markedGradientTail P (markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets)
          ret.sectionModes floor low) u q := by
      simpa only [show d ^ 2 / 8 / 2 = d ^ 2 / 16 by ring] using hside
    have hcross := hu.reset_or_markedGradientCrossing_of_weighted_integral hr (le_max_left _ _) ht hs
      (show 0 < d ^ 2 / 16 by positivity) hbudget hPlabels
      (markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) ret.sectionModes floor low)
      hPbudget hside'
    have hlevel : d ^ 2 / 16 / (2 * (payment / ν)) = d ^ 2 / (32 * (payment / ν)) := by ring
    exact Or.inr ⟨low, hside', by simpa only [hlevel] using hcross⟩

set_option maxHeartbeats 1600000 in
open scoped Classical in
/-- A retained-gradient hit is either present at the reset or has an
    earlier normalized velocity test with its heat-window source. -/
private theorem HasLowInputSourceRegistry.retainedGradient_source
    {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal)
    {active : Register} {t : ℝ} (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (ht : t ≤ s) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hhit : ∃ q ∈ Ioo (ownershipHeatWindowStart ν 1
        (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
        (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t) t,
      ret.sourceHeatCharge ^ 2 / (32 * (payment / ν)) <
        (ret.cellTest active (S active) (hS active) (false, 0, 0, 0)).maskGradientPower u q) :
    let a := ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
    let level := ret.sourceHeatCharge ^ 2 / (32 * (payment / ν))
    let R := 4 * periodicDyadicScale (ret.taylorCutoff : ℤ)
    let D := ret.shells.biUnion periodicDyadicBandModes
    let test := ret.cellTest active (S active) (hS active) (false, 0, 0, 0)
    ∃ q ∈ Ioo a t, level < test.maskGradientPower u q ∧
      (level ≤ test.maskGradientPower u r ∨
        ∃ v ∈ Ioo r q, test.maskGradientPower u v = level ∧
          (∀ z ∈ Ico r v, test.maskGradientPower u z < level) ∧
          ∃ w : WaveVector → ComplexVelocity, IsFourierBandVelocityTest D u r v level R w ∧
            let A := Real.sqrt level / R
            ∀ reset ∈ Ico r v,
              A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (v - reset) k • w k)
                (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
              hu.HasTransportHeatPackets D w 1 R A reset v ∧
                hu.HasTransportHighInputRecord D 1 R A reset v payment) := by
  obtain ⟨frontier, hfrontier, _, _, _, _, _, _, hfrontierEq, _, _, _, _, _, _⟩ := hregistry
  have hfrontier' : 0 < ret.sourceHeatFrontier := hfrontierEq ▸ hfrontier
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hfloor : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  have hbudget : 0 < payment / ν := div_pos hpayment hν
  have hlen : 0 < T - r := sub_pos.mpr ((e.time_mem.1.trans e.time_mem.2).trans hs)
  let a := ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
    (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  let level := ret.sourceHeatCharge ^ 2 / (32 * (payment / ν))
  let R := 4 * periodicDyadicScale (ret.taylorCutoff : ℤ)
  let D := ret.shells.biUnion periodicDyadicBandModes
  let test := ret.cellTest active (S active) (hS active) (false, 0, 0, 0)
  have hd : 0 < ret.sourceHeatCharge := by dsimp only [sourceHeatCharge]; positivity
  have hlevel : 0 < level := by dsimp only [level]; positivity
  have hR : 0 < R := mul_pos (by norm_num) (periodicDyadicScale_pos _)
  have hzero : (0 : WaveVector) ∉ D := by
    intro hn
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hn
    exact periodicDyadicBandModes_zero_notMem k hk
  have hband (n : WaveVector) (hn : n ∈ D) : frequencyMagnitude n ≤ R := by
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    exact (mem_annularCutoffModes.mp
      (retainedRegistryInputModes_subset_cutoff ret.taylorCutoff ret.sectionModes ret.zero_notMem_sectionModes
        (ret.shell_subset_taylorInput k hk hnk))).2
  have htT := ht.trans_lt hs
  by_cases hreset : test.maskGradientPower u r < level
  · have hfirst := test.hasEarlierMaskGradientCrossing_of_hit hu hr (le_max_left _ _) htT hreset hhit
    obtain ⟨q, hq, hdetect, v, hv, hval, hprior, w, hw⟩ :=
      hfirst.velocityTest hu hr htT hlevel hR hband
    have hvT := hv.2.trans (hq.2.trans htT)
    have hsource := IsFourierBandVelocityTest.reset_or_heatInputRecord (hu := hu)
      hw hzero hband hν hmean hr hvT hR hlevel htail
    exact ⟨q, hq, hdetect, Or.inr ⟨v, hv, hval, hprior, w, hw, hsource⟩⟩
  · obtain ⟨q, hq, hdetect⟩ := hhit
    exact ⟨q, hq, hdetect, Or.inl (le_of_not_gt hreset)⟩

set_option maxHeartbeats 1900000 in
/-- Apply the high-input split to the actual regenerated hull's first
    total-work hit. The payment and the retained charge are independent of
    the shell and cell counts. -/
theorem exists_uniform_totalWork_payment_or_lowInput
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) {terminal : ℝ} (hterminal : 0 < terminal) :
    ∃ physical > (0 : ℝ), ∀ {r s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff),
      0 ≤ r → s < T → ∃ root cut : ℕ, root ≤ cut ∧ scale ≤ (2 : ℝ) ^ root ∧ (2 : ℝ) ^ root ≤ 2 * scale ∧
        scale * Real.sqrt scale ≤ (2 : ℝ) ^ cut ∧ (2 : ℝ) ^ cut ≤ 2 * (scale * Real.sqrt scale) ∧
        ∀ active, ret.HasTotalWorkCrossing S hS active terminal →
        ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
          (∀ t ∈ Ico r q, ret.totalWork S hS active t < terminal / 32) ∧
          (RootReceiverPhysicalPayment T ν u r q physical ∨ ret.HasRetainedLowInputWork S hS active root cut q terminal) := by
  obtain ⟨C, hC, hchoose⟩ := hu.exists_transitionRegistry_outputDependent_payment_or_lowWork hν
  let A := Real.sqrt (terminal / 4)
  have hA : 0 < A := Real.sqrt_pos.mpr (by positivity)
  let physical := ν * (terminal / 32 / 4) / (C * A)
  refine ⟨physical, by dsimp only [physical]; positivity, ?_⟩
  intro r s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs basePoint ret S hS hr hs
  obtain ⟨root, cut, hroot, hrootLower, hrootUpper, hcut, hcutUpper, hsplit⟩ := hchoose e.scale_ge_one
  refine ⟨root, cut, hroot, hrootLower, hrootUpper, hcut, hcutUpper, ?_⟩
  intro active htotal
  obtain ⟨_, q, hq, hhit, hprior, hprefix, _⟩ := htotal
  let st := ret.stage active (S active) (hS active)
  let modulations := waveBox ⌈ret.width * periodicDyadicScale (ret.cutoff : ℤ)⌉₊
  let J := modulations.product (modulations.product modulations)
  have hmask₀ (z : PeriodicFramePhase) : 0 ≤ st.mask z :=
    (periodicPairedSoftUnionMask_bounds ret.shells (ret.hull active) ret.collar (L := ret.width) ret.amplitude_nonneg z).1
  have hcap (t : ℝ) (ht : t ∈ Icc r q) : scale * ret.sectionMaskEnergy active t ≤ A ^ 2 := by
    rw [ret.sectionMaskEnergy_eq_localized, show A ^ 2 = terminal / 4 from Real.sq_sqrt (by positivity)]
    have hdiss : 0 ≤ ret.localizedMaskDissipation active t := intervalIntegral.integral_nonneg_of_forall ht.1 (fun v =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg st.mask st.maskMeasurable
          st.maskBound hmask₀ ret.localizedModes j (periodicModeSynthesis ret.localizedModes
            (fun n => velocityFourierCoeff (fun x => u (x, v)) n i)))
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (mul_nonneg hν.le hdiss))
      (zero_le_one.trans e.scale_ge_one)).trans (hprefix t ht)
  refine ⟨q, hq, hhit, hprior, ?_⟩
  have hcharge : terminal / 32 ≤ scale * ∑ second : Bool, ∑ i ∈ J, |ret.run S hS active (second, i) q| := by
    apply le_of_eq
    calc
      terminal / 32 = scale * ∑ i ∈ (Finset.univ : Finset Bool).product J, |ret.run S hS active i q| := hhit.symm
      _ = _ := congrArg (scale * ·) (Finset.sum_product (Finset.univ : Finset Bool) J
        (fun i : CellLabel => |ret.run S hS active i q|))
  rcases hsplit hr hq.1.le (hq.2.trans hs) hA ret.shells (S active) ret.sectionModes ret.zero_notMem_sectionModes
      st.mask st.maskMeasurable st.maskBound hmask₀ st.maskSupported ret.width st.core st.exterior
      st.coreMeasurable st.exteriorMeasurable J 0 (fun t ht => by
        have hreg : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt (hq.2.trans hs)⟩
        simpa only [ret.sectionMaskEnergy_eq_projected active hreg] using hcap t ht) hcharge with hpayment | hlow
  · exact Or.inl ⟨r, q, le_rfl, hq.1, le_rfl, hpayment⟩
  obtain ⟨second, w, hw, hw₁, hsupp, hwork⟩ := hlow
  let selector (j k l : ℕ) (z : PacketTriple) := if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0
  let test : PeriodicRetainedTransitionTest ret.shells ret.taylorCutoff ret.sectionModes ret.width :=
    { ret.cellTest active (S active) (hS active) (second, 0, 0, 0) with
      selector := selector
      selectorMeasurable := fun j k l => by dsimp only [selector]; split_ifs; exacts [hw j k l, measurable_const]
      selectorBound := fun j k l z => by dsimp only [selector]; split_ifs; exacts [hw₁ j k l z, by simp]
      selectorSupported := fun j k l z hz => by
        apply hsupp j k l z
        by_contra hzero
        exact hz (by simp [selector, hzero]) }
  refine Or.inr ⟨test, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro j k l z hz
    apply le_of_not_gt
    intro h
    change (if max j k ≤ periodicInputCutoffAtOutput root cut l + 2 then w j k l z else 0) ≠ 0 at hz
    rw [if_neg (not_le_of_gt h)] at hz
    exact hz rfl
  · change terminal / 128 ≤ _
    exact (show terminal / 128 = terminal / 32 / 4 by ring).le.trans hwork

/-- The total-work queue records a payment or a band exit below the
    same physical threshold. -/
def HasRootReceiverTotalWork (ret : RegeneratedRetest regs basePoint) (D : Finset WaveVector)
    (hD : (0 : WaveVector) ∉ D) (x : FloorTaylorEvent) (terminal deficit calibration physical : ℝ) : Prop :=
  ∃ q ∈ Ioo r s, RootReceiverPhysicalPayment T ν u r q physical ∨
    (dissipationMeasure T ν 0 u (Ioc r q)).toReal < physical ∧
      ret.RootReceiverTotalWorkExit D hD x terminal deficit calibration q

theorem HasRootReceiverTotalWork.exists_unpaid_exit_of_small_tail
    {ret : RegeneratedRetest regs basePoint} {D : Finset WaveVector} {hD : (0 : WaveVector) ∉ D}
    {x : FloorTaylorEvent} {terminal deficit calibration physical : ℝ}
    (h : ret.HasRootReceiverTotalWork D hD x terminal deficit calibration physical)
    (hν : 0 ≤ ν) (hs : s < T) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical) :
    ∃ q ∈ Ioo r s, (dissipationMeasure T ν 0 u (Ioc r q)).toReal < physical ∧
      ret.RootReceiverTotalWorkExit D hD x terminal deficit calibration q := by
  obtain ⟨q, hq, hpay | hexit⟩ := h
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν 0
    have hsub : Ioc r q ⊆ Ioo r T := fun t ht => ⟨ht.1, ht.2.trans_lt (hq.2.trans hs)⟩
    exact (htail.not_ge ((hpay.le_prefix hu hν).trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)))).elim
  · exact ⟨q, hq, hexit⟩

theorem HasRootReceiverTotalWork.exists_exit_of_small_tail
    {ret : RegeneratedRetest regs basePoint} {D : Finset WaveVector} {hD : (0 : WaveVector) ∉ D}
    {x : FloorTaylorEvent} {terminal deficit calibration physical : ℝ}
    (h : ret.HasRootReceiverTotalWork D hD x terminal deficit calibration physical)
    (hν : 0 ≤ ν) (hs : s < T) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical) :
    ∃ q ∈ Ioo r s, ret.RootReceiverTotalWorkExit D hD x terminal deficit calibration q := by
  obtain ⟨q, hq, _, hexit⟩ := h.exists_unpaid_exit_of_small_tail hν hs htail
  exact ⟨q, hq, hexit⟩

def RootReceiverTotalWorkBound (hu : SolvesOn (before T) ν u₀ u p) (B terminal calibration physical : ℝ) : Prop :=
    ∀ {r b payment : ℝ}, r ∈ Ico 0 T → b < T →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment →
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale floor charge detector testConstant aboveTestConstant : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (U : Finset OwnershipInputPacketIndex) (D : Finset WaveVector)
      (hD : (0 : WaveVector) ∉ D) (x : FloorTaylorEvent),
      x.1 ⊆ bandAdmittedLabels U e.shells D →
      max b r < s → s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor → 4 * floor ≤ scale →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n →
      scale * highVelocityEnergy (fun y => u (y, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8 →
      ∀ m : ℕ, 0 < m → ∀ deficit > (0 : ℝ), ∀ initial ⊆ ret.events,
        ret.HasRootReceiverTotalWork D hD x terminal deficit calibration physical

set_option maxHeartbeats 7000000 in
theorem exists_uniformRootReceiverTotalWork
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    {B terminal : ℝ} (hB : 0 < B) (hterminal : 0 < terminal) :
    ∃ calibration > (0 : ℝ), ∃ physical > (0 : ℝ),
      RootReceiverTotalWorkBound hu B terminal calibration physical := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq ((WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  obtain ⟨C, hC, calibration, hcalibration, hqueue⟩ := hu.exists_totalWork_signedTraceQueue_energy_payment_or_event
    (γ := (WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) hν hu₀ hmean
  obtain ⟨residualConstant, hresidualConstant, hresidualRegistry⟩ :=
    hu.exists_retainedTransition_unmarkedResidual_crossing_registry hν.le
  let cap := Real.sqrt terminal
  let level := terminal / 64
  let physical := ν * (level / 4) / (C * (B ^ 2 * Real.sqrt B) * cap)
  have hcap : 0 < cap := Real.sqrt_pos.mpr hterminal
  have hlevel : 0 < level := by dsimp only [level]; positivity
  refine ⟨calibration, hcalibration, physical, by dsimp only [physical]; positivity, ?_⟩
  intro r b payment hr hb htail
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨Λdate, hΛdate, hdate⟩ := exists_scaleThreshold_for_rootReceiverDatedParent (B := B)
    hu hν hr hb hterminal hcalibration
  obtain ⟨ΛresidualDate, _, hresidualDate⟩ := exists_scaleThreshold_for_rootReceiverDatedParent (B := B)
    hu hν hr hb (div_pos hterminal (by norm_num : (0 : ℝ) < 4)) hresidualConstant
  let ledger := max b r
  have hledgerT : ledger < T := max_lt hb hr.2
  have hledger₀ : 0 ≤ ledger := hr.1.trans (le_max_right b r)
  let duration := T - ledger
  have hduration : 0 < duration := sub_pos.mpr hledgerT
  have hpay : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  let gradientBudget := payment / ν
  have hgradientBudget : 0 < gradientBudget := div_pos hpay hν
  obtain ⟨Λmarked, _, hmarkedPrefix⟩ := hu.exists_scale_bandGradient_after_prefix_with_loss
    (B := B) (charge := terminal / 64) (testConstant := calibration) (ρ := B / 4)
    hν hr hledgerT (by positivity) hcalibration (by positivity) 32
  obtain ⟨ΛresidualMarked, _, hresidualMarkedPrefix⟩ := hu.exists_scale_bandGradient_after_prefix_with_loss
    (B := B) (charge := (terminal / 4) / 64) (testConstant := residualConstant) (ρ := B / 4)
    hν hr hledgerT (by positivity) hresidualConstant (by positivity) 32
  let radiusFactor := 256 * max 1 B
  let heatScale := 4 * radiusFactor ^ 2 / (1 / 16 : ℝ) ^ 2
  let inputScale := 256 * 360 * (max 1 radiusFactor) ^ 3 * duration * (1 + gradientBudget)
  let frontierFloor := min
    (rootReceiverFrontierFactor B (T - r) (terminal / 64) calibration (payment / ν))
    (rootReceiverFrontierFactor B (T - r) ((terminal / 4) / 64) residualConstant (payment / ν))
  have hfrontierFloor : 0 < frontierFloor := by
    have hduration := sub_pos.mpr hr.2
    have hpayment := ENNReal.toReal_nonneg.trans_lt htail
    dsimp only [frontierFloor, rootReceiverFrontierFactor]
    exact lt_min (by positivity) (by positivity)
  let cutoffFactor := rootReceiverHeatCutoffFactor (max 1 radiusFactor) frontierFloor ν payment
  let nextHeatScale := 4 * cutoffFactor ^ 2 / (B / 4) ^ 2
  let retainedRadiusFactor := max (max 1 radiusFactor) cutoffFactor
  let retainedFrontier := frontierFloor / (5898240 * retainedRadiusFactor ^ 3 * duration * gradientBudget)
  have hretainedFrontier : 0 < retainedFrontier := by
    have hpos : 0 < retainedRadiusFactor := zero_lt_one.trans_le ((le_max_left 1 radiusFactor).trans (le_max_left _ _))
    dsimp only [retainedFrontier]
    positivity
  obtain ⟨Λmask, _, hmaskPrefix⟩ := hu.exists_scale_bandGradient_lt_on_prefix
    (ρ := (1 / 32 : ℝ)) hledgerT (by norm_num) hretainedFrontier 64
  let inputGradientBudget := 1 + gradientBudget
  let inputFrontier := retainedFrontier / (5898240 * retainedRadiusFactor ^ 3 * duration * inputGradientBudget)
  let inputFrequencyFactor := min (1 / 8192 : ℝ) (B / 64)
  let exteriorRadiusFactor := rootReceiverHeatCutoffFactor (max 1 radiusFactor) retainedFrontier ν payment
  let exteriorHeatScale := 4 * exteriorRadiusFactor ^ 2 / (1 / 512 : ℝ) ^ 2
  let exteriorInputFrontier := inputFrontier /
    (5898240 * (max 1 exteriorRadiusFactor) ^ 3 * duration * inputGradientBudget)
  let inputResetFrontier := min inputFrontier exteriorInputFrontier
  have hinputGradientBudget : 0 < inputGradientBudget := by dsimp only [inputGradientBudget]; positivity
  have hretainedRadiusFactor : 1 ≤ retainedRadiusFactor :=
    (le_max_left 1 radiusFactor).trans (le_max_left _ _)
  have hinputFrontier : 0 < inputFrontier := by
    have hrad := zero_lt_one.trans_le hretainedRadiusFactor
    dsimp only [inputFrontier]
    positivity
  have hinputResetFrontier : 0 < inputResetFrontier := by
    have hrad := zero_lt_one.trans_le (le_max_left 1 exteriorRadiusFactor)
    dsimp only [inputResetFrontier, exteriorInputFrontier]
    exact lt_min hinputFrontier (by positivity)
  have hinputFrequencyFactor : 0 < inputFrequencyFactor :=
    lt_min (by norm_num) (div_pos hB (by norm_num))
  obtain ⟨Λinput, _, hinputPrefix⟩ := hu.exists_scale_bandGradient_lt_on_prefix
    hledgerT hinputFrequencyFactor hinputResetFrontier 180
  let Λbase := max (max Λdate ΛresidualDate) (max (max heatScale inputScale) (max Λmarked ΛresidualMarked))
  let Λ := max Λbase (max nextHeatScale (max Λmask (max Λinput exteriorHeatScale)))
  refine ⟨Λ, (by norm_num : (1 : ℝ) ≤ 2).trans (hΛdate.trans
    ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))), ?_⟩
  intro s scale floor charge detector testConstant aboveTestConstant seeds e regs basePoint
    ret U D hD x hx hledger hs hΛall hfloor hfloorUpper hseed hreset m hm δ hδ initial hinit
  have hΛ : Λbase ≤ scale := (le_max_left _ _).trans hΛall
  have hnextHeatScale : nextHeatScale ≤ scale := (le_max_left _ _).trans ((le_max_right _ _).trans hΛall)
  have hΛmask : Λmask ≤ scale :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛall))
  have hinputScales : max Λinput exteriorHeatScale ≤ scale :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hΛall))
  have hΛinput : Λinput ≤ scale :=
    (le_max_left _ _).trans hinputScales
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  let K := e.shells
  let M := min floor (heatInputFloor scale / 4) / 2
  let ε := terminal / (128 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 32 := by
    rw [show scale * ε = terminal / 128 by dsimp only [ε]; field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, _, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, N, cut, hcutLo, hcutHi, deficit, hdeficit,
    frontier, hfrontier, hfrontierEq, J, records, _, hrec, hrun⟩ :=
    hqueue hr.1 hrs hs hε m e.scale_ge_one hB hcap hlevel hreset
  obtain ⟨L, hL, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ ret.width)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  obtain ⟨τ, hτ, Aenergy, hAenergy, hsmall⟩ := hsmall 0
  let E := ret.sectionModes
  let Ereg := ret.receiverSignedSection N
  let inputs := retainedRegistryInputModes (cut + 3) Ereg
  have hEreg₀ := ret.zero_notMem_receiverSignedSection N
  have hinputs₀ : (0 : WaveVector) ∉ inputs := fun h => hEreg₀ (Finset.mem_filter.mp h).1
  let labels := ownershipRegistryInputLabels J
  let admitted := bandAdmittedLabels labels K inputs
  let power (P : Finset OwnershipInputPacketIndex) := hu.ownershipInputClusterPower P r
  let cutoff := 4 * periodicDyadicScale ((cut + 3 : ℕ) : ℤ)
  have hcutoff : 0 < cutoff := mul_pos (by norm_num) (periodicDyadicScale_pos _)
  have hfloor₀ : 0 < floor := by
    have h : 0 < 8 * heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
    exact h.trans_le hfloor
  obtain ⟨gradientBound, hgradientBound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn_physicalPeriodicSource hs)
  let gradientCap := max 1 gradientBound
  have hgradientCap : 0 < gradientCap := zero_lt_one.trans_le (le_max_left _ _)
  have hgradient (q : ℝ) (hq : q ∈ Icc 0 s) :
      cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ gradientCap := by
    have htime : physicalTime 1 0 q = q := by simp [physicalTime]
    have hregular : physicalTime 1 0 q ∈ Ico 0 T := by
      rw [htime]
      exact ⟨hq.1, hq.2.trans_lt hs⟩
    have h := hgradientBound q hq
    rw [normalizedFourierSourceAt, dif_pos hregular, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, htime] at h
    exact h.trans (le_max_right _ _)
  let heatStages (f : ℝ) (hf : 0 < f) : RootReceiverHeatStages hu (max b r) s floor cutoff f payment := fun R hR =>
    Classical.choice (hu.exists_transportHeatInputRegistry (R := R) hν (hr.1.trans (le_max_right _ _)) hledger hs
      (div_pos (Real.sqrt_pos.mpr (show 0 < f / 4 by positivity)) (by
        rcases Finset.mem_insert.mp hR with h | h
        · rw [h]; positivity
        · rw [Finset.mem_singleton.mp h]; positivity)) hpay)
  let stages := heatStages frontier hfrontier
  let markedTolerance := level / 4 / scale / 2
  have hmarkedTolerance : 0 < markedTolerance := by dsimp only [markedTolerance]; positivity
  let residualThreshold := markedTolerance / 2
  have hresidualThreshold : 0 < residualThreshold := half_pos hmarkedTolerance
  obtain ⟨residualGap, hresidualGap, residualPairs, residualFrontier, hresidualFrontier, hresidualEq,
    residualRecords, hresidualRecords, hresidual⟩ :=
    hresidualRegistry hr.1 hrs hs hresidualThreshold (cut + 3)
  have hresidualCalibration : residualFrontier = recurrentInputRegistryFrontier u r s ((terminal / 4) / 64 / 4 / scale)
      (residualConstant * periodicDyadicScale ((cut + 3 : ℕ) : ℤ) ^ 5) / 2 := by
    rw [← show residualThreshold = (terminal / 4) / 64 / 4 / scale by
      dsimp only [residualThreshold, markedTolerance, level]; ring]
    exact hresidualEq
  let residualStages := heatStages residualFrontier hresidualFrontier
  let heatFrontiers : Finset ℝ := {frontier, residualFrontier}
  let heatParameters := heatFrontiers.product (rootReceiverHeatRadii floor cutoff)
  let heatCharge (p : ℝ × ℝ) := rootReceiverHeatCharge duration p.1 p.2
  let nextHeatCharge (p : ℝ × ℝ) :=
    let f := rootReceiverMarkedGradientLevel duration p.1 p.2 gradientBudget
    let R := rootReceiverMarkedHeatRadius ν p.1 p.2 payment
    let A := Real.sqrt f / R
    ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt duration))) / Real.sqrt 2
  let heatChargeFloor (p : ℝ × ℝ) := min (heatCharge p) (nextHeatCharge p)
  have hheatParameters : heatParameters.Nonempty := ⟨(frontier, 8 * floor),
    Finset.mem_product.mpr ⟨Finset.mem_insert_self _ _, Finset.mem_insert_self _ _⟩⟩
  obtain ⟨minimumParameters, hminimumParameters, hheatMin⟩ :=
    Finset.exists_min_image heatParameters heatChargeFloor hheatParameters
  let minHeatCharge := heatChargeFloor minimumParameters
  have hminHeatCharge : 0 < minHeatCharge := by
    obtain ⟨hf, hR⟩ := Finset.mem_product.mp hminimumParameters
    have hf₀ : 0 < minimumParameters.1 := by
      rcases Finset.mem_insert.mp hf with hf | hf
      · rw [hf]; exact hfrontier
      · rw [Finset.mem_singleton.mp hf]; exact hresidualFrontier
    have hR₀ : 0 < minimumParameters.2 := by
      rcases Finset.mem_insert.mp hR with hR | hR
      · rw [hR]; positivity
      · rw [Finset.mem_singleton.mp hR]; positivity
    have hnextR := rootReceiverMarkedHeatRadius_pos ν minimumParameters.1 minimumParameters.2 payment
    dsimp only [minHeatCharge, heatChargeFloor, heatCharge, nextHeatCharge, rootReceiverMarkedGradientLevel,
      rootReceiverHeatCharge]
    exact lt_min (by positivity) (by positivity)
  let retainedHeatCharges := heatParameters.image heatCharge ∪ heatParameters.image nextHeatCharge
  have hretainedChargeMin {d : ℝ} (hd : d ∈ retainedHeatCharges) : minHeatCharge ≤ d := by
    rcases Finset.mem_union.mp hd with hmain | hnext
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hmain
      exact (hheatMin p hp).trans (min_le_left _ _)
    · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hnext
      exact (hheatMin p hp).trans (min_le_right _ _)
  let retainedHeatRegistry (d : ℝ) (hd : d ∈ retainedHeatCharges) :
      TransportHeatInputRegistry hu ledger s (B * scale)
        (Real.sqrt (d ^ 2 / (32 * gradientBudget)) / (B * scale)) payment :=
    Classical.choice (hu.exists_transportHeatInputRegistry hν hledger₀ hledger hs
      (by
        have hd₀ := hminHeatCharge.trans_le (hretainedChargeMin hd)
        positivity) hpay)
  let retainedSourceEvents := retainedHeatCharges.attach.biUnion fun d =>
    let registry := retainedHeatRegistry d d.property
    registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff))
  let retainedAmplitude (d : ℝ) := Real.sqrt (d ^ 2 / (32 * gradientBudget)) / (B * scale)
  let exteriorRadiusAt (d : ℝ) := 4 * transportHeatInputCutoff ν (B * scale) (retainedAmplitude d) payment
  let exteriorLevelAt (d : ℝ) := transportHeatInputLevel ν duration (B * scale) (retainedAmplitude d) payment / 8 / 2
  have hexteriorRadiusPos (d : ℝ) : 0 < exteriorRadiusAt d := by
    have h := rootReceiverMarkedHeatRadius_pos ν (4 * (d ^ 2 / (32 * gradientBudget))) (B * scale) payment
    simpa only [exteriorRadiusAt, retainedAmplitude, rootReceiverMarkedHeatRadius,
      show 4 * (d ^ 2 / (32 * gradientBudget)) / 4 = d ^ 2 / (32 * gradientBudget) by ring] using h
  have hexteriorLevelPos (d : ℝ) (hd : d ∈ retainedHeatCharges) : 0 < exteriorLevelAt d := by
    have hcharge := hminHeatCharge.trans_le (hretainedChargeMin hd)
    dsimp only [exteriorLevelAt, retainedAmplitude, transportHeatInputLevel]
    positivity
  let exteriorHeatRegistry (d : ℝ) (hd : d ∈ retainedHeatCharges) :
      TransportHeatInputRegistry hu ledger s (exteriorRadiusAt d)
        (Real.sqrt (exteriorLevelAt d) / exteriorRadiusAt d) payment :=
    Classical.choice (hu.exists_transportHeatInputRegistry hν hledger₀ hledger hs
      (div_pos (Real.sqrt_pos.mpr (hexteriorLevelPos d hd)) (hexteriorRadiusPos d)) hpay)
  let exteriorSourceEvents := retainedHeatCharges.attach.biUnion fun d =>
    let registry := exteriorHeatRegistry d d.property
    registry.splitEvents K (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff))
  let nextHeatStages (f : ℝ) (hf : 0 < f) :
      RootReceiverMarkedHeatStages hu (max b r) s floor cutoff f payment := fun R hR =>
    Classical.choice (hu.exists_transportHeatInputRegistry hν (hr.1.trans (le_max_right _ _)) hledger hs
      (div_pos (Real.sqrt_pos.mpr (by
        have hR₀ : 0 < R := by
          rcases Finset.mem_insert.mp hR with h | h
          · rw [h]; positivity
          · rw [Finset.mem_singleton.mp h]; positivity
        have hduration := sub_pos.mpr hledgerT
        dsimp only [rootReceiverMarkedGradientLevel, rootReceiverHeatCharge]
        positivity)) (rootReceiverMarkedHeatRadius_pos ν f R payment)) hpay)
  let nextStages := nextHeatStages frontier hfrontier
  let nextResidualStages := nextHeatStages residualFrontier hresidualFrontier
  let gradientTolerance := minHeatCharge ^ 2 / (8 * gradientCap * gradientBudget)
  have hgradientTolerance : 0 < gradientTolerance := by dsimp only [gradientTolerance]; positivity
  let workPairs := stages.spatialPairs ∪ residualStages.spatialPairs ∪ residualPairs
  obtain ⟨δwork, hδwork, hmarkedWork⟩ :=
    hu.exists_retainedTransition_markedResidualWork_bound hν.le hs (cut + 3) workPairs hmarkedTolerance
  let δresidual := min δ δwork
  have hδresidual : 0 < δresidual := lt_min hδ hδwork
  let nextEvents := nextStages.admittedEvents K ∪ nextResidualStages.admittedEvents K
  let heatEvents := (stages.admittedRecords K ∪ residualStages.admittedRecords K) ∪ nextEvents
  let nextSplitEvents := nextStages.splitEvents K ∪ nextResidualStages.splitEvents K
  let heatSplitEvents := (stages.splitEvents K ∪ residualStages.splitEvents K) ∪ nextSplitEvents
  let residualLabels := ownershipRegistryInputLabels residualPairs
  let residualAdmitted := bandAdmittedLabels residualLabels K inputs
  let residualEvents := floorTaylorQueueEvents residualAdmitted (admittedQueueRecords residualRecords residualAdmitted)
    r residualFrontier power
  have hresidualAdmitted (y : FloorTaylorEvent) (hy : y ∈ residualEvents) : y.1 ⊆ residualAdmitted := by
    rcases Finset.mem_union.mp hy with hrecord | hreset
    · exact (Finset.mem_filter.mp hrecord).2
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hreset
      exact Finset.mem_powerset.mp (Finset.mem_filter.mp hP).1
  let retainedEvents := (heatEvents ∪ heatSplitEvents) ∪ (residualEvents ∪ (retainedSourceEvents ∪ exteriorSourceEvents))
  have hnextEvents : nextEvents ⊆ retainedEvents :=
    Finset.subset_union_right.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  have hprimarySplits : stages.splitEvents K ⊆ retainedEvents :=
    Finset.subset_union_left.trans
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hresidualSplits : residualStages.splitEvents K ⊆ retainedEvents :=
    Finset.subset_union_right.trans
      (Finset.subset_union_left.trans (Finset.subset_union_right.trans Finset.subset_union_left))
  have hnextSplits : nextSplitEvents ⊆ retainedEvents :=
    Finset.subset_union_right.trans (Finset.subset_union_right.trans Finset.subset_union_left)
  let extraEvents := ret.events ∪ retainedEvents
  let allEvents := floorTaylorQueueEvents admitted (admittedQueueRecords records admitted) r frontier power ∪ extraEvents
  let centers := K.image Int.toNat
  let seedTrace (_ : ℤ) (n : WaveVector) : Set PacketPoint := {(torusPoint basePoint, n)}
  let fixed := floorTaylorCanonicalHull centers L ret.seedBase floorTaylorEventPacketSeed {x} {x}
  let fixedTrace := floorTaylorCanonicalTraceSets centers L seedTrace floorTaylorEventPacketSeed
  let base (k : ℤ) : Finset ((WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) :=
    (fixed k).map ⟨Sum.inl, Sum.inl_injective⟩
  let tags := floorTaylorCanonicalTraceTags (γ := WaveVector ⊕ FloorTaylorEvent) centers L floorTaylorEventPacketSeed
  let Ω := floorTaylorCanonicalTraceSets centers L fixedTrace floorTaylorEventPacketSeed
  let H := floorTaylorQueueHull base tags allEvents
  have hfixed (k : ℤ) (hk : k ∈ K) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ fixed k) :
      (fixedTrace k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K centers L ret.seedBase seedTrace (fun _ _ _ _ => Set.singleton_nonempty _)
      floorTaylorEventPacketSeed {x} {x} k hk j hj
  have hΩ (active : Register) (k : ℤ) (hk : k ∈ K) (j : (WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent)
      (hj : j ∈ H active k) : (Ω k j).Nonempty :=
    floorTaylorCanonicalTraceSets_nonempty K centers L fixed fixedTrace hfixed floorTaylorEventPacketSeed
      allEvents active k hk j hj
  have hL₀L := (le_max_left L₀ ret.width).trans hLmin
  let ρ := periodicDyadicTraceCollar (zero_lt_one.trans_le hL) Ω
  have hρ (active : Register) (_ : active ∈ allEvents.powerset) (k : ℤ) (hk : k ∈ K)
      (j : (WaveVector ⊕ FloorTaylorEvent) ⊕ FloorTaylorEvent) (hj : j ∈ H active k) :
      Measurable (ρ k j) :=
    periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le hL) (hΩ active k hk j hj)
  let marked (active : Register) := floorTaylorQueueMarks active ∩ admitted
  have hsourceCover (active : Register) (ha : active ∈ allEvents.powerset)
      (j : OwnershipInputPacketIndex) (hj : j ∈ marked active) (n : WaveVector)
      (hn : n ∈ inputs ∩ ownershipInputPacketModes j) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ K ∧ (H active k).Nonempty :=
    floorTaylorCanonicalHull_covers_selected_input_bands K L fixed allEvents active (Finset.mem_powerset.mp ha)
      inputs hinputs₀ (marked active) Finset.inter_subset_left
      (fun j hj => (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2) j hj n hn k hk
  have hreceiverCover (active : Register) (_ : active ∈ allEvents.powerset)
      (j : OwnershipInputPacketIndex) (hj : j ∈ x.1) (n : WaveVector)
      (hn : n ∈ D ∩ ownershipInputPacketModes j) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ K ∧ (H active k).Nonempty := by
    have hxmark : x.1 ⊆ floorTaylorQueueMarks ({x} : Register) := fun j hj =>
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_singleton_self _, hj⟩
    obtain ⟨hkK, htag⟩ := floorTaylorCanonicalHull_covers_selected_input_bands K L ret.seedBase {x} {x}
      Finset.Subset.rfl D hD x.1 hxmark (fun j hj => (Finset.mem_filter.mp (hx hj)).2) j hj n hn k hk
    obtain ⟨tag, htag⟩ := htag
    exact ⟨hkK, ⟨Sum.inl tag, Finset.mem_union_left _ (Finset.mem_map.mpr ⟨tag, htag, rfl⟩)⟩⟩
  let residualMarks (active : Register) := floorTaylorQueueMarks (active ∩ retainedEvents)
  have hresidualCover (active : Register) (ha : active ∈ allEvents.powerset) (j : OwnershipInputPacketIndex)
      (hj : j ∈ residualMarks active) (n : WaveVector) (hn : n ∈ inputs ∩ ownershipInputPacketModes j)
      (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H active k).Nonempty := by
    apply floorTaylorCanonicalHull_covers_selected_input_bands K L fixed allEvents active (Finset.mem_powerset.mp ha)
      inputs hinputs₀ (residualMarks active) (fun j hj => ?_) (fun j hj n hn k hk => ?_) j hj n hn k hk
    · obtain ⟨event, hevent, hj⟩ := Finset.mem_biUnion.mp hj
      exact Finset.mem_biUnion.mpr ⟨event, (Finset.mem_inter.mp hevent).1, hj⟩
    · obtain ⟨event, hevent, hj⟩ := Finset.mem_biUnion.mp hj
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hevent).2 with hheat | hresidual
      · rcases Finset.mem_union.mp hheat with hheat | hsplit
        · have hfit : RootReceiverHeatFits K event := by
            rcases Finset.mem_union.mp hheat with h | h
            · rcases Finset.mem_union.mp h with h | h
              · exact (Finset.mem_filter.mp h).2
              · exact (Finset.mem_filter.mp h).2
            · rcases Finset.mem_union.mp h with h | h
              · exact (Finset.mem_filter.mp h).2
              · exact (Finset.mem_filter.mp h).2
          exact hfit j hj n (Finset.mem_inter.mp hn).2 k hk
        · have hnCut := retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀ (Finset.mem_inter.mp hn).1
          rcases Finset.mem_union.mp hsplit with h | h
          · rcases Finset.mem_union.mp h with h | h
            · exact stages.splitEvents_cover h hj hnCut (Finset.mem_inter.mp hn).2 hk
            · exact residualStages.splitEvents_cover h hj hnCut (Finset.mem_inter.mp hn).2 hk
          · rcases Finset.mem_union.mp h with h | h
            · exact nextStages.splitEvents_fit h j hj n (Finset.mem_inter.mp hn).2 k hk
            · exact nextResidualStages.splitEvents_fit h j hj n (Finset.mem_inter.mp hn).2 k hk
      · rcases Finset.mem_union.mp hresidual with hresidual | hsource
        · exact (Finset.mem_filter.mp (hresidualAdmitted event hresidual hj)).2 n hn k hk
        · rcases Finset.mem_union.mp hsource with hretained | hexterior
          · obtain ⟨d, _, he⟩ := Finset.mem_biUnion.mp hretained
            exact TransportHeatInputRegistry.splitEvents_fit (retainedHeatRegistry d d.property) he
              j hj n (Finset.mem_inter.mp hn).2 k hk
          · obtain ⟨d, _, he⟩ := Finset.mem_biUnion.mp hexterior
            exact TransportHeatInputRegistry.splitEvents_fit (exteriorHeatRegistry d d.property) he
              j hj n (Finset.mem_inter.mp hn).2 k hk
  obtain ⟨Asource, hAsource, hsource⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    allEvents.powerset K Ereg inputs hEreg₀ (Finset.filter_subset _ _) H marked ρ L hρ hsourceCover hdeficit
  obtain ⟨Areceiver, hAreceiver, hreceiver⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    allEvents.powerset K D D hD Finset.Subset.rfl H (fun _ => x.1) ρ L hρ hreceiverCover hδ
  obtain ⟨Aresidual, hAresidual, hretainResidual⟩ := exists_pairedSoftUnion_amplitude_retains_supported_packets
    allEvents.powerset K Ereg inputs hEreg₀ (Finset.filter_subset _ _) H residualMarks ρ L hρ hresidualCover hδresidual
  let gradientModes (active : Register) := ownershipInputClusterModes (residualMarks active) ∩ inputs
  have hgradientCover (active : Register) (ha : active ∈ allEvents.powerset) (n : WaveVector)
      (hn : n ∈ gradientModes active) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ K ∧ (H active k).Nonempty := by
    obtain ⟨hpackets, hnInput⟩ := Finset.mem_inter.mp hn
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hpackets
    exact hresidualCover active ha j hj n (Finset.mem_inter.mpr ⟨hnInput, hnj⟩) k hk
  obtain ⟨Agradient, hAgradient, hgradientRetained⟩ := exists_pairedSoftUnion_amplitude_retains_markedModes
    allEvents.powerset K Ereg hEreg₀ H gradientModes ρ L hρ
    (fun _ _ => Finset.inter_subset_right.trans (Finset.filter_subset _ _)) hgradientCover hgradientTolerance
  let cover := K.filter fun k => (ret.seedBase k).Nonempty
  have hseedCover (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover :=
    Finset.mem_filter.mpr ⟨e.seed_shells n hn k hk, n, Finset.mem_filter.mpr ⟨hn, hk⟩⟩
  have hbaseNonempty (k : ℤ) (hk : k ∈ cover) : (H ∅ k).Nonempty := by
    obtain ⟨n, hn⟩ := (Finset.mem_filter.mp hk).2
    have htag : Sum.inl n ∈ fixed k := Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, hn, rfl⟩)
    exact ⟨Sum.inl (Sum.inl n), Finset.mem_union_left _ (Finset.mem_map.mpr ⟨Sum.inl n, htag, rfl⟩)⟩
  have hreg := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.1.trans hrs.le, hs⟩)
  have hseedE : seeds ⊆ E := e.seeds_in_section.trans
    (Finset.subset_union_left.trans (Finset.subset_union_left.trans Finset.subset_union_left))
  obtain ⟨Aseed, hAseed, hkeep⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover
    hreg.1.continuous hreg.2.1 seeds (fun h => ret.zero_notMem_sectionModes (hseedE h))
    hscale hterminal hseed cover hseedCover (H ∅) ρ L
    (fun k hk => hρ ∅ (Finset.mem_powerset.mpr (Finset.empty_subset _)) k (Finset.mem_filter.mp hk).1) hbaseNonempty
  let A := max (max Aseed Aenergy) (max Asource (max Areceiver (max Aresidual Agradient)))
  have hA : 0 ≤ A := hAenergy.trans ((le_max_right _ _).trans (le_max_left _ _))
  let mask (active : Register) := periodicPairedSoftUnionMask K (H active) ρ A L
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
  let budget := terminal / 8 + 2 * (scale * error + level)
  have hsmall' : scale * (error + ∑ _ ∈ periodicTransitionLabels L 0, τ) < terminal / 32 := by
    simpa only [error, mul_one, one_mul] using hsmall A (show Aenergy ≤ A from (le_max_right _ _).trans (le_max_left _ _))
  have herr := (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => hτ.le)) hscale.le).trans_lt hsmall'
  have hbudget : budget < terminal / 4 := by dsimp only [budget, level]; linarith only [herr, hterminal]
  have hcapBudget : budget ≤ cap ^ 2 := by
    rw [Real.sq_sqrt hterminal.le]
    exact hbudget.le.trans (by linarith only [hterminal])
  let α := Real.sqrt scale / 16
  let accepted (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q R : ℝ)
      (hR : R ∈ rootReceiverHeatRadii floor cutoff) (time : ℝ) (modes : Finset WaveVector) (event : FloorTaylorEvent) :=
    ¬ RootReceiverHeatFits K event ∨
    ownershipInputClusterModes event.1 ⊆ inputs ∧
    ∃ marked : Finset OwnershipInputPacketIndex, event.1 ⊆ marked ∧ test.RetainsResidualInputs δ marked ∧
      stages.CompleteResolution nextStages hR α (B * scale) time modes marked test inputs gradientCap scale ∧
      |test.markedResidualWork hu workPairs marked r q| ≤ markedTolerance ∧
      markedTolerance ≤ test.unmarkedResidualWork hu workPairs marked r q ∧
      ∃ v ∈ Ioo r q, test.unmarkedResidualWork hu workPairs marked r v = residualThreshold ∧
        (∀ t ∈ Ico r v, test.unmarkedResidualWork hu workPairs marked r t < residualThreshold) ∧
        v - residualGap ∈ Ioo r v ∧
        residualThreshold / 2 ≤ test.unmarkedResidualWork hu workPairs marked r (v - residualGap) ∧
        EarlierOutsideRootBandInputEvent residualLabels residualRecords power inputs r residualFrontier floor (B * scale)
          (v - residualGap) ∧
        OneSidedInputVelocityTest residualLabels u r (v - residualGap) residualFrontier floor (B * scale) cutoff ∧
        ret.RootReceiverOrderedParent residualLabels residualFrontier cutoff (v - residualGap) residualStages
          (fun R hR time modes parent => ¬ RootReceiverHeatFits K parent ∨ parent.1 ⊆ marked ∧
            residualStages.CompleteResolution nextResidualStages hR α (B * scale) time modes marked test
              inputs gradientCap scale)
  let settledExit (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) :=
    (∀ j ∈ x.1, let f := periodicSolenoidalSectionSignal D hD (ownershipInverseGradientPacket D j)
      16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
        ∂periodicMultiscaleMeasure) ≤ δ ^ 2) ∧
    ret.RootReceiverOrderedParent labels frontier cutoff q stages (accepted test q)
  let step (active : Register) (q : ℝ) :=
    RootReceiverPhysicalPayment T ν u r q physical ∨
      ∃ y ∈ extraEvents, y ∉ active ∧ (y.2 = r ∨ y.2 ∈ Ioo r q)
  let keep (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) :=
    RootReceiverPhysicalPayment T ν u r q physical ∨
      (dissipationMeasure T ν 0 u (Ioc r q)).toReal < physical ∧ settledExit test q
  have hretains (active : Register) (ha : active ⊆ allEvents) (j : OwnershipInputPacketIndex)
      (hj : j ∈ floorTaylorQueueMarks active) (hj' : j ∈ admitted) :=
    hsource A ((le_max_left _ _).trans (le_max_right _ _)) active (Finset.mem_powerset.mpr ha) j (Finset.mem_inter.mpr ⟨hj, hj'⟩)
  have hroot (k : ℤ) (hk : k ∈ K) : k ∈ ret.shells :=
    Finset.mem_union_left _ (Finset.mem_union_left _ hk)
  have hheatScale : heatScale ≤ scale := (le_max_left _ _).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans hΛ))
  have hinputScale : inputScale ≤ scale := (le_max_right _ _).trans
    ((le_max_left _ _).trans ((le_max_right _ _).trans hΛ))
  have hscale64 : 64 ≤ scale := by
    have hfactor : 1 ≤ radiusFactor :=
      (by norm_num : (1 : ℝ) ≤ 256 * 1).trans (mul_le_mul_of_nonneg_left (le_max_left 1 B) (by norm_num))
    calc
      (64 : ℝ) ≤ 4 * 1 ^ 2 / (1 / 16 : ℝ) ^ 2 := by norm_num
      _ ≤ heatScale := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ zero_le_one hfactor 2) (by norm_num)) (sq_nonneg _)
      _ ≤ scale := hheatScale
  have hmarkedScale : Λmarked ≤ scale := (le_max_left _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hresidualMarkedScale : ΛresidualMarked ≤ scale := (le_max_right _ _).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans hΛ))
  have hmarkedReset {f : ℝ} (hf : f ∈ heatFrontiers) (D : Finset WaveVector)
      (hD : ∀ n ∈ D, (B / 4) * Real.sqrt scale ≤ frequencyMagnitude n) :
      (∑ n ∈ D, frequencyMagnitude n ^ 2 * velocityModeEnergy (fun x => u (x, max b r)) n) <
        (f / 2) / scale ^ 32 := by
    apply lt_of_not_ge
    intro h
    rcases Finset.mem_insert.mp hf with hmain | hresidual
    · exact (lt_irrefl (max b r)) (hmarkedPrefix hrs hs hmarkedScale (le_max_right b r)
        cut hcutHi (hmain.trans hfrontierEq) D hD h)
    · exact (lt_irrefl (max b r)) (hresidualMarkedPrefix hrs hs hresidualMarkedScale (le_max_right b r)
        cut hcutHi ((Finset.mem_singleton.mp hresidual).trans hresidualCalibration) D hD h)
  have hblockDissipation : (dissipationMeasure T ν 0 u (Ioc r s)).toReal ≤ payment := by
    let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have hsub : Ioc r s ⊆ Ioo r T := fun _ hx => ⟨hx.1, hx.2.trans_lt hs⟩
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans htail.le
  have hfrontierBound {f : ℝ} (hf : f ∈ heatFrontiers) : frontierFloor / scale ^ 22 ≤ f := by
    rcases Finset.mem_insert.mp hf with hmain | hresidual
    · rw [hmain, hfrontierEq]
      exact (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (SolvesOn.rootReceiverFrontier_ge hu hν hr.1 hrs hs e.scale_ge_one
          (by positivity : 0 < terminal / 64) hcalibration hpay hblockDissipation cut hcutHi)
    · rw [Finset.mem_singleton.mp hresidual, hresidualCalibration]
      exact (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)).trans
        (SolvesOn.rootReceiverFrontier_ge hu hν hr.1 hrs hs e.scale_ge_one
          (by positivity : 0 < (terminal / 4) / 64) hresidualConstant hpay hblockDissipation cut hcutHi)
  have hminHeatLevel : retainedFrontier / scale ^ 60 ≤ minHeatCharge ^ 2 / (32 * gradientBudget) := by
    obtain ⟨hfMem, hRMem⟩ := Finset.mem_product.mp hminimumParameters
    let f := minimumParameters.1
    let R := minimumParameters.2
    let nextRadius := rootReceiverMarkedHeatRadius ν f R payment
    let nextLevel := rootReceiverMarkedGradientLevel duration f R gradientBudget
    have hfBound := hfrontierBound hfMem
    have hf : 0 < f := (div_pos hfrontierFloor (pow_pos hscale _)).trans_le hfBound
    have hR : 0 < R := by
      rcases Finset.mem_insert.mp hRMem with h | h
      · change R = 8 * floor at h
        rw [h]
        positivity
      · have heq : R = 4 * cutoff := Finset.mem_singleton.mp h
        rw [heq]
        positivity
    have hRcap : R ≤ max 1 radiusFactor * scale ^ 2 :=
      (rootReceiverHeatRadius_le e.scale_ge_one hfloorUpper hcutHi hRMem).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    have hRlarge : R ≤ retainedRadiusFactor * scale ^ 10 := hRcap.trans
      (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ e.scale_ge_one (by decide)) (sq_nonneg _) (by positivity))
    have hprimary : frontierFloor / scale ^ 30 ≤ f :=
      (div_le_div_of_nonneg_left hfrontierFloor.le (by positivity)
        (pow_le_pow_right₀ e.scale_ge_one (by decide))).trans hfBound
    have hnext : frontierFloor / scale ^ 30 ≤ nextLevel := calc
      _ = (frontierFloor / scale ^ 22) / scale ^ 8 := by
        rw [div_div, ← pow_add]
      _ ≤ f / scale ^ 8 := div_le_div_of_nonneg_right hfBound (by positivity)
      _ ≤ _ := rootReceiverMarkedGradientLevel_ge hscale64 hf (le_max_left _ _) hR hRcap
        hduration hgradientBudget hinputScale
    have hnextRadius : 0 < nextRadius := rootReceiverMarkedHeatRadius_pos ν f R payment
    have hnextCap : nextRadius ≤ retainedRadiusFactor * scale ^ 10 :=
      (rootReceiverHeatCutoff_le (le_max_left _ _) e.scale_ge_one hfrontierFloor hfBound hν hR hRcap hpay).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hfirstLevel : retainedFrontier / scale ^ 60 ≤ heatCharge minimumParameters ^ 2 / (32 * gradientBudget) := by
      have h := rootReceiverMarkedGradientLevel_ge_of_bounds e.scale_ge_one hretainedRadiusFactor hfrontierFloor hprimary
        hR hRlarge hduration hgradientBudget
      simpa only [rootReceiverMarkedGradientLevel_eq_charge, heatCharge, f, R] using h
    have hsecondLevel : retainedFrontier / scale ^ 60 ≤ nextHeatCharge minimumParameters ^ 2 / (32 * gradientBudget) := by
      have hlevel : 0 < nextLevel := (div_pos hfrontierFloor (pow_pos hscale _)).trans_le hnext
      have h := rootReceiverMarkedGradientLevel_ge_of_bounds (frontier := 4 * nextLevel)
        e.scale_ge_one hretainedRadiusFactor hfrontierFloor (hnext.trans (by linarith only [hlevel]))
        hnextRadius hnextCap hduration hgradientBudget
      have heq : rootReceiverMarkedGradientLevel duration (4 * nextLevel) nextRadius gradientBudget =
          nextHeatCharge minimumParameters ^ 2 / (32 * gradientBudget) := by
        rw [rootReceiverMarkedGradientLevel_eq_charge, rootReceiverHeatCharge,
          show 4 * nextLevel / 4 = nextLevel by ring]
      exact h.trans_eq heq
    dsimp only [minHeatCharge, heatChargeFloor]
    rcases le_total (heatCharge minimumParameters) (nextHeatCharge minimumParameters) with h | h
    · simpa only [min_eq_left h] using hfirstLevel
    · simpa only [min_eq_right h] using hsecondLevel
  have hretainedLevel {d : ℝ} (hd : minHeatCharge ≤ d) :
      retainedFrontier / scale ^ 60 ≤ d ^ 2 / (32 * gradientBudget) :=
    hminHeatLevel.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ hminHeatCharge.le hd 2) (by positivity))
  have hheatInputSplitLevel {level R : ℝ} (hlevel : retainedFrontier / scale ^ 60 ≤ level)
      (hR : 0 < R) (hRcap : R ≤ retainedRadiusFactor * scale ^ 10) :
      inputFrontier / scale ^ 90 ≤ transportHeatInputLevel ν duration R (Real.sqrt level / R) payment / 8 / 2 := by
    have hlevel₀ := (div_pos hretainedFrontier (pow_pos hscale _)).trans_le hlevel
    have hfrontier : retainedFrontier / scale ^ 60 ≤ 4 * level :=
      hlevel.trans (by linarith only [hlevel₀])
    exact (rootReceiverMarkedGradientLevel_ge_of_bounds e.scale_ge_one hretainedRadiusFactor
      hretainedFrontier hfrontier hR hRcap hduration hinputGradientBudget).trans_eq
        (rootReceiverMarkedGradientLevel_eq_transportHalfSplit duration level R ν payment)
  have hheatInputSplitReset {level R α : ℝ} (hlevel : retainedFrontier / scale ^ 60 ≤ level)
      (hR : 0 < R) (hRcap : R ≤ retainedRadiusFactor * scale ^ 10)
      (hα : inputFrequencyFactor * Real.sqrt scale ≤ α / 16)
      (P : Finset OwnershipInputPacketIndex)
      (hband : ∀ n ∈ ownershipInputClusterModes P, α / 16 ≤ frequencyMagnitude n) :
      (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
        velocityModeEnergy (fun x => u (x, ledger)) n) <
        (transportHeatInputLevel ν duration R (Real.sqrt level / R) payment / 8 / 2) / scale ^ 60 := by
    have hdecay := hinputPrefix hΛinput ⟨hledger₀, le_rfl⟩ (ownershipInputClusterModes P)
      (fun n hn => hα.trans (hband n hn))
    refine hdecay.trans_le ?_
    calc
      _ ≤ inputFrontier / scale ^ 180 := div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ inputFrontier / scale ^ 150 := div_le_div_of_nonneg_left hinputFrontier.le (by positivity)
        (pow_le_pow_right₀ e.scale_ge_one (by decide))
      _ = (inputFrontier / scale ^ 90) / scale ^ 60 := by
        rw [show scale ^ (150 : ℕ) = scale ^ 90 * scale ^ 60 by rw [← pow_add]]
        exact (div_div inputFrontier (scale ^ 90) (scale ^ 60)).symm
      _ ≤ _ := div_le_div_of_nonneg_right (hheatInputSplitLevel hlevel hR hRcap) (by positivity)
  have hretainedBand : ∀ n ∈ K.biUnion periodicDyadicBandModes,
      floor ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ B * scale := by
    intro n hn
    obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
    have hshell := ((e.shell_range k).mp hk).2
    have hband := mem_periodicDyadicBandModes.mp hnk
    exact ⟨hshell.1.trans hband.1.le, hband.2.le.trans hshell.2⟩
  have hfloorScale : Real.sqrt scale / 32 ≤ floor := by
    convert hfloor using 1
    rw [heatInputFloor]
    ring
  have hretainedReset {d : ℝ} (hd : minHeatCharge ≤ d) :
      (∑ n ∈ K.biUnion periodicDyadicBandModes, frequencyMagnitude n ^ 2 *
        velocityModeEnergy (fun x => u (x, ledger)) n) < d ^ 2 / (32 * gradientBudget) / scale ^ 4 := by
    have hdecay := hmaskPrefix hΛmask ⟨hledger₀, le_rfl⟩ (K.biUnion periodicDyadicBandModes)
      (fun n hn => (by simpa only [div_eq_mul_inv, one_mul, mul_comm] using hfloorScale :
        (1 / 32 : ℝ) * Real.sqrt scale ≤ floor).trans (hretainedBand n hn).1)
    refine hdecay.trans_le ?_
    rw [show scale ^ (64 : ℕ) = scale ^ 60 * scale ^ 4 by rw [← pow_add], ← div_div]
    exact div_le_div_of_nonneg_right (hretainedLevel hd) (by positivity)
  have hretainedRadius : 4 * (B * scale) ^ 2 ≤ floor ^ 2 * scale ^ 4 := by
    have hsize : 4096 * B ^ 2 ≤ scale := by
      have hBmax : B ^ 2 ≤ max 1 B ^ 2 := pow_le_pow_left₀ hB.le (le_max_right _ _) 2
      calc
        _ ≤ 4096 * (max 1 B) ^ 2 := mul_le_mul_of_nonneg_left hBmax (by norm_num)
        _ ≤ (4 * 256 ^ 2 / (1 / 16 : ℝ) ^ 2) * (max 1 B) ^ 2 :=
          mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = heatScale := by dsimp only [heatScale, radiusFactor]; ring
        _ ≤ _ := hheatScale
    have hfloorSq : scale / 1024 ≤ floor ^ 2 := by
      have hsq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt scale / 32 by positivity) hfloorScale 2
      rw [div_pow, Real.sq_sqrt hscale.le] at hsq
      norm_num at hsq
      exact hsq
    calc
      _ = (4096 * B ^ 2) * (scale ^ 2 / 1024) := by ring
      _ ≤ scale * (scale ^ 2 / 1024) := mul_le_mul_of_nonneg_right hsize (by positivity)
      _ = (scale / 1024) * scale ^ 2 := by ring
      _ ≤ floor ^ 2 * scale ^ 2 := mul_le_mul_of_nonneg_right hfloorSq (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e.scale_ge_one (by decide)) (sq_nonneg _)
  have hwindowDissipation {a t : ℝ} (ha : ledger ≤ a) (ht : t < T) :
      (dissipationMeasure T ν 0 u (Ioc a t)).toReal < payment := by
    let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hq =>
      ⟨((le_max_right b r).trans ha).trans_lt hq.1, hq.2.trans_lt ht⟩
    exact (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail
  have hwindowGradient {a t : ℝ} (ha : ledger ≤ a) (hat : a ≤ t) (ht : t < T) :
      (∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ≤ gradientBudget := by
    apply (le_div_iff₀ hν).mpr
    have ha₀ := (hr.1.trans (le_max_right b r)).trans ha
    rw [mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le ha₀ hat ht 0]
    exact (hwindowDissipation ha ht).le
  have hmaskSource (active : Register) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      {a t q d : ℝ} (hd : d ∈ retainedHeatCharges) (ha : ledger ≤ a) (htq : t < q) (hqs : q < s)
      (hhit : ∃ z ∈ Ioo a t, d ^ 2 / (32 * gradientBudget) < test.maskGradientPower u z) :
      PeriodicRetainedTransitionTest.HasEarlierMaskHeatInput (hu := hu) (ledger := ledger) (s := s) (a := a) (t := t)
        (α := floor) (R := B * scale) (level := d ^ 2 / (32 * gradientBudget)) (payment := payment)
        test cutoff (residualMarks active) ∨ step active q := by
    let ell := d ^ 2 / (32 * gradientBudget)
    let radius := B * scale
    let amplitude := Real.sqrt ell / radius
    let registry := retainedHeatRegistry d hd
    have hdMin := hretainedChargeMin hd
    have hdpos := hminHeatCharge.trans_le hdMin
    have hell : 0 < ell := by dsimp only [ell]; positivity
    have hradius : 0 < radius := mul_pos hB hscale
    have hamp : 0 < amplitude := div_pos (Real.sqrt_pos.mpr hell) hradius
    have htT := htq.trans (hqs.trans hs)
    have hreset : test.maskGradientPower u ledger < ell :=
      (test.maskGradientPower_le_bandGradient u ledger).trans_lt ((hretainedReset hdMin).trans_le
        (div_le_self hell.le (one_le_pow₀ e.scale_ge_one)))
    have hfirst := test.hasEarlierMaskGradientCrossing_of_hit hu hledger₀ ha htT hreset hhit
    obtain ⟨z, hz, hdetect, v, hv, hval, hprior, w, hw⟩ := hfirst.velocityTest hu hledger₀ htT hell hradius
      (fun n hn => (hretainedBand n hn).2)
    have hvT := hv.2.trans (hz.2.trans htT)
    have hvs := hv.2.le.trans (hz.2.le.trans (htq.le.trans hqs.le))
    have hpackets := IsFourierBandVelocityTest.hasTransportHeatPackets (v := w) hw hu hν hmean₀ hledger₀ hv.1 hvT hell hfloor₀ hradius
      hretainedRadius hretainedBand (hretainedReset hdMin).le
    let a' := ownershipHeatWindowStart ν floor amplitude (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger v
    have ha' : ledger ≤ a' := hpackets.1
    have hav : a' < v := hpackets.2.1
    by_cases hpaid : physical ≤ (dissipationMeasure T ν 0 u (Ioc a' v)).toReal
    · exact Or.inr (Or.inl ⟨a', v, (le_max_right b r).trans ha', hav, hv.2.le.trans (hz.2.le.trans htq.le), hpaid⟩)
    rcases hpackets.payment_or_highInputRecord_in_registry hν hmean₀ hfloor₀ hamp hledger₀ hvT hpay
      hretainedBand (fun n _ => hw.2.1 n) hw.2.2.1 (fun hba hat => registry.extracts hba hat hvs) with
      hpaid | hrecord
    · exact (hpaid.not_gt (hwindowDissipation ha' hvT)).elim
    · have hBcap : B ≤ max 1 radiusFactor := by
        refine (le_max_right 1 B).trans (le_trans ?_ (le_max_right 1 radiusFactor))
        dsimp only [radiusFactor]
        linarith only [le_max_left (1 : ℝ) B]
      have hRcap : radius ≤ retainedRadiusFactor * scale ^ 10 :=
        mul_le_mul (hBcap.trans (le_max_left _ _)) (by
          simpa only [pow_one] using (pow_le_pow_right₀ e.scale_ge_one (show (1 : ℕ) ≤ 10 by decide)))
          hscale.le (zero_lt_one.trans_le hretainedRadiusFactor).le
      have hinputLower : inputFrequencyFactor * Real.sqrt scale ≤ floor / 16 := calc
        _ ≤ (1 / 512 : ℝ) * Real.sqrt scale :=
          mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (by norm_num)) (Real.sqrt_nonneg _)
        _ = Real.sqrt scale / 32 / 16 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hfloorScale (by norm_num)
      have hinputPos : 0 < transportHeatInputLevel ν duration radius amplitude payment := by
        dsimp only [transportHeatInputLevel]
        positivity
      have hsplitReset := hheatInputSplitReset (hretainedLevel hdMin) hradius hRcap hinputLower
      have hresetToInput : (transportHeatInputLevel ν duration radius amplitude payment / 8 / 2) / scale ^ 60 ≤
          transportHeatInputLevel ν duration radius amplitude payment :=
        (div_le_self (by positivity) (one_le_pow₀ e.scale_ge_one)).trans
          ((half_le_self (by positivity)).trans (div_le_self hinputPos.le (by norm_num)))
      obtain ⟨_, child, hmem, hne, htime, hlo, hparent, _⟩ :=
        SolvesOn.HasTransportHighInputRecord.exists_recordParentBefore registry hrecord hν hamp hpay hledger₀ hvs hs
          (fun P hP => (hsplitReset P hP).trans_le hresetToInput)
      let exteriorRadius := exteriorRadiusAt d
      have hfour : 4 * ell / 4 = ell := by ring
      have hRext : 0 < exteriorRadius := hexteriorRadiusPos d
      have hRextBound : exteriorRadius ≤ exteriorRadiusFactor * scale ^ 30 := by
        have hlarge : retainedFrontier / (scale ^ 3) ^ 22 ≤ 4 * ell := by
          rw [← pow_mul, show (3 : ℕ) * 22 = 66 by decide]
          exact (div_le_div_of_nonneg_left hretainedFrontier.le (by positivity)
            (pow_le_pow_right₀ e.scale_ge_one (show (60 : ℕ) ≤ 66 by decide))).trans
            ((hretainedLevel hdMin).trans (by change ell ≤ 4 * ell; linarith only [hell]))
        have hcap : radius ≤ max 1 radiusFactor * (scale ^ 3) ^ 2 := by
          rw [← pow_mul, show (3 : ℕ) * 2 = 6 by decide]
          exact mul_le_mul hBcap (by
            simpa only [pow_one] using (pow_le_pow_right₀ e.scale_ge_one (show (1 : ℕ) ≤ 6 by decide)))
            hscale.le (zero_le_one.trans (le_max_left _ _))
        have h := rootReceiverHeatCutoff_le (le_max_left 1 radiusFactor) (one_le_pow₀ e.scale_ge_one)
          hretainedFrontier hlarge hν hradius hcap hpay
        simpa only [hfour, ← pow_mul, show (3 : ℕ) * 10 = 30 by decide] using h
      have hαSq : scale / (512 : ℝ) ^ 2 ≤ (floor / 16) ^ 2 := by
        have hfloor' : Real.sqrt scale / 512 ≤ floor / 16 := by
          simpa only [div_div, show (32 : ℝ) * 16 = 512 by norm_num] using
            div_le_div_of_nonneg_right hfloorScale (show (0 : ℝ) ≤ 16 by norm_num)
        have hsq := pow_le_pow_left₀ (show 0 ≤ Real.sqrt scale / 512 by positivity) hfloor' 2
        simpa only [div_pow, Real.sq_sqrt hscale.le] using hsq
      have hRextSmall : 4 * exteriorRadius ^ 2 ≤ (floor / 16) ^ 2 * (scale ^ 15) ^ 4 := by
        have hcoef : 4 * exteriorRadiusFactor ^ 2 ≤ scale / (512 : ℝ) ^ 2 := by
          have h := (le_max_right Λinput exteriorHeatScale).trans hinputScales
          exact ((div_le_iff₀ (show 0 < (1 / 512 : ℝ) ^ 2 by norm_num)).mp h).trans_eq (by ring)
        calc
          _ ≤ 4 * (exteriorRadiusFactor * scale ^ 30) ^ 2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hRext.le hRextBound 2) (by norm_num)
          _ = (4 * exteriorRadiusFactor ^ 2) * (scale ^ 15) ^ 4 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (hcoef.trans hαSq) (by positivity)
      have hclusterReset (P : Finset OwnershipInputPacketIndex) (hP : P ⊆ child.1) :
          (∑ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ^ 2 *
            velocityModeEnergy (fun x => u (x, ledger)) n) <
            (transportHeatInputLevel ν duration radius amplitude payment / 8 / 2) / (scale ^ 15) ^ 4 := by
        rw [← pow_mul, show (15 : ℕ) * 4 = 60 by decide]
        refine hsplitReset P ?_
        intro n hn
        obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
        exact hlo n (Finset.mem_biUnion.mpr ⟨j, hP hj, hnj⟩)
      rcases TransportHeatInputRegistry.splitSourceCrossing registry K floor (B * scale) cutoff
        (active ∩ retainedEvents) e.shell_range hfloor₀ hinputPos hledger₀ hvs hs hmem htime
        hν hmean₀ (one_le_pow₀ e.scale_ge_one) hRext hRextSmall (fun n hn => ⟨hlo n hn, hparent.1 n hn⟩)
        hclusterReset with
        hsettled | ⟨x, hx, hfresh, hxTime⟩
      · let exteriorRegistry := exteriorHeatRegistry d hd
        let acceptExterior (y : ℝ) :=
          TransportHeatInputRegistry.SettledSourceVelocitySplit exteriorRegistry K floor radius cutoff y
            ((floor / 16) / 16) (residualMarks active)
        let followExterior (P : Finset OwnershipInputPacketIndex) (y : ℝ) (z : WaveVector → ComplexVelocity) :=
          TransportHeatSignedCutoffWork T ν u₀ u (ownershipInputClusterModes P) z (floor / 16) exteriorRadius
            (Real.sqrt (exteriorLevelAt d) / exteriorRadius) ledger y payment ∧
          TransportHeatInputRegistry.HasEarlierHeatInput exteriorRegistry (ownershipInputClusterModes P)
            (floor / 16) y (acceptExterior y)
        have haccept (hfinal : TransportHeatInputRegistry.SettledSourceHeatSplit registry K floor radius cutoff v
            (residualMarks active) child followExterior) : PeriodicRetainedTransitionTest.HasEarlierMaskHeatInput
            (hu := hu) (ledger := ledger) (s := s) (a := a) (t := t) (α := floor) (R := radius)
            (level := ell) (payment := payment) test cutoff (residualMarks active) :=
          ⟨z, hz, hdetect, v, hv, hval, hprior, w, hw, hpackets, registry, exteriorRegistry, hrecord, child,
            hmem, hne, htime, hlo, hparent, hfinal⟩
        obtain ⟨split, hsplit, hsplitNe, hsplitSub, hsplitTime, hquiet, hcovered | ⟨houtside, hexit, hroute⟩⟩ :=
          hsettled
        · exact Or.inl (haccept ⟨split, hsplit, hsplitNe, hsplitSub, hsplitTime, hquiet, Or.inl hcovered⟩)
        have hacceptRoute (route : ExteriorSourceHeatRoute (hu := hu) split.1 ledger v
            (transportHeatInputLevel ν duration radius amplitude payment / 8) floor radius exteriorRadius
            followExterior) :=
          haccept ⟨split, hsplit, hsplitNe, hsplitSub, hsplitTime, hquiet, Or.inr ⟨houtside, hexit, route⟩⟩
        obtain ⟨P, hP, hPne, y, hy, hyHit, hyPrior, hlow | ⟨hbandExt, wExt, htestExt, hheat, _⟩⟩ := hroute
        · exact Or.inl (hacceptRoute ⟨P, hP, hPne, y, hy, hyHit, hyPrior, Or.inl hlow⟩)
        let exteriorLevel := exteriorLevelAt d
        let exteriorAmplitude := Real.sqrt exteriorLevel / exteriorRadius
        let start := ownershipHeatWindowStart ν (floor / 16)
          exteriorAmplitude (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger y
        by_cases hpaid : physical ≤ (dissipationMeasure T ν 0 u (Ioc start y)).toReal
        · exact Or.inr (Or.inl ⟨start, y, (le_max_right b r).trans hheat.1, hheat.2.1,
            hy.2.le.trans (hv.2.le.trans (hz.2.le.trans htq.le)), hpaid⟩)
        · have hyT := hy.2.trans hvT
          have hys := hy.2.le.trans hvs
          have hExteriorAmplitude : 0 < exteriorAmplitude :=
            div_pos (Real.sqrt_pos.mpr (hexteriorLevelPos d hd)) hRext
          have hbandHeat (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
              floor / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ exteriorRadius :=
            ⟨(hbandExt n hn).1, (hbandExt n hn).2.1⟩
          have hunpaid := hwindowDissipation hheat.1 hyT
          have hα := div_pos hfloor₀ (show (0 : ℝ) < 16 by norm_num)
          have hsigned : TransportHeatSignedCutoffWork T ν u₀ u (ownershipInputClusterModes P) wExt
              (floor / 16) exteriorRadius exteriorAmplitude ledger y payment :=
            SolvesOn.HasTransportHeatPackets.signedCutoffWork (hu := hu) hheat hν hα
              hExteriorAmplitude hledger₀ hyT hpay hbandHeat htestExt.2.2.1 hunpaid
          have hrecordExterior : hu.HasTransportHighInputRecord (ownershipInputClusterModes P) (floor / 16)
              exteriorRadius exteriorAmplitude ledger y payment (exteriorRegistry.packets : Set OwnershipSpatialSourceIndex) :=
            SolvesOn.HasTransportHeatPackets.highInputRecord_of_lowInputCharge (hu := hu) hheat hν hmean₀ hα
              hExteriorAmplitude hledger₀ hyT hpay hbandHeat (fun n _ => htestExt.2.1 n) htestExt.2.2.1
              (fun hba hyb => exteriorRegistry.extracts hba hyb hys) hunpaid
              (TransportHeatSignedCutoffWork.lowInputCharge hsigned)
          have hlevelBound : inputFrontier / (scale ^ 3) ^ 30 ≤ 4 * exteriorLevel := by
            rw [← pow_mul, show (3 : ℕ) * 30 = 90 by decide]
            exact (hheatInputSplitLevel (hretainedLevel hdMin) hradius hRcap).trans (by
              change exteriorLevel ≤ 4 * exteriorLevel
              linarith only [hexteriorLevelPos d hd])
          have hcap : exteriorRadius ≤ max 1 exteriorRadiusFactor * (scale ^ 3) ^ 10 := by
            rw [← pow_mul, show (3 : ℕ) * 10 = 30 by decide]
            exact hRextBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          have hlevelExterior : exteriorInputFrontier / scale ^ 180 ≤
              transportHeatInputLevel ν duration exteriorRadius exteriorAmplitude payment / 8 / 2 := by
            have h := (rootReceiverMarkedGradientLevel_ge_of_bounds (one_le_pow₀ e.scale_ge_one)
              (le_max_left 1 exteriorRadiusFactor) hinputFrontier hlevelBound hRext hcap hduration
              hinputGradientBudget).trans_eq
                (rootReceiverMarkedGradientLevel_eq_transportHalfSplit duration exteriorLevel exteriorRadius ν payment)
            simpa only [← pow_mul, show (3 : ℕ) * (30 + 30) = 180 by decide] using h
          have hnextLower : inputFrequencyFactor * Real.sqrt scale ≤ (floor / 16) / 16 := calc
            _ ≤ (1 / 8192 : ℝ) * Real.sqrt scale :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
            _ = Real.sqrt scale / 32 / 16 / 16 := by ring
            _ ≤ _ := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hfloorScale (by norm_num)) (by norm_num)
          have hnextReset (S : Finset OwnershipInputPacketIndex)
              (hS : ∀ n ∈ ownershipInputClusterModes S, (floor / 16) / 16 ≤ frequencyMagnitude n) :
              (∑ n ∈ ownershipInputClusterModes S, frequencyMagnitude n ^ 2 *
                velocityModeEnergy (fun x => u (x, ledger)) n) <
                transportHeatInputLevel ν duration exteriorRadius exteriorAmplitude payment / 8 / 2 := by
            calc
              _ < inputResetFrontier / scale ^ 180 := hinputPrefix hΛinput ⟨hledger₀, le_rfl⟩
                (ownershipInputClusterModes S) (fun n hn => hnextLower.trans (hS n hn))
              _ ≤ exteriorInputFrontier / scale ^ 180 :=
                div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)
              _ ≤ _ := hlevelExterior
          have hnextLevel : 0 < transportHeatInputLevel ν duration exteriorRadius exteriorAmplitude payment := by
            dsimp only [transportHeatInputLevel]
            positivity
          have hnextSplitLevel : 0 < transportHeatInputLevel ν duration exteriorRadius exteriorAmplitude payment / 8 :=
            div_pos hnextLevel (by norm_num)
          obtain ⟨_, input, hinput, hinputNe, hinputTime, hinputBand, hinputParent, _⟩ :=
            SolvesOn.HasTransportHighInputRecord.exists_recordParentBefore exteriorRegistry hrecordExterior
              hν hExteriorAmplitude hpay hledger₀ hys hs (fun S hS => (hnextReset S hS).trans_le
                ((half_le_self hnextSplitLevel.le).trans (div_le_self hnextLevel.le (by norm_num))))
          have hfinish (hinputAccepted : acceptExterior y input) :=
            hacceptRoute ⟨P, hP, hPne, y, hy, hyHit, hyPrior, Or.inr
              ⟨hbandExt, wExt, htestExt, hheat,
                ⟨hsigned, hrecordExterior, input, hinput, hinputNe, hinputTime,
                  hinputBand, hinputParent, hinputAccepted⟩⟩⟩
          have hnextResetPower (S : Finset OwnershipInputPacketIndex) (hS : S ⊆ input.1) :
              hu.ownershipInputClusterPower S ledger <
                transportHeatInputLevel ν duration exteriorRadius exteriorAmplitude payment / 8 / 2 := by
            refine (hu.ownershipInputClusterPower_le_bandGradient ⟨hledger₀, hledgerT⟩ S).trans_lt
              (hnextReset S ?_)
            intro n hn
            obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
            exact hinputBand n (Finset.mem_biUnion.mpr ⟨j, hS hj, hnj⟩)
          have hsplitResult : acceptExterior y input ∨
              ∃ x ∈ exteriorRegistry.splitEvents K
                (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff exteriorRegistry cutoff)),
                x ∉ active ∩ retainedEvents ∧ x.2 ∈ Ioc ledger input.2 := by
            refine TransportHeatInputRegistry.splitRecordedSourceCrossing exteriorRegistry K floor radius cutoff
              (active ∩ retainedEvents) e.shell_range hnextLevel hinput hinputTime
              (fun S hS => (hnextResetPower S hS).trans_le (half_le_self hnextSplitLevel.le)) ?_
            intro S hS hExit
            have hnextRadius : 0 < 4 * transportHeatInputCutoff ν exteriorRadius exteriorAmplitude payment := by
              have h := rootReceiverMarkedHeatRadius_pos ν (4 * exteriorLevel) exteriorRadius payment
              simpa only [rootReceiverMarkedHeatRadius, show 4 * exteriorLevel / 4 = exteriorLevel by ring] using h
            refine SolvesOn.exteriorInputRoute_of_band_exit hExit hledger₀
              (hinputTime.1.trans hinputTime.2) hyT hnextSplitLevel hfloor₀
              (div_pos (div_pos hfloor₀ (by norm_num)) (by norm_num)) hnextRadius
              (fun x hx => (exteriorRegistry.splitRecords_first x hx).2.2.1) ?_
              (fun Q hQ => hnextResetPower Q (hQ.trans hS)) (fun _ _ _ _ _ _ _ => trivial)
            intro n hn
            obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
            have hnInput := Finset.mem_biUnion.mpr ⟨j, hS hj, hnj⟩
            exact ⟨hinputBand n hnInput, hinputParent.1 n hnInput⟩
          rcases hsplitResult with hsettledInput | ⟨x, hx, hfresh, hxTime⟩
          · exact Or.inl (hfinish hsettledInput)
          · have hregistered : x ∈ retainedEvents :=
              Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                ⟨⟨d, hd⟩, Finset.mem_attach _ _, hx⟩)))
            exact Or.inr (Or.inr ⟨x, Finset.mem_union_right _ hregistered,
              fun hactive => hfresh (Finset.mem_inter.mpr ⟨hactive, hregistered⟩),
              Or.inr ⟨(le_max_right b r).trans_lt hxTime.1,
                hxTime.2.trans_lt (hinputTime.2.trans (hy.2.trans (hv.2.trans (hz.2.trans htq))))⟩⟩)
      · have hregistered : x ∈ retainedEvents :=
          Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_biUnion.mpr
            ⟨⟨d, hd⟩, Finset.mem_attach _ _, hx⟩)))
        exact Or.inr (Or.inr ⟨x, Finset.mem_union_right _ hregistered,
          fun hactive => hfresh (Finset.mem_inter.mpr ⟨hactive, hregistered⟩),
          Or.inr ⟨(le_max_right b r).trans_lt hxTime.1,
            hxTime.2.trans_lt (htime.2.trans (hv.2.trans (hz.2.trans htq)))⟩⟩)
  have hmarkedBudget (active : Register) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (hretain : periodicFourierModesDeficit test.mask (gradientModes active) ≤ gradientTolerance)
      {a t d : ℝ} (ha : ledger ≤ a) (hat : a < t) (ht : t ≤ s) (hd : minHeatCharge ≤ d)
      (Q : Finset OwnershipInteractionPacketIndex)
      (hmarks : ∀ z ∈ Q, z.2.1 ∈ residualMarks active ∧ z.2.2 ∈ residualMarks active)
      (hcharge : d ^ 2 / 2 ≤ ∑ z ∈ Q, ‖∫ q in Ioc a t, ⟪ownershipInteractionPacketAtom (r := a) (s := t) z q,
        normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) :
      let charged := ownershipRegistryInputLabels (Q.image Prod.snd)
      let weighted := ∫ q in Ioc a t, hu.ownershipInputClusterPower charged q * test.maskGradientPower u q
      d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower charged q ^ 2) ∧
      weighted ≤ gradientCap * test.maskDissipation u a t ∧
      d ^ 2 / 4 ≤ 2 * weighted +
        (∫ q in Ioc a t, hu.ownershipInputClusterPower charged q * markedGradientTail charged inputs u q) := by
    intro charged weighted
    have ha₀ := (hr.1.trans (le_max_right b r)).trans ha
    have htT := ht.trans_lt hs
    have hmarked (j : OwnershipInputPacketIndex) (hj : j ∈ charged) :
        j ∈ residualMarks active := by
      rcases Finset.mem_union.mp hj with hleft | hright
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hleft
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        exact (hmarks z hz).1
      · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hright
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
        exact (hmarks z hz).2
    have hboth (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ charged ∧ z.2.2 ∈ charged := by
      have hzPair := Finset.mem_image_of_mem Prod.snd hz
      exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst hzPair),
        Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd hzPair)⟩
    have hgradSub : ownershipInputClusterModes charged ∩ inputs ⊆ gradientModes active := by
      intro n hn
      obtain ⟨hmode, hnInput⟩ := Finset.mem_inter.mp hn
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hmode
      exact Finset.mem_inter.mpr ⟨Finset.mem_biUnion.mpr ⟨j, hmarked j hj, hnj⟩, hnInput⟩
    have hretainCharged :
        periodicFourierModesDeficit test.mask (ownershipInputClusterModes charged ∩ inputs) ≤ gradientTolerance :=
      (Finset.sum_le_sum_of_subset_of_nonneg hgradSub (fun n _ _ =>
        integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))).trans hretain
    have hpower := hu.sum_ownership_packet_charge_sq_on_le_input_powers
      ha₀ hat htT Q charged charged hboth (Ioc a t) measurableSet_Ioc Subset.rfl
    have hchargePower := hcharge.trans (show _ ≤ ∫ q in Ioc a t,
      hu.ownershipInputClusterPower charged q ^ 2 by simpa only [pow_two] using hpower)
    obtain ⟨hweighted, hlocalized⟩ := test.markedHeatCharge_weighted hu ha₀ hat.le htT
      charged inputs (Finset.filter_subset _ _) hgradientTolerance.le
      (fun q hq => hgradient q ⟨ha₀.trans hq.1, hq.2.trans ht⟩) hretainCharged hchargePower
    let G := ∫ q in Ioc a t, cellIntegral 0 (gradientSquared (fun x => u (x, q)))
    have hleak : gradientCap * (2 * gradientTolerance * G) ≤ minHeatCharge ^ 2 / 4 := calc
      _ ≤ gradientCap * (2 * gradientTolerance * gradientBudget) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (hwindowGradient ha hat.le htT) (by positivity)) hgradientCap.le
      _ = _ := by
        dsimp only [gradientTolerance]
        field_simp [hgradientCap.ne', hgradientBudget.ne']
        ring
    have hd' := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ hminHeatCharge.le hd 2) (show (0 : ℝ) ≤ 4 by norm_num)
    change d ^ 2 / 2 ≤ 2 * weighted + gradientCap * (2 * gradientTolerance * G) +
      ∫ q in Ioc a t, hu.ownershipInputClusterPower charged q * markedGradientTail charged inputs u q at hlocalized
    exact ⟨hchargePower, hweighted, by linarith only [hlocalized, hleak.trans hd']⟩
  have hresolveCompleteHeat (active : Register) (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (hretain : periodicFourierModesDeficit test.mask (gradientModes active) ≤ gradientTolerance)
      {R A α v q : ℝ} {D : Finset WaveVector} (registry : TransportHeatInputRegistry hu ledger s R A payment)
      (hqueue : registry.splitEvents K
        (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)) ⊆ retainedEvents)
      (hv : v ∈ Ioo ledger q) (hq : q < s) (hA : 0 < A)
      (hd : ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt duration))) / Real.sqrt 2 ∈
        retainedHeatCharges)
      (hsource : hu.HasTransportHighInputRecord D α R A ledger v payment
        (registry.packets : Set OwnershipSpatialSourceIndex)) :
      TransportHeatInputRegistry.SplitResolution registry α floor (B * scale) cutoff v
        D (residualMarks active) test inputs gradientCap ∨ step active q := by
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger v
    let splitCutoff := TransportHeatInputRegistry.splitInputCutoff registry cutoff
    let coveredActive := (active ∩ retainedEvents).filter (RootReceiverHeatFits K)
    let coveredMarks := floorTaylorQueueMarks coveredActive
    have hva := hv.2.trans hq
    have hvT := hva.trans hs
    have ha : ledger ≤ a := le_max_left _ _
    have hledger₀ := hr.1.trans (le_max_right b r)
    have hinputCut : annularCutoffModes (transportHeatInputCutoff ν R A payment) ⊆
        annularCutoffModes splitCutoff := by
      intro n hn
      obtain ⟨hn₀, hfreq⟩ := mem_annularCutoffModes.mp hn
      exact mem_annularCutoffModes.mpr ⟨hn₀, hfreq.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
    rcases registry.markedCharge_or_splitInput hsource hν hledger₀ hv.1 hva.le hs hA hpay.le K
      (annularCutoffModes splitCutoff) hinputCut coveredActive (hwindowDissipation ha hvT).le with
      ⟨Q, hQ, hcharge⟩ | ⟨y, hy, hfresh, hwhen⟩ | hout
    · have hav : a < v := by
        obtain ⟨_, _, _, _, _, _, w, hw, _, _⟩ := hsource
        exact hw.1.trans hw.2
      let charged := ownershipRegistryInputLabels (Q.image Prod.snd)
      have hlift {j : OwnershipInputPacketIndex} (hj : j ∈ coveredMarks) : j ∈ residualMarks active := by
        obtain ⟨event, hevent, hj⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨event, (Finset.mem_filter.mp hevent).1, hj⟩
      have hmark (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) :
          z.2.1 ∈ residualMarks active ∧ z.2.2 ∈ residualMarks active :=
        let h := (Finset.mem_filter.mp (hQ z hz).1).2
        ⟨hlift h.1, hlift h.2⟩
      have hslot (j : OwnershipInputPacketIndex) (hj : j ∈ coveredMarks)
          (hcontact : (ownershipInputPacketModes j ∩ annularCutoffModes (transportHeatInputCutoff ν R A payment)).Nonempty) :
          ownershipInputPacketModes j ⊆ inputs := by
        intro n hn
        obtain ⟨event, hevent, hjEvent⟩ := Finset.mem_biUnion.mp hj
        have hfit := (Finset.mem_filter.mp hevent).2
        rcases hlabel : j.1 with z | d
        · obtain ⟨m, hm⟩ := hcontact
          have hm₀ : m = 0 := by
            simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inl, Finset.mem_singleton] using
              (Finset.mem_inter.mp hm).1
          exact ((mem_annularCutoffModes.mp (Finset.mem_inter.mp hm).2).1 hm₀).elim
        · have hnBand : n ∈ periodicDyadicBandModes d.1 := by
            simpa only [ownershipInputPacketModes, hlabel, Sum.elim_inr] using hn
          have hk := hfit j hjEvent n hn d.1 hnBand
          exact Finset.mem_filter.mpr ⟨test.sectionCovered _ hk hnBand, (mem_periodicDyadicBandModes.mp hnBand).2.le.trans
            (((e.shell_range d.1).mp hk).2.2.trans hcutLo)⟩
      have hcoverage : ownershipInputClusterModes charged ⊆ inputs := by
        intro n hn
        obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
        rcases Finset.mem_union.mp hj with hj₁ | hj₂
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj₁
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
          exact hslot z.2.1 (Finset.mem_filter.mp (hQ z hz).1).2.1
            (hQ z hz).2.meets_both_inputs.1 hnj
        · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj₂
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hp
          exact hslot z.2.2 (Finset.mem_filter.mp (hQ z hz).1).2.2
            (hQ z hz).2.meets_both_inputs.2 hnj
      have htailZero (q : ℝ) : markedGradientTail charged inputs u q = 0 := by
        have hempty : ownershipInputClusterModes charged \ inputs = ∅ :=
          Finset.eq_empty_iff_forall_notMem.mpr fun n hn =>
            (Finset.mem_sdiff.mp hn).2 (hcoverage (Finset.mem_sdiff.mp hn).1)
        unfold markedGradientTail
        rw [hempty, Finset.sum_empty]
      have hdMin := hretainedChargeMin hd
      obtain ⟨hpower, hweighted, hbudget⟩ := hmarkedBudget active test hretain ha hav hva.le hdMin Q hmark hcharge
      let d := ((A / 2) / 2 / (2 * (Real.sqrt (360 * max 1 R) * Real.sqrt duration))) / Real.sqrt 2
      let weighted := ∫ q in Ioc a v, hu.ownershipInputClusterPower charged q * test.maskGradientPower u q
      change d ^ 2 / 4 ≤ 2 * weighted +
        (∫ q in Ioc a v, hu.ownershipInputClusterPower charged q * markedGradientTail charged inputs u q) at hbudget
      simp only [htailZero, mul_zero, integral_zero, add_zero] at hbudget
      have hmask : d ^ 2 / 4 ≤ gradientCap * (2 * test.maskDissipation u a v) := by
        change weighted ≤ gradientCap * test.maskDissipation u a v at hweighted
        rw [mul_left_comm gradientCap 2]
        linarith only [hweighted, hbudget]
      have hcharge' : d ^ 2 / 8 ≤ 2 * weighted := by
        linarith only [hbudget, sq_nonneg d]
      have hPbudget := (hu.integral_ownershipInputClusterPower_le_gradient (hledger₀.trans ha) hvT charged 0)
        |>.trans (hwindowGradient ha hav.le hvT)
      have hearlier := test.exists_earlier_maskGradientPower hu (hledger₀.trans ha) hvT
        (hminHeatCharge.trans_le hdMin) hgradientBudget charged hPbudget hcharge'
      have hlower : d ^ 2 / (8 * gradientCap) ≤ test.maskDissipation u a v :=
        (div_le_iff₀ (mul_pos (by norm_num) hgradientCap)).mpr (by nlinarith only [hmask])
      have hphysical : ν * d ^ 2 / (8 * gradientCap) ≤ (dissipationMeasure T ν 0 u (Ioc a v)).toReal := by
        rw [mul_div_assoc]
        exact (mul_le_mul_of_nonneg_left hlower hν.le).trans
          (test.viscosity_mul_maskDissipation_le hu hν.le (hledger₀.trans ha) hav.le hvT)
      by_cases hpaid : physical ≤ (dissipationMeasure T ν 0 u (Ioc a v)).toReal
      · exact Or.inr (Or.inl ⟨a, v, (le_max_right b r).trans ha, hav, hv.2.le, hpaid⟩)
      · rcases hmaskSource active test hd ha hv.2 hq hearlier with hfirst | hstep
        · exact Or.inl (Or.inl ⟨Q, fun z hz => ⟨Finset.mem_filter.mpr
            ⟨(Finset.mem_filter.mp (hQ z hz).1).1, hmark z hz⟩, (hQ z hz).2⟩, hcharge,
            hpower, hcoverage, hmask, hfirst, hphysical⟩)
        · exact Or.inr hstep
    · have hyRetained := hqueue hy
      have hyFit := TransportHeatInputRegistry.splitEvents_fit registry hy
      refine Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hyRetained,
        (fun hyActive => hfresh (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hyActive, hyRetained⟩, hyFit⟩)), ?_⟩)
      have htime : y.2 ∈ Ico ledger q := hwhen.elim
        (fun hy => ⟨hy.ge, hy.trans_lt (hv.1.trans hv.2)⟩)
        (fun hy => ⟨hy.1.le, hy.2.trans hv.2⟩)
      exact ((le_max_right b r).trans htime.1).eq_or_lt.elim
        (fun heq => Or.inl heq.symm) (fun hlt => Or.inr ⟨hlt, htime.2⟩)
    · have houtside := hout.outside_root_band e.shell_range
      have hsplit₀ : 0 < splitCutoff := hcutoff.trans_le ((le_max_left _ _).trans (le_max_left _ _))
      have hlevel : 0 < transportHeatInputLevel ν duration R A payment / 8 := by
        unfold transportHeatInputLevel
        positivity
      exact Or.inl (Or.inr ⟨houtside, hu.exists_oneSided_velocity_test_of_band_exit hledger₀ hv.1 hvT
        hlevel hsplit₀ Finset.Subset.rfl (fun y hy => (registry.splitRecords_first y hy).2.2.1) houtside⟩)
  have hsettlePartialHeat {f : ℝ} (hf : 0 < f) (hfMem : f ∈ heatFrontiers)
      (stageFamily : RootReceiverHeatStages hu (max b r) s floor cutoff f payment)
      (nextFamily : RootReceiverMarkedHeatStages hu (max b r) s floor cutoff f payment)
      (hstageFamily : stageFamily.splitEvents K ⊆ retainedEvents)
      (hnextFamily : nextFamily.admittedEvents K ⊆ retainedEvents)
      (hnextSplit : nextFamily.splitEvents K ⊆ retainedEvents) (active : Register)
      (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (hretain : periodicFourierModesDeficit test.mask (gradientModes active) ≤ gradientTolerance)
      {R t q : ℝ} (hR₀ : 0 < R) (hR : R ∈ rootReceiverHeatRadii floor cutoff)
      (hAfter : max b r < t) (htq : t < q) (hqs : q < s) {modes : Finset WaveVector}
      (hinput : hu.HasTransportHighInputRecord modes α R (Real.sqrt (f / 4) / R) (max b r) t payment
        ((stageFamily R hR).packets : Set OwnershipSpatialSourceIndex)) :
      stageFamily.MarkedChargeOrOutside nextFamily hR α (B * scale) t modes (residualMarks active)
        test inputs gradientCap scale ∨ step active q := by
    let ledger := max b r
    let A := Real.sqrt (f / 4) / R
    let heatCutoff := transportHeatInputCutoff ν R A payment
    let splitCutoff := max cutoff heatCutoff
    let stage := stageFamily R hR
    let a := ownershipHeatWindowStart ν α A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 ledger t
    have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (show 0 < f / 4 by positivity)) hR₀
    have hts := htq.trans hqs
    have htT := hts.trans hs
    have hledger₀ : 0 ≤ ledger := hr.1.trans (le_max_right _ _)
    have hale : ledger ≤ a := le_max_left _ _
    have htailHeat := (hwindowDissipation hale htT).le
    have hinputCut : annularCutoffModes heatCutoff ⊆ annularCutoffModes splitCutoff := fun n hn =>
      let hn' := mem_annularCutoffModes.mp hn
      mem_annularCutoffModes.mpr ⟨hn'.1, hn'.2.trans (le_max_right _ _)⟩
    rcases stage.markedCharge_or_splitInput hinput hν hledger₀ hAfter hts.le hs hA hpay.le K
        (annularCutoffModes splitCutoff) hinputCut (active ∩ retainedEvents) htailHeat with
      hmarked | ⟨y, hy, hfresh, hwhen⟩ | hout
    · obtain ⟨Q, hQ, hcharge⟩ := hmarked
      let pairs := Q.image Prod.snd
      let chargedInputs := ownershipRegistryInputLabels pairs
      have hat : a < t := by
        obtain ⟨_, _, _, _, _, _, w, hw, _, _⟩ := hinput
        exact hw.1.trans hw.2
      have hchargeMem : heatCharge (f, R) ∈ retainedHeatCharges :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hfMem, hR⟩))
      have hheatChargeLe := hretainedChargeMin hchargeMem
      obtain ⟨hchargePower, hweighted, hchargeSplit⟩ := hmarkedBudget active test hretain hale hat hts.le hheatChargeLe Q
        (fun z hz => (Finset.mem_filter.mp (hQ z hz).1).2) hcharge
      let tail := ∫ q in Ioc a t, hu.ownershipInputClusterPower chargedInputs q * markedGradientTail chargedInputs inputs u q
      let weighted := ∫ q in Ioc a t, hu.ownershipInputClusterPower chargedInputs q * test.maskGradientPower u q
      change weighted ≤ gradientCap * test.maskDissipation u a t at hweighted
      change heatCharge (f, R) ^ 2 / 4 ≤ 2 * weighted + tail at hchargeSplit
      have hweightedUpper : 2 * weighted ≤ gradientCap * (2 * test.maskDissipation u a t) := by
        rw [mul_left_comm gradientCap 2]
        exact mul_le_mul_of_nonneg_left hweighted (by norm_num)
      have hcharged : heatCharge (f, R) ^ 2 / 4 ≤ gradientCap * (2 * test.maskDissipation u a t) + tail :=
        hchargeSplit.trans (add_le_add hweightedUpper le_rfl)
      have hPbudget := (hu.integral_ownershipInputClusterPower_le_gradient (hledger₀.trans hale) htT chargedInputs 0)
        |>.trans (hwindowGradient hale hat.le htT)
      by_cases hmask : heatCharge (f, R) ^ 2 / 8 ≤ 2 * weighted
      · have hearlier := test.exists_earlier_maskGradientPower hu (hledger₀.trans hale) htT
          (hminHeatCharge.trans_le hheatChargeLe) hgradientBudget chargedInputs hPbudget hmask
        rcases hmaskSource active test hchargeMem hale htq hqs hearlier with hfirst | hstep
        · exact Or.inl (Or.inl ⟨Q, hQ, hcharge, hchargePower, hcharged, Or.inl ⟨hmask.trans hweightedUpper, hfirst⟩⟩)
        · exact Or.inr hstep
      · have htailCharge : heatCharge (f, R) ^ 2 / 8 ≤ tail := by
          linarith only [hchargeSplit, lt_of_not_ge hmask]
        have hsubPairs : pairs ⊆ stage.packets := by
          intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact (Finset.mem_filter.mp (hQ z hz).1).1
        have hsubLabels : chargedInputs ⊆ ownershipRegistryInputLabels stage.packets :=
          Finset.union_subset_union
            (fun _ hj => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
              exact Finset.mem_image_of_mem _ (hsubPairs hy))
            (fun _ hj => by
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
              exact Finset.mem_image_of_mem _ (hsubPairs hy))
        have houtside (n : WaveVector) (hn : n ∈ ownershipInputClusterModes chargedInputs \ inputs)
            (k : ℤ) (hk : k ∈ K) (hnk : n ∈ periodicDyadicBandModes k) : False :=
          (Finset.mem_sdiff.mp hn).2 (Finset.mem_filter.mpr ⟨test.sectionCovered k hk hnk,
            (mem_periodicDyadicBandModes.mp hnk).2.le.trans (((e.shell_range k).mp hk).2.2.trans hcutLo)⟩)
        have hchargePos : 0 < heatCharge (f, R) ^ 2 / 8 :=
          div_pos (sq_pos_of_pos (hminHeatCharge.trans_le hheatChargeLe)) (by norm_num)
        have hcontact (j : OwnershipInputPacketIndex) (hj : j ∈ chargedInputs) :
            (ownershipInputPacketModes j ∩ annularCutoffModes heatCutoff).Nonempty := by
          rcases Finset.mem_union.mp hj with hj | hj
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            exact (hQ z hz).2.meets_both_inputs.1
          · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
            obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
            exact (hQ z hz).2.meets_both_inputs.2
        have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes chargedInputs \ inputs) :
            frequencyMagnitude n ≤ 4 * heatCutoff := by
          obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hn).1
          exact ownershipInputPacket_frequency_le_of_cutoff_overlap (hcontact j hj) hnj
        let nextRadius := rootReceiverMarkedHeatRadius ν f R payment
        have hnextRadius : 0 < nextRadius := rootReceiverMarkedHeatRadius_pos ν f R payment
        obtain ⟨low, hmass⟩ := hu.exists_markedGradientSide_of_weighted_integral (floor := floor)
          (hledger₀.trans hale) htT hsubLabels inputs htailCharge
        let sideCut := markedGradientSideCut (ownershipRegistryInputLabels stage.packets) inputs floor low
        let radius := if low then 4 * floor else nextRadius
        let level := rootReceiverMarkedGradientLevel (T - ledger) f R gradientBudget
        have hlevel : 0 < level := div_pos (half_pos hchargePos) (by positivity)
        have hradius : 0 < radius := by
          cases low
          · exact hnextRadius
          · exact mul_pos (by norm_num) hfloor₀
        have hside (n : WaveVector) (hn : n ∈ ownershipInputClusterModes chargedInputs \ sideCut) :
            n ∈ annularCutoffModes radius ∧
              (if low then frequencyMagnitude n < 4 * floor else B * scale < 4 * frequencyMagnitude n) := by
          obtain ⟨hnTail, hnSide⟩ := (mem_omitted_markedGradientSideCut_iff hsubLabels).mp hn
          obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp (Finset.mem_sdiff.mp hnTail).1
          obtain ⟨z | d, i⟩ := j
          · obtain ⟨m, hm⟩ := hcontact (Sum.inl z, i) hj
            exact ((mem_annularCutoffModes.mp (Finset.mem_inter.mp hm).2).1
              (Finset.mem_singleton.mp (Finset.mem_inter.mp hm).1)).elim
          have hnBand : n ∈ periodicDyadicBandModes d.1 := hnj
          have hn₀ : n ≠ 0 := fun he => periodicDyadicBandModes_zero_notMem d.1 (he ▸ hnBand)
          cases low
          · have hd : 0 < (d.1 : ℤ) := lt_of_not_ge fun hd => by
              rw [periodicDyadicBandModes_eq_empty_of_nonpos hd] at hnBand
              exact Finset.notMem_empty _ hnBand
            have hfreq := mem_periodicDyadicBandModes.mp hnBand
            have hmin : floor ≤ periodicDyadicScale d.1 := by
              have hhi : 4 * floor ≤ frequencyMagnitude n := hnSide
              linarith only [hhi, hfreq.2]
            have hmax : B * scale < 4 * periodicDyadicScale d.1 := lt_of_not_ge fun hmax =>
              houtside n hnTail d.1 ((e.shell_range d.1).mpr ⟨hd, hmin, hmax⟩) hnBand
            exact ⟨mem_annularCutoffModes.mpr ⟨hn₀, hband n hnTail⟩,
              hmax.trans (mul_lt_mul_of_pos_left hfreq.1 (by norm_num))⟩
          · have hlo : frequencyMagnitude n < 4 * floor := hnSide
            exact ⟨mem_annularCutoffModes.mpr ⟨hn₀, hlo.le⟩, hlo⟩
        have hmodeBound (n : WaveVector) (hn : n ∈ ownershipInputClusterModes chargedInputs \ sideCut) :
            frequencyMagnitude n ≤ radius := (mem_annularCutoffModes.mp (hside n hn).1).2
        have hRcap : R ≤ max 1 radiusFactor * scale ^ 2 :=
          (rootReceiverHeatRadius_le e.scale_ge_one hfloorUpper hcutHi hR).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        have hsqrt : Real.sqrt scale ≤ scale := (Real.sqrt_le_left hscale.le).mpr (by
          nlinarith only [mul_nonneg hscale.le (sub_nonneg.mpr e.scale_ge_one)])
        have hsmallReset (hhigh : low = false) :
            markedGradientTail chargedInputs sideCut u ledger < level / scale ^ 24 := by
          let D := ownershipInputClusterModes chargedInputs \ sideCut
          have hfreq (n : WaveVector) (hn : n ∈ D) : (B / 4) * Real.sqrt scale ≤ frequencyMagnitude n := by
            have hnHigh : B * scale < 4 * frequencyMagnitude n := by
              simpa only [hhigh, Bool.false_eq_true, if_false] using (hside n hn).2
            calc
              _ ≤ (B / 4) * scale := mul_le_mul_of_nonneg_left hsqrt (by positivity)
              _ ≤ _ := by nlinarith only [hnHigh]
          have hlevelBound : f / scale ^ 8 ≤ level :=
            rootReceiverMarkedGradientLevel_ge hscale64 hf (le_max_left _ _) hR₀ hRcap
              (sub_pos.mpr hledgerT) hgradientBudget hinputScale
          have hle : (f / 2) / scale ^ 32 ≤ level / scale ^ 24 := calc
            _ ≤ f / scale ^ 32 := div_le_div_of_nonneg_right (half_le_self hf.le) (by positivity)
            _ = (f / scale ^ 8) / scale ^ 24 := by
              simp only [div_div, ← pow_add, show (8 : ℕ) + 24 = 32 by decide]
            _ ≤ _ := div_le_div_of_nonneg_right hlevelBound (by positivity)
          exact (hmarkedReset hfMem D hfreq).trans_le hle
        have hvelocity (v : ℝ) (hv : v ∈ Ico ledger t)
            (hval : level ≤ markedGradientTail chargedInputs sideCut u v)
            (hfirst : ∀ q ∈ Ico ledger v, markedGradientTail chargedInputs sideCut u q < level) :
            MarkedGradientVelocityTest chargedInputs sideCut
              (if low then fun z => periodicLowFrequencyVelocity radius (fun x => u (x, z.2)) z.1 else u)
              ledger v level radius := by
          have hvT := hv.2.trans htT
          have htest := hu.exists_velocity_test_at_markedGradientCrossing ⟨hledger₀.trans hv.1, hvT⟩
            hlevel hradius chargedInputs sideCut hmodeBound hval hfirst
          cases low
          · exact htest
          · exact htest.lowFrequencyVelocity hu hledger₀ hv.1 hvT (fun n hn => (hside n hn).1)
        let highLower := B * scale / 4
        let registry := nextFamily R hR
        have hchild (v : ℝ) (hv : v ∈ Ico ledger t)
            (hrecord : (chargedInputs, v) ∈
              markedGradientCrossingRecords (ownershipRegistryInputLabels stage.packets) sideCut u ledger s level)
            (htest : MarkedGradientVelocityTest chargedInputs sideCut
              (if low then fun z => periodicLowFrequencyVelocity radius (fun x => u (x, z.2)) z.1 else u)
              ledger v level radius)
            (hhigh : low = false) :
            TransportHeatInputRegistry.HasEarlierHeatInput registry
              (ownershipInputClusterModes chargedInputs \ sideCut) highLower v := by
          have htest' : MarkedGradientVelocityTest chargedInputs sideCut u ledger v level nextRadius := by
            simpa only [hhigh, Bool.false_eq_true, if_false, radius] using htest
          have hband' (n : WaveVector) (hn : n ∈ ownershipInputClusterModes chargedInputs \ sideCut) :
              highLower ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ nextRadius := by
            have hnHigh : B * scale < 4 * frequencyMagnitude n := by
              simpa only [hhigh, Bool.false_eq_true, if_false] using (hside n hn).2
            exact ⟨(div_le_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr (by linarith only [hnHigh]),
              by simpa only [radius, hhigh, Bool.false_eq_true, if_false] using hmodeBound n hn⟩
          have hRbound : nextRadius ≤ cutoffFactor * scale ^ 10 :=
            rootReceiverHeatCutoff_le (le_max_left _ _) e.scale_ge_one hfrontierFloor
              (hfrontierBound hfMem) hν hR₀ hRcap hpay
          have hconst : 4 * cutoffFactor ^ 2 ≤ (B / 4) ^ 2 * scale := by
            have h := (div_le_iff₀ (show 0 < (B / 4) ^ 2 by positivity)).mp hnextHeatScale
            exact h.trans_eq (mul_comm _ _)
          have hrad : 4 * nextRadius ^ 2 ≤ highLower ^ 2 * (scale ^ 6) ^ 4 := calc
            _ ≤ 4 * (cutoffFactor * scale ^ 10) ^ 2 := by gcongr
            _ = (4 * cutoffFactor ^ 2) * scale ^ 20 := by ring
            _ ≤ (B / 4) ^ 2 * scale * scale ^ 20 := mul_le_mul_of_nonneg_right hconst (by positivity)
            _ = (B / 4) ^ 2 * scale ^ 21 := by ring
            _ ≤ (B / 4) ^ 2 * scale ^ 26 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ e.scale_ge_one (by norm_num)) (sq_nonneg _)
            _ = _ := by dsimp only [highLower]; ring
          have htime := (mem_markedGradientCrossingRecords_iff.mp hrecord).2.1.1
          have hlevelBound : retainedFrontier / scale ^ 60 ≤ level := by
            dsimp only [level]
            rw [rootReceiverMarkedGradientLevel_eq_charge]
            exact hretainedLevel hheatChargeLe
          have hinputLower : inputFrequencyFactor * Real.sqrt scale ≤ highLower / 16 := calc
            _ ≤ (B / 64) * Real.sqrt scale := mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
            _ ≤ (B / 64) * scale := mul_le_mul_of_nonneg_left hsqrt (by positivity)
            _ = _ := by dsimp only [highLower]; ring
          have hinputRadius : nextRadius ≤ retainedRadiusFactor * scale ^ 10 :=
            hRbound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
          exact MarkedGradientVelocityTest.exists_heatChild (hu := hu) htest' hν hmean₀ hr.1
            (le_max_right b r) htime (hv.2.le.trans hts.le) hs hlevel (by dsimp only [highLower]; positivity) hnextRadius
            hpay htail hband' (hsmallReset hhigh).le hrad
            (fun P hP => (hheatInputSplitReset hlevelBound hnextRadius hinputRadius hinputLower P hP).trans_le
              ((div_le_self (by unfold transportHeatInputLevel; positivity) (one_le_pow₀ e.scale_ge_one)).trans
                ((half_le_self (by unfold transportHeatInputLevel; positivity)).trans
                  (div_le_self (by unfold transportHeatInputLevel; positivity) (by norm_num))))) registry
        let accepts (v : ℝ) (child : FloorTaylorEvent) :=
          (RootReceiverHeatFits K child ∧ child.1 ⊆ residualMarks active) ∨
          (¬ RootReceiverHeatFits K child ∧
            TransportHeatInputRegistry.SplitResolution registry highLower floor (B * scale) cutoff v
              (ownershipInputClusterModes chargedInputs \ sideCut) (residualMarks active) test inputs gradientCap)
        have hsettled :
            (∃ v ∈ Ico ledger t,
              ((low = true ∧ v = ledger ∧ level ≤ markedGradientTail chargedInputs sideCut u ledger) ∨
                (chargedInputs, v) ∈
                  markedGradientCrossingRecords (ownershipRegistryInputLabels stage.packets) sideCut u ledger s level) ∧
              MarkedGradientVelocityTest chargedInputs sideCut
                (if low then fun z => periodicLowFrequencyVelocity radius (fun x => u (x, z.2)) z.1 else u)
                ledger v level radius ∧
              (low = false →
                TransportHeatInputRegistry.HasEarlierHeatInput registry
                  (ownershipInputClusterModes chargedInputs \ sideCut) highLower v (accepts v))) →
            stageFamily.MarkedChargeOrOutside nextFamily hR α (B * scale) t modes (residualMarks active)
              test inputs gradientCap scale := by
          intro hv
          exact Or.inl ⟨Q, hQ, hcharge, hchargePower, hcharged, Or.inr
            ⟨houtside, low, (fun n hn => (hside n hn).1), (fun n hn => (hside n hn).2), hsmallReset, hv⟩⟩
        rcases hu.reset_or_markedGradientCrossing_of_weighted_integral hledger₀ hale hts.le hs
          (half_pos hchargePos) hgradientBudget hsubLabels sideCut hPbudget hmass with hreset | ⟨v, hv, hrecord⟩
        · have hlow : low = true := by
            cases hlo : low
            · have hupper : level / scale ^ 24 ≤ level := div_le_self hlevel.le (one_le_pow₀ e.scale_ge_one)
              exact ((hsmallReset hlo).not_ge (hupper.trans hreset)).elim
            · rfl
          exact Or.inl (hsettled ⟨ledger, ⟨le_rfl, hAfter⟩, Or.inl ⟨hlow, rfl, hreset⟩,
            hvelocity ledger ⟨le_rfl, hAfter⟩ hreset (fun _ hq => (hq.2.not_ge hq.1).elim),
            fun hhigh => (Bool.noConfusion (hlow.symm.trans hhigh))⟩)
        · have hhit := mem_markedGradientCrossingRecords_iff.mp hrecord
          have hv' : v ∈ Ico ledger t := ⟨hv.1.le, hv.2⟩
          have htest := hvelocity v hv' hhit.2.2.1.ge hhit.2.2.2
          have hregenerated := hchild v hv' hrecord htest
          by_cases hhigh : low = false
          · obtain ⟨hsource, child, hmem, hne, htime, hlo, hparent, _⟩ := hregenerated hhigh
            by_cases hfit : RootReceiverHeatFits K child
            · have hretained := hnextFamily (nextFamily.mem_admittedEvents (hR := hR) hmem hfit)
              by_cases hfresh : child ∉ active
              · exact Or.inr (Or.inr ⟨child, Finset.mem_union_right _ hretained, hfresh,
                  Or.inr ⟨(le_max_right b r).trans_lt htime.1, htime.2.trans (hv.2.trans htq)⟩⟩)
              · have hmarks : child.1 ⊆ residualMarks active := fun j hj =>
                  Finset.mem_biUnion.mpr ⟨child, Finset.mem_inter.mpr ⟨not_not.mp hfresh, hretained⟩, hj⟩
                exact Or.inl (hsettled ⟨v, hv', Or.inr hrecord, htest,
                  fun _ => ⟨hsource, child, hmem, hne, htime, hlo, hparent, Or.inl ⟨hfit, hmarks⟩⟩⟩)
            · have hqueue : registry.splitEvents K
                  (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)) ⊆ retainedEvents :=
                fun _ hy => hnextSplit (Finset.mem_biUnion.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, hy⟩)
              have hnextChargeMem : nextHeatCharge (f, R) ∈ retainedHeatCharges :=
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hfMem, hR⟩))
              rcases hresolveCompleteHeat active test hretain registry hqueue ⟨hv.1, hv.2.trans htq⟩ hqs
                (div_pos (Real.sqrt_pos.mpr hlevel) hnextRadius) hnextChargeMem hsource with hresolved | hstep
              · exact Or.inl (hsettled ⟨v, hv', Or.inr hrecord, htest,
                  fun _ => ⟨hsource, child, hmem, hne, htime, hlo, hparent, Or.inr ⟨hfit, hresolved⟩⟩⟩)
              · exact Or.inr hstep
          · exact Or.inl (hsettled ⟨v, hv', Or.inr hrecord, htest, fun hf => (hhigh hf).elim⟩)
    · have hyRetained : y ∈ retainedEvents := hstageFamily (Finset.mem_biUnion.mpr
        ⟨⟨R, hR⟩, Finset.mem_attach _ _, Finset.mem_union_left _ hy⟩)
      refine Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hyRetained,
        fun hyActive => hfresh (Finset.mem_inter.mpr ⟨hyActive, hyRetained⟩), ?_⟩)
      rcases hwhen with hreset | hyTime
      · by_cases hlate : r < ledger
        · exact Or.inr ⟨hreset.symm ▸ hlate, hreset.trans_lt (hAfter.trans htq)⟩
        · exact Or.inl (hreset.trans (le_antisymm (le_of_not_gt hlate) (le_max_right _ _)))
      · exact Or.inr ⟨(le_max_right b r).trans_lt hyTime.1, hyTime.2.trans htq⟩
    · have houtside := hout.outside_root_band e.shell_range
      have hsplitCut : 0 < splitCutoff := hcutoff.trans_le (le_max_left _ _)
      have hthreshold : 0 < transportHeatInputLevel ν (T - ledger) R A payment / 8 := by
        unfold transportHeatInputLevel
        have : 0 < T - ledger := sub_pos.mpr (hAfter.trans htT)
        positivity
      exact Or.inl (Or.inr ⟨houtside, hu.exists_oneSided_velocity_test_of_band_exit hledger₀ hAfter htT
        hthreshold hsplitCut Finset.Subset.rfl (fun y hy => (stage.splitRecords_first y hy).2.2.1) houtside⟩)
  have hsettleHeat {f : ℝ} (hf : 0 < f) (hfMem : f ∈ heatFrontiers)
      (stageFamily : RootReceiverHeatStages hu (max b r) s floor cutoff f payment)
      (nextFamily : RootReceiverMarkedHeatStages hu (max b r) s floor cutoff f payment)
      (hstageFamily : stageFamily.splitEvents K ⊆ retainedEvents)
      (hnextFamily : nextFamily.admittedEvents K ⊆ retainedEvents)
      (hnextSplit : nextFamily.splitEvents K ⊆ retainedEvents) (active : Register)
      (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L)
      (hretain : periodicFourierModesDeficit test.mask (gradientModes active) ≤ gradientTolerance)
      {R t q : ℝ} (hR₀ : 0 < R) (hR : R ∈ rootReceiverHeatRadii floor cutoff)
      (hAfter : max b r < t) (htq : t < q) (hqs : q < s) {modes : Finset WaveVector}
      (hinput : hu.HasTransportHighInputRecord modes α R (Real.sqrt (f / 4) / R) (max b r) t payment
        ((stageFamily R hR).packets : Set OwnershipSpatialSourceIndex)) :
      stageFamily.CompleteResolution nextFamily hR α (B * scale) t modes (residualMarks active)
        test inputs gradientCap scale ∨ step active q := by
    let registry := stageFamily R hR
    have hA : 0 < Real.sqrt (f / 4) / R := div_pos (Real.sqrt_pos.mpr (by positivity)) hR₀
    have hchargeMem : heatCharge (f, R) ∈ retainedHeatCharges :=
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_product.mpr ⟨hfMem, hR⟩))
    have hqueue : registry.splitEvents K
        (annularCutoffModes (TransportHeatInputRegistry.splitInputCutoff registry cutoff)) ⊆ retainedEvents :=
      fun _ hy => hstageFamily (Finset.mem_biUnion.mpr ⟨⟨R, hR⟩, Finset.mem_attach _ _, Finset.mem_union_right _ hy⟩)
    rcases hresolveCompleteHeat active test hretain registry hqueue ⟨hAfter, htq⟩ hqs hA hchargeMem hinput with
      hcomplete | hstep
    · exact (hsettlePartialHeat hf hfMem stageFamily nextFamily hstageFamily hnextFamily hnextSplit active
        test hretain hR₀ hR hAfter htq hqs hinput).imp (fun hpartial => ⟨hpartial, hcomplete⟩) id
    · exact Or.inr hstep
  have hrouteHeat (active : Register) (ha : active ⊆ allEvents)
      (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) (hq : q ∈ Ioo r s)
      (hmask : test.mask = mask active) (hwork : level / 4 / scale ≤ test.runningWork u r q)
      (hearly : EarlierUnadmittedInputEvent labels admitted records power inputs r frontier q) :
      settledExit test q ∨ step active q := by
    have hreceiverRetained : ∀ j ∈ x.1, let f := periodicSolenoidalSectionSignal D hD (ownershipInverseGradientPacket D j)
        16 * (∑ i : Fin 3, ∫ z, (1 - test.mask z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
          ∂periodicMultiscaleMeasure) ≤ δ ^ 2 := by
      intro j hj
      rw [hmask]
      exact hreceiver A ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
        active (Finset.mem_powerset.mpr ha) j hj
    have hretainGradient : periodicFourierModesDeficit test.mask (gradientModes active) ≤ gradientTolerance := by
      rw [hmask]
      exact hgradientRetained A ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans (le_max_right _ _)))) active (Finset.mem_powerset.mpr ha)
    have houtside := hearly.outside_root_band e.shell_range
    have hdated := hdate ret cut hs ((le_max_left _ _).trans ((le_max_left _ _).trans hΛ))
      hfloor hfloorUpper hq hfrontier hcutHi hfrontierEq
      (retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀) (fun y hy => (hrec y hy).2.2.1) houtside
    obtain ⟨P, hP, hne, t, ht, hlow | ⟨htAfter, hhit, hfirst, R, hR, hRmem, hband, hparent,
        event, hevent, heventne, heventTime, heventBand, hvelocity, hheatInput, _⟩⟩ :=
      hdated.exists_orderedParent hfrontier stages hν hmean₀ hr hb hq hs htail hheatScale hinputScale
    · exact Or.inl ⟨hreceiverRetained, P, hP, hne, t, ht, Or.inl hlow⟩
    · have hsettle : accepted test q R hRmem t (ownershipInputClusterModes P) event ∨ step active q := by
        by_cases hfit : RootReceiverHeatFits K event
        · have hheatEvent : event ∈ retainedEvents :=
            Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_union_left _ (stages.mem_admittedRecords (hR := hRmem) hevent hfit))))
          by_cases hactive : event ∈ active
          · have hsupport : ownershipInputClusterModes event.1 ⊆ inputs := by
              intro n hn
              obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
              rcases hp : j.1 with p | d
              · have hn₀ : n = 0 := by simpa only [ownershipInputPacketModes, hp, Sum.elim_inl, Finset.mem_singleton] using hnj
                have hmin := heventBand n hn
                rw [hn₀, show frequencyMagnitude (0 : WaveVector) = 0 by simp [frequencyMagnitude]] at hmin
                exact ((show 0 < Real.sqrt scale / 16 / 16 by positivity).not_ge hmin).elim
              · have hnd : n ∈ periodicDyadicBandModes d.1 := by
                  simpa only [ownershipInputPacketModes, hp, Sum.elim_inr] using hnj
                have hk : d.1 ∈ K := hfit j hj n hnj _ hnd
                exact Finset.mem_filter.mpr ⟨test.sectionCovered _ hk hnd,
                  (mem_periodicDyadicBandModes.mp hnd).2.le.trans
                    (((e.shell_range d.1).mp hk).2.2.trans hcutLo)⟩
            have hmarkedInputs : event.1 ⊆ residualMarks active := fun j hj =>
              Finset.mem_biUnion.mpr ⟨event, Finset.mem_inter.mpr ⟨hactive, hheatEvent⟩, hj⟩
            have hdeficit : test.RetainsResidualInputs δresidual (residualMarks active) := by
              intro j hj
              rw [hmask]
              exact hretainResidual A ((le_max_left _ _).trans ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right _ _))))
                active (Finset.mem_powerset.mpr ha) j hj
            have hdeficit_le {a : ℝ} (ha : δresidual ≤ a) : test.RetainsResidualInputs a (residualMarks active) :=
              fun j hj => (hdeficit j hj).trans (pow_le_pow_left₀ hδresidual.le ha 2)
            have hmarked := hmarkedWork test (residualMarks active) (hdeficit_le (min_le_right _ _)) hr.1 hq.1.le hq.2.le
            have hrem : markedTolerance ≤ test.unmarkedResidualWork hu workPairs (residualMarks active) r q := by
              apply (add_le_add_iff_left markedTolerance).mp
              calc
                _ = level / 4 / scale := by dsimp only [markedTolerance]; ring
                _ ≤ test.runningWork u r q := hwork
                _ = _ := test.runningWork_eq_marked_add_unmarked hu workPairs _ hr.1 hq.1.le (hq.2.trans hs)
                _ ≤ _ := add_le_add ((le_abs_self _).trans hmarked) le_rfl
            rcases (hsettleHeat hfrontier (Finset.mem_insert_self _ _) stages nextStages hprimarySplits
                (Finset.subset_union_left.trans hnextEvents) (Finset.subset_union_left.trans hnextSplits)
                active test hretainGradient
                hR hRmem htAfter ht.2 hq.2 hheatInput).symm with
              hstep | hsettledHeat
            · exact Or.inr hstep
            obtain ⟨v, hv, hvHit, hvFirst⟩ := test.first_unmarkedResidualWork_crossing hu workPairs (residualMarks active)
              hr.1 hq.1.le (hq.2.trans hs) hresidualThreshold ((half_lt_self hmarkedTolerance).trans_le hrem)
            obtain ⟨hdeadline, hprefixWork, hresult⟩ :=
              hresidual test workPairs (active ∩ retainedEvents) Finset.subset_union_right
                ⟨hv.1, hv.2.le.trans hq.2.le⟩ hvHit.ge
            have hbefore : v - residualGap < q := hdeadline.2.trans hv.2
            rcases hresult with ⟨y, hy, hfresh, hwhen⟩ | hout
            · have hretained : y ∈ retainedEvents := Finset.mem_union_right _ (Finset.mem_union_left _ hy)
              exact Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hretained,
                fun hyActive => hfresh (Finset.mem_inter.mpr ⟨hyActive, hretained⟩),
                hwhen.imp id (fun hyq => ⟨hyq.1, hyq.2.trans hbefore⟩)⟩)
            · have houtsideResidual := hout.outside_root_band e.shell_range
              have hqResidual : v - residualGap ∈ Ioo r s := ⟨hdeadline.1, hbefore.trans hq.2⟩
              have hresidualCut := retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀
              have hresidualPower : ∀ y ∈ residualRecords, hu.ownershipInputClusterPower y.1 y.2 = residualFrontier :=
                fun y hy => (hresidualRecords y hy).2.2.1
              have hresidualVelocity := hu.exists_oneSided_velocity_test_of_band_exit hr.1 hqResidual.1 (hqResidual.2.trans hs)
                hresidualFrontier hcutoff hresidualCut hresidualPower houtsideResidual
              have hresidualDated := hresidualDate ret cut hs ((le_max_right _ _).trans ((le_max_left _ _).trans hΛ))
                hfloor hfloorUpper hqResidual hresidualFrontier hcutHi hresidualCalibration hresidualCut
                hresidualPower houtsideResidual
              have hresolveResidual :
                  ret.RootReceiverOrderedParent residualLabels residualFrontier cutoff (v - residualGap) residualStages
                    (fun R hR time modes parent => ¬ RootReceiverHeatFits K parent ∨ parent.1 ⊆ residualMarks active ∧
                      residualStages.CompleteResolution nextResidualStages hR α (B * scale) time modes (residualMarks active)
                        test inputs gradientCap scale) ∨ step active q := by
                obtain ⟨S, hS, hSne, z, hz, hlow | ⟨hafter, hhit', hfirst', R', hR', hR'mem, hband', hparent',
                    y, hy, hyne, hyTime, hyBand, hyVelocity, hyInput, _⟩⟩ :=
                  hresidualDated.exists_orderedParent hresidualFrontier residualStages hν hmean₀ hr hb hqResidual hs htail
                    hheatScale hinputScale
                · exact Or.inl ⟨S, hS, hSne, z, hz, Or.inl hlow⟩
                · have hresolve : (¬ RootReceiverHeatFits K y ∨ y.1 ⊆ residualMarks active ∧
                      residualStages.CompleteResolution nextResidualStages hR'mem α (B * scale) z (ownershipInputClusterModes S)
                        (residualMarks active) test inputs gradientCap scale) ∨ step active q := by
                    by_cases hyFits : RootReceiverHeatFits K y
                    · have hyRetained : y ∈ retainedEvents := Finset.mem_union_left _ (Finset.mem_union_left _
                        (Finset.mem_union_left _
                          (Finset.mem_union_right _ (residualStages.mem_admittedRecords (hR := hR'mem) hy hyFits))))
                      by_cases hyActive : y ∈ active
                      · rcases hsettleHeat hresidualFrontier (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton_self _)))
                            residualStages nextResidualStages hresidualSplits (Finset.subset_union_right.trans hnextEvents)
                            (Finset.subset_union_right.trans hnextSplits) active test hretainGradient
                            hR' hR'mem hafter (hz.2.trans hbefore) hq.2 hyInput with hsettled | hstep
                        · exact Or.inl (Or.inr ⟨fun j hj =>
                            Finset.mem_biUnion.mpr ⟨y, Finset.mem_inter.mpr ⟨hyActive, hyRetained⟩, hj⟩, hsettled⟩)
                        · exact Or.inr hstep
                      · exact Or.inr (Or.inr ⟨y, Finset.mem_union_right _ hyRetained, hyActive,
                          Or.inr ⟨(le_max_right b r).trans_lt hyTime.1, hyTime.2.trans (hz.2.trans hbefore)⟩⟩)
                    · exact Or.inl (Or.inl hyFits)
                  exact hresolve.imp (fun h => ⟨S, hS, hSne, z, hz, Or.inr
                    ⟨hafter, hhit', hfirst', R', hR', hR'mem, hband', hparent', y, hy, hyne, hyTime, hyBand, hyVelocity,
                      hyInput, h⟩⟩) id
              exact hresolveResidual.imp (fun h => Or.inr ⟨hsupport, residualMarks active, hmarkedInputs,
                hdeficit_le (min_le_left _ _), hsettledHeat, hmarked, hrem, v, hv, hvHit, hvFirst, hdeadline, hprefixWork,
                houtsideResidual, hresidualVelocity, h⟩) id
          · exact Or.inr (Or.inr ⟨event, Finset.mem_union_right _ hheatEvent, hactive,
              Or.inr ⟨(le_max_right b r).trans_lt heventTime.1, heventTime.2.trans ht.2⟩⟩)
        · exact Or.inl (Or.inl hfit)
      exact hsettle.imp (fun h => ⟨hreceiverRetained, P, hP, hne, t, ht, Or.inr ⟨htAfter, hhit, hfirst,
        R, hR, hRmem, hband, hparent, event, hevent, heventne, heventTime, heventBand, hvelocity, hheatInput, h⟩⟩) id
  have hroute (active : Register) (ha : active ⊆ allEvents)
      (test : PeriodicRetainedTransitionTest K (cut + 3) Ereg L) (q : ℝ) (hq : q ∈ Ioo r s)
      (hmask : test.mask = mask active) (hwork : level / 4 / scale ≤ test.runningWork u r q)
      (hearly : EarlierUnadmittedInputEvent labels admitted records power inputs r frontier q) :
      keep test q ∨ ∃ event ∈ extraEvents, event ∉ active ∧ (event.2 = r ∨ event.2 ∈ Ioo r q) := by
    rcases hrouteHeat active ha test q hq hmask hwork hearly with hexit | hpaid | hstep
    · by_cases hpaid : physical ≤ (dissipationMeasure T ν 0 u (Ioc r q)).toReal
      · exact Or.inl (Or.inl ⟨r, q, le_rfl, hq.1, le_rfl, hpaid⟩)
      · exact Or.inl (Or.inr ⟨lt_of_not_ge hpaid, hexit⟩)
    · exact Or.inl (Or.inl hpaid)
    · exact Or.inr hstep
  rcases hrun admitted (Finset.filter_subset _ _) extraEvents K (fun k hk => ret.shell_scale_ge (hroot k hk))
    (fun k hk => ((e.shell_range k).mp hk).2.2) E ret.zero_notMem_sectionModes ret.sectionModes_reflect
    (fun k hk => ret.band_subset_sectionModes k (hroot k hk)) base tags Ω hΩ A L hA hL₀L basePoint
    hEreg₀ hretains keep hroute hcapBudget initial
    (hinit.trans (Finset.subset_union_left.trans Finset.subset_union_right)) with hcross | ⟨final, hfinal, _, hupper, _, _⟩
  · obtain ⟨q, hq, hpay | ⟨test, hwork, hcore, hpre, hxkeep, hearly⟩⟩ := hcross
    · exact ⟨q, hq, Or.inl ⟨r, q, le_rfl, hq.1, le_rfl, hpay⟩⟩
    rcases hxkeep with hpaid | ⟨hunpaid, hxkeep⟩
    · exact ⟨q, hq, Or.inl hpaid⟩
    have hcut := retainedRegistryInputModes_subset_cutoff (cut + 3) Ereg hEreg₀
    have hrecordPower : ∀ x ∈ records, hu.ownershipInputClusterPower x.1 x.2 = frontier :=
      fun x hx => (hrec x hx).2.2.1
    have houtside := hearly.outside_root_band e.shell_range
    have hvelocity := hu.exists_oneSided_velocity_test_of_band_exit hr.1 hq.1 (hq.2.trans hs) hfrontier
      hcutoff hcut hrecordPower houtside
    refine ⟨q, hq, Or.inr ⟨hunpaid, labels, frontier, hfrontier, cut, hcutLo, hcutHi, hfrontierEq,
      ⟨records, inputs, hcut, hrecordPower, houtside⟩, hvelocity, Ereg, L, A, hA, test,
      hwork, hcore, fun t ht => (hpre t ht).trans hbudget.le, hxkeep.1, stages, nextStages, gradientCap, hgradientCap,
      residualConstant, hresidualConstant, residualGap, hresidualGap, residualPairs, residualFrontier, hresidualFrontier,
      hresidualEq, residualRecords, hresidualRecords, residualStages, nextResidualStages, hxkeep.2⟩⟩
  · have hlower := hkeep K (Finset.filter_subset _ _) (H final)
      (fun k _ => floorTaylorQueueHull_mono base tags allEvents (Finset.empty_subset _) k)
      (fun k hk => hρ final (Finset.mem_powerset.mpr hfinal) k hk)
      A (show Aseed ≤ A from (le_max_left _ _).trans (le_max_left _ _)) E hseedE ret.zero_notMem_sectionModes
    exact (hbudget.not_ge (hlower.trans hupper)).elim

/-- Continue a receiver input in the same shell set when it is admitted.
    An excluded input instead gives a test on one side of the root band. -/
def ReceiverInputContinuation (ret : RegeneratedRetest regs basePoint) (M η t terminal : ℝ) : Prop :=
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  let len := ownershipHeatWindowLength ν 1 δ δ
  let cutoff := floorReceiverInputRatio ν M η payment * M
  let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
  let frontier := (M * (d / (4 * Real.sqrt len))) / 2
  let D := annularCutoffModes cutoff
  ∃ U : Finset OwnershipInputPacketIndex, ∃ records : Register,
    records.card ≤ 2 ^ U.card ∧
    (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc a t ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
      ∀ v ∈ Ico a x.2, hu.ownershipInputClusterPower x.1 v < frontier) ∧
    let events := floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a)
    ∃ x ∈ events, x.1.Nonempty ∧ x.2 ∈ Ico a t ∧ HeatInputVelocityParent u a x.2 cutoff frontier x.1 ∧
      ((ret.ReceiverQueueInsertion U D events x terminal ∧
        ∀ deficit > (0 : ℝ), ret.HasAugmentedReceiverStage U D events terminal deficit) ∨
        OneSidedInputVelocityTest U u a t frontier floor (B * scale) cutoff)

set_option maxHeartbeats 2000000 in
theorem receiverInputContinuation_of_queueParent (ret : RegeneratedRetest regs basePoint)
    {M η t terminal : ℝ} (h : hu.HasFloorReceiverQueueParent M η r t payment ret.shells)
    (hν : 0 < ν) (hM : 0 < M) (hη : 0 < η) (hr : 0 ≤ r) (hrt : r < t) (ht : t < T) (hs : s < T)
    (hterminal : 0 < terminal) (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n)
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ret.ReceiverInputContinuation M η t terminal := by
  classical
  obtain ⟨U, records, hcontact, hcard, hrecords, x, hx, hP, hne, hxt, hadm | hout, hvelocity⟩ := h
  · exact ⟨U, records, hcard, hrecords, x, hx, hne, hxt, hvelocity,
      Or.inl ⟨ret.receiverQueueInsertion_of_admitted (Finset.mem_filter.mpr ⟨hx, hadm⟩)
        (zero_notMem_annularCutoffModes _) hr hs hterminal hseed, fun _ hdeficit =>
          ret.exists_augmentedReceiverStage _ _ _ hν hu₀ hmean (zero_notMem_annularCutoffModes _)
            hr hs hterminal hdeficit hseed hreset m hm⟩⟩
  · let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    let len := ownershipHeatWindowLength ν 1 δ δ
    let cutoff := floorReceiverInputRatio ν M η payment * M
    let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
    let frontier := (M * (d / (4 * Real.sqrt len))) / 2
    let D := annularCutoffModes cutoff
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
    have hfrontier : 0 < frontier := by dsimp only [frontier, d]; positivity
    have hcutoff : 0 < cutoff := mul_pos ((by norm_num : (0 : ℝ) < 128).trans_le (le_max_left _ _)) hM
    obtain ⟨ha, hat, _⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hM hrt
    have htime : frontier ≤ hu.ownershipInputClusterPower x.1 a ∨ ∃ v ∈ Ioo a t, (x.1, v) ∈ records := by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact Or.inr ⟨x.2, ⟨(hrecords x hx').2.1.1, hxt.2⟩, hx'⟩
      · obtain ⟨P, hP', rfl⟩ := Finset.mem_image.mp hx'
        exact Or.inl (Finset.mem_filter.mp hP').2
    have hmissing : EarlierUnadmittedInputEvent U (bandAdmittedLabels U e.shells D) records
        (fun P => hu.ownershipInputClusterPower P a) D a frontier t := by
      refine ⟨x.1, hP, hne, fun j hj => hcontact j (hP hj), htime, ?_⟩
      intro j hj hj'
      obtain ⟨hjU, hcover⟩ := Finset.mem_filter.mp hj'
      exact hout j hj (Finset.mem_filter.mpr ⟨hjU, fun n hn k hk =>
        Finset.mem_union_left _ (Finset.mem_union_left _ (hcover n hn k hk))⟩)
    have hexit := EarlierUnadmittedInputEvent.outside_root_band e.shell_range hmissing
    have htest := hu.exists_oneSided_velocity_test_of_band_exit (hr.trans ha) hat ht hfrontier hcutoff
      Finset.Subset.rfl (fun q hq => (hrecords q hq).2.2.1) hexit
    exact ⟨U, records, hcard, hrecords, x, hx, hne, hxt, hvelocity, Or.inr htest⟩

open scoped Classical in
/-- Use the actual receiver heat record on the original shell range.
    Its first input either leaves that range or supplies the total-work retest. -/
def RootReceiverContinuation (ret : RegeneratedRetest regs basePoint) (M η t terminal calibration : ℝ) : Prop :=
  let δ := Real.sqrt M * η
  let a := ownershipHeatWindowStart ν 1 δ δ M r t
  let len := ownershipHeatWindowLength ν 1 δ δ
  let cutoff := floorReceiverInputRatio ν M η payment * M
  let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
  let frontier := (M * (d / (4 * Real.sqrt len))) / 2
  let D := annularCutoffModes cutoff
  ∃ U : Finset OwnershipInputPacketIndex, ∃ records : Register,
    records.card ≤ 2 ^ U.card ∧
    (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc a t ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
      ∀ v ∈ Ico a x.2, hu.ownershipInputClusterPower x.1 v < frontier) ∧
    let events := floorTaylorQueueEvents U records a frontier (fun P => hu.ownershipInputClusterPower P a)
    ∃ x ∈ events, x.1.Nonempty ∧ x.2 ∈ Ico a t ∧ HeatInputVelocityParent u a x.2 cutoff frontier x.1 ∧
      ((x.1 ⊆ bandAdmittedLabels U e.shells D ∧ ∀ deficit > (0 : ℝ), ∀ initial ⊆ ret.events,
        ∃ q ∈ Ioo r s, ret.RootReceiverTotalWorkExit D (zero_notMem_annularCutoffModes _)
          x terminal deficit calibration q) ∨
        OneSidedInputVelocityTest U u a t frontier floor (B * scale) cutoff)

set_option maxHeartbeats 2000000 in
theorem rootReceiverContinuation_of_inputRecord (ret : RegeneratedRetest regs basePoint)
    {M η t terminal calibration physical : ℝ} (h : hu.HasFloorReceiverInputRecord M η r t payment)
    (hν : 0 < ν) (hM : 0 < M) (hη : 0 < η) (hr : 0 ≤ r) (hrt : r < t) (ht : t < T) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical)
    (hretest : ∀ (U : Finset OwnershipInputPacketIndex) (D : Finset WaveVector) (hD : (0 : WaveVector) ∉ D)
      (x : FloorTaylorEvent), x.1 ⊆ bandAdmittedLabels U e.shells D →
      ∀ deficit > (0 : ℝ), ∀ initial ⊆ ret.events,
        ret.HasRootReceiverTotalWork D hD x terminal deficit calibration physical) :
    ret.RootReceiverContinuation M η t terminal calibration := by
  classical
  obtain ⟨U, records, hcontact, hcard, hrecords, x, hx, hP, hne, hxt, hadm | hout, hvelocity⟩ :=
    h.exists_queueParentBefore hν hM hη hr hrt ht e.shells
  · exact ⟨U, records, hcard, hrecords, x, hx, hne, hxt, hvelocity, Or.inl ⟨hadm,
      fun deficit hdeficit initial hinit =>
        HasRootReceiverTotalWork.exists_exit_of_small_tail
          (hretest U _ (zero_notMem_annularCutoffModes _) x hadm deficit hdeficit initial hinit)
          hν.le hs htail⟩⟩
  · let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    let len := ownershipHeatWindowLength ν 1 δ δ
    let cutoff := floorReceiverInputRatio ν M η payment * M
    let d := (δ / 2) / 2 / (2 * (Real.sqrt (360 * 64) * Real.sqrt len))
    let frontier := (M * (d / (4 * Real.sqrt len))) / 2
    let D := annularCutoffModes cutoff
    have hδ : 0 < δ := by dsimp only [δ]; positivity
    have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
    have hfrontier : 0 < frontier := by dsimp only [frontier, d]; positivity
    have hcutoff : 0 < cutoff := mul_pos ((by norm_num : (0 : ℝ) < 128).trans_le (le_max_left _ _)) hM
    obtain ⟨ha, hat, _⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hM hrt
    have htime : frontier ≤ hu.ownershipInputClusterPower x.1 a ∨ ∃ v ∈ Ioo a t, (x.1, v) ∈ records := by
      rcases Finset.mem_union.mp hx with hx' | hx'
      · exact Or.inr ⟨x.2, ⟨(hrecords x hx').2.1.1, hxt.2⟩, hx'⟩
      · obtain ⟨P, hP', rfl⟩ := Finset.mem_image.mp hx'
        exact Or.inl (Finset.mem_filter.mp hP').2
    have hmissing : EarlierUnadmittedInputEvent U (bandAdmittedLabels U e.shells D) records
        (fun P => hu.ownershipInputClusterPower P a) D a frontier t :=
      ⟨x.1, hP, hne, fun j hj => hcontact j (hP hj), htime, hout⟩
    have htest := hu.exists_oneSided_velocity_test_of_band_exit (hr.trans ha) hat ht hfrontier hcutoff
      Finset.Subset.rfl (fun q hq => (hrecords q hq).2.2.1) (hmissing.outside_root_band e.shell_range)
    exact ⟨U, records, hcard, hrecords, x, hx, hne, hxt, hvelocity, Or.inr htest⟩

/-- A late-block alternative for the actual regenerated hull. Its quiet
    receiver branch pays the summed two-low allowance. Its receiver hit
    supplies an earlier normalized input after the ledger time. -/
def HasFixedCapFloorWork (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ)
    (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (ledger terminal calibration : ℝ) : Prop :=
  let M := min floor (heatInputFloor scale / 4) / 2
  let η := (M ^ 6)⁻¹
  let τ := ret.tolerance / 2
  ((∀ t ∈ Icc r s, periodicFloorReceiverEnergy M u t ≤ η ^ 2) ∧
    ∃ registries : ∀ transport : Bool, ret.HighWorkRegistry M τ transport,
      ∀ active : Register, ∃ i ∈ ret.cells, ∃ transport : Bool, ∃ t ∈ Ioo r s,
        let work := ret.highWork M transport (ret.cellTest active (S active) (hS active) i)
        |work t| = τ ∧ (∀ v ∈ Ico r t, |work v| < τ) ∧ (registries transport).HasOneSidedParent t) ∨
  ∃ t ∈ Ioo ledger s, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
    (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
    let δ := Real.sqrt M * η
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    ledger < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧ ret.ReceiverInputContinuation M η t terminal ∧
      ret.RootReceiverContinuation M η t terminal calibration

set_option maxHeartbeats 1700000 in
theorem exists_scaleThreshold_for_fixedCapFloorWork
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) (hb : b < T) {terminal calibration physical : ℝ} (hterminal : 0 < terminal)
    (hroot : RootReceiverTotalWorkBound hu B terminal calibration physical)
    (htailPhysical : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment) (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale floor charge detector testConstant aboveTestConstant : ℝ}
      {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      {regs : e.RegeneratedInputRegistries b payment} {basePoint : Space}
      (ret : RegeneratedRetest regs basePoint) (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff),
      s < T → Λ ≤ scale → 8 * heatInputFloor scale ≤ floor → 4 * floor ≤ scale →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun y => u (y, s)) n →
      ret.HasFloorResidualExcess S hS terminal →
      ret.HasFixedCapFloorWork S hS (max b r) terminal calibration := by
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  obtain ⟨L, hL, hresidual⟩ := exists_scaleThreshold_for_residual_crossing_of_receiver_cap hu hν hmean₀ hr.1 hterminal
  obtain ⟨C, _, hresetTail⟩ := exists_regeneratedHull_reset_tail (hu := hu) hr
  obtain ⟨Λroot, _, hrootRetest⟩ := hroot hr hb htail
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  obtain ⟨Q, _, hreceiver⟩ := hu.exists_floorReceiver_cap_or_late_heat hν hmean₀ hr.1 (le_max_right b r)
    (max_lt hb hr.2) hpayment
  let Λ := max (C / (terminal / 8)) (max ((2048 : ℝ) ^ 2) (Q * (2048 : ℝ) ^ 2))
  refine ⟨max (max L Λ) Λroot, (hL.trans (le_max_left _ _)).trans (le_max_left _ _), ?_⟩
  intro s scale floor charge detector testConstant aboveTestConstant seeds e regs basePoint ret S hS hs hscale hchart hfloor hseed hbulk
  let M := min floor (heatInputFloor scale / 4) / 2
  have hbase : max L Λ ≤ scale := (le_max_left _ _).trans hscale
  have hΛ : Λ ≤ scale := (le_max_right _ _).trans hbase
  have hΛroot : Λroot ≤ scale := (le_max_right _ _).trans hscale
  have hlarge := (le_max_right _ _).trans hΛ
  have hscale₁ := (le_max_left _ _).trans hlarge
  have hM : 1 ≤ M := one_le_floorReceiver_cutoff_of_large_scale hscale₁ hchart
  have hheat : 0 ≤ heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hcutoff : M = Real.sqrt scale / 2048 := by
    dsimp only [M]
    rw [min_eq_right (by linarith only [hchart, hheat])]
    dsimp only [heatInputFloor]
    ring
  have hQ : Q ≤ M ^ 2 := by
    rw [hcutoff, div_pow, Real.sq_sqrt (zero_le_one.trans e.scale_ge_one)]
    exact (le_div_iff₀ (by norm_num)).mpr ((le_max_right _ _).trans hlarge)
  rcases hreceiver hM hQ hs with hcap | ⟨t, ht, hhit, hfirst, hfresh, hheatPackets, hpay | hinput⟩
  · exact Or.inl ⟨hcap, hresidual ret S hS hs ((le_max_left _ _).trans hbase) hchart htail hbulk hcap⟩
  · let μ := dissipationMeasure T ν 0 u
    letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
    let δ := Real.sqrt M * (M ^ 6)⁻¹
    let a := ownershipHeatWindowStart ν 1 δ δ M r t
    have hsub : Ioc a t ⊆ Ioo r T := fun _ hz => ⟨(le_max_right b r).trans_lt (hfresh.trans hz.1), hz.2.trans_lt (ht.2.trans hs)⟩
    exact (hpay.not_gt ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail)).elim
  · have hM₀ := zero_lt_one.trans_le hM
    have htT := ht.2.trans hs
    have hrt := (le_max_right b r).trans_lt ht.1
    have hη := inv_pos.mpr (pow_pos hM₀ 6)
    have hparent := hinput.exists_queueParentBefore hν hM₀ hη hr.1 hrt htT ret.shells
    have hreset : scale * highVelocityEnergy (fun x => u (x, r)) M ≤ terminal / 8 := by
      refine (hresetTail e.scale_ge_one (by linarith only [hchart, hheat])).trans
        ((div_le_iff₀ (zero_lt_one.trans_le e.scale_ge_one)).mpr ?_)
      simpa only [mul_comm] using
        (div_le_iff₀ (div_pos hterminal (by norm_num))).mp ((le_max_left _ _).trans hΛ)
    exact Or.inr ⟨t, ht, hhit, hfirst, hfresh, hheatPackets,
      ret.receiverInputContinuation_of_queueParent hparent hν hM₀ hη hr.1 hrt htT hs hterminal hseed
        hu₀ hmean hreset m hm,
      ret.rootReceiverContinuation_of_inputRecord hinput hν hM₀ hη hr.1 hrt htT hs htailPhysical
        (fun U D hD x hfit => hrootRetest ret U D hD x hfit (ht.1.trans ht.2)
          hs hΛroot hchart hfloor hseed hreset m hm)⟩

end RegeneratedRetest

/-- A finite retest whose last crossing either pays or presents a
    recorded input cluster outside the fixed analysis set. -/
def RegeneratedRetest.SignedRetestCertificate {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
    (initial : Register) (terminal : ℝ) : Prop :=
  ret.PrefixReceiverBound S hS terminal ∧
    (1 ≤ min floor (heatInputFloor scale / 4) / 2 → ret.HasFloorReceiverRoute) ∧
    ret.HasFloorResidualExcess S hS terminal ∧
    ret.HasTotalWorkCrossing S hS initial terminal ∧
    ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (ret.Inserts S hS) ∧
        (∀ active ∈ initial :: history, active ⊆ ret.events) ∧ history.length ≤ ret.events.card - initial.card ∧
        ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS final i q ∧ ret.DoneAt final q ∧
          (8 * heatInputFloor scale ≤ floor → ret.HasOneSidedFloorWork S hS final i q)

def RegeneratedRetest.SourceEventResolved {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
    (active : Register) (terminal : ℝ) : Prop :=
  ∃ q ∈ Ioo r s, ret.totalWork S hS active q = terminal / 32 ∧
    ∃ event ∈ ret.sourceEvents, event.1.Nonempty ∧ (event.2 = r ∨ event.2 ∈ Ioo r q) ∧
      (event ∈ active ∨ ∃ n ∈ ownershipInputClusterModes event.1, frequencyMagnitude n < heatInputFloor scale)

open scoped Classical in
/-- A retained-gradient hit has a reset contribution or a prior velocity
    test with its heat-window source records. -/
def RegeneratedRetest.HasRetainedGradientSource {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
    (active : Register) (t : ℝ) : Prop :=
  let a := ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
    (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  let level := ret.sourceHeatCharge ^ 2 / (32 * (payment / ν))
  let R := 4 * periodicDyadicScale (ret.taylorCutoff : ℤ)
  let D := ret.shells.biUnion periodicDyadicBandModes
  let test := ret.cellTest active (S active) (hS active) (false, 0, 0, 0)
  ∃ q ∈ Ioo a t, level < test.maskGradientPower u q ∧
    (level ≤ test.maskGradientPower u r ∨
      ∃ v ∈ Ioo r q, test.maskGradientPower u v = level ∧
        (∀ z ∈ Ico r v, test.maskGradientPower u z < level) ∧
        ∃ w : WaveVector → ComplexVelocity, IsFourierBandVelocityTest D u r v level R w ∧
          let A := Real.sqrt level / R
          ∀ reset ∈ Ico r v,
            A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (v - reset) k • w k)
              (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
            hu.HasTransportHeatPackets D w 1 R A reset v ∧
              hu.HasTransportHighInputRecord D 1 R A reset v payment)

open scoped Classical in
/-- The exact low field of a second heat parent has a divergence-free
    affine jet and an energy-controlled quadratic remainder. -/
def RegeneratedRetest.SecondHeatAffineJet {basePoint : Space} (_ret : RegeneratedRetest regs basePoint)
    (v : ℝ) : Prop :=
  ∃ C ≥ (0 : ℝ), 1 ≤ 4 * heatInputFloor scale → ∀ center : Space,
    let U := periodicLowFrequencyVelocity (4 * heatInputFloor scale) (fun y => u (y, v))
    let A := fderiv ℝ U center
    spatialDivergence U center = 0 ∧ ‖A‖ ≤ C * (4 * heatInputFloor scale) ^ (5 / 2 : ℝ) ∧
      ∀ y : Space, ‖U y - U center - A (y - center)‖ ≤
        C * (4 * heatInputFloor scale) ^ (7 / 2 : ℝ) * ‖y - center‖ ^ 2

open scoped Classical in
/-- The second heat input has a one-sided first hit at its fixed frontier. -/
def RegeneratedRetest.SecondHeatFloorResolution {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (x : FloorTaylorEvent) (t : ℝ) (active : Register) : Prop :=
  ∃ P ⊆ x.1, P.Nonempty ∧ ∃ v ∈ Ico r t, (P, v) ∈ ret.sourceMarkedParents.sideEvents ∧
    (v = r ∨ hu.ownershipInputClusterPower P v = ret.sourceMarkedSideLevel ∧
      ∀ z ∈ Ico r v, hu.ownershipInputClusterPower P z < ret.sourceMarkedSideLevel) ∧
    (((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
        HeatInputVelocityParent u r v (heatInputFloor scale) ret.sourceMarkedSideLevel P ∧
        HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * heatInputFloor scale)
          (fun y => u (y, z.2)) z.1) r v (heatInputFloor scale) ret.sourceMarkedSideLevel P ∧
        ret.SecondHeatAffineJet v ∧
        (let D := ownershipInputClusterModes P
         let A := Real.sqrt ret.sourceMarkedSideLevel / (4 * heatInputFloor scale)
         ∃ w : WaveVector → ComplexVelocity, (∀ k ∉ D, w k = 0) ∧ (∀ k, waveDot k (w k) = 0) ∧
           (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) = 1 ∧
           A ≤ (periodicBandPairing D w (velocityFourierCoeff (fun y => u (y, v)))).re ∧
           ∀ reset ∈ Ico r v,
             A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (v - reset) k • w k)
               (velocityFourierCoeff (fun y => u (y, reset)))‖ ∨
             hu.HasTransportHeatPackets D w 1 (4 * heatInputFloor scale) A reset v ∧
               hu.HasTransportHighInputRecord D 1 (4 * heatInputFloor scale) A reset v payment)) ∨
      (∀ n ∈ ownershipInputClusterModes P, heatInputFloor scale ≤ frequencyMagnitude n) ∧
        HeatInputVelocityParent u r v ret.sourceMarkedHeatCutoff ret.sourceMarkedSideLevel P ∧ (P, v) ∈ active)

open scoped Classical in
/-- The marked input cluster has an active first hit, and its heat source
    is inherited at the reset or assigned to the second fixed registry. -/
def RegeneratedRetest.HasSourceMarkedParent {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (P : Finset OwnershipInputPacketIndex) (t : ℝ) (active : Register) : Prop :=
  let R := 4 * heatInputFloor scale
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / R
  let level := sourceMarkedParentLevel T ν r R A payment
  let cutoff := ret.sourceHeatInputCutoff
  ∃ v ∈ Ico r t, (P, v) ∈ ret.sourceMarkedParents.queueEvents ∧ (P, v) ∈ active ∧
    HeatInputVelocityParent u r v cutoff level P ∧
    let D := ownershipInputClusterModes P
    let amplitude := Real.sqrt level / (4 * cutoff)
    ∃ w : WaveVector → ComplexVelocity, (∀ k ∉ D, w k = 0) ∧ (∀ k, waveDot k (w k) = 0) ∧
      (∑ k ∈ D, ∑ i : Fin 3, ‖w k i‖ ^ 2) = 1 ∧
      amplitude ≤ (periodicBandPairing D w (velocityFourierCoeff (fun x => u (x, v)))).re ∧
      (∀ reset ∈ Ico r v,
        amplitude / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (v - reset) k • w k)
          (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
        hu.HasTransportHeatPackets D w 1 (4 * cutoff) amplitude reset v ∧
          hu.HasTransportHighInputRecord D 1 (4 * cutoff) amplitude reset v payment) ∧
      (v ≤ r ∨ amplitude / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (v - r) k • w k)
          (velocityFourierCoeff (fun x => u (x, r)))‖ ∨
        hu.HasTransportHeatPackets D w 1 (4 * cutoff) amplitude r v ∧
          hu.HasTransportHighInputRecord D 1 (4 * cutoff) amplitude r v payment
            (ret.sourceMarkedParents.heatInputs.packets : Set OwnershipSpatialSourceIndex) ∧
          ∃ x ∈ ret.sourceMarkedParents.heatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r v ∧
            (∀ n ∈ ownershipInputClusterModes x.1, (1 : ℝ) / 16 ≤ frequencyMagnitude n) ∧
            HeatInputVelocityParent u r x.2 (transportHeatInputCutoff ν (4 * cutoff) amplitude payment)
              (transportHeatInputLevel ν (T - r) (4 * cutoff) amplitude payment) x.1 ∧
            (x ∈ active ∨ (∃ n ∈ ownershipInputClusterModes x.1,
              frequencyMagnitude n < heatInputFloor scale) ∧ ret.SecondHeatFloorResolution x v active))

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Resolve the fixed marked-source parent, inserting a fresh crossing
    whenever it belongs to the admitted part of the spectral hull. -/
private theorem RegeneratedRetest.HasLowInputSourceRegistry.resolve_sourceMarkedParent
    {basePoint : Space} {ret : RegeneratedRetest regs basePoint} {S : Register → Finset ℕ}
    {hS : ∀ active, S active ⊆ Finset.range ret.cutoff} {terminal : ℝ}
    (hregistry : ret.HasLowInputSourceRegistry S hS terminal)
    {active : Register} {P : Finset OwnershipInputPacketIndex} {t : ℝ}
    (hP : P ⊆ floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents))
    (hPlabels : P ⊆ ownershipRegistryInputLabels ret.sourceHeatInputs.packets)
    (hband : ∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * ret.sourceHeatInputCutoff)
    (hmass : ret.sourceHeatCharge ^ 2 / 2 ≤
      ∫ q in Ioc (ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
        (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t) t, hu.ownershipInputClusterPower P q ^ 2)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (ht : t ≤ s) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hat : ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t < t) :
    ret.HasSourceMarkedParent P t active ∨
      ∃ x ∈ ret.sourceEvents, x ∈ ret.events ∧ x.2 ∈ Ico r t ∧ x ∉ active := by
  classical
  have hparentSubsets := RegeneratedRetest.HasLowInputSourceRegistry.sourceMarkedParent_subsets hregistry
  obtain ⟨frontier, hfrontier, _, _, _, _, _, _, hfrontierEq, _, _, _, _, _, _⟩ := hregistry
  have hfrontier' : 0 < ret.sourceHeatFrontier := hfrontierEq ▸ hfrontier
  have hscale : 0 < scale := zero_lt_one.trans_le e.scale_ge_one
  have hfloor : 0 < heatInputFloor scale := by dsimp only [heatInputFloor]; positivity
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  have hbudget : 0 < payment / ν := div_pos hpayment hν
  let R := 4 * heatInputFloor scale
  let A := Real.sqrt (ret.sourceHeatFrontier / 2) / R
  let cutoff := ret.sourceHeatInputCutoff
  let level := sourceMarkedParentLevel T ν r R A payment
  let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
  have hA : 0 < A := by dsimp only [A, R]; positivity
  have hcutoff : 0 < cutoff := by
    dsimp only [cutoff, RegeneratedRetest.sourceHeatInputCutoff]
    exact (show 0 < 2 * max 1 (4 * heatInputFloor scale) from mul_pos (by norm_num)
      (zero_lt_one.trans_le (le_max_left _ _))).trans_le (le_max_left _ _)
  have hlen : 0 < T - r := sub_pos.mpr ((le_max_left _ _).trans_lt (hat.trans (ht.trans_lt hs)))
  have hlevel : 0 < level := by
    dsimp only [level, sourceMarkedParentLevel, sourceMarkedParentCharge]
    positivity
  have hfloorBand (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
      heatInputFloor scale ≤ frequencyMagnitude n := by
    obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨record, hrecord, hjrecord⟩ := Finset.mem_biUnion.mp (hP hj)
    exact (Finset.mem_filter.mp (Finset.mem_inter.mp hrecord).2).2 n
      (Finset.mem_biUnion.mpr ⟨j, hjrecord, hnj⟩)
  have hzero : (0 : WaveVector) ∉ ownershipInputClusterModes P := by
    intro hn
    have h := hfloorBand 0 hn
    exact hfloor.not_ge (by simpa [frequencyMagnitude] using h)
  have ha : 0 ≤ a := hr.trans (le_max_left _ _)
  have htT : t < T := ht.trans_lt hs
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have hsub : Ioc a t ⊆ Ioo r T := fun _ hz => ⟨(le_max_left _ _).trans_lt hz.1, hz.2.trans_lt htT⟩
  have hwindow : (μ (Ioc a t)).toReal ≤ payment :=
    ((ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htail).le
  have hcap : (∫ q in Ioc a t, hu.ownershipInputClusterPower P q) ≤ payment / ν := by
    refine (hu.integral_ownershipInputClusterPower_le_gradient ha htT P 0).trans ?_
    apply (le_div_iff₀ hν).mpr
    rw [mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le ha hat.le htT 0]
    exact hwindow
  obtain ⟨v, hv, hqueue, _, hparent⟩ := ret.sourceMarkedParents.exists_parent_before
    hν hr (le_max_left _ _) hat ht hs hA hpayment hPlabels hband hcap hmass
  by_cases hvActive : (P, v) ∈ active
  · obtain ⟨w, hw, hsol, hunit, hhit, hreset, hregistered⟩ :=
      RegeneratedRetest.HeatInputVelocityParent.reset_or_registeredHeatInput (hu := hu)
        hparent hzero hν hmean hr (hv.2.le.trans ht) hs hcutoff hlevel htail ret.sourceMarkedParents.heatInputs
    rcases hregistered with hbefore | hinherited | ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent⟩
    · exact Or.inl ⟨v, hv, hqueue, hvActive, hparent, w, hw, hsol, hunit, hhit, hreset, Or.inl hbefore⟩
    · exact Or.inl ⟨v, hv, hqueue, hvActive, hparent, w, hw, hsol, hunit, hhit, hreset, Or.inr (Or.inl hinherited)⟩
    by_cases hxFloor : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n
    · by_cases hxActive : x ∈ active
      · exact Or.inl ⟨v, hv, hqueue, hvActive, hparent, w, hw, hsol, hunit, hhit, hreset,
          Or.inr (Or.inr ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent, Or.inl hxActive⟩)⟩
      · have hxsource : x ∈ ret.sourceEvents := hparentSubsets.2.1 hx
        have hxevent : x ∈ ret.events := Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxsource, hxFloor⟩)
        exact Or.inr ⟨x, hxsource, hxevent, ⟨hxtime.1, hxtime.2.trans hv.2⟩, hxActive⟩
    · push Not at hxFloor
      have hpositive (n : WaveVector) (hn : n ∈ ownershipInputClusterModes x.1) :
          0 < frequencyMagnitude n := (show (0 : ℝ) < 1 / 16 by norm_num).trans_le (hxband n hn)
      obtain ⟨Q, hQ, hQne, z, hz, hzEvent, hzWhen, hside⟩ :=
        ret.sourceMarkedParents.heatInput_floorSplit hν hr (hv.2.le.trans ht) hs hA hpayment hfloor
          hx hxtime hpositive hxparent
      rcases hside with ⟨hQzero, hQparent, hQlow⟩ | ⟨hQfloor, hQparent⟩
      · have hamp : 0 < ret.sourceMarkedHeatAmplitude := by
          change 0 < Real.sqrt level / (4 * cutoff)
          positivity
        have hsideLevel : 0 < ret.sourceMarkedSideLevel := by
          dsimp only [RegeneratedRetest.sourceMarkedSideLevel, transportHeatInputLevel]
          positivity
        have hheat := RegeneratedRetest.HeatInputVelocityParent.reset_or_heatInputRecord (hu := hu)
          hQparent hQzero hν hmean hr (hz.2.trans (hv.2.trans htT)) hfloor hsideLevel htail
        have hjet : ret.SecondHeatAffineJet z := by
          obtain ⟨C, hC, hbound⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν.le
          refine ⟨C, hC, fun hM center => ?_⟩
          have hzT : z ∈ Ico 0 T := ⟨hr.trans hz.1, hz.2.trans (hv.2.trans htT)⟩
          exact ⟨hu.periodicLowFrequencyVelocity_divergence_zero hzT center, (hbound z hzT _ hM center).1,
            (hbound z hzT _ hM center).2⟩
        exact Or.inl ⟨v, hv, hqueue, hvActive, hparent, w, hw, hsol, hunit, hhit, hreset,
          Or.inr (Or.inr ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent,
            Or.inr ⟨hxFloor, Q, hQ, hQne, z, hz, hzEvent, hzWhen, Or.inl ⟨hQzero, hQparent, hQlow, hjet, hheat⟩⟩⟩)⟩
      · by_cases hzActive : (Q, z) ∈ active
        · exact Or.inl ⟨v, hv, hqueue, hvActive, hparent, w, hw, hsol, hunit, hhit, hreset,
            Or.inr (Or.inr ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent,
              Or.inr ⟨hxFloor, Q, hQ, hQne, z, hz, hzEvent, hzWhen, Or.inr ⟨hQfloor, hQparent, hzActive⟩⟩⟩)⟩
        · have hzsource : (Q, z) ∈ ret.sourceEvents := hparentSubsets.2.2 hzEvent
          have hzevent : (Q, z) ∈ ret.events := Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hzsource, hQfloor⟩)
          exact Or.inr ⟨(Q, z), hzsource, hzevent, ⟨hz.1, hz.2.trans hv.2⟩, hzActive⟩
  · have hvsource : (P, v) ∈ ret.sourceEvents := hparentSubsets.1 hqueue
    have hvevent : (P, v) ∈ ret.events := Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hvsource, hfloorBand⟩)
    exact Or.inr ⟨(P, v), hvsource, hvevent, hv, hvActive⟩

open scoped Classical in
/-- The marked heat charge has a retained-gradient hit or an omitted-input
    tail, both carrying the original quantitative heat charge. -/
def RegeneratedRetest.HasSourceHeatGradientAlternative {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
    (active : Register) (D : Finset WaveVector) (t : ℝ) : Prop :=
  ret.HasMarkedSourceHeatCharge D t (active ∩ ret.admittedHeatEvents) →
    let a := ownershipHeatWindowStart ν 1 (Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale))
      (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
    let d := ret.sourceHeatCharge
    ∃ P ⊆ floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents),
      P.Nonempty ∧ P ⊆ ownershipRegistryInputLabels ret.sourceHeatInputs.packets ∧
      (∀ n ∈ ownershipInputClusterModes P, frequencyMagnitude n ≤ 4 * ret.sourceHeatInputCutoff) ∧
      d ^ 2 / 2 ≤ (∫ q in Ioc a t, hu.ownershipInputClusterPower P q ^ 2) ∧
      ret.HasSourceMarkedParent P t active ∧
      (ret.HasRetainedGradientSource S hS active t ∨
        ∃ low : Bool, d ^ 2 / 16 ≤ ∫ q in Ioc a t,
          hu.ownershipInputClusterPower P q * markedGradientTail P
            (markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) ret.sectionModes floor low) u q ∧
          let sideCut := markedGradientSideCut (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) ret.sectionModes floor low
          let level := d ^ 2 / (32 * (payment / ν))
          (level ≤ markedGradientTail P sideCut u r ∧ (P, r) ∈ active) ∨
            ∃ v ∈ Ioo r t, (P, v) ∈ markedGradientCrossingRecords
              (ownershipRegistryInputLabels ret.sourceHeatInputs.packets) sideCut u r s level ∧ (P, v) ∈ active)

/-- A charged source subcluster has a first hit on one side of the reset
    floor, with a velocity test on its complete input band. -/
def RegeneratedRetest.HasChargedSourceFloorSplit {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff)
    (active : Register) (terminal : ℝ) : Prop :=
  ∃ frontier > (0 : ℝ), frontier = ret.sourceHeatFrontier ∧ ∃ q ∈ Ioo r s,
    ret.totalWork S hS active q = terminal / 32 ∧
    ∃ P : Finset OwnershipInputPacketIndex, P.Nonempty ∧ ∃ t ∈ Ico r q, (P, t) ∈ ret.sourceEvents ∧
      (t = r ∨ hu.ownershipInputClusterPower P t = frontier / 2 ∧
        ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < frontier / 2) ∧
      ((0 : WaveVector) ∉ ownershipInputClusterModes P ∧
          HeatInputVelocityParent u r t (heatInputFloor scale) (frontier / 2) P ∧
          HeatInputVelocityParent (fun z => periodicLowFrequencyVelocity (4 * heatInputFloor scale)
            (fun x => u (x, z.2)) z.1) r t (heatInputFloor scale) (frontier / 2) P ∧
          (let D := ownershipInputClusterModes P
           let A := Real.sqrt (frontier / 2) / (4 * heatInputFloor scale)
           ∃ v : WaveVector → ComplexVelocity, (∀ k ∉ D, v k = 0) ∧ (∀ k, waveDot k (v k) = 0) ∧
             (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) = 1 ∧
             A ≤ (periodicBandPairing D v (velocityFourierCoeff (fun x => u (x, t)))).re ∧
             (∀ reset ∈ Ico r t,
               A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - reset) k • v k)
                 (velocityFourierCoeff (fun x => u (x, reset)))‖ ∨
               hu.HasTransportHeatPackets D v 1 (4 * heatInputFloor scale) A reset t ∧
                 hu.HasTransportHighInputRecord D 1 (4 * heatInputFloor scale) A reset t payment) ∧
             (t ≤ r ∨ A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k)
                 (velocityFourierCoeff (fun x => u (x, r)))‖ ∨
               hu.HasTransportHeatPackets D v 1 (4 * heatInputFloor scale) A r t ∧
                 hu.HasTransportHighInputRecord D 1 (4 * heatInputFloor scale) A r t payment
                   (ret.sourceHeatInputs.packets : Set OwnershipSpatialSourceIndex) ∧
                 ∃ x ∈ ret.sourceHeatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r t ∧
                 (∀ k ∈ ownershipInputClusterModes x.1, (1 : ℝ) / 16 ≤ frequencyMagnitude k) ∧
                 HeatInputVelocityParent u r x.2
                   (transportHeatInputCutoff ν (4 * heatInputFloor scale) A payment)
                   (transportHeatInputLevel ν (T - r) (4 * heatInputFloor scale) A payment) x.1 ∧
                 (x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1,
                   frequencyMagnitude n < heatInputFloor scale) ∧
                 ret.SourceHeatChargeResolved D t active ∧
                 ret.HasSourceHeatGradientAlternative S hS active D t)) ∨
        (∀ n ∈ ownershipInputClusterModes P, heatInputFloor scale ≤ frequencyMagnitude n) ∧
          HeatInputVelocityParent u r t (4 * periodicDyadicScale (ret.cutoff : ℤ)) (frontier / 2) P ∧
          (P, t) ∈ active)

/-- One register for strain hits and signed retests, with a length bound from
    the fixed registry. Every strain hit has an active source at the last retest. -/
def RegeneratedRetest.StrainRetestHistory {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (initial : Register)
    (hit : ℝ → Prop) (source : ℝ → FloorTaylorEvent → Prop) (terminal : ℝ) : Prop :=
  ∃ history : List Register,
    let final := (initial :: history).getLast (by simp)
    (initial :: history).IsChain (ret.InsertsWithStrain S hS hit source) ∧
      (∀ active ∈ initial :: history, initial ⊆ active ∧ active ⊆ ret.events) ∧
      history.length ≤ ret.events.card - initial.card ∧ RegeneratedRetest.StrainRecordsCover r hit source final ∧
      ret.HasTotalWorkCrossing S hS final terminal ∧
      ret.HasLowInputWorkAtTotalCrossing S hS final terminal ∧
      ret.SourceEventResolved S hS final terminal ∧
      ret.HasChargedSourceFloorSplit S hS final terminal ∧
      ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS final i q ∧ ret.DoneAt final q ∧
        (8 * heatInputFloor scale ≤ floor → ret.HasOneSidedFloorWork S hS final i q)

theorem RegeneratedRetest.exists_strain_retest_history {basePoint : Space} (ret : RegeneratedRetest regs basePoint)
    (S : Register → Finset ℕ) (hS : ∀ active, S active ⊆ Finset.range ret.cutoff) (initial : Register)
    (hit : ℝ → Prop) (source : ℝ → FloorTaylorEvent → Prop) {terminal : ℝ}
    (hinit : initial ⊆ ret.events) (hcert : ∀ active ⊆ ret.events, ret.SignedRetestCertificate S hS active terminal)
    (hlow : ∀ active ⊆ ret.events, ret.HasLowInputWorkAtTotalCrossing S hS active terminal)
    (hsource : ret.HasLowInputSourceRegistry S hS terminal)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hr : 0 ≤ r) (hs : s < T)
    (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    (hstrain : ∀ t, hit t → ∃ record ∈ ret.events, record.2 ∈ Ioo r t ∧ source t record) :
    ret.StrainRetestHistory S hS initial hit source terminal := by
  classical
  obtain ⟨sourceEvents, hsourceSubset, hsourceFind⟩ := hsource.exists_queueEvent
  obtain ⟨frontier, hfrontier, hfrontierEq, hqueueSubset, hsplitQueueSubset, hfloorSplit⟩ := hsource.exists_floorSplit hr hs
  subst frontier
  let valid (active : Register) := initial ⊆ active ∧ active ⊆ ret.events
  let done (active : Register) := RegeneratedRetest.StrainRecordsCover r hit source active ∧
    ret.HasTotalWorkCrossing S hS active terminal ∧
    ret.HasLowInputWorkAtTotalCrossing S hS active terminal ∧
    ret.SourceEventResolved S hS active terminal ∧
    ret.HasChargedSourceFloorSplit S hS active terminal ∧
    ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS active i q ∧ ret.DoneAt active q ∧
      (8 * heatInputFloor scale ≤ floor → ret.HasOneSidedFloorWork S hS active i q)
  have advance (active : Register) (hactive : valid active) :
      done active ∨ ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
    have add_record {next : Register} {record : FloorTaylorEvent} (hmem : record ∈ ret.events)
        (hfresh : record ∉ active) (hnext : next = insert record active)
        (hstep : ret.InsertsWithStrain S hS hit source active next) :
        ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
      subst next
      refine ⟨insert record active, hstep, ⟨hactive.1.trans (Finset.subset_insert _ _), Finset.insert_subset hmem hactive.2⟩, ?_⟩
      rw [Finset.card_insert_of_notMem hfresh]
      exact Nat.lt_succ_self _
    by_cases hcover : RegeneratedRetest.StrainRecordsCover r hit source active
    · have hlowActive := hlow active hactive.2
      obtain ⟨q, hq, hhit, split, hneSplit, t, ht, hevent, hwhen, hbranch⟩ := hfloorSplit active hlowActive
      have hsplitResolved : ret.HasChargedSourceFloorSplit S hS active terminal ∨
          ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
        rcases hbranch with hlowBranch | ⟨hband, hparent⟩
        · obtain ⟨hzero, hparent, hlowVelocity⟩ := hlowBranch
          have hfloorPos : 0 < heatInputFloor scale := by
            have hscale := zero_lt_one.trans_le e.scale_ge_one
            dsimp only [heatInputFloor]
            positivity
          let D := ownershipInputClusterModes split
          let A := Real.sqrt (ret.sourceHeatFrontier / 2) / (4 * heatInputFloor scale)
          obtain ⟨v, hv, hsol, hunit, hvelocity, hresetVelocity, hregistered⟩ :=
            RegeneratedRetest.HeatInputVelocityParent.reset_or_registeredHeatInput (hu := hu)
              hparent hzero hν hmean hr (ht.2.le.trans hq.2.le) hs
              hfloorPos (half_pos hfrontier) htail ret.sourceHeatInputs
          have hstatus :
              (t ≤ r ∨ A / 2 < ‖periodicBandPairing D (fun k => heatFactor ν (t - r) k • v k)
                  (velocityFourierCoeff (fun x => u (x, r)))‖ ∨
                hu.HasTransportHeatPackets D v 1 (4 * heatInputFloor scale) A r t ∧
                  hu.HasTransportHighInputRecord D 1 (4 * heatInputFloor scale) A r t payment
                    (ret.sourceHeatInputs.packets : Set OwnershipSpatialSourceIndex) ∧
                  ∃ x ∈ ret.sourceHeatInputs.queueEvents, x.1.Nonempty ∧ x.2 ∈ Ico r t ∧
                  (∀ k ∈ ownershipInputClusterModes x.1, (1 : ℝ) / 16 ≤ frequencyMagnitude k) ∧
                  HeatInputVelocityParent u r x.2
                    (transportHeatInputCutoff ν (4 * heatInputFloor scale) A payment)
                    (transportHeatInputLevel ν (T - r) (4 * heatInputFloor scale) A payment) x.1 ∧
                  (x ∈ active ∨ ∃ n ∈ ownershipInputClusterModes x.1,
                    frequencyMagnitude n < heatInputFloor scale) ∧
                  ret.SourceHeatChargeResolved D t active ∧
                  ret.HasSourceHeatGradientAlternative S hS active D t) ∨
                ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
            rcases hregistered with hbefore | hinherited | ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent⟩
            · exact Or.inl (Or.inl hbefore)
            · exact Or.inl (Or.inr (Or.inl hinherited))
            have hrt : r < t := hxtime.1.trans_lt hxtime.2
            have hA : 0 < A := div_pos (Real.sqrt_pos.mpr (half_pos hfrontier)) (by positivity)
            have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
            let μ := dissipationMeasure T ν 0 u
            letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
            let a := ownershipHeatWindowStart ν 1 A (max 1 (Real.sqrt (cellEnergy 0 u₀))) 1 r t
            have hsub : Ioc a t ⊆ Ioo r T := fun _ hz =>
              ⟨hpackets.1.trans_lt hz.1, hz.2.trans_lt (ht.2.trans (hq.2.trans hs))⟩
            have hsmall : (μ (Ioc a t)).toReal ≤ payment :=
              (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans htail.le
            have hcharged : ret.SourceHeatChargeResolved D t active ∨
                ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
              rcases ret.sourceHeatCharge_marked_or_split (active ∩ ret.admittedHeatEvents) hν hr hrt (ht.2.le.trans hq.2.le) hs
                  hA hpayment.le hrecord hsmall with hmarked | ⟨y, hy, hyfresh, hywhen⟩
              · exact Or.inl (Or.inl hmarked)
              by_cases hyfloor : ∀ n ∈ ownershipInputClusterModes y.1, heatInputFloor scale ≤ frequencyMagnitude n
              · have hysource : y ∈ ret.sourceEvents := hsplitQueueSubset hy
                have hyheat : y ∈ ret.admittedHeatEvents :=
                  Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hysource, hyfloor⟩
                have hyadmitted : y ∈ ret.events := Finset.mem_union_right _ hyheat
                have hyfreshActive : y ∉ active := fun h => hyfresh (Finset.mem_inter.mpr ⟨h, hyheat⟩)
                have hytime : y.2 ∈ Ico r t := by
                  rcases hywhen with heq | hytime
                  · rw [heq]; exact ⟨le_rfl, hrt⟩
                  · exact ⟨hytime.1.le, hytime.2⟩
                exact Or.inr (add_record hyadmitted hyfreshActive rfl
                  (Or.inr (Or.inr ⟨t, y, hysource, hyadmitted, hytime, hyfreshActive, rfl⟩)))
              · push Not at hyfloor
                exact Or.inl (Or.inr ⟨y, hy, hyfresh, hywhen, hyfloor⟩)
            rcases hcharged with hcharge | hstep
            ·
              have hgradientResolved : ret.HasSourceHeatGradientAlternative S hS active D t ∨
                  ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
                by_cases hmarked : ret.HasMarkedSourceHeatCharge D t (active ∩ ret.admittedHeatEvents)
                · obtain ⟨P, hP, hPne, hPlabels, hinputBand, hmass, hgradient⟩ :=
                    hsource.markedHeat_gradient_or_tail hactive.2 hmarked hν hr
                      (ht.2.le.trans hq.2.le) hs htail hpackets.2.1
                  rcases hsource.resolve_sourceMarkedParent hP hPlabels hinputBand hmass hν hmean hr
                      (ht.2.le.trans hq.2.le) hs htail hpackets.2.1 with hmarkedParent | ⟨child, hchild, hmem, htime, hfresh⟩
                  · rcases hgradient with hmask | ⟨low, hside, hcross⟩
                    · have hretained := hsource.retainedGradient_source hν hmean hr
                        (ht.2.le.trans hq.2.le) hs htail hmask
                      exact Or.inl (fun _ => ⟨P, hP, hPne, hPlabels, hinputBand, hmass, hmarkedParent, Or.inl hretained⟩)
                    have hband (n : WaveVector) (hn : n ∈ ownershipInputClusterModes P) :
                        heatInputFloor scale ≤ frequencyMagnitude n := by
                      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
                      obtain ⟨record, hrecord, hjrecord⟩ := Finset.mem_biUnion.mp (hP hj)
                      have hheat := (Finset.mem_inter.mp hrecord).2
                      exact (Finset.mem_filter.mp hheat).2 n (Finset.mem_biUnion.mpr ⟨j, hjrecord, hnj⟩)
                    let level := ret.sourceHeatCharge ^ 2 / (32 * (payment / ν))
                    have advanceGradient (z : ℝ) (hz : z ∈ Ico r t)
                        (hregistered : (P, z) ∈ ret.sourceGradientEvents) :
                        (P, z) ∈ active ∨
                          ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
                      by_cases ha : (P, z) ∈ active
                      · exact Or.inl ha
                      · have hsourceEvent : (P, z) ∈ ret.sourceEvents := hsource.sourceGradient_subset hregistered
                        have hadmitted : (P, z) ∈ ret.events := Finset.mem_union_right _
                          (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hsourceEvent, hband⟩)
                        exact Or.inr (add_record hadmitted ha rfl
                          (Or.inr (Or.inr ⟨t, (P, z), hsourceEvent, hadmitted, hz, ha, rfl⟩)))
                    rcases hcross with hreset | ⟨z, hz, hrecord⟩
                    · have hregistered : (P, r) ∈ ret.sourceGradientEvents :=
                        markedGradientQueueEvents.mem_reset hPlabels ret.sectionModes floor low u r s level hreset
                      rcases advanceGradient r ⟨le_rfl, hrt⟩ hregistered with ha | hstep
                      · exact Or.inl (fun _ => ⟨P, hP, hPne, hPlabels, hinputBand, hmass, hmarkedParent, Or.inr ⟨low, hside, Or.inl ⟨hreset, ha⟩⟩⟩)
                      · exact Or.inr hstep
                    · have hregistered : (P, z) ∈ ret.sourceGradientEvents :=
                        markedGradientQueueEvents.mem_crossing hPlabels ret.sectionModes floor low u r s level z hrecord
                      rcases advanceGradient z ⟨hz.1.le, hz.2⟩ hregistered with ha | hstep
                      · exact Or.inl (fun _ => ⟨P, hP, hPne, hPlabels, hinputBand, hmass, hmarkedParent, Or.inr ⟨low, hside, Or.inr ⟨z, hz, hrecord, ha⟩⟩⟩)
                      · exact Or.inr hstep
                  · exact Or.inr (add_record hmem hfresh rfl
                      (Or.inr (Or.inr ⟨t, child, hchild, hmem, htime, hfresh, rfl⟩)))
                · exact Or.inl (fun h => (hmarked h).elim)
              rcases hgradientResolved with hgradientAlt | hstep
              · by_cases hfloor : ∀ n ∈ ownershipInputClusterModes x.1, heatInputFloor scale ≤ frequencyMagnitude n
                · by_cases hxactive : x ∈ active
                  · exact Or.inl (Or.inr (Or.inr ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent, Or.inl hxactive, hcharge, hgradientAlt⟩))
                  · have hxsource : x ∈ ret.sourceEvents := hqueueSubset hx
                    have hxadmitted : x ∈ ret.events := Finset.mem_union_right _
                      (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hxsource, hfloor⟩)
                    exact Or.inr (add_record hxadmitted hxactive rfl
                      (Or.inr (Or.inr ⟨t, x, hxsource, hxadmitted, hxtime, hxactive, rfl⟩)))
                · push Not at hfloor
                  exact Or.inl (Or.inr (Or.inr ⟨hpackets, hrecord, x, hx, hxne, hxtime, hxband, hxparent, Or.inr hfloor, hcharge, hgradientAlt⟩))
              · exact Or.inr hstep
            · exact Or.inr hstep
          rcases hstatus with hready | hstep
          · exact Or.inl ⟨ret.sourceHeatFrontier, hfrontier, rfl, q, hq, hhit, split, hneSplit, t, ht, hevent, hwhen,
              Or.inl ⟨hzero, hparent, hlowVelocity, v, hv, hsol, hunit, hvelocity, hresetVelocity, hready⟩⟩
          · exact Or.inr hstep
        · by_cases hactiveSplit : (split, t) ∈ active
          · exact Or.inl ⟨ret.sourceHeatFrontier, hfrontier, rfl, q, hq, hhit, split, hneSplit, t, ht, hevent, hwhen,
              Or.inr ⟨hband, hparent, hactiveSplit⟩⟩
          · have hadmitted : (split, t) ∈ ret.events := Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hevent, hband⟩)
            exact Or.inr (add_record hadmitted hactiveSplit rfl
              (Or.inr (Or.inr ⟨q, (split, t), hevent, hadmitted, ht, hactiveSplit, rfl⟩)))
      rcases hsplitResolved with hsplitReady | hstep
      · obtain ⟨q, hq, hhit, record, hrecord, hne, _, hbefore, hfloor, hstatus⟩ :=
          hsourceFind active hlowActive
        have hsourceResolved : ret.SourceEventResolved S hS active terminal ∨
            ∃ next, ret.InsertsWithStrain S hS hit source active next ∧ valid next ∧ active.card < next.card := by
          rcases hfloor with hadmitted | hbelow
          · rcases hstatus with hactiveRecord | ⟨hfresh, _⟩
            · exact Or.inl ⟨q, hq, hhit, record, hsourceSubset hrecord, hne, hbefore, Or.inl hactiveRecord⟩
            · have htime : record.2 ∈ Ico r q := by
                rcases hbefore with heq | htime
                · rw [heq]; exact ⟨le_rfl, hq.1⟩
                · exact ⟨htime.1.le, htime.2⟩
              exact Or.inr (add_record hadmitted hfresh rfl
                (Or.inr (Or.inr ⟨q, record, hsourceSubset hrecord, hadmitted, htime, hfresh, rfl⟩)))
          · exact Or.inl ⟨q, hq, hhit, record, hsourceSubset hrecord, hne, hbefore, Or.inr hbelow⟩
        rcases hsourceResolved with hresolved | hstep
        · obtain ⟨htotal, history, hchain, _, _, hdone⟩ := (hcert active hactive.2).2.2.2
          cases history with
          | nil => exact Or.inl ⟨hcover, htotal, hlowActive, hresolved, hsplitReady, by simpa using hdone⟩
          | cons next rest =>
            have hstep := (List.isChain_cons_cons.mp hchain).1
            obtain ⟨record, hmem, hfresh, hnext⟩ := hstep.fresh_record
            exact Or.inr (add_record hmem hfresh hnext (Or.inl hstep))
        · exact Or.inr hstep
      · exact Or.inr hstep
    · have hmiss : ∃ t, hit t ∧ ¬ ∃ record ∈ active, record.2 ∈ Ioo r t ∧ source t record := by
        by_contra hnone
        apply hcover
        intro t hhit
        by_contra hmissing
        exact hnone ⟨t, hhit, hmissing⟩
      obtain ⟨t, hhit, hmissing⟩ := hmiss
      obtain ⟨record, hmem, hbefore, hsource⟩ := hstrain t hhit
      have hfresh : record ∉ active := fun ha => hmissing ⟨record, ha, hbefore, hsource⟩
      exact Or.inr (add_record hmem hfresh rfl (Or.inr (Or.inl ⟨t, hhit, hmissing, record, hmem, hbefore, hsource, hfresh, rfl⟩)))
  obtain ⟨history, hchain, hvalid, hdone, hlength⟩ := exists_finite_saturation_chain Finset.card ret.events.card
    valid done (ret.InsertsWithStrain S hS hit source) (fun _ ha => Finset.card_le_card ha.2) advance initial ⟨Subset.rfl, hinit⟩
  exact ⟨history, hchain, hvalid, hlength, hdone⟩

def RegeneratedInputRegistries.HasSignedRetest (regs : e.RegeneratedInputRegistries b payment)
    (basePoint : Space) (initial : Register) (terminal : ℝ) : Prop :=
  ∃ ret : RegeneratedRetest regs basePoint, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
    ret.SignedRetestCertificate S hS initial terminal

def RegeneratedInputRegistries.HasFixedCapRetest (regs : e.RegeneratedInputRegistries b payment)
    (basePoint : Space) (initial : Register) (terminal calibration : ℝ) : Prop :=
  ∃ ret : RegeneratedRetest regs basePoint, ∃ S : Register → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
    ret.SignedRetestCertificate S hS initial terminal ∧
      ret.HasFixedCapFloorWork S hS (max b r) terminal calibration ∧ ret.SeedEnergyBound terminal

set_option maxHeartbeats 5500000 in
/-- Fix the signed retest and all its possible crossings before choosing
    the active records. Retest the actual signed cells of the regenerated hull.
    The normalized tolerance budget excludes a terminal hull whose cells
    all pass. An admissible earlier crossing is inserted and the new mask
    is tested again. The remaining outcomes carry either the calibrated
    physical payment or an earlier cluster outside the analysis shells. -/
theorem RegeneratedInputRegistries.exists_signed_retest_stage
    (regs : e.RegeneratedInputRegistries b payment) (basePoint : Space)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) :
    ∃ ret : RegeneratedRetest regs basePoint, ∃ S : Register → Finset ℕ,
      ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
        ret.HasLowInputSourceRegistry S hS terminal ∧ ret.SeedEnergyBound terminal ∧
          ∀ initial ⊆ ret.events, ret.SignedRetestCertificate S hS initial terminal := by
  classical
  letI : DecidableEq (WaveVector ⊕ FloorTaylorEvent) := Classical.decEq _
  letI : DecidableEq FloorTaylorEvent := Classical.decEq _
  have hrs := e.time_mem.1.trans e.time_mem.2
  have hscale := zero_lt_one.trans_le e.scale_ge_one
  let ε := terminal / (64 * scale)
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεgap : scale * ε < terminal / 32 := by
    dsimp only [ε]
    rw [show scale * (terminal / (64 * scale)) = terminal / 64 by field_simp [hscale.ne']]
    linarith only [hterminal]
  obtain ⟨L₀, _, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, hbudget⟩ :=
    hu.periodicTraceBlock_energy_le_tolerances (ι := WaveVector ⊕ FloorTaylorEvent) hν hu₀ hmean hr hrs.le hs m
  obtain ⟨N, hbudget⟩ := hbudget ε hε
  obtain ⟨sourceFrontier, hsourceFrontier, sourcePairs, sourceRecords, hsourceCard, hsourceRecords, hsourceFind⟩ :=
    RegeneratedRetest.exists_lowInputSourceRegistry_before_retest (regs := regs) basePoint N hν.le hr hs hterminal
  obtain ⟨sourceSideRecords, _, hsourceSideRecords, hsourceSideFind⟩ :=
    hu.exists_finite_input_cluster_crossing_registry (frontier := sourceFrontier / 2) hr hs
      (ownershipRegistryInputLabels sourcePairs)
  obtain ⟨L, hL, hLmin, hsmall⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy basePoint u₀) (B := 1) (Cdiff := Cdiff) (Cᵢ := Cᵢ)
    (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := 3) (cOut := 1) (absorb := max L₀ e.width)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg basePoint u₀) zero_le_one hCₗ zero_lt_one hscale hεgap
  obtain ⟨tol, htol, Aenergy, hAenergy, hsmall⟩ := hsmall N
  obtain ⟨bound, hbound, frontier, hfrontier, packets, records, hcard, hrec, hfind⟩ :=
    hu.exists_signedTransition_crossing_registry hν hr hrs hs htol N
  obtain ⟨sideRecords, hsideCard, hsideRec, hsideFind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := frontier / 2) hr hs (ownershipRegistryInputLabels packets)
  have hpayment : 0 < payment := ENNReal.toReal_nonneg.trans_lt htail
  have hsourceRadius : 0 < 4 * heatInputFloor scale := by
    dsimp only [heatInputFloor]
    positivity
  let sourceHeat : TransportHeatInputRegistry hu r s (4 * heatInputFloor scale)
      (Real.sqrt (sourceFrontier / 2) / (4 * heatInputFloor scale)) payment :=
    Classical.choice (hu.exists_transportHeatInputRegistry hν hr hrs hs
      (div_pos (Real.sqrt_pos.mpr (half_pos hsourceFrontier)) hsourceRadius) hpayment)
  let sourceParents : SourceMarkedParentRegistry hu r s (4 * heatInputFloor scale)
      (Real.sqrt (sourceFrontier / 2) / (4 * heatInputFloor scale)) payment
      (ownershipRegistryInputLabels sourceHeat.packets) :=
    Classical.choice (SolvesOn.exists_sourceMarkedParentRegistry hu _ hν hr hrs hs
      (div_pos (Real.sqrt_pos.mpr (half_pos hsourceFrontier)) hsourceRadius) hpayment)
  let sourceCharge := ((Real.sqrt (sourceFrontier / 2) / (4 * heatInputFloor scale) / 2) / 2 /
    (2 * (Real.sqrt (360 * max 1 (4 * heatInputFloor scale)) * Real.sqrt (T - r)))) / Real.sqrt 2
  let sourceGradient := markedGradientQueueEvents (ownershipRegistryInputLabels sourceHeat.packets) u r s
    (sourceCharge ^ 2 / (32 * (payment / ν))) floor
  have hR₀ (R : ℝ) (hR : R ∈ retestHeatRadii floor N) : 0 < R := by
    simp only [retestHeatRadii, Finset.mem_insert, Finset.mem_singleton] at hR
    rcases hR with rfl | rfl <;> exact zero_lt_one.trans_le (le_max_left _ _)
  let heatInputs (R : ℝ) (hR : R ∈ retestHeatRadii floor N) :
      TransportHeatInputRegistry hu r s R (Real.sqrt (frontier / 2) / R) payment :=
    Classical.choice (hu.exists_transportHeatInputRegistry hν hr hrs hs
      (div_pos (Real.sqrt_pos.mpr (half_pos hfrontier)) (hR₀ R hR)) hpayment)
  let registered : RegeneratedRetest regs basePoint :=
    { cutoff := N
      width := L
      width_ge_one := hL
      width_ge_old := (le_max_right _ _).trans hLmin
      amplitude := Aenergy
      amplitude_nonneg := hAenergy
      tolerance := tol
      tolerance_pos := htol
      bound := bound
      bound_pos := hbound
      frontier := frontier
      frontier_pos := hfrontier
      labels := ownershipRegistryInputLabels packets
      records := records
      records_card := hcard
      records_first := hrec
      sideRecords := sideRecords
      sideRecords_card := hsideCard
      sideRecords_first := hsideRec
      sideRecord_of := hsideFind
      heatInputs := heatInputs
      sourceHeatFrontier := sourceFrontier
      sourceHeatInputs := sourceHeat
      sourceMarkedParents := sourceParents
      sourceEvents := (((floorTaylorQueueEvents (ownershipRegistryInputLabels sourcePairs) sourceRecords r sourceFrontier
        (fun P => hu.ownershipInputClusterPower P r) ∪
        floorTaylorQueueEvents (ownershipRegistryInputLabels sourcePairs) sourceSideRecords r (sourceFrontier / 2)
          (fun P => hu.ownershipInputClusterPower P r)) ∪
        (sourceHeat.queueEvents ∪ sourceHeat.splitEvents (sourceHeat.traceShells ∅)
          (annularCutoffModes (transportHeatInputCutoff ν (4 * heatInputFloor scale)
            (Real.sqrt (sourceFrontier / 2) / (4 * heatInputFloor scale)) payment)))) ∪ sourceGradient) ∪
        (sourceParents.queueEvents ∪ (sourceParents.heatInputs.queueEvents ∪ sourceParents.sideEvents)) }
  let baseTags (k : ℤ) : Finset (WaveVector ⊕ FloorTaylorEvent) :=
    (registered.seedBase k).map ⟨Sum.inl, Sum.inl_injective⟩
  have hL₀ := (le_max_left L₀ e.width).trans hLmin
  let cover := regs.shells.filter (fun k => (registered.seedBase k).Nonempty)
  have hcover (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) : k ∈ cover :=
    Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (e.seed_shells n hn k hk), n, Finset.mem_filter.mpr ⟨hn, hk⟩⟩
  have hbase (k : ℤ) (hk : k ∈ cover) : (baseTags k).Nonempty := (Finset.mem_filter.mp hk).2.map
  have hbaseMeas (k : ℤ) (_ : k ∈ cover) (j : WaveVector ⊕ FloorTaylorEvent) (hj : j ∈ baseTags k) :
      Measurable (registered.collar k j) := by
    obtain ⟨n, _, rfl⟩ := Finset.mem_map.mp hj
    exact periodicTraceCollar_measurable (periodicDyadicScale_pos k) (zero_lt_one.trans_le hL) (Set.singleton_nonempty _)
  have hreg := hu.smoothPeriodicSolenoidal_slice (show s ∈ Ico 0 T from ⟨hr.trans hrs.le, hs⟩)
  have hseedE : seeds ⊆ registered.localizedModes := e.seeds_in_section.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)
  obtain ⟨Aseed, hAseed, hkeep⟩ := exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover
    hreg.1.continuous hreg.2.1 seeds (fun h => registered.zero_notMem_localizedModes (hseedE h))
    hscale hterminal hseed cover hcover baseTags registered.collar L hbaseMeas hbase
  obtain ⟨gradientBound, hgradientBound⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hu.continuousOn_physicalPeriodicSource hs)
  let gradientCap := max 1 gradientBound
  have hgradientCap : 0 < gradientCap := zero_lt_one.trans_le (le_max_left _ _)
  have hgradient (q : ℝ) (hq : q ∈ Icc 0 s) :
      cellIntegral 0 (gradientSquared (fun x => u (x, q))) ≤ gradientCap := by
    have htime : physicalTime 1 0 q = q := by simp [physicalTime]
    have hregular : physicalTime 1 0 q ∈ Ico 0 T := by
      rw [htime]
      exact ⟨hq.1, hq.2.trans_lt hs⟩
    have h := hgradientBound q hq
    rw [normalizedFourierSourceAt, dif_pos hregular, norm_normalizedFourierSource _ _ zero_lt_one 0,
      inv_one, one_mul, htime] at h
    exact h.trans (le_max_right _ _)
  have hsourceCharge : 0 < registered.sourceHeatCharge := by
    dsimp only [RegeneratedRetest.sourceHeatCharge, registered]
    have htime : 0 < T - r := sub_pos.mpr (hrs.trans hs)
    positivity
  let gradientTolerance := registered.sourceHeatCharge ^ 2 / (8 * gradientCap * (payment / ν))
  have hgradientTolerance : 0 < gradientTolerance := by dsimp only [gradientTolerance]; positivity
  obtain ⟨Agradient, hAgradient, hkeepGradient⟩ :=
    registered.exists_heatMarkedGradientAmplitude hgradientTolerance
  let seedTolerance := terminal / (8 * scale * (1 + cellEnergy 0 u₀))
  have hInitialEnergy := cellEnergy_nonneg 0 u₀
  have hInitialDen : 1 + cellEnergy 0 u₀ ≠ 0 := by positivity
  have hSeedTolerance : 0 < seedTolerance := by dsimp only [seedTolerance]; positivity
  have hSeedSection : seeds ⊆ registered.sectionModes := hseedE.trans Finset.subset_union_left
  have hSeedCover (active : Register) (_ : active ∈ registered.events.powerset)
      (n : WaveVector) (hn : n ∈ seeds) (k : ℤ) (hk : n ∈ periodicDyadicBandModes k) :
      k ∈ registered.shells ∧ (registered.hull active k).Nonempty := by
    have hcovered := Finset.mem_filter.mp (hcover n hn k hk)
    refine ⟨Finset.mem_union_left _ hcovered.1, ⟨Sum.inl n, ?_⟩⟩
    exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, hk⟩, rfl⟩)
  obtain ⟨Aplanes, _, hkeepPlanes⟩ := exists_pairedSoftUnion_amplitude_retains_markedModes
    registered.events.powerset registered.shells registered.sectionModes registered.zero_notMem_sectionModes
    registered.hull (fun _ => seeds) registered.collar L
    (fun active _ k hk j hj => registered.collar_measurable active k hk j hj)
    (fun _ _ => hSeedSection) hSeedCover hSeedTolerance
  let ret : RegeneratedRetest regs basePoint :=
    { registered with
      amplitude := max (max (max Aseed Aenergy) Agradient) Aplanes
      amplitude_nonneg := hAseed.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))) }
  have hSeedBound : ret.SeedEnergyBound terminal := by
    intro active hactive t ht
    have hDeficit : periodicFourierModesDeficit (ret.mask active) seeds ≤ seedTolerance :=
      hkeepPlanes ret.amplitude (le_max_right _ _) active (Finset.mem_powerset.mpr hactive)
    have hPhysical := ret.annularEnergy_le_of_maskDeficit seeds
      hSeedSection hν.le active hSeedTolerance.le hDeficit ht
    have hError : scale * (2 * seedTolerance * cellEnergy 0 u₀) ≤ terminal / 4 := by
      calc
        _ ≤ scale * (2 * seedTolerance * (1 + cellEnergy 0 u₀)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left zero_le_one) (by positivity)) hscale.le
        _ = terminal / 4 := by dsimp only [seedTolerance]; field_simp [hscale.ne', hInitialDen]; ring
    calc
      _ ≤ scale * (2 * ret.localizedMaskEnergy active t + 2 * seedTolerance * cellEnergy 0 u₀) :=
        mul_le_mul_of_nonneg_left hPhysical hscale.le
      _ = 2 * (scale * ret.localizedMaskEnergy active t) + scale * (2 * seedTolerance * cellEnergy 0 u₀) := by ring
      _ ≤ _ := add_le_add_right hError _
  have hgradientRetained (active : Register) (hactive : active ⊆ ret.events) :
      periodicFourierModesDeficit (ret.mask active)
        (ownershipInputClusterModes (floorTaylorQueueMarks (active ∩ ret.admittedHeatEvents)) ∩ ret.sectionModes) ≤
        ret.sourceHeatCharge ^ 2 / (8 * gradientCap * (payment / ν)) := by
    exact hkeepGradient ret.amplitude ((le_max_right _ _).trans (le_max_left _ _)) active hactive
  have hstate (active : Register) := hbudget ret.shells ret.localizedModes ret.zero_notMem_localizedModes
    ret.localizedModes_reflect ret.band_subset_localizedModes (ret.hull active) ret.traces (ret.trace_nonempty active)
    ret.count (ret.card_le_count active)
    ret.amplitude L ret.amplitude_nonneg hL₀ basePoint ret.zero_notMem_sectionModes
  choose S hS henergy using hstate
  have hsmall' : scale * (((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
      (s - r) * (Cᵢ * Real.exp (-(ret.amplitude * Real.exp (-3))) + Cₒ * Real.exp (-ret.amplitude) + Cₗ / L ^ m) + ε +
      ∑ _ ∈ ret.cells, ret.tolerance) < terminal / 32 := by
    simpa only [mul_one, one_mul] using hsmall ret.amplitude
      (show Aenergy ≤ ret.amplitude from (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
  let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis ret.localizedModes (fun n => velocityFourierCoeff (fun x => u (x, t)) n i)
  let energy := ret.localizedMaskEnergy
  let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy basePoint u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(ret.amplitude * Real.exp (-3))) + Cₒ * Real.exp (-ret.amplitude) + Cₗ / L ^ m) + ε
  have hmask₀ (active : Register) (z : PeriodicFramePhase) : 0 ≤ ret.mask active z :=
    (periodicPairedSoftUnionMask_bounds ret.shells (ret.hull active) ret.collar (L := L) ret.amplitude_nonneg z).1
  have hbudgetAt (active : Register) :
      scale * (energy active r + 2 * (error + ∑ _ ∈ ret.cells, tol)) < 3 * terminal / 16 := by
    have hreg := hu.smoothPeriodicSolenoidal_slice (show r ∈ Ico 0 T from ⟨hr, hrs.trans hs⟩)
    have her : scale * energy active r ≤ terminal / 8 :=
      (mul_le_mul_of_nonneg_left (sum_periodicDyadicAmbientAntiWick_le_highVelocityEnergy_of_floor
        hreg.1.continuous hreg.2.1 _ ret.localizedModes ret.zero_notMem_localizedModes ret.shells
        (fun _ hk => ret.shell_scale_ge hk) (ret.mask active) (ret.mask_measurable active) (hmask₀ active)
        (ret.mask_bound active) (fun _ hk _ => if_neg hk)) hscale.le).trans hreset
    have hsum : scale * (error + ∑ _ ∈ ret.cells, tol) < terminal / 32 := hsmall'
    linarith only [her, hsum, hterminal, show
      scale * (energy active r + 2 * (error + ∑ _ ∈ ret.cells, tol)) =
        scale * energy active r + 2 * (scale * (error + ∑ _ ∈ ret.cells, tol)) by ring]
  have hreceiver : ret.PrefixReceiverBound S hS terminal := by
    intro active t ht hwithin j
    have ht₀ : t ∈ Ico 0 T := ⟨hr.trans ht.1, ht.2.trans_lt hs⟩
    have hcap : ret.sectionMaskEnergy active t ≤ energy active r + 2 * (error + ∑ _ ∈ ret.cells, tol) := by
      rw [ret.sectionMaskEnergy_eq_projected active ht₀]
      exact ((henergy active (fun _ => tol)).1 t ht hwithin).1
    refine ret.taylorReceiver_le_sqrt_of_sectionMaskEnergy_le active ht₀ ?_ j
    calc
      _ ≤ _ := hcap
      _ ≤ terminal / scale := (le_div_iff₀ hscale).mpr (by
        have hbound := (hbudgetAt active).le
        rw [mul_comm scale] at hbound
        exact hbound.trans (by linarith only [hterminal]))
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hseedEnergy (active : Register) : terminal / 4 ≤ scale * energy active s :=
    hkeep ret.shells ((Finset.filter_subset _ _).trans Finset.subset_union_left) (ret.hull active)
      (fun _ _ => Finset.subset_union_left) (ret.collar_measurable active) ret.amplitude
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _)))
      ret.localizedModes hseedE ret.zero_notMem_localizedModes
  have hupper (active : Register) (τ' : CellLabel → ℝ) (hwithin : ∀ i ∈ ret.cells, |ret.run S hS active i s| ≤ τ' i) :
      scale * energy active s ≤ scale * (energy active r + 2 * (error + ∑ i ∈ ret.cells, τ' i)) := by
    have hdiss : 0 ≤ ret.localizedMaskDissipation active s := intervalIntegral.integral_nonneg_of_forall hrs.le (fun t =>
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg (ret.mask active) (ret.mask_measurable active)
          (ret.mask_bound active) (hmask₀ active) ret.localizedModes j (F i t))
    have hboundEnergy : energy active s + ν * ret.localizedMaskDissipation active s ≤
        energy active r + 2 * (error + ∑ i ∈ ret.cells, τ' i) :=
      ((henergy active τ').1 s ⟨hrs.le, le_rfl⟩ hwithin).2
    exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (mul_nonneg hν.le hdiss)).trans hboundEnergy) hscale.le
  have htolBudget : scale * (∑ _ ∈ ret.cells, tol) < terminal / 32 := by
    have herror : 0 ≤ error := by
      have hcell := cellEnergy_nonneg basePoint u₀
      have htime := sub_nonneg.mpr hrs.le
      have hwidth := zero_lt_one.trans_le hL
      dsimp only [error]
      positivity
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left herror) hscale.le).trans_lt hsmall'
  have htotal (active : Register) : ret.HasTotalWorkCrossing S hS active terminal := by
    let total := ret.totalWork S hS active
    have hbudget_eq (t : ℝ) :
        scale * (energy active r + 2 * (error + ∑ i ∈ ret.cells, |ret.run S hS active i t|)) =
          scale * (energy active r + 2 * error) + 2 * total t := by
      dsimp only [total, RegeneratedRetest.totalWork]
      ring
    have hbase : scale * (energy active r + 2 * error) < 3 * terminal / 16 := by
      have hsum : 0 ≤ ∑ _ ∈ ret.cells, tol := Finset.sum_nonneg fun _ _ => htol.le
      apply lt_of_le_of_lt _ (hbudgetAt active)
      apply mul_le_mul_of_nonneg_left _ hscale.le
      linarith only [hsum]
    have hlast : terminal / 32 < total s := by
      have hupper' := hupper active (fun i => |ret.run S hS active i s|) (fun _ _ => le_rfl)
      rw [hbudget_eq s] at hupper'
      linarith only [hupper', hseedEnergy active, hbase]
    have hresetWork : total r < terminal / 32 := by
      change ret.totalWork S hS active r < terminal / 32
      rw [ret.totalWork_reset]
      positivity
    obtain ⟨q, hq, hhit, hprior⟩ := exists_first_crossing hrs.le
      (ret.continuousOn_totalWork S hS active hr hrs.le hs) hresetWork hlast.le
    have hqs : q < s := hq.2.lt_of_ne (fun heq => hlast.ne (heq ▸ hhit).symm)
    refine ⟨hseedEnergy active, q, ⟨hq.1, hqs⟩, hhit, hprior, ?_, ?_⟩
    · intro t ht
      have hcap : total t ≤ terminal / 32 := by
        rcases ht.2.eq_or_lt with rfl | hbefore
        · exact hhit.le
        exact (hprior t ⟨ht.1, hbefore⟩).le
      have hpoint : scale * (energy active t + ν * ret.localizedMaskDissipation active t) ≤
          scale * (energy active r + 2 * (error + ∑ i ∈ ret.cells, |ret.run S hS active i t|)) :=
        mul_le_mul_of_nonneg_left (((henergy active (fun i => |ret.run S hS active i t|)).1
          t ⟨ht.1, ht.2.trans hq.2⟩ (fun _ _ => le_rfl)).2) hscale.le
      rw [hbudget_eq t] at hpoint
      linarith only [hcap, hpoint, hbase]
    · intro i _ t hfirst
      refine lt_of_not_ge fun ht => htolBudget.not_ge ?_
      have hwithin := hfirst.all_le_on_prefix hr hs q ⟨hq.1.le, ht⟩
      calc
        terminal / 32 = total q := hhit.symm
        _ ≤ scale * ∑ _ ∈ ret.cells, tol :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hwithin) hscale.le
  have hbulk : ret.HasFloorResidualExcess S hS terminal := by
    let M := min floor (heatInputFloor scale / 4) / 2
    intro active allowance hallow hcost
    by_contra! hno
    have hwithin (i : CellLabel) (hi : i ∈ ret.cells) : |ret.run S hS active i s| ≤ tol + allowance i := by
      let test := ret.cellTest active (S active) (hS active) i
      have hh : |test.highInputWork hu M r s| ≤ tol / 2 := hno i hi s ⟨hrs.le, le_rfl⟩ false
      have ht : |test.floorTransportResidualWork M u r s| ≤ tol / 2 := hno i hi s ⟨hrs.le, le_rfl⟩ true
      have hdebit : |if test.second then 0 else test.floorLowLowWork hu M r s| ≤ allowance i := hallow i hi s ⟨hrs.le, le_rfl⟩
      rw [← ret.cellTest_runningWork S hS active i,
        hu.retainedTransitionWork_eq_high_add_floor_terms hr hrs.le hs (fun _ hk => ret.shell_scale_ge hk) test]
      have hsum := (abs_add_le (test.highInputWork hu M r s + test.floorTransportResidualWork M u r s)
        (if test.second then 0 else test.floorLowLowWork hu M r s)).trans
          (add_le_add (abs_add_le _ _) le_rfl)
      linarith only [hh, ht, hdebit, hsum]
    have hbad := hupper active (fun i => tol + allowance i) hwithin
    rw [Finset.sum_add_distrib, show scale * (energy active r + 2 * (error +
        ((∑ _ ∈ ret.cells, tol) + ∑ i ∈ ret.cells, allowance i))) =
        scale * (energy active r + 2 * (error + ∑ _ ∈ ret.cells, tol)) + 2 * (scale * ∑ i ∈ ret.cells, allowance i) by ring] at hbad
    linarith only [hbad, hbudgetAt active, hseedEnergy active, hcost]
  have hsourceSide (P : Finset OwnershipInputPacketIndex) (hP : P ⊆ ownershipRegistryInputLabels sourcePairs)
      (t : ℝ) (ht : t ∈ Ico r s)
      (hwhen : t = r ∧ sourceFrontier / 2 ≤ hu.ownershipInputClusterPower P r ∨
        hu.ownershipInputClusterPower P t = sourceFrontier / 2 ∧
          ∀ a ∈ Ico r t, hu.ownershipInputClusterPower P a < sourceFrontier / 2) :
      (P, t) ∈ ret.sourceEvents := by
    have hreset (hcharge : sourceFrontier / 2 ≤ hu.ownershipInputClusterPower P r) : (P, r) ∈ ret.sourceEvents :=
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨P, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hP, hcharge⟩, rfl⟩)))))
    rcases hwhen with ⟨rfl, hcharge⟩ | ⟨hhit, hfirst⟩
    · exact hreset hcharge
    by_cases htReset : t = r
    · subst t
      exact hreset hhit.ge
    have hrt : r < t := ht.1.lt_of_ne (Ne.symm htReset)
    obtain ⟨v, hv, hrecord⟩ := hsourceSideFind P hP t ⟨hrt, ht.2.le⟩ (hfirst r ⟨le_rfl, hrt⟩) hhit.ge
    have hvt : v = t := le_antisymm hv.2 (le_of_not_gt fun hlt =>
      (hfirst v ⟨hv.1.le, hlt⟩).ne ((hsourceSideRecords (P, v) hrecord).2.2.1))
    subst v
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_union_left _ hrecord))))
  have hsource : ret.HasLowInputSourceRegistry S hS terminal :=
    ⟨sourceFrontier, hsourceFrontier, sourcePairs, sourceRecords, hsourceCard, hsourceRecords,
      ((Finset.subset_union_left.trans Finset.subset_union_left).trans Finset.subset_union_left).trans
        Finset.subset_union_left, hsourceSide, rfl,
      ((Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_left).trans
        Finset.subset_union_left,
      ((Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_left).trans
        Finset.subset_union_left,
      Finset.subset_union_right.trans Finset.subset_union_left,
      ⟨Finset.subset_union_left.trans Finset.subset_union_right,
        (Finset.subset_union_left.trans Finset.subset_union_right).trans Finset.subset_union_right,
        (Finset.subset_union_right.trans Finset.subset_union_right).trans Finset.subset_union_right⟩,
      ⟨gradientCap, hgradientCap, hgradient, hgradientRetained⟩, hsourceFind ret rfl S hS⟩
  refine ⟨ret, S, hS, hsource, hSeedBound, fun initial hinit => ?_⟩
  suffices hhistory : ∃ history : List Register,
      let final := (initial :: history).getLast (by simp)
      (initial :: history).IsChain (ret.Inserts S hS) ∧
        (∀ active ∈ initial :: history, active ⊆ ret.events) ∧ history.length ≤ ret.events.card - initial.card ∧
        ∃ i ∈ ret.cells, ∃ q, ret.FirstCrossing S hS final i q ∧ ret.DoneAt final q by
    obtain ⟨history, hchain, hvalid, hlength, i, hi, q, hfirst, hdone⟩ := hhistory
    exact ⟨hreceiver, fun hM => ret.exists_floorReceiver_route hν hmean₀ hr hs hM htail, hbulk, htotal initial,
      history, hchain, hvalid, hlength, i, hi, q, hfirst, hdone,
      fun hchart => hfirst.hasOneSidedFloorWork hν hmean₀ hr hs hchart htail⟩
  refine ret.exists_retest_trace S hS initial hinit
    hν hmean₀ hr hs htail ?_ ?_
  · intro active hactive excluded stop hstop hbad
    let st := ret.stage active (S active) (hS active)
    obtain ⟨i, hi, q, hq, hhit, hfirst, hresult⟩ := hfind ret.shells st.shells st.shellsBelow ret.sectionModes
      ret.zero_notMem_sectionModes (fun k hk => (ret.band_subset_localizedModes k hk).trans Finset.subset_union_left) st.shellsCovered st.mask
      st.maskMeasurable st.maskBound st.maskSupported L st.core st.exterior st.coreMeasurable st.exteriorMeasurable
      (fun _ => tol) (fun _ _ => le_rfl) (floorTaylorQueueMarks active ∪ excluded) hstop hbad
    refine ⟨i, hi, q, ⟨stop, hstop, hq, hbad, hhit, hfirst⟩, hresult.imp id ?_⟩
    rintro ⟨P, hP, hne, hnew, hrecord⟩
    exact ⟨P, ⟨hP, hne, (fun j hj => ⟨fun h => (hnew j hj).1 (Finset.mem_union_left _ h), (hnew j hj).2⟩), hrecord⟩,
      fun j hj h => (hnew j hj).1 (Finset.mem_union_right _ h)⟩
  · intro active _ hwithin
    have hbad := hupper active (fun _ => tol) (fun i hi => hwithin i hi s ⟨hrs.le, le_rfl⟩)
    linarith only [hbad, hbudgetAt active, hseedEnergy active, hterminal]

theorem RegeneratedInputRegistries.exists_signed_retest
    (regs : e.RegeneratedInputRegistries b payment) (basePoint : Space)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hs : s < T) (htail : (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment)
    {terminal : ℝ} (hterminal : 0 < terminal)
    (hseed : terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) (min floor (heatInputFloor scale / 4) / 2) ≤ terminal / 8)
    (m : ℕ) (hm : 0 < m) (initial : Register) (hinit : initial ⊆ regs.events) :
    regs.HasSignedRetest basePoint initial terminal := by
  obtain ⟨ret, S, hS, _, _, hstage⟩ := regs.exists_signed_retest_stage basePoint hν hu₀ hmean hr hs htail
    hterminal hseed hreset m hm
  exact ⟨ret, S, hS, hstage initial (hinit.trans (Finset.subset_union_left.trans Finset.subset_union_left))⟩

/-- One scale threshold at the fixed regular reset supplies the whole
    reset allowance in every later regenerated block. -/
theorem exists_scaleThreshold_for_signed_retest_stage
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) {terminal : ℝ} (hterminal : 0 < terminal) (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ} {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      (regs : e.RegeneratedInputRegistries b payment), s < T →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      ∀ basePoint : Space, ∃ ret : RegeneratedRetest regs basePoint, ∃ S : Register → Finset ℕ,
        ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
          ret.HasLowInputSourceRegistry S hS terminal ∧ ret.SeedEnergyBound terminal ∧
            ∀ initial ⊆ ret.events, ret.SignedRetestCertificate S hS initial terminal := by
  obtain ⟨C, _, hresetTail⟩ := exists_regeneratedHull_reset_tail (hu := hu) hr
  let Λ := max 1 (C / (terminal / 8))
  refine ⟨Λ, le_max_left _ _, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs hs htail hΛ hfloor
    hseed basePoint
  apply regs.exists_signed_retest_stage basePoint hν hu₀ hmean hr.1 hs htail hterminal hseed ?_ m hm
  refine (hresetTail e.scale_ge_one hfloor).trans ((div_le_iff₀ (zero_lt_one.trans_le e.scale_ge_one)).mpr ?_)
  simpa only [mul_comm] using
    (div_le_iff₀ (div_pos hterminal (by norm_num))).mp ((le_max_right _ _).trans hΛ)

theorem exists_scaleThreshold_for_signed_retest
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : r ∈ Ico 0 T) {terminal : ℝ} (hterminal : 0 < terminal) (m : ℕ) (hm : 0 < m) :
    ∃ Λ ≥ (1 : ℝ), ∀ {s scale B floor charge detector testConstant aboveTestConstant b payment : ℝ} {seeds : Finset WaveVector}
      {e : RecurrentBlockBandExit hu r s scale B floor charge detector testConstant aboveTestConstant seeds}
      (regs : e.RegeneratedInputRegistries b payment), s < T →
      (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment → Λ ≤ scale → heatInputFloor scale / 4 ≤ floor →
      terminal ≤ scale * ∑ n ∈ seeds, velocityModeEnergy (fun x => u (x, s)) n →
      ∀ (basePoint : Space) (initial : Register), initial ⊆ regs.events → regs.HasSignedRetest basePoint initial terminal := by
  obtain ⟨Λ, hΛ, hstage⟩ := exists_scaleThreshold_for_signed_retest_stage (hu := hu) hν hu₀ hmean hr hterminal m hm
  refine ⟨Λ, hΛ, ?_⟩
  intro s scale B floor charge detector testConstant aboveTestConstant b payment seeds e regs hs htail hlarge hfloor hseed
    basePoint initial hinit
  obtain ⟨ret, S, hS, _, _, hcert⟩ := hstage regs hs htail hlarge hfloor hseed basePoint
  exact ⟨ret, S, hS, hcert initial (hinit.trans (Finset.subset_union_left.trans Finset.subset_union_left))⟩

private theorem WorkWithinToleranceOrEarlierRecord.choose_activation {work : ℝ → ℝ} {t tol : ℝ}
    {events : Register} {covered : ℝ → Prop} {before : FloorTaylorEvent → ℝ → Prop}
    (h : WorkWithinToleranceOrEarlierRecord work r b t tol (fun q => covered q ∨ ∃ x ∈ events, before x q)) :
    ∃ chosen ⊆ events,
      WorkWithinToleranceOrEarlierRecord work r b t tol (fun q => covered q ∨ ∃ x ∈ chosen, before x q) := by
  classical
  rcases h with hwithin | ⟨q, hq, hhit, hfirst, hcovered | ⟨x, hx, hbefore⟩⟩
  · exact ⟨∅, Finset.empty_subset _, Or.inl hwithin⟩
  · exact ⟨∅, Finset.empty_subset _, Or.inr ⟨q, hq, hhit, hfirst, Or.inl hcovered⟩⟩
  · exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, Or.inr ⟨q, hq, hhit, hfirst,
      Or.inr ⟨x, Finset.mem_singleton_self _, hbefore⟩⟩⟩

/-- The initial active set contains the old hull and supplies an
    inserted record for each of its three regeneration routes that
    selects an outside parent. -/
def RegeneratedInputRegistries.InitialRegeneration (regs : e.RegeneratedInputRegistries b payment)
    (initial : Register) : Prop :=
  let M := max 0 floor
  let tol := charge / 16 / scale
  let marked := e.transportRegistry.markedHighInputs e.shells e.sectionModes M e.taylorActive
  let transportParent (q : ℝ) := ∃ x ∈ initial, regs.transport.HasInputBefore x (q - e.transportRegistry.gap / 2)
  e.taylorActive ⊆ initial ∧ initial ⊆ regs.events ∧
  WorkWithinToleranceOrEarlierRecord (e.transition.highInputWork hu M r) r b e.time tol
    (fun q => ∃ x ∈ initial, regs.aboveFloor.HasInputBefore x q) ∧
  WorkWithinToleranceOrEarlierRecord (e.transition.floorTransportResidualWork M u r) r b e.time tol
    (fun q => (∃ x ∈ e.transportRegistry.admittedEvents e.shells e.sectionModes M,
      x.1.Nonempty ∧ x.1 ⊆ floorTaylorQueueMarks e.taylorActive ∧ x.2 ∈ Ioc (max b r) (q - e.transportRegistry.gap)) ∨
        transportParent q) ∧
  WorkWithinToleranceOrEarlierRecord
    (fun q => e.transition.floorTransportUnmarkedWork hu M r q e.transportRegistry.packets marked)
    r b e.time tol transportParent

theorem exists_initialRegeneration_of_stagedRoutes
    (above : e.HasStagedAboveFloorRoute b payment) (transport : e.HasStagedTransportRoute b payment) :
    ∃ regs : e.RegeneratedInputRegistries b payment, ∃ initial, regs.InitialRegeneration initial := by
  classical
  obtain ⟨regs, habove, hraw, hunmarked⟩ := exists_regeneratedInputRegistries_of_stagedRoutes above transport
  obtain ⟨aboveActive, haboveSub, haboveChosen⟩ :=
    WorkWithinToleranceOrEarlierRecord.choose_activation (covered := fun _ => False)
      (habove.imp id fun ⟨q, hq, hhit, hfirst, hparent⟩ => ⟨q, hq, hhit, hfirst, Or.inr hparent⟩)
  obtain ⟨rawActive, hrawSub, hrawChosen⟩ := WorkWithinToleranceOrEarlierRecord.choose_activation hraw
  obtain ⟨unmarkedActive, hunmarkedSub, hunmarkedChosen⟩ :=
    WorkWithinToleranceOrEarlierRecord.choose_activation (covered := fun _ => False)
      (hunmarked.imp id fun ⟨q, hq, hhit, hfirst, hparent⟩ => ⟨q, hq, hhit, hfirst, Or.inr hparent⟩)
  let initial := e.taylorActive ∪ ((aboveActive ∪ rawActive) ∪ unmarkedActive)
  have hA : aboveActive ⊆ initial := Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have hR : rawActive ⊆ initial := Finset.subset_union_right.trans
    (Finset.subset_union_left.trans Finset.subset_union_right)
  have hU : unmarkedActive ⊆ initial := Finset.subset_union_right.trans Finset.subset_union_right
  have hinit : initial ⊆ regs.events := Finset.union_subset Finset.subset_union_left
    ((Finset.union_subset (Finset.union_subset haboveSub hrawSub) hunmarkedSub).trans Finset.subset_union_right)
  refine ⟨regs, initial, Finset.subset_union_left, hinit, haboveChosen.imp id ?_, hrawChosen.imp id ?_,
    hunmarkedChosen.imp id ?_⟩
  · rintro ⟨q, hq, hh, hf, hfalse | ⟨x, hx, hbefore⟩⟩
    · exact hfalse.elim
    · exact ⟨q, hq, hh, hf, x, hA hx, hbefore⟩
  · rintro ⟨q, hq, hh, hf, hcovered | ⟨x, hx, hbefore⟩⟩
    · exact ⟨q, hq, hh, hf, Or.inl hcovered⟩
    · exact ⟨q, hq, hh, hf, Or.inr ⟨x, hR hx, hbefore⟩⟩
  · rintro ⟨q, hq, hh, hf, hfalse | ⟨x, hx, hbefore⟩⟩
    · exact hfalse.elim
    · exact ⟨q, hq, hh, hf, x, hU hx, hbefore⟩

end RecurrentBlockBandExit

private theorem lowerDetectorCutoff_shortWindow {scale : ℝ} (hscale : (8 : ℝ) ^ (3 : ℝ) ≤ scale) :
    1 ≤ 8 * (scale ^ (5 / 9 : ℝ) / 4) ∧ (8 * (scale ^ (5 / 9 : ℝ) / 4)) ^ 3 ≤ scale ^ 2 := by
  have hscale₁ : 1 ≤ scale := (Real.one_le_rpow (by norm_num : (1 : ℝ) ≤ 8) (by norm_num)).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale₁
  have hpower : 1 ≤ scale ^ (5 / 9 : ℝ) := Real.one_le_rpow hscale₁ (by norm_num)
  refine ⟨by linarith only [hpower], ?_⟩
  have height : 8 ≤ scale ^ (1 / 3 : ℝ) := calc
    8 = ((8 : ℝ) ^ (3 : ℝ)) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8), show (3 : ℝ) * (1 / 3) = 1 by norm_num, Real.rpow_one]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) hscale (by norm_num)
  calc
    _ = (2 * scale ^ (5 / 9 : ℝ)) ^ 3 := by congr 1; ring
    _ = 8 * scale ^ (5 / 3 : ℝ) := by
      rw [mul_pow, ← Real.rpow_natCast (scale ^ (5 / 9 : ℝ)) 3, ← Real.rpow_mul hscale₀.le]
      norm_num
    _ ≤ scale ^ (1 / 3 : ℝ) * scale ^ (5 / 3 : ℝ) := mul_le_mul_of_nonneg_right height (by positivity)
    _ = scale ^ 2 := by
      rw [← Real.rpow_add hscale₀, show (1 / 3 : ℝ) + 5 / 3 = 2 by norm_num, Real.rpow_two]

set_option maxHeartbeats 1000000 in
/-- The second heat parent's exact square-root cutoff has uniformly small
    affine strain and core Taylor remainder on sufficiently large blocks. -/
theorem SolvesOn.exists_secondHeat_lowFrequencyTaylorBounds
    {T ν t₀ radius ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor scale) scale radius ε := by
  obtain ⟨Λ, _, hbound⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale_mul
    (θ := 5 / 9) (κ := 1 / 64) (R := max 0 radius) hν ht₀
    (by norm_num) (by norm_num) (by norm_num) hε
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_rpow_atTop (show (0 : ℝ) < 9 / 10 by norm_num))) Λ)
  refine ⟨max 1 L, le_max_left _ _, ?_⟩
  intro scale hscale
  have hscale₁ : 1 ≤ scale := (le_max_left _ _).trans hscale
  have hscale₀ : 0 < scale := zero_lt_one.trans_le hscale₁
  let scale' := scale ^ (9 / 10 : ℝ)
  have hscale' : 0 < scale' := Real.rpow_pos_of_pos hscale₀ _
  have hscale'le : scale' ≤ scale := by
    exact (Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans_eq
      (Real.rpow_one scale)
  have hΛ' : Λ ≤ scale' := hL scale ((le_max_right _ _).trans hscale)
  have hcut : (1 / 64 : ℝ) * scale' ^ (5 / 9 : ℝ) =
      4 * RecurrentBlockBandExit.heatInputFloor scale := by
    dsimp only [scale']
    rw [← Real.rpow_mul hscale₀.le, show (9 / 10 : ℝ) * (5 / 9) = 1 / 2 by norm_num,
      ← Real.sqrt_eq_rpow]
    dsimp only [RecurrentBlockBandExit.heatInputFloor]
    ring
  have hsmall := (hbound scale' hΛ').2
  rw [hcut] at hsmall
  intro t ht center
  obtain ⟨hdiv, hstrain, hTaylor⟩ := hsmall t ht center
  refine ⟨hdiv, hstrain.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hscale'.le hscale'le 2) hε.le
  · intro y hy
    have hradius : radius / scale ≤ max 0 radius / scale' :=
      (div_le_div_of_nonneg_right (le_max_right 0 radius) hscale₀.le).trans
        (div_le_div_of_nonneg_left (le_max_left 0 radius) hscale' hscale'le)
    exact (hTaylor y (hy.trans hradius)).trans (mul_le_mul_of_nonneg_left hscale'le hε.le)

private def strainQueueSource
    {T ν r endTime scale C δ W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {J : Finset ℤ} (K : ℝ)
    (stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r endTime (periodicDyadicScale j)
      (C * Real.sqrt (periodicDyadicScale j)) (δ / 2) (ownershipHeatWindowLength ν 1 δ δ))
    (highStages : ∀ j (hj : j ∈ J), AnnularHeatHighInputRegistry (stages j hj) W)
    (t : ℝ) (record : FloorTaylorEvent) : Prop :=
  ∃ j : ℤ, ∃ hj : j ∈ J, scale ^ (5 / 9 : ℝ) ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ scale / K ∧
    ∃ q ∈ Ioc r t,
      let D := periodicDyadicBandModes j
      let a := ownershipHeatWindowStart ν 1 δ δ (periodicDyadicScale j) r q
      periodicDyadicScale j * (∑ k ∈ D, velocityModeEnergy (fun y => u (y, q)) k) = δ ^ 2 ∧
      (∀ i : ℤ, scale ^ (5 / 9 : ℝ) ≤ periodicDyadicScale i → periodicDyadicScale i ≤ scale / K →
        ∀ z ∈ Ico r q, periodicDyadicScale i *
          (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, z)) k) < δ ^ 2) ∧
      ∃ v : WaveVector → ComplexVelocity, AnnularRecordedHeatInput (stages j hj) a q D v ∧
        AnnularHeatHighInputRecord (highStages j hj) a q D record

/-- The recurrent strain route inserts registered high inputs into the same
    finite history as the signed retests of the block. -/
def RecurrentBlockBandExit.HasStrainQueue
    {T ν r endTime scale B floor charge detector testConstant aboveTestConstant : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} {hu : SolvesOn (before T) ν u₀ u p}
    {seeds : Finset WaveVector}
    (e : RecurrentBlockBandExit hu r endTime scale B floor charge detector testConstant aboveTestConstant seeds)
    (basePoint : Space) (payment calibration terminal K C c₀ δ W : ℝ) : Prop := by
  classical
  exact
    let duration := ownershipHeatWindowLength ν 1 δ δ
    ∃ J : Finset ℤ, ∃ stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r endTime (periodicDyadicScale j)
      (C * Real.sqrt (periodicDyadicScale j)) (δ / 2) duration,
    ∃ highStages : ∀ j (hj : j ∈ J), AnnularHeatHighInputRegistry (stages j hj) W,
      let strainRecords : Finset FloorTaylorEvent := J.attach.biUnion fun j => (highStages j.val j.property).records
      ∃ regs : e.RegeneratedInputRegistries r payment,
      ∃ ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint,
      ∃ S : Finset FloorTaylorEvent → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
      ∃ initial,
        strainRecords ⊆ regs.strain ∧ regs.InitialRegeneration initial ∧
        ret.HasFixedCapFloorWork S hS (max r r) terminal calibration ∧
        ret.SeedEnergyBound terminal ∧
        (∀ active ⊆ ret.events, ret.SignedRetestCertificate S hS active terminal) ∧
        ret.HasLowInputSourceRegistry S hS terminal ∧
        ret.StrainRetestHistory S hS initial
          (fun t => t ∈ Ioc r e.time ∧ ∃ x : Space,
            c₀ * scale ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (scale / K) (fun y => u (y, t))) x‖)
          (strainQueueSource (scale := scale) K stages highStages) terminal

abbrev SolvesOn.DiagonalRecurrentSignedRetestsAfter
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (roots shell : ℕ → ℕ) (seedSet : ℝ → Finset WaveVector → Finset WaveVector) : Prop :=
    let scale (n : ℕ) := (w n).paid.scale
    let lower (k : ℕ) := R ^ shell k * scale (roots k)
    let floor (k : ℕ) := lower k ^ (5 / 9 : ℝ) / 4
    let detector := fourierFrontierEnergy ν / R / 4
    let B := 3072 * R
    let charge := detector / 8
    ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ), ∃ r ∈ Ico 0 T, ledgerEnd < r ∧
    ∃ pick : ℕ → ℕ, StrictMono pick ∧ Tendsto (lower ∘ pick) Filter.atTop Filter.atTop ∧
    ∃ visits : ℕ → Finset ℕ, ∃ terminal : ℕ → ℕ, StrictMono terminal ∧
      Tendsto (fun n => (w (terminal n)).paid.right) Filter.atTop (nhds T) ∧
      (∀ n, n + 1 ≤ (visits n).card ∧ terminal n ∈ visits n ∧
        ∀ j ∈ visits n, j ∈ RelativeShell scale R (roots (pick n)) (shell (pick n)) ∧
          r < (w j).paid.left ∧ (w j).paid.right ≤ (w (terminal n)).paid.right) ∧
    ∃ exits : ∀ n, RecurrentBlockBandExit hu r (w (terminal n)).paid.right
      (lower (pick n)) B (floor (pick n)) charge detector testConstant aboveTestConstant
      (seedSet (lower (pick n)) ((visits n).biUnion fun j => (w j).output)),
    ∃ payment > (0 : ℝ), (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment ∧
    ∃ calibration > (0 : ℝ), ∃ physical > (0 : ℝ), (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical ∧
      (∀ coreRadius : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in Filter.atTop,
        LowFrequencyTaylorBounds u T (8 * floor (pick n)) (lower (pick n)) coreRadius ε ∧
          LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor (lower (pick n)))
            (lower (pick n)) coreRadius ε) ∧
      (∀ c₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀,
        ∀ᶠ n in Filter.atTop,
          (exits n).HasStrainQueue basePoint payment calibration (fourierFrontierEnergy ν / R)
            K C c₀ δ (1 + physical / ν)) ∧
      ∀ b < T, ∀ᶠ n in Filter.atTop,
        ∃ regs : (exits n).RegeneratedInputRegistries b payment, ∃ initial,
          regs.InitialRegeneration initial ∧
          8 * RecurrentBlockBandExit.heatInputFloor (lower (pick n)) ≤ floor (pick n) ∧
          1 ≤ min (floor (pick n)) (RecurrentBlockBandExit.heatInputFloor (lower (pick n)) / 4) / 2 ∧
          regs.HasFixedCapRetest basePoint initial (fourierFrontierEnergy ν / R) calibration ∧
          ShortLowFrequencyCharts ν r (w (terminal n)).paid.right (8 * floor (pick n)) 2 1
            (Units.mk0 (lower (pick n)) (zero_lt_one.trans_le (exits n).scale_ge_one).ne') u p basePoint

set_option maxHeartbeats 3000000 in
private theorem SolvesOn.exists_diagonal_recurrent_signedRetests_after_with_seeds
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint) (roots shell : ℕ → ℕ)
    (m : ℕ) (hm : 0 < m) (seedSet : ℝ → Finset WaveVector → Finset WaveVector)
    (hSeedSet : ∀ a D, D ⊆ seedSet a D)
    (hExits : ∀ ledger ∈ Ico 0 T,
      hu.DiagonalRecurrentBandExitsAfter (R := R) (ledgerEnd := ledger) w roots shell seedSet) :
    hu.DiagonalRecurrentSignedRetestsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell seedSet := by
  classical
  unfold DiagonalRecurrentSignedRetestsAfter
  intro scale lower floor detector B charge
  let terminalCharge := fourierFrontierEnergy ν / R
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hterminalCharge : 0 < terminalCharge := div_pos (fourierFrontierEnergy_pos hν) hRpos
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨calibration, hcalibration, rootPhysical, hrootPhysical, hroot⟩ :=
    RecurrentBlockBandExit.RegeneratedRetest.exists_uniformRootReceiverTotalWork
    hu hν hu₀ hmean hB hterminalCharge
  obtain ⟨signedPhysical, hsignedPhysical, htotalWork⟩ :=
    RecurrentBlockBandExit.RegeneratedRetest.exists_uniform_totalWork_payment_or_lowInput hu hν hterminalCharge
  let physical := min rootPhysical signedPhysical
  have hphysical : 0 < physical := lt_min hrootPhysical hsignedPhysical
  obtain ⟨r₀, hr₀, htail₀⟩ := exists_reset_dissipation_lt hu hν.le (hledger.1.trans_lt hledger.2) hphysical 0
  let ledger := max ledgerEnd r₀
  have hledger' : ledger ∈ Ico 0 T := ⟨hledger.1.trans (le_max_left _ _), max_lt hledger.2 hr₀.2⟩
  obtain ⟨testConstant, htest, aboveTestConstant, habove, r, hr, hledgerR, pick, hpick, hLower,
    visits, terminal, hterminal, hterminalLimit, hblocks, exits,
    _, _, _, _, _, _, _, _, _, payment, hpayment, htail, htailAffine, hroutes⟩ :=
    hExits ledger hledger'
  let μ := dissipationMeasure T ν 0 u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν.le 0
  have htailPhysical : (μ (Ioo r T)).toReal < physical :=
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono
      (Ioo_subset_Ioo_left ((le_max_right ledgerEnd r₀).trans hledgerR.le)))).trans_lt htail₀
  obtain ⟨Λ, _, hretest⟩ := RecurrentBlockBandExit.exists_scaleThreshold_for_signed_retest_stage (hu := hu)
    hν hu₀ hmean hr hterminalCharge m hm
  have hfixedCap (b : ℝ) (hb : b < T) : ∀ᶠ n in Filter.atTop,
      ∀ regs : (exits n).RegeneratedInputRegistries b payment,
        8 * RecurrentBlockBandExit.heatInputFloor (lower (pick n)) ≤ floor (pick n) ∧
        1 ≤ min (floor (pick n)) (RecurrentBlockBandExit.heatInputFloor (lower (pick n)) / 4) / 2 ∧
        ShortLowFrequencyCharts ν r (w (terminal n)).paid.right (8 * floor (pick n)) 2 1
          (Units.mk0 (lower (pick n)) (zero_lt_one.trans_le (exits n).scale_ge_one).ne') u p basePoint ∧
        ∃ ret : RecurrentBlockBandExit.RegeneratedRetest regs basePoint,
          ∃ S : Finset FloorTaylorEvent → Finset ℕ, ∃ hS : ∀ active, S active ⊆ Finset.range ret.cutoff,
            ret.HasLowInputSourceRegistry S hS terminalCharge ∧
            ret.SeedEnergyBound terminalCharge ∧
            (∀ initial ⊆ ret.events, ret.SignedRetestCertificate S hS initial terminalCharge) ∧
            ret.HasFixedCapFloorWork S hS (max b r) terminalCharge calibration := by
    obtain ⟨Λcap, _, hcap⟩ := RecurrentBlockBandExit.RegeneratedRetest.exists_scaleThreshold_for_fixedCapFloorWork
      hu hν hu₀ hmean hr hb hterminalCharge hroot (htailPhysical.trans_le (min_le_left _ _)) htail m hm
    filter_upwards [tendsto_atTop.mp hLower Λ, tendsto_atTop.mp hLower ((8 : ℝ) ^ (3 : ℝ)),
      tendsto_atTop.mp hLower ((2048 : ℝ) ^ 2), tendsto_atTop.mp hLower Λcap]
      with n hn hlarge hreceiverScale hncap
    intro regs
    let v (x : Space) := u (x, (w (terminal n)).paid.right)
    have hmem := (hblocks n).2.1
    have hshell := ((hblocks n).2.2.1 (terminal n) hmem).1
    have hband : (w (terminal n)).paid.scale ≤ R * lower (pick n) := by
      refine hshell.2.2.le.trans_eq ?_
      dsimp only [lower]
      rw [pow_succ]
      ring
    let seeds := seedSet (lower (pick n)) ((visits n).biUnion fun j => (w j).output)
    have hsub : (w (terminal n)).output ⊆ seeds :=
      fun k hk => hSeedSet _ _ (Finset.mem_biUnion.mpr ⟨terminal n, hmem, hk⟩)
    have hseed : terminalCharge ≤ lower (pick n) * ∑ k ∈ seeds,
        velocityModeEnergy v k := by
      apply (div_le_iff₀ hRpos).mpr
      have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => velocityModeEnergy_nonneg v k)
      calc
        _ ≤ (w (terminal n)).paid.scale * ∑ k ∈ (w (terminal n)).output, velocityModeEnergy v k := (w (terminal n)).terminalEnergy
        _ ≤ (w (terminal n)).paid.scale * ∑ k ∈ seeds, velocityModeEnergy v k :=
          mul_le_mul_of_nonneg_left hsum (w (terminal n)).paid.scalePositive.le
        _ ≤ (R * lower (pick n)) * ∑ k ∈ seeds, velocityModeEnergy v k :=
          mul_le_mul_of_nonneg_right hband (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg v k)
        _ = _ := by ring
    have hscale₁ := (exits n).scale_ge_one
    have hchartFloor := RecurrentBlockBandExit.RegeneratedRetest.eight_mul_heatInputFloor_le_recurrent_floor hscale₁
    have hfloorUpper : 4 * floor (pick n) ≤ lower (pick n) := by
      rw [show 4 * floor (pick n) = lower (pick n) ^ (5 / 9 : ℝ) by dsimp only [floor]; ring]
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hscale₁ (show (5 / 9 : ℝ) ≤ 1 by norm_num)
    have hreceiverFloor := RecurrentBlockBandExit.RegeneratedRetest.one_le_floorReceiver_cutoff_of_large_scale hreceiverScale hchartFloor
    let root : ℝˣ := Units.mk0 (lower (pick n)) (zero_lt_one.trans_le hscale₁).ne'
    have hcut := lowerDetectorCutoff_shortWindow hlarge
    have hs := (w (terminal n)).paid.rightLtTerminal
    have hcharts := hu.shortLowFrequencyCharts_of_small_tail hν hr.1
      ((exits n).time_mem.1.trans (exits n).time_mem.2).le hs hcut.1 (by norm_num : (1 : ℝ) < 2) zero_lt_one
      root hscale₁ hcut.2 htailAffine basePoint
    obtain ⟨ret, S, hS, hsource, hseedBound, hcert⟩ := hretest regs hs htail hn
      (RecurrentBlockBandExit.heatInputFloor_div_four_le_recurrent_floor hscale₁) hseed basePoint
    have hbulk := (hcert ∅ (Finset.empty_subset _)).2.2.1
    exact ⟨hchartFloor, hreceiverFloor, hcharts,
      ret, S, hS, hsource, hseedBound, hcert, hcap ret S hS hs hncap hchartFloor hfloorUpper hseed hbulk⟩
  refine ⟨testConstant, htest, aboveTestConstant, habove, r, hr, (le_max_left _ _).trans_lt hledgerR, pick, hpick, hLower,
    visits, terminal, hterminal, hterminalLimit, (fun n => ⟨(hblocks n).1, (hblocks n).2.1, (hblocks n).2.2.1⟩),
    exits, payment, hpayment, htail, calibration, hcalibration, physical, hphysical, htailPhysical, ?_, ?_, ?_⟩
  · intro coreRadius ε hε
    obtain ⟨Λlow, _, hlow⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale_mul
      (θ := 5 / 9) (κ := 2) (R := coreRadius) hν.le hr (by norm_num) (by norm_num) (by norm_num) hε
    obtain ⟨Λsecond, _, hsecond⟩ := hu.exists_secondHeat_lowFrequencyTaylorBounds (radius := coreRadius) hν.le hr hε
    filter_upwards [tendsto_atTop.mp hLower Λlow, tendsto_atTop.mp hLower Λsecond] with n hn hnSecond
    refine ⟨?_, hsecond (lower (pick n)) hnSecond⟩
    have hcutoff : 8 * floor (pick n) = 2 * lower (pick n) ^ (5 / 9 : ℝ) := by dsimp only [floor]; ring
    rw [hcutoff]
    exact (hlow (lower (pick n)) hn).2
  · intro c₀ hc₀ δ hδ
    have hmean₀ : velocityFourierCoeff u₀ 0 = 0 := by rw [velocityFourierCoeff_zero hu₀, hmean, map_zero]
    obtain ⟨C, hC, K₀, hK₀, hstrain⟩ := hu.exists_strain_hit_fixed_payment_or_registered_power_parent
      (θ := 5 / 9) hν hmean₀ (by norm_num) (by norm_num) hc₀ hδ hphysical 0
    let duration := ownershipHeatWindowLength ν 1 δ δ
    let W := 1 + physical / ν
    have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
    have hW : 0 < W := by dsimp only [W]; positivity
    have hlevel : 0 < annularHeatHighInputLevel (δ / 2) duration W := by
      unfold annularHeatHighInputLevel
      positivity
    obtain ⟨Λhigh, _, hhighReset⟩ := hu.exists_scale_bandGradient_lt_on_prefix
      (ρ := (1 / 16 : ℝ)) hr.2 (by norm_num) hlevel 0
    refine ⟨C, hC, K₀, hK₀, fun K hK => ?_⟩
    obtain ⟨Λ, _, hhit⟩ := hstrain K hK r hr
    filter_upwards [tendsto_atTop.mp hLower Λ, tendsto_atTop.mp hLower Λhigh, hroutes r hr.2, hfixedCap r hr.2]
      with n hn hnHigh hroute hfixed
    unfold RecurrentBlockBandExit.HasStrainQueue
    intro _
    let root := lower (pick n)
    let endTime := (w (terminal n)).paid.right
    have hendTime : endTime ∈ Ioo r T :=
      ⟨(exits n).time_mem.1.trans (exits n).time_mem.2, (w (terminal n)).paid.rightLtTerminal⟩
    obtain ⟨J, stages, hstaged⟩ := hhit root hn endTime hendTime
    let highStages (j : ℤ) (hj : j ∈ J) : AnnularHeatHighInputRegistry (stages j hj) W :=
      Classical.choice ((stages j hj).exists_highInputRegistry hr.1 hendTime.2)
    let strainRecords := J.attach.biUnion fun j => (highStages j j.property).records
    obtain ⟨baseRegs, initial, hbase⟩ :=
      RecurrentBlockBandExit.exists_initialRegeneration_of_stagedRoutes hroute.2.1 hroute.2.2
    let regs := baseRegs.addStrain strainRecords
    have hinitial : regs.InitialRegeneration initial :=
      ⟨hbase.1, hbase.2.1.trans (baseRegs.events_subset_addStrain strainRecords), hbase.2.2⟩
    obtain ⟨_, _, _, ret, S, hS, hsource, hseedBound, hcert, hfloor⟩ := hfixed regs
    let hit (t : ℝ) : Prop := t ∈ Ioc r (exits n).time ∧ ∃ x : Space,
      c₀ * root ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (root / K) (fun y => u (y, t))) x‖
    let source := strainQueueSource (scale := root) K stages highStages
    have hinit : initial ⊆ ret.events :=
      hinitial.2.1.trans (Finset.subset_union_left.trans Finset.subset_union_left)
    obtain ⟨rootShell, cut, hcutOrder, hrootLower, hrootUpper, hcutLower, hcutUpper, hwork⟩ :=
      htotalWork ret S hS hr.1 hendTime.2
    have hlow : ∀ active ⊆ ret.events, ret.HasLowInputWorkAtTotalCrossing S hS active terminalCharge := by
      intro active hactive
      obtain ⟨q, hq, hcross, hprior, hpaid | hretained⟩ := hwork active (hcert active hactive).2.2.2.1
      · have hsub : Ioc r q ⊆ Ioo r T := fun t ht => ⟨ht.1, ht.2.trans_lt (hq.2.trans hendTime.2)⟩
        have hlarge : signedPhysical ≤ (μ (Ioo r T)).toReal :=
          (hpaid.le_prefix hu hν.le).trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))
        exact ((htailPhysical.trans_le (min_le_right _ _)).not_ge hlarge).elim
      · exact ⟨rootShell, cut, hcutOrder, hrootLower, hrootUpper, hcutLower, hcutUpper, q, hq, hcross, hprior, hretained⟩
    refine ⟨J, stages, highStages, regs, ret, S, hS, initial, Finset.subset_union_right, hinitial, hfloor, hseedBound, hcert,
      hsource,
      ret.exists_strain_retest_history S hS initial hit source hinit hcert hlow hsource
        hν hmean₀ hr.1 hendTime.2 htail (fun t htHit => ?_)⟩
    obtain ⟨ht, x, hstrainHit⟩ := htHit
    have htEnd : t ≤ endTime := ht.2.trans (exits n).time_mem.2.le
    obtain ⟨j, hj, hjlo, hjhi, q, hq, henergy, hprior, hpay | hrecord⟩ :=
      hstaged t ⟨ht.1, htEnd⟩ x hstrainHit
    · let a := ownershipHeatWindowStart ν 1 δ δ (periodicDyadicScale j) r q
      have hsub : Ioc a q ⊆ Ioo r T := fun _ hz =>
        ⟨(show r ≤ a from le_max_left _ _).trans_lt hz.1, hz.2.trans_lt (hq.2.trans_lt (htEnd.trans_lt hendTime.2))⟩
      exact ((hpay.trans (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub))).not_gt htailPhysical).elim
    · obtain ⟨v, hrecord⟩ := hrecord
      let child := periodicDyadicScale j
      let a := ownershipHeatWindowStart ν 1 δ δ child r q
      have hchild := periodicDyadicScale_pos j
      have hratio : 0 < C * Real.sqrt child := mul_pos ((by norm_num : (0 : ℝ) < 8).trans_le hC)
        (Real.sqrt_pos.mpr hchild)
      have hqT := hq.2.trans_lt (htEnd.trans_lt hendTime.2)
      obtain ⟨ha, haq, _⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hchild hq.1
      have hsub : Ioc a q ⊆ Ioo r T := fun _ hz => ⟨ha.trans_lt hz.1, hz.2.trans_lt hqT⟩
      have hpaid : (μ (Ioc a q)).toReal < physical :=
        (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)).trans_lt htailPhysical
      have hbudget : (∫ z in Ioc a q, cellIntegral 0 (gradientSquared (fun y => u (y, z)))) ≤ W := by
        refine le_trans ((le_div_iff₀ hν).mpr ?_) (le_add_of_nonneg_left zero_le_one)
        rw [mul_comm, hu.viscosity_mul_integral_slice_gradientSquared hν.le (hr.1.trans ha) haq.le hqT 0]
        exact hpaid.le
      have hrootChild : Real.sqrt root ≤ child := by
        rw [Real.sqrt_eq_rpow]
        exact (Real.rpow_le_rpow_of_exponent_le (exits n).scale_ge_one
          (show (1 / 2 : ℝ) ≤ 5 / 9 by norm_num)).trans hjlo
      have hreset (P : Finset OwnershipInputPacketIndex)
          (hband : ∀ k ∈ ownershipInputClusterModes P, child / 16 ≤ frequencyMagnitude k) :
          hu.ownershipInputClusterPower P r < annularHeatHighInputLevel (δ / 2) duration W := by
        refine (hu.ownershipInputClusterPower_le_bandGradient hr P).trans_lt ?_
        simpa only [pow_zero, div_one] using hhighReset hnHigh ⟨hr.1, le_rfl⟩ (ownershipInputClusterModes P) (fun k hk => by
          calc
            _ = Real.sqrt root / 16 := by
              change (1 / 16 : ℝ) * Real.sqrt root = Real.sqrt root / 16
              ring
            _ ≤ child / 16 := div_le_div_of_nonneg_right hrootChild (by norm_num)
            _ ≤ frequencyMagnitude k := hband k hk)
      obtain ⟨record, hhigh⟩ := hrecord.exists_highInputRecord (highStages j hj) hchild hratio (half_pos hδ)
        hduration hW hr.1 ha haq hqT (hq.2.trans htEnd) (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)
        hbudget hreset
      have hmem : record ∈ strainRecords :=
        Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_attach _ _, hhigh.1⟩
      have htime : record.2 ∈ Ioc (max r r) endTime := by
        rw [max_self]
        exact ⟨hhigh.2.2.1.1, hhigh.2.2.1.2.le.trans (hq.2.trans htEnd)⟩
      have hband : ∀ n' ∈ ownershipInputClusterModes record.1,
          RecurrentBlockBandExit.heatInputFloor root ≤ frequencyMagnitude n' := by
        intro n' hn'
        calc
          _ ≤ Real.sqrt root / 16 := by
            unfold RecurrentBlockBandExit.heatInputFloor
            nlinarith only [Real.sqrt_nonneg root]
          _ ≤ child / 16 := div_le_div_of_nonneg_right hrootChild (by norm_num)
          _ ≤ frequencyMagnitude n' := (hhigh.2.2.2.1 n' hn').1
      have hadmit : record ∈ regs.events := baseRegs.mem_addStrain_events hmem htime hband
      have hadmitRet : record ∈ ret.events := Finset.mem_union_left _ (Finset.mem_union_left _ hadmit)
      exact ⟨record, hadmitRet, ⟨hhigh.2.2.1.1, hhigh.2.2.1.2.trans_le hq.2⟩,
        j, hj, hjlo, hjhi, q, hq, henergy, hprior, v, hrecord, hhigh⟩
  intro b hb
  filter_upwards [hroutes b hb, hfixedCap b hb] with n hroute hfixed
  obtain ⟨regs, initial, hinitial⟩ := RecurrentBlockBandExit.exists_initialRegeneration_of_stagedRoutes hroute.2.1 hroute.2.2
  obtain ⟨hchart, hreceiver, hcharts, ret, S, hS, _, hseedBound, hcert, hfloor⟩ := hfixed regs
  have hinit : initial ⊆ ret.events :=
    hinitial.2.1.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  exact ⟨regs, initial, hinitial, hchart, hreceiver, ⟨ret, S, hS, hcert initial hinit, hfloor, hseedBound⟩, hcharts⟩

/-- Use one fixed annulus at each root scale throughout the signed retest.
    The original terminal visit supplies the lower energy bound. -/
theorem SolvesOn.exists_diagonal_recurrent_signedRetests_after_with_annulus
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) Filter.atTop Filter.atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) Filter.atTop (nhds T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) Filter.atTop Filter.atTop)
    (m : ℕ) (hm : 0 < m) (O : ℝ → Finset WaveVector)
    (hO : ∀ a ≥ (1 : ℝ), ∀ k ∈ O a,
      a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a)) :
    hu.DiagonalRecurrentSignedRetestsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell (fun a D => D ∪ O a) :=
  hu.exists_diagonal_recurrent_signedRetests_after_with_seeds hν hu₀ hmean hR hledger w roots shell m hm
    (fun a D => D ∪ O a) (fun _ _ => Finset.subset_union_left) (fun _ h =>
      hu.exists_diagonal_recurrent_bandExits_after_with_annulus hν hu₀ hmean hR h w hchrono hscale hleft
        roots shell hroots hvisit m hm O hO)

/-- Retest the original chronological visit sections with their selected
    earlier source records and a single regular reset. -/
theorem SolvesOn.exists_diagonal_recurrent_signedRetests_after
    {T ν R ledgerEnd : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} {basePoint : Space}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hR : 1 < R) (hledger : ledgerEnd ∈ Ico 0 T)
    (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint)
    (hchrono : ∀ n, (w n).paid.right < (w (n + 1)).paid.left)
    (hscale : Tendsto (fun n => (w n).paid.scale) Filter.atTop Filter.atTop)
    (hleft : Tendsto (fun n => (w n).paid.left) Filter.atTop (nhds T))
    (roots shell : ℕ → ℕ) (hroots : StrictMono roots)
    (hvisit : Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) Filter.atTop Filter.atTop)
    (m : ℕ) (hm : 0 < m) :
    hu.DiagonalRecurrentSignedRetestsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell (fun _ D => D) :=
  hu.exists_diagonal_recurrent_signedRetests_after_with_seeds hν hu₀ hmean hR hledger w roots shell m hm
    (fun _ D => D) (fun _ _ => Finset.Subset.rfl) (fun _ h =>
      hu.exists_diagonal_recurrent_bandExits_after hν hu₀ hmean hR h w hchrono hscale hleft roots shell hroots hvisit m hm)

end NavierStokes
