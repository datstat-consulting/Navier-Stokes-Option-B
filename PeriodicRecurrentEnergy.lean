import PeriodicConvectionTruncation
import FourierWavelengthPayment

/-!
# Nonlinear work in the recurrent localization energy

The energy identity pairs the physical projected transport with the localized
velocity. Fourier truncation of the transport has a uniform integrated limit
for the fixed spatial mask on each regular time block.
-/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

set_option maxHeartbeats 750000 in
/-- Self-adjointness transfers the mask from the convection to the velocity.
    The projected convection permits the Leray projection on that test. -/
theorem re_periodicConvectionWork_localized_eq_energyWork (E : Finset WaveVector)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c f g : WaveVector → ComplexVelocity) (hc : ∀ n ∈ E, waveDot n (c n) = 0) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let F (i : Fin 3) := periodicModeSynthesis E (fun n => c n i)
    let P (i : Fin 3) := periodicModeSynthesis E (fun n => fullProjectedConvection f g n i)
    (periodicConvectionWork E f g (periodicDyadicLerayLocalizedModes E a ha ha₁ c)).re =
      ∑ i : Fin 3, (⟪Q (P i), F i⟫_ℂ).re := by
  intro Q F P
  let p := fullProjectedConvection f g
  let q (n : WaveVector) (i : Fin 3) := UnitAddTorus.mFourierCoeff (Q (F i)) n
  let v := periodicDyadicLerayLocalizedModes E a ha ha₁ c
  have hQ : Q.adjoint = Q := periodicAmbientAntiWick_adjoint_eq _ _ _
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁
  have hFin (i : Fin 3) : periodicModeSynthesis E (fun n => lerayMode n (c n) i) = F i := by
    apply Finset.sum_congr rfl
    intro n hn
    dsimp only
    rw [lerayMode_of_solenoidal (hc n hn)]
  have hV (n : WaveVector) (hn : n ∈ E) : v n = lerayMode n (q n) := by
    simp only [v, periodicDyadicLerayLocalizedModes, if_pos hn, hFin]
    rfl
  have hp (n : WaveVector) : waveDot n (p n) = 0 := by
    simp only [p, fullProjectedConvection_eq_leray, waveDot_lerayMode]
  have hpair (i : Fin 3) : ⟪P i, Q (F i)⟫_ℂ = ∑ n ∈ E, (starRingEnd ℂ) (p n i) * q n i := by
    change ⟪∑ n ∈ E, p n i • UnitAddTorus.mFourierBasis n, Q (F i)⟫_ℂ = _
    simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis, q]
  have hproj (n : WaveVector) (hn : n ∈ E) :
      ∑ i : Fin 3, (starRingEnd ℂ) (p n i) * v n i = ∑ i : Fin 3, (starRingEnd ℂ) (p n i) * q n i := by
    rw [hV n hn]
    exact sum_conj_mul_lerayMode_eq_of_solenoidal n (q n) (p n) (hp n)
  change (∑ i : Fin 3, ⟪periodicModeSynthesis E (fun n => v n i), P i⟫_ℂ).re = _
  calc
    _ = ∑ i : Fin 3, (⟪P i, periodicModeSynthesis E (fun n => v n i)⟫_ℂ).re := by
      rw [Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => inner_re_symm (𝕜 := ℂ) _ _
    _ = (∑ n ∈ E, ∑ i : Fin 3, (starRingEnd ℂ) (p n i) * v n i).re := by
      rw [Finset.sum_comm, Complex.re_sum]
      exact Finset.sum_congr rfl fun i _ => congrArg Complex.re (inner_periodicModeSynthesis_eq_modePairing E _ _)
    _ = (∑ n ∈ E, ∑ i : Fin 3, (starRingEnd ℂ) (p n i) * q n i).re :=
      congrArg Complex.re (Finset.sum_congr rfl hproj)
    _ = ∑ i : Fin 3, (⟪Q (P i), F i⟫_ℂ).re := by
      rw [Finset.sum_comm, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [← hpair i, ← Q.adjoint_inner_right, hQ]

theorem continuousOn_periodicLerayLocalizedModes {J : Type*} [TopologicalSpace J] {I : Set J}
    (E : Finset WaveVector) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (c : J → WaveVector → ComplexVelocity) (hc : ∀ n, ContinuousOn (fun t => c t n) I) (n : WaveVector) :
    ContinuousOn (fun t => periodicDyadicLerayLocalizedModes E a ha ha₁ (c t) n) I := by
  by_cases hn : n ∈ E
  · simp only [periodicDyadicLerayLocalizedModes, if_pos hn]
    apply (smooth_lerayMode n).continuous.comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    apply (periodicModeFunctional n).continuous.comp_continuousOn
    apply (periodicDyadicAmbientAntiWick a ha ha₁).continuous.comp_continuousOn
    apply continuousOn_finset_sum
    intro m _
    exact ((continuous_apply i).comp_continuousOn ((smooth_lerayMode m).continuous.comp_continuousOn (hc m))).smul
      continuousOn_const
  · simpa only [periodicDyadicLerayLocalizedModes, if_neg hn] using
      (continuousOn_const (c := (0 : ComplexVelocity)) (s := I))

theorem continuousOn_periodicConvectionWork {J : Type*} [TopologicalSpace J] {I : Set J}
    (E : Finset WaveVector) {a b v : J → WaveVector → ComplexVelocity}
    (ha : UniformFourierDecayOn I a) (hb : UniformFourierDecayOn I b)
    (hca : ∀ n, ContinuousOn (fun t => a t n) I) (hcb : ∀ n, ContinuousOn (fun t => b t n) I)
    (hv : ∀ n, ContinuousOn (fun t => v t n) I) :
    ContinuousOn (fun t => periodicConvectionWork E (a t) (b t) (v t)) I := by
  apply continuousOn_finset_sum
  intro i _
  apply ContinuousOn.inner
  · apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn (hv n)).smul continuousOn_const
  · apply continuousOn_finset_sum
    intro n _
    have hn : ContinuousOn (fun t => fullProjectedConvection (a t) (b t) n) I := by
      simp only [fullProjectedConvection_eq_leray]
      exact (smooth_lerayMode n).continuous.comp_continuousOn (continuousOn_fullConvection ha hb hca hcb n)
    exact ((continuous_apply i).comp_continuousOn hn).smul continuousOn_const

set_option maxHeartbeats 1050000 in
/-- Truncating the convection inputs gives uniform convergence of integrated
    nonlinear work for the actual localized test and all end times of a
    regular block. -/
theorem SolvesOn.tendstoUniformlyOn_integral_periodicLocalizedConvection_waveBox
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    (E : Finset WaveVector) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let v (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (c t)
    let cut (N : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ waveBox N then c t n else 0
    TendstoUniformlyOn (fun N q => ∫ t in r..q, (periodicConvectionWork E (cut N t) (cut N t) (v t)).re)
      (fun q => ∫ t in r..q, (periodicConvectionWork E (c t) (c t) (v t)).re) atTop (Icc r s) := by
  intro c v cut
  let I := Icc 0 s
  let w (t : ℝ) := periodicConvectionWork E (c t) (c t) (v t)
  let wN (N : ℕ) (t : ℝ) := periodicConvectionWork E (cut N t) (cut N t) (v t)
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) I := hu.continuousOn_velocityFourierCoeff hs n
  have hv (n : WaveVector) : ContinuousOn (fun t => v t n) I :=
    continuousOn_periodicLerayLocalizedModes E a ha ha₁ c hc n
  have hb (n : WaveVector) : ∃ M, ∀ t ∈ I, ‖v t n‖ ≤ M := isCompact_Icc.exists_bound_of_continuousOn (hv n)
  choose M hM using hb
  let B := ∑ n ∈ E, max 0 (M n)
  have hB : 0 ≤ B := Finset.sum_nonneg fun _ _ => le_max_left _ _
  have hbound (t : ℝ) (ht : t ∈ I) (n : WaveVector) (hn : n ∈ E) : ‖v t n‖ ≤ B :=
    (hM n t ht).trans ((le_max_right _ _).trans (Finset.single_le_sum (fun _ _ => le_max_left _ _) hn))
  have hlim : TendstoUniformlyOn wN w atTop I := hu.tendstoUniformlyOn_convectionWork_waveBox hs E v hB hbound
  have hdec : UniformFourierDecayOn I c :=
    uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hdecCut (N : ℕ) : UniformFourierDecayOn I (cut N) := by
    intro m
    obtain ⟨C, hC, h⟩ := hdec m
    refine ⟨C, hC, fun t ht n => ?_⟩
    by_cases hn : n ∈ waveBox N
    · simpa only [cut, if_pos hn] using h t ht n
    · simpa only [cut, if_neg hn, norm_zero, mul_zero] using hC
  have hcCut (N : ℕ) (n : WaveVector) : ContinuousOn (fun t => cut N t n) I := by
    by_cases hn : n ∈ waveBox N
    · simpa only [cut, if_pos hn] using hc n
    · simpa only [cut, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := I))
  have hw : ContinuousOn (fun t => (w t).re) I :=
    Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork E hdec hdec hc hc hv)
  have hwN (N : ℕ) : ContinuousOn (fun t => (wN N t).re) I :=
    Complex.continuous_re.comp_continuousOn (continuousOn_periodicConvectionWork E (hdecCut N) (hdecCut N) (hcCut N) (hcCut N) hv)
  change TendstoUniformlyOn (fun N q => ∫ t in r..q, (wN N t).re) (fun q => ∫ t in r..q, (w t).re) atTop (Icc r s)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_cases hrs : r ≤ s
  · let δ := ε / (s - r + 1)
    have hp : 0 < s - r + 1 := by linarith only [hrs]
    have hδ : 0 < δ := div_pos hε hp
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim δ hδ] with N hN q hq
    have hsub : Icc r q ⊆ I := fun _ ht => ⟨hr.trans ht.1, ht.2.trans hq.2⟩
    rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hw.mono hsub).intervalIntegrable_of_Icc hq.1)
      (((hwN N).mono hsub).intervalIntegrable_of_Icc hq.1)]
    calc
      _ ≤ δ * |q - r| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const
        intro t ht
        rw [uIoc_of_le hq.1] at ht
        change |(w t).re - (wN N t).re| ≤ δ
        rw [← Complex.sub_re]
        exact (Complex.abs_re_le_norm _).trans (by
          rw [← dist_eq_norm]
          exact (hN t (hsub ⟨ht.1.le, ht.2⟩)).le)
      _ < δ * (s - r + 1) := mul_lt_mul_of_pos_left (by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]; linarith [hq.2]) hδ
      _ = ε := by dsimp only [δ]; field_simp [ne_of_gt hp]
  · exact Eventually.of_forall fun N q hq => False.elim (hrs (hq.1.trans hq.2))

/-- The pairing only sums over the finite output modes of its test. Enlarging
    that section has no effect even for untruncated convection inputs. -/
theorem periodicConvectionWork_eq_on_test_support {E E' : Finset WaveVector} (hE : E ⊆ E')
    (a b v : WaveVector → ComplexVelocity) (hv : ∀ n ∉ E, v n = 0) :
    periodicConvectionWork E' a b v = periodicConvectionWork E a b v := by
  unfold periodicConvectionWork
  simp only [inner_periodicModeSynthesis_eq_modePairing]
  apply Finset.sum_congr rfl
  intro i _
  exact (Finset.sum_subset hE fun n _ hn => by simp [hv n hn]).symm

set_option maxHeartbeats 950000 in
/-- The same uniform limit holds when both the test and the truncated
    convection are synthesized on the padded sections used in the collar
    estimate. All padding outside the active bands cancels from the test. -/
theorem SolvesOn.tendstoUniformlyOn_integral_periodicLocalizedConvection_padded_waveBox
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hr : 0 ≤ r) (hs : s < T)
    (K : Finset ℤ) (E : Finset WaveVector) (hE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (hE₀ : (0 : WaveVector) ∉ E) (E' : ℕ → Finset WaveVector)
    (hpad : ∀ N, E ⊆ E' N) (hpad₀ : ∀ N, (0 : WaveVector) ∉ E' N)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let cut (N : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ (waveBox N).erase 0 then c t n else 0
    let v (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (c t)
    let vN (N : ℕ) (t : ℝ) := periodicDyadicLerayLocalizedModes (E' N) a ha ha₁ (cut N t)
    TendstoUniformlyOn (fun N q => ∫ t in r..q, (periodicConvectionWork (E' N) (cut N t) (cut N t) (vN N t)).re)
      (fun q => ∫ t in r..q, (periodicConvectionWork E (c t) (c t) (v t)).re) atTop (Icc r s) := by
  intro c cut v vN
  let cutFull (N : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ waveBox N then c t n else 0
  have hlim := hu.tendstoUniformlyOn_integral_periodicLocalizedConvection_waveBox hr hs E a ha ha₁
  have hv (t : ℝ) (n : WaveVector) (hn : n ∉ E) : v t n = 0 := if_neg hn
  have hcZero (t : ℝ) (ht : t ∈ Icc 0 s) : c t 0 = 0 := by
    change velocityFourierCoeff (fun x => u (x, t)) 0 = 0
    rw [hu.velocityFourierCoeff_zero_eq_initial hν ⟨ht.1, ht.2.trans_lt hs⟩, velocityFourierCoeff_zero hu₀, hmean, map_zero]
  have hcut (N : ℕ) (t : ℝ) (ht : t ∈ Icc 0 s) : cut N t = cutFull N t := by
    funext n
    by_cases hn : n = 0
    · subst n
      simp [cut, cutFull, hcZero t ht]
    · simp [cut, cutFull, hn]
  have hlarge : ∀ᶠ N in atTop, ∀ n ∈ E, n ∈ waveBox N :=
    (eventually_all_finset E).mpr fun n _ => eventually_mem_waveBox n
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hlim ε hε, hlarge] with N hN hbig q hq
  have hwork :
      (∫ t in r..q, (periodicConvectionWork (E' N) (cut N t) (cut N t) (vN N t)).re) =
        ∫ t in r..q, (periodicConvectionWork E (cutFull N t) (cutFull N t) (v t)).re := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hq.1] at ht
    have ht' : t ∈ Icc 0 s := ⟨hr.trans ht.1, ht.2.trans hq.2⟩
    have hvN : vN N t = v t := by
      apply periodicDyadicLerayLocalizedModes_eq_of_active_agreement K (E' N) E
        (fun k hk => (hE k hk).trans (hpad N)) hE (hpad₀ N) hE₀ a ha ha₁ haK
      intro k hk n hn
      rw [hcut N t ht']
      exact if_pos (hbig n (hE k hk hn))
    dsimp only
    rw [hvN, periodicConvectionWork_eq_on_test_support (hpad N) _ _ _ (hv t), hcut N t ht']
  rw [hwork]
  exact hN q hq

private theorem SolvesOn.integral_periodicLocalizedConvection_eq_energyWork {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (E : Finset WaveVector)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
    let P (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => fullProjectedConvection (c t) (c t) n i)
    let v (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (c t)
    (∫ t in r..s, (periodicConvectionWork E (c t) (c t) (v t)).re) =
      ∑ i : Fin 3, ∫ t in r..s, (⟪Q (P i t), F i t⟫_ℂ).re := by
  intro c Q F P v
  let I := Icc r s
  have hsub : I ⊆ Icc 0 s := Icc_subset_Icc_left hr
  have hc (n : WaveVector) := hu.continuousOn_velocityFourierCoeff hs n
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hF (i : Fin 3) : ContinuousOn (F i) I := by
    apply continuousOn_finset_sum
    intro n _
    exact ((continuous_apply i).comp_continuousOn ((hc n).mono hsub)).smul continuousOn_const
  have hP (i : Fin 3) : ContinuousOn (P i) I := by
    apply continuousOn_finset_sum
    intro n _
    have hn := (smooth_lerayMode n).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc hc n).mono hsub)
    simpa only [fullProjectedConvection_eq_leray] using
      ((continuous_apply i).comp_continuousOn hn).smul (continuousOn_const (c := UnitAddTorus.mFourierBasis n) (s := I))
  have hint (i : Fin 3) : IntervalIntegrable (fun t => (⟪Q (P i t), F i t⟫_ℂ).re) volume r s :=
    (Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn (hP i)).inner (hF i))).intervalIntegrable_of_Icc hrs
  rw [← intervalIntegral.integral_finset_sum (fun i _ => hint i)]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hrs] at ht
  have hsol := velocityFourierCoeff_solenoidal
    (hu.smoothPeriodicSolenoidal_slice ⟨hr.trans ht.1, ht.2.trans_lt hs⟩)
  exact re_periodicConvectionWork_localized_eq_energyWork E a ha ha₁ (c t) (c t) (c t) (fun n _ => hsol n)

set_option maxHeartbeats 1100000 in
/-- The diffusion estimate and the signed nonlinear work use the same paired
    anti-Wick mask. The diffusion error is charged to the physical energy
    budget on the block. -/
theorem exists_integral_periodicPairedSoftUnion_energy_le_work {ι : Type*} :
    ∃ A₀ ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ),
      ∀ {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {pressure : Pressure},
      SolvesOn (before T) ν u₀ u pressure → 0 < ν → 0 ≤ r → r ≤ s → s < T →
      ∀ {L A B J : ℝ}, 1 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ J →
      6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ x₀ : Space,
      let a := periodicPairedSoftUnionMask K H ρ A L
      ∃ (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let v (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (c t)
      (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) +
        (∫ t in r..s, (periodicConvectionWork E (c t) (c t) (v t)).re) ≤
        ((108 * B * C ^ 2) / L ^ N) * (cellEnergy x₀ u₀ / 2) := by
  obtain ⟨A₀, hA₀, hEnergy⟩ := exists_integral_periodicSoftUnion_energy_le_initial (ι := ι × Bool)
  refine ⟨A₀, hA₀, fun N => ?_⟩
  obtain ⟨C, hC, hEnergy⟩ := hEnergy N
  refine ⟨C, hC, ?_⟩
  intro T ν r s u₀ u pressure hu hν hr hrs hs L A B J hL hA hB hJ habsorb K E H ρ hE hE₀ hρ hgrad hvar x₀ a
  let H' (k : ℤ) := (H k).product (Finset.univ : Finset Bool)
  let ρ' (k : ℤ) (h : ι × Bool) (z : PacketPoint) := ρ k h.1 (z.1, if h.2 then -z.2 else z.2)
  have hρ' (k : ℤ) (hk : k ∈ K) (h : ι × Bool) (hh : h ∈ H' k) (q : WaveVector) :
      ContDiff ℝ ∞ (fun x : Space => ρ' k h (torusPoint x, q)) :=
    hρ k hk h.1 (Finset.mem_product.mp hh).1 (if h.2 then -q else q)
  have hgrad' (k : ℤ) (hk : k ∈ K) (h : ι × Bool) (hh : h ∈ H' k) (j : Fin 3) (q : WaveVector) (x : Space) :
      |fderiv ℝ (fun y : Space => ρ' k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k :=
    hgrad k hk h.1 (Finset.mem_product.mp hh).1 j (if h.2 then -q else q) x
  have hvar' (k : ℤ) (hk : k ∈ K) (z w : PacketPoint)
      (hzw : periodicPacketDistance (periodicDyadicScale k) z w < L) (h : ι × Bool) (hh : h ∈ H' k) :
      ρ' k h w - ρ' k h z ≤ J * L := by
    obtain ⟨i, b⟩ := h
    have hi := (Finset.mem_product.mp hh).1
    cases b
    · exact hvar k hk z w hzw i hi
    · have hnear : periodicPacketDistance (periodicDyadicScale k) (z.1, -z.2) (w.1, -w.2) < L := by
        simpa only [periodicPacketDistance, show -z.2 - -w.2 = -(z.2 - w.2) by abel, frequencyMagnitude_neg] using hzw
      exact hvar k hk (z.1, -z.2) (w.1, -w.2) hnear i hi
  obtain ⟨ha, ha₁, h⟩ := hEnergy hu hν hr hrs hs hL hA hB hJ habsorb K E H' ρ' hE hE₀ hρ' hgrad' hvar' x₀
  refine ⟨ha, ha₁, ?_⟩
  intro c F D Q v
  rw [hu.integral_periodicLocalizedConvection_eq_energyWork hr hrs hs E a ha ha₁, ← Finset.sum_add_distrib]
  exact h

theorem SolvesOn.integral_periodicPairedSoftUnion_energy_le_work {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {pressure : Pressure} (hu : SolvesOn (before T) ν u₀ u pressure)
    (hν : 0 < ν) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) :
    ∃ A₀ ≥ (0 : ℝ), ∀ N : ℕ, ∃ C ≥ (0 : ℝ), ∀ {L A B J : ℝ}, 1 ≤ L → 0 ≤ A → 0 ≤ B → 0 ≤ J →
      6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector) (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ),
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (0 : WaveVector) ∉ E →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ x₀ : Space,
      let a := periodicPairedSoftUnionMask K H ρ A L
      ∃ (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1),
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let v (t : ℝ) := periodicDyadicLerayLocalizedModes E a ha ha₁ (c t)
      (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
        ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) +
        (∫ t in r..s, (periodicConvectionWork E (c t) (c t) (v t)).re) ≤
        ((108 * B * C ^ 2) / L ^ N) * (cellEnergy x₀ u₀ / 2) := by
  obtain ⟨A₀, hA₀, hEnergy⟩ := exists_integral_periodicPairedSoftUnion_energy_le_work (ι := ι)
  refine ⟨A₀, hA₀, fun N => ?_⟩
  obtain ⟨C, hC, h⟩ := hEnergy N
  exact ⟨C, hC, h hu hν hr hrs hs⟩

end NavierStokes
