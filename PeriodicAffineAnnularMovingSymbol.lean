import PeriodicGuardedAnnularFrequencyGap

open Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The time derivative of the linear part of the periodic affine chart. -/
noncomputable def periodicAffineEuclideanLinearPartRate (a : ℝ) (F' : Space →L[ℝ] Space) :
    V →L[ℝ] V :=
  chart.symm.toContinuousLinearMap.comp ((a⁻¹ • F').comp chart.toContinuousLinearMap)

theorem hasDerivWithinAt_periodicAffineEuclideanLinearPart (a : ℝ)
    {t : ℝ} {J : Set ℝ} {F : ℝ → Space ≃L[ℝ] Space} {F' : Space →L[ℝ] Space}
    (hF : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) F' J t) :
    HasDerivWithinAt (fun s => periodicAffineEuclideanLinearPart a (F s))
      (periodicAffineEuclideanLinearPartRate a F') J t := by
  simpa only [periodicAffineEuclideanLinearPart, periodicAffineEuclideanLinearPartRate,
    ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero, zero_add] using
      (hasDerivWithinAt_const t J chart.symm.toContinuousLinearMap).clm_comp
        ((hF.const_smul a⁻¹).clm_comp (hasDerivWithinAt_const t J chart.toContinuousLinearMap))

/-- Sample a normalized chart symbol at the chart frequency of a physical
    periodic mode, before applying the spatial cutoff. -/
noncomputable def periodicAffineAnnularSymbolSample
    (a : ℝ) (e : Space ≃L[ℝ] Space) (p : V → ℝ) (k : WaveVector) : ℝ :=
  p ((periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k))

/-- The multiplier of a physical mode differentiates with its chart
    frequency. This term is additional to the Fourier momentum derivative. -/
theorem hasDerivWithinAt_periodicAffineAnnularSymbolSample
    (a : ℝ) {t : ℝ} {J : Set ℝ} {F : ℝ → Space ≃L[ℝ] Space} {L' : V →L[ℝ] V}
    (hF : HasDerivWithinAt (fun s => periodicAffineEuclideanLinearPart a (F s)) L' J t)
    (p : V → ℝ) (hp : ContDiff ℝ 1 p) (k : WaveVector) :
    let ξ := (periodicAffineEuclideanLinearPart a (F t)).adjoint (euclideanWaveVector k)
    HasDerivWithinAt (fun s => periodicAffineAnnularSymbolSample a (F s) p k)
      (fderiv ℝ p ξ (L'.adjoint (euclideanWaveVector k))) J t := by
  intro ξ
  let adj : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let sample := (ContinuousLinearMap.apply ℝ V (euclideanWaveVector k)).comp adj
  have hFreq := sample.hasFDerivAt.comp_hasDerivWithinAt t hF
  exact ((hp.differentiable (by norm_num)) ξ).hasFDerivAt.comp_hasDerivWithinAt t hFreq

/-- The signed sample rate for a fixed normalized symbol in a moving chart. -/
noncomputable def periodicAffineAnnularSymbolSampleRate
    (a : ℝ) (e : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (p : V → ℝ) (k : WaveVector) : ℝ :=
  fderiv ℝ p ((periodicAffineEuclideanLinearPart a e).adjoint (euclideanWaveVector k))
    ((periodicAffineEuclideanLinearPartRate a F').adjoint (euclideanWaveVector k))

/-- In chart frequencies the sample rate has the affine commutator
    symbol: the symbol gradient applied to the adjoint frame strain. -/
theorem periodicAffineAnnularSymbolSampleRate_eq_chartStrain
    (a : ℝ) (F : Space ≃L[ℝ] Space) (F' : Space →L[ℝ] Space) (p : V → ℝ) (k : WaveVector) :
    let ξ := (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)
    let C := chart.symm.toContinuousLinearMap.comp
      (F.symm.toContinuousLinearMap.comp (F'.comp chart.toContinuousLinearMap))
    periodicAffineAnnularSymbolSampleRate a F F' p k = fderiv ℝ p ξ (C.adjoint ξ) := by
  intro ξ C
  have hL : periodicAffineEuclideanLinearPartRate a F' =
      (periodicAffineEuclideanLinearPart a F).comp C := by
    apply ContinuousLinearMap.ext
    intro y
    change chart.symm (a⁻¹ • F' (chart y)) =
      chart.symm (a⁻¹ • F (chart (chart.symm (F.symm (F' (chart y))))))
    rw [chart.apply_symm_apply, F.apply_symm_apply]
  unfold periodicAffineAnnularSymbolSampleRate
  rw [hL, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]

/-- Both sampled coefficients and their exact time rates are continuous
    on the chart interval. -/
theorem periodicAffineAnnularSymbolSample_regularity
    (a : ℝ) {J : Set ℝ} (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ J, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) J t)
    (hF' : ContinuousOn F' J) (p : V → ℝ) (hp : ContDiff ℝ 1 p) (k : WaveVector) :
    (∀ t ∈ J, HasDerivWithinAt (fun s => periodicAffineAnnularSymbolSample a (F s) p k)
      (periodicAffineAnnularSymbolSampleRate a (F t) (F' t) p k) J t) ∧
    ContinuousOn (fun t => periodicAffineAnnularSymbolSampleRate a (F t) (F' t) p k) J := by
  have hDeriv (t : ℝ) (ht : t ∈ J) :=
    hasDerivWithinAt_periodicAffineEuclideanLinearPart a (hF t ht)
  refine ⟨fun t ht => hasDerivWithinAt_periodicAffineAnnularSymbolSample a (hDeriv t ht) p hp k, ?_⟩
  let v := euclideanWaveVector k
  let adj : (V →L[ℝ] V) →L[ℝ] (V →L[ℝ] V) :=
    ContinuousLinearMap.adjoint.toContinuousLinearEquiv.toContinuousLinearMap
  let sample := (ContinuousLinearMap.apply ℝ V v).comp adj
  have hL : ContinuousOn (fun t => periodicAffineEuclideanLinearPart a (F t)) J :=
    fun t ht => (hDeriv t ht).continuousWithinAt
  have hL' : ContinuousOn (fun t => periodicAffineEuclideanLinearPartRate a (F' t)) J :=
    continuousOn_const.clm_comp ((hF'.const_smul a⁻¹).clm_comp continuousOn_const)
  exact ((hp.continuous_fderiv (by norm_num)).comp_continuousOn
    (sample.continuous.comp_continuousOn hL)).clm_apply (sample.continuous.comp_continuousOn hL')

/-- One finite guard contains the sampled support for every frame on the
    strip. The symbol may vary with time inside the same normalized annulus. -/
theorem exists_periodicAffineAnnularSymbolSample_guard
    {a c C M D : ℝ} (ha : 0 < a) (hc : 0 < c) (hC : c ≤ C)
    (hM : 0 < M) (hD : 0 < D) (j : ℤ) {X : Type*}
    (F : X → Space ≃L[ℝ] Space) (p : X → V → ℝ) (J : Set X)
    (hF : ∀ t ∈ J, ‖(affineEuclideanFrame (F t)).toContinuousLinearMap‖ ≤ M)
    (hInv : ∀ t ∈ J, ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap‖ ≤ D)
    (hSupport : ∀ t ∈ J, ∀ ξ,
      ξ ∉ norm ⁻¹' Icc (c * (periodicDyadicScale j / a)) (C * (periodicDyadicScale j / a)) →
        p t ξ = 0) :
    ∃ O : Finset WaveVector, ∀ t ∈ J, ∀ k ∉ O,
      periodicAffineAnnularSymbolSample a (F t) (p t) k = 0 := by
  obtain ⟨ρ, _, R, _, _, hGuard⟩ := exists_guardedAnnularModes_frequency_gap hc hC hM hD
  refine ⟨guardedAnnularModes ρ R j, fun t ht k hk => hSupport t ht _ ?_⟩
  let ξ := (periodicAffineEuclideanLinearPart a (F t)).adjoint (euclideanWaveVector k)
  intro hξ
  have hGap := hGuard ha (F t) (hF t ht) (hInv t ht) j ξ hξ.1 hξ.2 k hk
  change (c / 2) * (periodicDyadicScale j / a) ≤ ‖ξ - ξ‖ at hGap
  rw [sub_self, norm_zero] at hGap
  exact hGap.not_gt (mul_pos (half_pos hc) (div_pos (periodicDyadicScale_pos j) ha))

/-- The same time-uniform guard also contains the signed derivative's
    support, including at either endpoint of a nondegenerate interval. -/
theorem periodicAffineAnnularSymbolSampleRate_eq_zero_of_off_guard
    (scale : ℝ) {a b : ℝ} (hab : a < b)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) (F' t) (Icc a b) t)
    (p : V → ℝ) (hp : ContDiff ℝ 1 p) (k : WaveVector)
    (hOff : ∀ t ∈ Icc a b, periodicAffineAnnularSymbolSample scale (F t) p k = 0)
    {t : ℝ} (ht : t ∈ Icc a b) :
    periodicAffineAnnularSymbolSampleRate scale (F t) (F' t) p k = 0 := by
  have hd := hasDerivWithinAt_periodicAffineAnnularSymbolSample scale
    (hasDerivWithinAt_periodicAffineEuclideanLinearPart scale (hF t ht)) p hp k
  have hz : HasDerivWithinAt (fun s => periodicAffineAnnularSymbolSample scale (F s) p k)
      0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr (fun s hs => hOff s hs) (hOff t ht)
  have heq := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) ((uniqueDiffOn_Icc hab).eq ht hd hz)
  simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using heq

#print axioms exists_periodicAffineAnnularSymbolSample_guard
#print axioms hasDerivWithinAt_periodicAffineAnnularSymbolSample
#print axioms periodicAffineAnnularSymbolSample_regularity
#print axioms periodicAffineAnnularSymbolSampleRate_eq_chartStrain
#print axioms periodicAffineAnnularSymbolSampleRate_eq_zero_of_off_guard

end NavierStokes
