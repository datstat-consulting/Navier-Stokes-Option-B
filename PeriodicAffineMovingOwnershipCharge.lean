import PeriodicAffineMovingPhysicalSource
import PeriodicAffineOwnershipCharge

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- A charged moving affine Fourier test creates a finite ownership bundle
    on the corresponding physical interval. -/
theorem SolvesOn.exists_affineMovingResidual_ownership_charge
    {T ν origin M a q d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (ha : 0 ≤ a) (haq : a < q) (hq : q < T) (hd : 0 < d)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hc : ContinuousOn center (Icc (normalizedTime scale origin a) (normalizedTime scale origin q)))
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap)
      (Icc (normalizedTime scale origin a) (normalizedTime scale origin q)))
    (hΨsmooth : ∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin q), ContDiff ℝ 1 (Ψ t))
    (hΨsupport : ∀ t ∈ Icc (normalizedTime scale origin a) (normalizedTime scale origin q), tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2)
      ((Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2)
      ((Icc (normalizedTime scale origin a) (normalizedTime scale origin q)) ×ˢ (univ : Set Space)))
    (hwork : d ≤ |(∫ τ in Ioc (normalizedTime scale origin a) (normalizedTime scale origin q),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ : ℂ)).re|) :
    ∃ bound > (0 : ℝ), ∃ P : Finset OwnershipInteractionPacketIndex,
      P.Nonempty ∧
      (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
        (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
      d ^ 2 / 2 ≤ bound ^ 2 *
        ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  classical
  let l := normalizedTime scale origin a
  let b := normalizedTime scale origin q
  let clock := physicalTime scale origin
  let μ := ownershipTimeMeasure a q
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  let W (τ : ℝ) : ℂ := parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ τ
  let g (t : ℝ) : PhysicalPeriodicSource :=
    (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ t
  have hlb : l ≤ b := normalizedTime_monotone scale origin haq.le
  have htime : Continuous (normalizedTime scale origin) := by unfold normalizedTime; fun_prop
  have hmap : MapsTo (normalizedTime scale origin) (Icc a q) (Icc l b) := fun t ht =>
    ⟨normalizedTime_monotone scale origin ht.1, normalizedTime_monotone scale origin ht.2⟩
  have hback : MapsTo clock (Icc l b) (Ico 0 T) := by
    intro τ hτ
    exact ⟨ha.trans ((physicalTime_normalizedTime hscale.ne' origin a).symm.trans_le
      (physicalTime_monotone scale origin hτ.1)),
      ((physicalTime_monotone scale origin hτ.2).trans_eq
        (physicalTime_normalizedTime hscale.ne' origin q)).trans_lt hq⟩
  have hg : MemLp g 2 μ := by
    change MemLp (fun t => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ t) 2 (ownershipTimeMeasure a q)
    exact (affineMovingResidualPhysicalTest_memLp (M := M) scale S center e hc he hmap Ψ K hK
      hΨsupport hΨ hDΨ).const_smul (((scale : ℝ) : ℂ) ^ 2)
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource ha hq
  let G := hg.toLp g
  let F₂ := hF.toLp F
  have hWc : ContinuousOn W (Icc l b) := Complex.continuous_ofReal.comp_continuousOn
    (hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hlb S scale center e hback hc he Ψ K hK
      hΨsupport hΨ hDΨ)
  have hWphys : ContinuousOn (fun t => (((scale : ℝ) : ℂ) ^ 2) * W (normalizedTime scale origin t)) (Icc a q) :=
    continuousOn_const.mul (hWc.comp htime.continuousOn hmap)
  have hWi : Integrable (fun t => (((scale : ℝ) : ℂ) ^ 2) * W (normalizedTime scale origin t)) μ :=
    (hWphys.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hpoint (t : ℝ) (ht : t ∈ Ioc a q) :
      (⟪g t, F t⟫_ℂ).re = ((((scale : ℝ) : ℂ) ^ 2) * W (normalizedTime scale origin t)).re := by
    have ht' : t ∈ Ico 0 T := ⟨ha.trans ht.1.le, ht.2.trans_lt hq⟩
    have htNorm := hmap (Ioc_subset_Icc_self ht)
    have hΨc : HasCompactSupport (Ψ (normalizedTime scale origin t)) :=
      hK.of_isClosed_subset (isClosed_tsupport _) (hΨsupport _ htNorm)
    have hpair := hu.affineMovingResidualPhysicalTest_pairing (origin := origin) (M := M)
      S hS scale center e Ψ ht' (hΨsmooth _ htNorm) hΨc
    have hs : ((((scale : ℝ) : ℂ) ^ 2).im) = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
    simp only [g, F, inner_smul_left, map_pow, Complex.conj_ofReal, W, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, hs, zero_mul, sub_zero]
    rw [← hpair]
  have hinner : (⟪G, F₂⟫_ℂ).re =
      (∫ t in Ioc a q, (((scale : ℝ) : ℂ) ^ 2) * W (normalizedTime scale origin t)).re := by
    rw [L2.inner_def]
    change Complex.reCLM (∫ t, ⟪G t, F₂ t⟫_ℂ ∂μ) =
      Complex.reCLM (∫ t, (((scale : ℝ) : ℂ) ^ 2) * W (normalizedTime scale origin t) ∂μ)
    rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) G F₂),
      ← Complex.reCLM.integral_comp_comm hWi]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp,
      ae_restrict_mem (show MeasurableSet (Ioc a q) from measurableSet_Ioc)] with t hgt hft ht
    rw [show G t = g t from hgt, show F₂ t = F t from hft]
    exact hpoint t ht
  have hinnerIntegral : ⟪G, F₂⟫_ℂ = ∫ t in Ioc a q, ⟪g t, F t⟫_ℂ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hg.coeFn_toLp, hF.coeFn_toLp] with t hgt hft
    rw [show G t = g t from hgt, show F₂ t = F t from hft]
  have hchange := integral_normalizedTime_pullback (origin := origin) hscale haq.le W
  have hcharge : d ≤ ‖∫ t in Ioc a q, ⟪g t, F t⟫_ℂ‖ := by
    rw [← hinnerIntegral]
    apply (le_trans ?_ (Complex.abs_re_le_norm _))
    rw [hinner, hchange]
    exact hwork
  have hspan (t : ℝ) (_ht : t ∈ Ioc a q) (z : OwnershipSpatialSourceIndex)
      (hz : ¬((ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
        (ownershipInputPacketModes z.2 ∩ S).Nonempty)) : ⟪physicalSourcePacketAtom z, g t⟫_ℂ = 0 := by
    simp only [g, inner_smul_right,
      affineMovingResidualPhysicalTest_packet_eq_zero_of_disjoint scale origin M S center e Ψ t z hz, mul_zero]
  let bound := ‖G‖ + 1
  have hbound : 0 < bound := by dsimp only [bound]; positivity
  obtain ⟨P, hP, hmass⟩ := hu.exists_spatially_supported_ownership_packet_charge (M := bound) ha haq hq hd
    (fun z => (ownershipInputPacketModes z.1 ∩ annularCutoffModes M).Nonempty ∧
      (ownershipInputPacketModes z.2 ∩ S).Nonempty) g hg (by change ‖G‖ ≤ bound; dsimp only [bound]; linarith)
    hspan hcharge
  have hne : P.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty, mul_zero] at hmass
    nlinarith [sq_pos_of_pos hd]
  exact ⟨bound, hbound, P, hne, hP, hmass⟩

end NavierStokes
