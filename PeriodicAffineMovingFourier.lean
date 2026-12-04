import PeriodicAffineMovingRegistry

open MeasureTheory Set

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

private theorem continuousOn_movingLift {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : ContinuousOn f I) :
    ContinuousOn (fun z : ℝ × Space => f z.1) (I ×ˢ (univ : Set Space)) :=
  hf.comp continuous_fst.continuousOn (fun _ hz => hz.1)

private theorem continuousOn_movingAffineFourierCoefficient {I : Set ℝ}
    {B : ℝ → EndSpace} {x : ℝ → Space} {Φ : ℝ → Space → Space} {K : Set Space}
    (hB : ContinuousOn B I) (hx : ContinuousOn x I) (hK : IsCompact K)
    (hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) (I ×ˢ (univ : Set Space)))
    (hz : ∀ t ∈ I, ∀ y ∉ K, Φ t y = 0) (k : WaveVector) (i : Fin 3) :
    ContinuousOn (fun t => affineFourierTestCoefficient (B t) (x t) (Φ t) k i) I := by
  let f (t : ℝ) (y : Space) : ℂ := (Φ t y i : ℂ) * modeCharacter k (B t y + x t)
  have hf : ContinuousOn f.uncurry (I ×ˢ (univ : Set Space)) := by
    have hpos : ContinuousOn (fun z : ℝ × Space => B z.1 z.2 + x z.1) (I ×ˢ (univ : Set Space)) :=
      ((continuousOn_movingLift hB).clm_apply continuous_snd.continuousOn).add (continuousOn_movingLift hx)
    exact ((Complex.continuous_ofReal.comp (continuous_apply i)).comp_continuousOn hΦ).mul
      ((smooth_modeCharacter k).continuous.comp_continuousOn hpos)
  exact continuousOn_integral_of_compact_support hK hf (fun t y ht hy => by simp [hz t ht y hy])

/-- The retained finite Fourier trace for a moving affine test. -/
noncomputable def parabolicAffineMovingLowFourierTrace (S : Finset WaveVector) (scale : ℝˣ) (origin M : ℝ)
    (u : Velocity) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (t : ℝ) : ℝ :=
  parabolicAffineLowFourierTrace S scale origin M u center e (Ψ t) t

set_option maxHeartbeats 1000000 in
/-- The finite Fourier trace remains continuous for jointly regular
    moving tests with one compact support. -/
theorem SolvesOn.continuousOn_parabolicAffineMovingLowFourierTrace {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (S : Finset WaveVector) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc r s))
    (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsupport : ∀ t ∈ Icc r s, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc r s) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc r s) ×ˢ (univ : Set Space))) :
    ContinuousOn (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ) (Icc r s) := by
  let I := Icc r s
  let a : ℝ := scale
  let clock := physicalTime scale origin
  let w (t : ℝ) (x : Space) := u (x, clock t)
  let U (t : ℝ) := periodicLowFrequencyVelocity M (w t)
  let B (t : ℝ) : EndSpace := a⁻¹ • (e t).toContinuousLinearMap
  let Φ (t : ℝ) := parabolicAffineLowReceiver a (e t) (U t) (center t) (Ψ t)
  have ht : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have htime : MapsTo clock I (Icc 0 (clock s)) := fun t ht =>
    ⟨(hclock ht).1, add_le_add (mul_le_mul_of_nonneg_left ht.2 (sq_nonneg _)) le_rfl⟩
  have hclk : ContinuousOn clock I := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hΦ : ContinuousOn (fun z : ℝ × Space => Φ z.1 z.2) (I ×ˢ (univ : Set Space)) :=
    hu.continuousOn_parabolicAffineMovingReceiver hν hM hrs scale center e hclock hc he Ψ hΨ hDΨ
  have hz (t : ℝ) (ht : t ∈ I) (y : Space) (hy : y ∉ K) : Φ t y = 0 := by
    have hy' : y ∉ tsupport (Ψ t) := fun h => hy (hΨsupport t ht h)
    have hzero : parabolicAffineLowAdjoint a (e t) (U t) (center t) (Ψ t) y = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hy' (tsupport_parabolicAffineLowAdjoint_subset a (e t) (U t) (center t) (Ψ t) h))
    simp [Φ, parabolicAffineLowReceiver, hzero]
  change ContinuousOn (fun t => ∑ i : Fin 3,
    (∑ k ∈ S, velocityFourierCoeff (w t) k i * affineFourierTestCoefficient (B t) (center t) (Φ t) k i).re) I
  apply continuousOn_finset_sum
  intro i _
  apply Complex.continuous_re.comp_continuousOn
  apply continuousOn_finset_sum
  intro k _
  have hvel := (hu.continuousOn_velocityFourierCoeff ht.2 k).comp hclk htime
  exact ((continuous_apply i).comp_continuousOn hvel).mul
    (continuousOn_movingAffineFourierCoefficient (he.const_smul a⁻¹) hc hK hΦ hz k i)

end NavierStokes
