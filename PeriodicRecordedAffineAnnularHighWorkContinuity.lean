import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularCutoffState

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The signed annular high source is continuous in the original chart,
    so its work has a separate interval integral on every terminal prefix. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnularCutoffHigh_work
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (hcenter : ContinuousOn center (Icc a b))
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc a b)) :
    let work (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center (χ ∘ chart.symm) u (chart y, t))
    ContinuousOn (fun t => ∫ y, work t y) (Icc a b) ∧ ∀ t ∈ Icc a b, Integrable (work t) := by
  classical
  intro work
  let J := Icc a b
  let Jv := (univ : Set V) ×ˢ J
  let clock := physicalTime scale origin
  let s := clock b
  let B := parabolicFrame (fun _ => scale) F
  let X (q : V × ℝ) := B q.2 (chart q.1) + center q.2
  have hs : s < T := (hclock ⟨hab, le_rfl⟩).2
  have htime : MapsTo clock J (Icc 0 s) := fun t ht =>
    ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hTimeC : Continuous clock := continuous_iff_continuousAt.mpr fun t =>
    (physicalTime_hasDerivAt scale origin t).continuousAt
  have hJv : MapsTo (Prod.snd : V × ℝ → ℝ) Jv J := fun _ h => h.2
  have hB : ContinuousOn (fun t => (B t).toContinuousLinearMap) J := by
    simpa only [B, parabolicFrame_toCLM] using hF.const_smul ((scale : ℝ)⁻¹)
  have hBv := hB.comp continuous_snd.continuousOn hJv
  have hX : ContinuousOn X Jv :=
    (hBv.clm_apply (chart.continuous.comp continuous_fst).continuousOn).add
      (hcenter.comp continuous_snd.continuousOn hJv)
  let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
  let low (t : ℝ) := velocityFourierCoeff (periodicLowFrequencyVelocity M (fun x => u (x, t)))
  let C (t : ℝ) := fullConvection (c t) (c t) - fullConvection (low t) (c t)
  have hLow (t : ℝ) (ht : t ∈ Icc 0 s) (k : WaveVector) :
      low t k = if k ∈ annularCutoffModes M then c t k else 0 :=
    velocityFourierCoeff_periodicLowFrequencyVelocity (hu.smoothPeriodicSolenoidal_slice ⟨ht.1, ht.2.trans_lt hs⟩) M k
  have hc' (k : WaveVector) : ContinuousOn (fun t => c t k) (Icc 0 s) :=
    hu.continuousOn_velocityFourierCoeff hs k
  have hlow' (k : WaveVector) : ContinuousOn (fun t => low t k) (Icc 0 s) := by
    by_cases hk : k ∈ annularCutoffModes M
    · exact (hc' k).congr (fun t ht => by rw [hLow t ht k, if_pos hk])
    · exact continuousOn_const.congr (fun t ht => by rw [hLow t ht k, if_neg hk])
  have hCdec : UniformFourierDecayOn (Icc 0 s) c :=
    uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hLowdec : UniformFourierDecayOn (Icc 0 s) low := hCdec.of_multiplier_bound zero_le_one 0 (by
    intro t ht k
    rw [hLow t ht k]
    by_cases hk : k ∈ annularCutoffModes M <;> simp [hk, waveWeight])
  have hC (k : WaveVector) : ContinuousOn (fun t => C t k) (Icc 0 s) :=
    (continuousOn_fullConvection hCdec hCdec hc' hc' k).sub
      (continuousOn_fullConvection hLowdec hCdec hlow' hc' k)
  have hRead := continuousOn_periodicTerminalSectionRead_comp O (fun q : V × ℝ => C (clock q.2)) X
    (fun k _ => (hC k).comp (hTimeC.comp continuous_snd).continuousOn (htime.comp hJv)) hX
  let force (q : V × ℝ) := periodicTerminalAnnularCutoffHigh M scale origin O F center (χ ∘ chart.symm) u (chart q.1, q.2)
  have hForce : ContinuousOn force Jv := by
    have hχv := (hχ.comp continuous_fst).continuousOn (s := Jv)
    have hBtr := spatialTranspose.continuous.comp_continuousOn hBv
    simpa only [force, periodicTerminalAnnularCutoffHigh, Function.comp_apply, chart.symm_apply_apply, B, C, c, low, X, clock] using
      (hχv.smul (hBtr.clm_apply (hRead.const_smul ((scale : ℝ)⁻¹ ^ 2)))).neg
  have hPair : ContinuousOn (fun q : V × ℝ => dotVelocity (complexPacketRealVelocity (Ψ q)) (force q)) Jv :=
    (continuous_dotVelocity continuous_fst continuous_snd).comp_continuousOn
      ((complexPacketRealVelocity.continuous.comp_continuousOn hΨ).prodMk hForce)
  have hPair' : ContinuousOn (Function.uncurry work) (J ×ˢ (univ : Set V)) :=
    hPair.comp continuous_swap.continuousOn (fun _ h => ⟨h.2, h.1⟩)
  have hZero (t : ℝ) (y : V) (_ : t ∈ J) (hy : y ∉ tsupport χ) : work t y = 0 := by
    have hzero := image_eq_zero_of_notMem_tsupport hy
    simp [work, periodicTerminalAnnularCutoffHigh, Function.comp_apply, chart.symm_apply_apply, hzero, dotVelocity]
  refine ⟨continuousOn_integral_of_compact_support hc hPair' hZero, ?_⟩
  intro t ht
  have hCont : Continuous (work t) := by
    apply continuousOn_univ.mp
    exact hPair'.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun y hy => ⟨ht, hy⟩)
  apply hCont.integrable_of_hasCompactSupport
  apply hc.of_isClosed_subset (isClosed_tsupport _)
  exact closure_minimal (fun y hy => by_contra fun h => hy (hZero t y ht h)) (isClosed_tsupport χ)

#print axioms SolvesOn.continuousOn_periodicTerminalAnnularCutoffHigh_work

end NavierStokes
