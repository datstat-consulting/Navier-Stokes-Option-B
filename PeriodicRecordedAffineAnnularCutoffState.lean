import PeriodicRecordedAffineAnnularMovingTest
import CompactSupportL2PacketConstruction
import AffineCutoffGradientProduct

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2500000 in
/-- A finite physical Fourier section is jointly continuous along a
    continuous chart whenever the selected coefficients are continuous. -/
theorem continuousOn_periodicTerminalSectionRead_comp {X : Type*} [TopologicalSpace X] {J : Set X}
    (O : Finset WaveVector) (c : X → WaveVector → ComplexVelocity) (x : X → Space)
    (hc : ∀ k ∈ O, ContinuousOn (fun q => c q k) J) (hx : ContinuousOn x J) :
    ContinuousOn (fun q => periodicTerminalSectionRead O (c q) (x q)) J := by
  apply continuousOn_pi.mpr
  intro i
  apply Complex.continuous_re.comp_continuousOn
  exact continuousOn_finset_sum _ fun k hk =>
    (((continuous_apply i).comp_continuousOn (hc k hk)).mul
      ((smooth_modeCharacter k).continuous.comp_continuousOn hx))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
/-- The actual preprojected cutoff one-form gives a continuous spatial
    Hilbert path on each regular normalized interval. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_L2
    {T ν origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hab : a ≤ b) (scale : ℝˣ)
    (O : Finset WaveVector) (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hcenter : ContinuousOn center (Icc a b))
    (hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b)) :
    let field (t : ℝ) (y : V) := χ y • ((scale : ℝ)⁻¹ • spatialTranspose (F t).toContinuousLinearMap
      (periodicTerminalAnnularVelocity O (fun x => u (x, physicalTime scale origin t))
        (affinePosition (scale : ℝ) (center t) (F t) (chart y))))
    ContinuousOn (fun z : ℝ × V => field z.1 z.2) (Icc a b ×ˢ univ) ∧
    ∃ U : ℝ → Packet, ContinuousOn U (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ᵐ y ∂(volume : Measure V), U t y = complexAffineVelocity (field t y) := by
  intro field
  let J := Icc a b ×ˢ (univ : Set V)
  let clock := physicalTime scale origin
  let s := clock b
  have hs : s < T := (hclock ⟨hab, le_rfl⟩).2
  have hmap : MapsTo clock (Icc a b) (Icc 0 s) := fun t ht =>
    ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hClock : Continuous clock := continuous_iff_continuousAt.mpr fun t =>
    (physicalTime_hasDerivAt scale origin t).continuousAt
  have hTime : ContinuousOn (fun z : ℝ × V => clock z.1) J := (hClock.comp continuous_fst).continuousOn
  have hF' : ContinuousOn (fun z : ℝ × V => (F z.1).toContinuousLinearMap) J :=
    hF.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hc' : ContinuousOn (fun z : ℝ × V => center z.1) J :=
    hcenter.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hX : ContinuousOn (fun z : ℝ × V => affinePosition (scale : ℝ) (center z.1) (F z.1) (chart z.2)) J :=
    (continuousOn_const.smul (hF'.clm_apply (chart.continuous.comp continuous_snd).continuousOn)).add hc'
  have hv : ContinuousOn (fun z : ℝ × V => periodicTerminalAnnularVelocity O (fun x => u (x, clock z.1))
      (affinePosition (scale : ℝ) (center z.1) (F z.1) (chart z.2))) J := by
    exact continuousOn_periodicTerminalSectionRead_comp O
      (fun z : ℝ × V => velocityFourierCoeff (fun x => u (x, clock z.1))) _
      (fun k _ => (hu.continuousOn_velocityFourierCoeff hs k).comp hTime (fun z hz => hmap hz.1)) hX
  have hField : ContinuousOn (fun z : ℝ × V => field z.1 z.2) J :=
    ((hχ.comp continuous_snd).continuousOn).smul
      (continuousOn_const.smul ((spatialTranspose.continuous.comp_continuousOn hF').clm_apply hv))
  refine ⟨hField, exists_continuous_packet_of_joint_continuous_compactSupport χ hc
    (fun z => complexAffineVelocity (field z.1 z.2)) (complexAffineVelocityCLM.continuous.comp_continuousOn hField) ?_⟩
  intro t _ y hy
  change complexAffineVelocityCLM (field t y) = 0
  have hzero : field t y = 0 := by simp only [field, image_eq_zero_of_notMem_tsupport hy, zero_smul]
  rw [hzero, map_zero]

#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_L2

end NavierStokes
