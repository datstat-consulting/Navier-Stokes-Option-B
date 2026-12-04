import PeriodicRecordedAffineAnnularCutoffPacketMomentum
import AffineProjectedAdjointContinuumTest
import AffinePeriodicFrameRegularity
import PeriodicLowFrequencyCenterContinuity
import PeriodicAffineComplexPressureTest
import CompactChartIntegrable

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem continuousOn_dotVelocity_terminal {J : Set (V × ℝ)} {f g : V × ℝ → Space}
    (hf : ContinuousOn f J) (hg : ContinuousOn g J) :
    ContinuousOn (fun q => dotVelocity (f q) (g q)) J := by
  exact continuousOn_finset_sum Finset.univ fun i _ =>
    ((continuous_apply i).comp_continuousOn hf).mul ((continuous_apply i).comp_continuousOn hg)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6800000 in
/-- The actual compact-band adjoint tests the annular cutoff momentum.
    Its equality holds on each terminal subinterval of the same chart. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_rawAdjoint_trajectory
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center B (periodicTerminalAnnularForward O u)
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    let clock := physicalTime scale origin
    let σ := (scale : ℝ)⁻¹ ^ 2
    let low (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let F' (t : ℝ) := σ • (fderiv ℝ (low t) (center t)).comp (F t).toContinuousLinearMap
    let center' (t : ℝ) := σ • low t (center t)
    let B' (t : ℝ) := (scale : ℝ)⁻¹ • F' t
    let R := periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' low χS u
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³),
      ContinuousOn U (Icc a b) ∧ ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t)) : V → C³)) ∧
      (∀ t ∈ Icc a b, ∀ D : C³ ≃L[ℂ] C³, (affinePhysicalLeray D).adjoint (w t) = w t) ∧
      (∀ t ∈ Icc a b, Integrable (fun y : V =>
        dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t)))) ∧
      ContinuousOn (fun t => ∫ y : V,
        dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) (Icc a b) ∧
      ∀ q ∈ Icc a b,
        ⟪U b, w b⟫_ℝ - ⟪U q, w q⟫_ℝ =
          ∫ t in q..b, ∫ y,
            (dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
              dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) := by
  intro L w B χS W Vcut clock σ low F' center' B' R
  let J := Icc a b
  let Kχ := tsupport χ
  let s := clock b
  have hb : b ∈ J := ⟨hab.le, le_rfl⟩
  have hs : s < T := (hclock hb).2
  have hMap : MapsTo clock J (Icc 0 s) := fun t ht =>
    ⟨(hclock ht).1, physicalTime_monotone scale origin ht.2⟩
  obtain ⟨hFderiv, hF, _, _, _⟩ :=
    hu.periodicLowFrequencyChart_frame_regularity hν.le hM hab.le scale center F hclock hchart
  have hcenter : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hBderiv (t : ℝ) (ht : t ∈ J) :
      HasDerivWithinAt (fun t => (B t).toContinuousLinearMap) (B' t) J t := by
    simpa only [B, parabolicFrame_toCLM] using (hFderiv t ht).const_smul ((scale : ℝ)⁻¹)
  let Jv := (univ : Set V) ×ˢ J
  obtain ⟨hVcont, hRcont⟩ :=
    hu.continuousOn_periodicTerminalAnnular_cutoff_momentum_fields
      hν hM hab scale O F center hclock hchart χ hχ.continuous
  obtain ⟨Ψ, Ψ', hΨ, hΨ', hDerivative, hRep, hRep', hSol, _, _, _⟩ :=
    exists_projected_compactBand_adjoint_test hK hab A hA z hz hband
  obtain ⟨_, U, hU, hRawRep⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_L2 hab.le scale O χ hχ.continuous hc center F hclock hcenter hF
  have hUrep (t : ℝ) (ht : t ∈ J) : ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t)) := by
    filter_upwards [hRawRep t ht] with y hy
    simpa only [Vcut, χS, chart.symm_apply_apply, W, B, affineOneForm, affineSpacetime,
      parabolicFrame_apply, parabolicFrame_toCLM, map_smul, ContinuousLinearMap.smul_apply,
      periodicTerminalAnnularForward, affinePosition] using hy
  let Φ (q : V × ℝ) := complexPacketRealVelocity (Ψ q)
  let Φ' (q : V × ℝ) := complexPacketRealVelocity (Ψ' q)
  let d (q : V × ℝ) := dotVelocity (Φ q) (Vcut q)
  let g (q : V × ℝ) := dotVelocity (Φ' q) (Vcut q) + dotVelocity (Φ q) (R (chart q.1, q.2))
  have hΦ : ContinuousOn Φ Jv := complexPacketRealVelocity.continuous.comp_continuousOn hΨ
  have hΦ' : ContinuousOn Φ' Jv := complexPacketRealVelocity.continuous.comp_continuousOn hΨ'
  have hd : ContinuousOn d Jv := continuousOn_dotVelocity_terminal hΦ hVcont
  have hg : ContinuousOn g Jv :=
    (continuousOn_dotVelocity_terminal hΦ' hVcont).add (continuousOn_dotVelocity_terminal hΦ hRcont)
  have hZero (y : V) (hy : y ∉ Kχ) : χS (chart y) = 0 := by
    have hz : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    change χ (chart.symm (chart y)) = 0
    rw [chart.symm_apply_apply, hz]
  have hZeroD (y : V) (hy : y ∉ Kχ) (t : ℝ) : d (y, t) = 0 := by
    simp only [d, Vcut, hZero y hy, zero_smul, dotVelocity, Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  have hZeroG (y : V) (hy : y ∉ Kχ) (t : ℝ) : g (y, t) = 0 := by
    simp only [g, Vcut, R, periodicTerminalAnnularCutoffSplitSource, hZero y hy, zero_smul,
      dotVelocity, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hGint (t : ℝ) (ht : t ∈ J) : Integrable (fun y : V => g (y, t)) :=
    integrable_of_compact_continuousOn_zero_off hc
      (hg.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ y, ht⟩))
      (fun y hy => hZeroG y hy t)
  have hWorkCont : ContinuousOn (fun t => ∫ y : V, g (y, t)) J := by
    have hg' : ContinuousOn (fun q : ℝ × V => g (q.2, q.1)) (J ×ˢ univ) :=
      hg.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩)
    exact continuousOn_integral_of_compact_support hc hg' (fun t y _ hy => hZeroG y hy t)
  have hPair (t : ℝ) (ht : t ∈ J) : ⟪U t, w t⟫_ℝ = ∫ y, d (y, t) := by
    change (⟪U t, w t⟫_ℂ).re = _
    rw [L2.inner_def]
    calc
      _ = ∫ y, (⟪U t y, w t y⟫_ℂ).re :=
        (integral_re (𝕜 := ℂ) (L2.integrable_inner (U t) (w t))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hUrep t ht, hRep t ht] with y hy hy'
        rw [hy, ← hy', re_inner_complexAffineVelocity_left]
        rfl
  refine ⟨U, Ψ, Ψ', hU, hΨ, hΨ', hUrep, hRep, hRep', hSol, hGint, hWorkCont, ?_⟩
  intro q hq
  have hSub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1
  have hProduct : Kχ ×ˢ Icc q b ⊆ Jv := fun _ hx => ⟨mem_univ _, hSub hx.2⟩
  have hWeak := hu.periodicTerminalAnnularCutoff_movingTest hν hq.2 hs O clock B center center'
    B' low (fun _ ht => hMap (hSub ht))
    (fun t _ => (physicalTime_hasDerivAt scale origin t).hasDerivWithinAt)
    (fun t ht => ((hchart t (hSub ht)).1).mono hSub)
    (fun t ht => (hBderiv t (hSub ht)).mono hSub) χ hc Φ Φ'
    (fun y _ t ht => (complexPacketRealVelocity.hasFDerivAt.comp_hasDerivWithinAt t
      (hDerivative y t (hSub ht))).mono hSub) (hd.mono hProduct) (hg.mono hProduct)
  change (∫ y in Kχ, d (y, b)) - (∫ y in Kχ, d (y, q)) = ∫ t in q..b, ∫ y in Kχ, g (y, t) at hWeak
  have hCutD (t : ℝ) : (∫ y in Kχ, d (y, t)) = ∫ y, d (y, t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hZeroD y hy t)
  have hCutG (t : ℝ) : (∫ y in Kχ, g (y, t)) = ∫ y, g (y, t) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => hZeroG y hy t)
  rw [hCutD, hCutD] at hWeak
  rw [hPair b hb, hPair q hq, hWeak]
  exact intervalIntegral.integral_congr fun t _ => hCutG t

#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_rawAdjoint_trajectory

end NavierStokes
