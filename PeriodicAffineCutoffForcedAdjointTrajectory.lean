import AffineProjectedForcedAdjointTest
import PeriodicAffineProjectedAdjointWeak
import PeriodicAffineCutoffSchwartz
import PeriodicAffineMovingFourier

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 10000000 in
/-- The actual compactly supported one-form has L² snapshots, and its
    pairing with a forced projected adjoint test is continuous and obeys the
    pressure-free weak identity on every terminal subinterval. -/
theorem SolvesOn.exists_periodicAffine_cutoff_projectedForcedAdjoint_trajectory
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b))
    (g : ℝ → Packet) (hg : ContinuousOn g (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t) - g t) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³),
      ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Ψ (y, s)) (Ψ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol]
        (L ((A t).adjoint (z t) - g t) : V → C³)) ∧
      (∀ t ∈ Icc a b, w t ∈ packetFourierBand K) ∧
      (∀ t ∈ Icc a b, HasDerivWithinAt w
        (L ((A t).adjoint (w t)) + L ((A t).adjoint (z t - w t)) - L (g t)) (Icc a b) t) ∧
      ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
      ∀ q ∈ Ioo a b,
        ⟪U b, w b⟫_ℝ - ⟪U q, w q⟫_ℝ =
          ∫ t in q..b, ∫ y,
            (dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
              dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) := by
  classical
  intro L w χS W N Vcut
  obtain ⟨Ψ, Ψ', hΨ, hΨ', htime, hrep, hrep', hsol, hwband, hwevol, hres⟩ :=
    exists_projected_compactBand_forcedAdjoint_test hK hab A hA g hg z hz hband
  have hex (t : ℝ) : ∃ v : Packet, t ∈ Icc a b →
      ∀ᵐ y ∂vol, v y = complexAffineVelocity (Vcut (y, t)) := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨f, hf, _⟩ := hu.exists_periodicOneForm_cutoffSchwartzTransport (M := M)
        scale center F (hclock ht) χ hχ hc
      refine ⟨f.toLp 2 vol, fun _ => ?_⟩
      filter_upwards [f.coeFn_toLp 2 vol] with y hy
      rw [hy, hf y]
    · exact ⟨0, fun h => (ht h).elim⟩
  choose U hU using hex
  have hpair (t : ℝ) (ht : t ∈ Icc a b) :
      ⟪U t, w t⟫_ℝ = ∫ y, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (Vcut (y, t)) := by
    change (⟪U t, w t⟫_ℂ).re = _
    rw [L2.inner_def]
    calc
      _ = ∫ y, (⟪(U t) y, (w t) y⟫_ℂ).re :=
        (integral_re (𝕜 := ℂ) (L2.integrable_inner (U t) (w t))).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hU t ht, hrep t ht] with y hUy hwy
        rw [hUy, ← hwy, re_inner_complexAffineVelocity_left]
        rfl
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hV : ContinuousOn Vcut (univ ×ˢ Icc a b) := by
    apply continuousOn_pi.mpr
    intro i
    have h := hu.continuousOn_periodicAffineLowCutoff_testField scale F center hclock hchart χS hχS.continuous
      univ (fun _ => basis i) continuousOn_const
    change ContinuousOn (fun q : V × ℝ => dotVelocity (basis i) (Vcut q)) _ at h
    simpa [dotVelocity, basis, Pi.single_apply] using h
  let c (t : ℝ) := ∫ y, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (Vcut (y, t))
  let pair (q : ℝ × V) := dotVelocity (complexPacketRealVelocity (Ψ (q.2, q.1))) (Vcut (q.2, q.1))
  have hΨswap : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1)))
      (Icc a b ×ˢ univ) := by
    apply complexPacketRealVelocity.continuous.comp_continuousOn
    exact hΨ.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hVswap : ContinuousOn (fun q : ℝ × V => Vcut (q.2, q.1)) (Icc a b ×ˢ univ) :=
    hV.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩)
  have hpairC : ContinuousOn pair (Icc a b ×ˢ univ) := by
    unfold pair dotVelocity
    exact continuousOn_finset_sum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hΨswap).mul ((continuous_apply i).comp_continuousOn hVswap)
  have hzero (t : ℝ) (y : V) (_ht : t ∈ Icc a b) (hy : y ∉ tsupport χ) : pair (t, y) = 0 := by
    have hχzero : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
    have hcut : Vcut (y, t) = 0 := by
      change χ (chart.symm (chart y)) • W (chart y, t) = 0
      rw [chart.symm_apply_apply, hχzero, zero_smul]
    simp [pair, hcut, dotVelocity]
  have hcPair : ContinuousOn c (Icc a b) :=
    continuousOn_integral_of_compact_support hc hpairC hzero
  have hsolTest : ∀ t ∈ Icc a b, ∃ v : Packet, ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint v y = Ψ (y, t) := by
    intro t ht
    refine ⟨w t, ?_⟩
    rw [hsol t ht (affineFrameInverseTranspose (F t))]
    exact (hrep t ht).symm
  refine ⟨U, Ψ, Ψ', hΨ, hΨ', htime, hU, hrep, hrep', hwband, hwevol, ?_, ?_⟩
  · exact hcPair.congr (fun t ht => hpair t ht)
  · intro q hq
    have hsub : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1.le
    have hΨq : ContinuousOn Ψ (tsupport χ ×ˢ Icc q b) :=
      hΨ.mono (fun v hv => ⟨mem_univ _, hsub hv.2⟩)
    have hΨ'q : ContinuousOn Ψ' (tsupport χ ×ˢ Icc q b) :=
      hΨ'.mono (fun v hv => ⟨mem_univ _, hsub hv.2⟩)
    have htimeq : ∀ y ∈ tsupport χ, ∀ t ∈ Icc q b,
        HasDerivWithinAt (fun s => Ψ (y, s)) (Ψ' (y, t)) (Icc q b) t :=
      fun y _ t ht => (htime y t (hsub ht)).mono hsub
    have hweak := hu.periodicAffineLowCutoffMomentum_complexAdjoint_movingTest hν hM hq.2 scale F center
      (fun t ht => hclock (hsub ht)) (hchart.mono hsub) χ hχ hc Ψ Ψ' hΨq hΨ'q htimeq
      (fun t ht => hsolTest t (hsub ht))
    rw [hpair b ⟨hab.le, le_rfl⟩, hpair q ⟨hq.1.le, hq.2.le⟩]
    exact hweak

end NavierStokes
