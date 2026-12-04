import PeriodicAffineComplexCutoffSourceSplit
import PeriodicAffineComplexProjectedDriftPairing
import PeriodicAffineAdjointDerivativePairing
import PeriodicAffineNonDriftDiffusionSplit

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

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

set_option maxHeartbeats 15000000 in
/-- The actual pressure-free cutoff equation on every terminal subinterval,
    with its complex adjoint derivative and projected Taylor drift
    transposed. The frame-stretch and diffusion terms are isolated, and
    the high-frequency and cutoff tail remains explicit. -/
theorem SolvesOn.exists_periodicAffine_complexDrift_pointwiseBalance
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ E) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun x => χS x.1 • W x
    let cutoffW (t : ℝ) (x : Space) := Vcut (x, t)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let Fprime (t : ℝ) := (scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp
        (F t).toContinuousLinearMap
    let rem := periodicAffineLowCutoffNonDriftRemainder ν M scale origin F center χS u p
    let tail := periodicAffineLowCutoffNonDriftTail ν M scale origin F center χS u p
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³) (f : ℝ → 𝓢(V, C³)) (s : ℝ → Packet),
      ContinuousOn Ψ (univ ×ˢ Icc a b) ∧ ContinuousOn Ψ' (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol] (L ((A t).adjoint (z t)) : V → C³)) ∧
      (∀ t ∈ Icc a b, U t = (f t).toLp 2 vol ∧ RepresentsFourierSobolev 1 (U t) (s t)) ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 2 (U t) (schwartzOrderTwoCoordinate (f t))) ∧
      ContinuousOn (fun t => ⟪U t, w t⟫_ℝ) (Icc a b) ∧
      (∀ t ∈ Icc a b,
        (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) =
          (⟪A t (L (U t)), z t⟫_ℝ +
            ⟪affineFramePacketStretch (F t) (Fprime t) (U t), w t⟫_ℝ +
            ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t))
              (schwartzOrderTwoCoordinate (f t)), w t⟫_ℝ +
            (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))) +
            ⟪U t, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (w t))))⟫_ℝ +
            ⟪U t, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (w t)))⟫_ℝ -
            ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ)) ∧
      ∀ r ∈ Ioo a b,
        ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ = ∫ t in r..b,
          (⟪A t (L (U t)), z t⟫_ℝ +
            ⟪affineFramePacketStretch (F t) (Fprime t) (U t), w t⟫_ℝ +
            ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t))
              (schwartzOrderTwoCoordinate (f t)), w t⟫_ℝ +
            (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))) +
            ⟪U t, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (w t))))⟫_ℝ +
            ⟪U t, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (w t)))⟫_ℝ -
            ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ) := by
  classical
  intro L w clock B χS W Vcut cutoffW q Fprime rem tail N
  let R := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χS u p
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  obtain ⟨U, Ψ, Ψ', hΨ, hΨ', _htime, hU, hrep, hrep', hwband, _hwevol, hcont, hweak⟩ :=
    hu.exists_periodicAffine_cutoff_projectedAdjoint_trajectory hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA z hz hband
  have hex (t : ℝ) : ∃ (f : 𝓢(V, C³)) (s : Packet), t ∈ Icc a b →
      (∀ y, f y = complexAffineVelocity (cutoffW t (chart y))) ∧
      RepresentsFourierSobolev 1 (f.toLp 2 vol) s ∧
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (fderiv ℝ (cutoffW t) (chart y) (χ y • parabolicAffineRemainderDrift scale (F t)
          (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t) (chart y)))) =
        -⟪f.toLp 2 vol, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (w t))))⟫_ℝ -
         ⟪f.toLp 2 vol, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (w t)))⟫_ℝ +
         ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s - C (P (f.toLp 2 vol)))), w t⟫_ℝ := by
    by_cases ht : t ∈ Icc a b
    · obtain ⟨f, s, hf, hs, hp⟩ := hu.exists_periodicOneForm_complexProjectedDrift_weakPairing
        hK scale center F (hclock ht) χ hχ hc C hC (fun y => Ψ (y, t)) (w t)
        (hwband t ht) (hrep t ht).symm hD hE (hbound t ht) (hdiv t ht)
      exact ⟨f, s, fun _ => ⟨hf, hs, hp⟩⟩
    · exact ⟨0, 0, fun ht' => (ht ht').elim⟩
  choose f s hsel using hex
  have hUeq (t : ℝ) (ht : t ∈ Icc a b) : U t = (f t).toLp 2 vol := by
    apply Lp.ext
    filter_upwards [hU t ht, (f t).coeFn_toLp 2 vol] with y hUy hfy
    rw [hUy, hfy, (hsel t ht).1 y]
  have hpoint (t : ℝ) (ht' : t ∈ Icc a b) :
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t))) =
        (⟪A t (L (U t)), z t⟫_ℝ +
            ⟪affineFramePacketStretch (F t) (Fprime t) (U t), w t⟫_ℝ +
            ⟪ν • affinePhysicalMetricDiffusion (affineEuclideanFrame (F t))
              (schwartzOrderTwoCoordinate (f t)), w t⟫_ℝ +
            (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (tail (chart y, t))) +
            ⟪U t, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (w t))))⟫_ℝ +
            ⟪U t, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (w t)))⟫_ℝ -
            ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (s t - C (P (U t)))), w t⟫_ℝ) := by
    have hΨt : ContinuousOn (fun y => Ψ (y, t)) (tsupport χ) :=
      hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht'⟩)
    have hΨ't : ContinuousOn (fun y => Ψ' (y, t)) (tsupport χ) :=
      hΨ'.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht'⟩)
    have hsol : ∀ᵐ y ∂vol, (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint (w t) y = Ψ (y, t) := by
      have hfixed : affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (w t) = w t :=
        affinePhysicalLeray_idempotent (ContinuousLinearEquiv.refl ℂ C³) (z t)
      rw [affinePhysicalLeray_adjoint_eq_self_of_euclidean _ _ hfixed]
      exact (hrep t ht').symm
    obtain ⟨hrest, hsplit⟩ := hu.periodicAffineLowCutoffComplexNonDrift_integral_split
      hν hM hab scale F center hclock hchart χ hχ hc (fun y => Ψ (y, t)) (fun y => Ψ' (y, t))
      hΨt hΨ't ht' (w t) hsol
    have hder := periodicAffine_cutoff_adjointDerivative_pairing (U t) (z t) (A t)
      (fun y => Vcut (chart y, t)) (fun y => Ψ' (y, t)) (hU t ht') (hrep' t ht')
    have hderInt := periodicAffine_cutoff_adjointDerivative_integrable (U t) (z t) (A t)
      (fun y => Vcut (chart y, t)) (fun y => Ψ' (y, t)) (hU t ht') (hrep' t ht')
    change Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) at hrest
    have hrestOnly : Integrable (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) := by
      have h := hrest.sub hderInt
      have heq : (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
          dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) -
          (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t))) =
          (fun y : V => dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) := by
        funext y
        dsimp only [Pi.sub_apply]
        abel
      rw [heq] at h
      exact h
    have hrestSplit := integral_add hderInt hrestOnly
    have hstretch := periodicAffine_complexNonDrift_stretch_split ν M scale origin t F center χS u p
      (U t) (w t) (fun y => Ψ (y, t)) (hU t ht') (hrep t ht').symm hrestOnly
    obtain ⟨f₂, z₂, _hUeq₂, hrep₂, _htailInt, hdiffsplit⟩ :=
      hu.exists_periodicAffine_complexNonDrift_diffusion_split (M := M) scale F center (hclock ht')
        χ hχ hc (U t) (w t) (fun y => Ψ (y, t)) (hU t ht') (hrep t ht').symm hstretch.1
    have hcoord : RepresentsFourierSobolev 2 (U t) (schwartzOrderTwoCoordinate (f t)) := by
      rw [hUeq t ht']
      exact schwartz_represents_orderTwoBesselCoordinate (f t)
    have hz₂eq : z₂ = schwartzOrderTwoCoordinate (f t) := hrep₂.unique hcoord
    rw [hz₂eq] at hdiffsplit
    have hdrift := (hsel t ht').2.2
    rw [← hUeq t ht'] at hdrift
    change (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p (chart y, t))) =
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
        dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (R (chart y, t))) -
      ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (fderiv ℝ (cutoffW t) (chart y) (χ y • parabolicAffineRemainderDrift scale (F t)
          (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t) (chart y))) at hsplit
    change (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (chart y, t)) +
      dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p (chart y, t))) = _
    rw [hsplit, hrestSplit, hder, hstretch.2, hdiffsplit, hdrift]
    ring
  refine ⟨U, Ψ, Ψ', f, s, hΨ, hΨ', hU, hrep, hrep', ?_, ?_, hcont, hpoint, ?_⟩
  · intro t ht
    exact ⟨hUeq t ht, by rw [hUeq t ht]; exact (hsel t ht).2.1⟩
  · intro t ht
    rw [hUeq t ht]
    exact schwartz_represents_orderTwoBesselCoordinate (f t)
  · intro r hr
    rw [hweak r hr]
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc a b := (Icc_subset_Icc_left hr.1.le)
      (by simpa only [uIcc_of_le hr.2.le] using ht)
    exact hpoint t ht'

end NavierStokes
