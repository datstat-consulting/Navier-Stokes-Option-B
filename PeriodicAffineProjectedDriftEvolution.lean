import PeriodicAffineCutoffSourcePairing
import PeriodicAffineProjectedDriftPairing
import PeriodicAffineCutoffSolenoidalWeak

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

set_option maxHeartbeats 12000000 in
/-- The regular cutoff momentum equation tested against a moving,
    band-limited affine-solenoidal field, with Taylor transport transposed
    and both cutoff-divergence and off-band leakage retained. The three
    projected terms remain together inside one time integral. -/
theorem SolvesOn.exists_periodicAffineProjectedDrift_weakEvolution
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    (Φ Φ' : V × ℝ → Space)
    (hΦ : ContinuousOn Φ (tsupport χ ×ˢ Icc a b))
    (hΦ' : ContinuousOn Φ' (tsupport χ ×ˢ Icc a b))
    (hΦderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t)
    (hsol : ∀ t ∈ Icc a b, ∃ w : Packet, ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint w y =
        complexAffineVelocity (Φ (y, t)))
    (v : ℝ → Packet) (hband : ∀ t ∈ Icc a b, v t ∈ packetFourierBand K)
    (hrep : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, v t y = complexAffineVelocity (Φ (y, t)))
    {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hbound : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ D)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ E) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm clock center B u
    let Vcut : Velocity := fun z => χS z.1 • W z
    let cutoffW (t : ℝ) (x : Space) := Vcut (x, t)
    let low (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let q (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let N := periodicAffineLowCutoffNonDriftSource ν M scale origin F center χS u p
    let endpoint (t : ℝ) := ∫ y : V, dotVelocity (Φ (y, t)) (Vcut (chart y, t))
    let rest (t : ℝ) := ∫ y : V, dotVelocity (Φ' (y, t)) (Vcut (chart y, t)) +
      dotVelocity (Φ (y, t)) (N (chart y, t))
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ∃ (f : ℝ → 𝓢(V, C³)) (z : ℝ → Packet),
      (∀ t ∈ Icc a b, (∀ y, f t y = complexAffineVelocity (cutoffW t (chart y))) ∧
        RepresentsFourierSobolev 1 ((f t).toLp 2 vol) (z t)) ∧
      endpoint b - endpoint a = ∫ t in a..b,
        (rest t +
          ⟪(f t).toLp 2 vol, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (v t))))⟫_ℝ +
          ⟪(f t).toLp 2 vol, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (v t)))⟫_ℝ -
          ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t)
            (z t - C (P ((f t).toLp 2 vol)))), v t⟫_ℝ) := by
  classical
  intro clock B χS W Vcut cutoffW low q N endpoint rest
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P
  let J := Icc a b
  let drift (t : ℝ) := ∫ y : V, dotVelocity (Φ (y, t))
    (fderiv ℝ (cutoffW t) (chart y) (χ y • low t (chart y)))
  let original (t : ℝ) := ∫ y : V, dotVelocity (Φ' (y, t)) (Vcut (chart y, t)) +
    dotVelocity (Φ (y, t))
      (periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p (chart y, t))
  have hex (t : ℝ) : ∃ (f : 𝓢(V, C³)) (z : Packet), t ∈ J →
      (∀ y, f y = complexAffineVelocity (cutoffW t (chart y))) ∧
      RepresentsFourierSobolev 1 (f.toLp 2 vol) z ∧
      drift t =
        -⟪f.toLp 2 vol, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (v t))))⟫_ℝ -
         ⟪f.toLp 2 vol, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (v t)))⟫_ℝ +
         ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t) (z - C (P (f.toLp 2 vol)))), v t⟫_ℝ := by
    by_cases ht : t ∈ J
    · obtain ⟨f, z, hf, hz, hpair⟩ := hu.exists_periodicOneForm_projectedDrift_weakPairing
        hK scale center F (hclock ht) χ hχ hc C hC (fun y => Φ (y, t)) (v t)
          (hband t ht) (hrep t ht) hD hE (hbound t ht) (hdiv t ht)
      exact ⟨f, z, fun _ => ⟨hf, hz, hpair⟩⟩
    · exact ⟨0, 0, fun ht' => (ht ht').elim⟩
  choose f z hsel using hex
  refine ⟨f, z, ?_, ?_⟩
  · intro t ht
    exact ⟨(hsel t ht).1, (hsel t ht).2.1⟩
  · have hweak := hu.periodicAffineLowCutoffMomentum_solenoidal_movingTest hν hM hab scale F center
      hclock hchart χ hχ hc Φ Φ' hΦ hΦ' hΦderiv hsol
    change endpoint b - endpoint a = ∫ t in a..b, original t at hweak
    calc
      _ = ∫ t in a..b, original t := hweak
      _ = ∫ t in a..b,
          (rest t +
            ⟪(f t).toLp 2 vol, P (physicalBesselSchwartzDrift 1 le_rfl (q t) (C (P (v t))))⟫_ℝ +
            ⟪(f t).toLp 2 vol, P (schwartzRealL2Multiplier (schwartzDriftDivergence (q t)) (P (v t)))⟫_ℝ -
            ⟪P (physicalBesselSchwartzDrift 1 le_rfl (q t)
              (z t - C (P ((f t).toLp 2 vol)))), v t⟫_ℝ) := by
        apply intervalIntegral.integral_congr
        intro t ht
        have ht' : t ∈ J := by simpa only [J, uIcc_of_le hab.le] using ht
        have hΦt : ContinuousOn (fun y => Φ (y, t)) (tsupport χ) :=
          hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, ht'⟩)
        have hΦ't : ContinuousOn (fun y => Φ' (y, t)) (tsupport χ) :=
          hΦ'.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨hy, ht'⟩)
        obtain ⟨w, hw⟩ := hsol t ht'
        have hsplit := hu.periodicAffineLowCutoffNonDrift_integral_split hν hM hab scale F center
          hclock hchart χ hχ hc (fun y => Φ (y, t)) (fun y => Φ' (y, t)) hΦt hΦ't ht' w hw
        change original t = rest t - drift t at hsplit
        rw [hsplit, (hsel t ht').2.2]
        ring

end NavierStokes
