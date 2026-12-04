import PeriodicRecordedAffineAnnularAdjointMovingBalance
import PeriodicRecordedAffineAnnularAdjointSliceBalance
import PeriodicRecordedAffineAnnularHighWorkContinuity
import PeriodicRecordedAffineAnnularLowContinuity
import PeriodicRecordedAffineAnnularShellContinuity
import PeriodicRecordedAffineAnnularShellPayment
import AffineMetricLeakageOffBandBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "chart" => (EuclideanSpace.equiv (Fin 3) ℝ)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ _
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem annular_integral_force_sum {a b : ℝ} {f g h k : ℝ → ℝ}
    (hf : IntervalIntegrable f volume a b) (hg : IntervalIntegrable g volume a b)
    (hh : IntervalIntegrable h volume a b) (hk : IntervalIntegrable k volume a b) :
    (∫ t in a..b, ((g t + f t) + k t) + h t) =
      (∫ t in a..b, f t) + (∫ t in a..b, g t) + ((∫ t in a..b, h t) + ∫ t in a..b, k t) := by
  rw [intervalIntegral.integral_add ((hg.add hf).add hk) hh,
    intervalIntegral.integral_add (hg.add hf) hk, intervalIntegral.integral_add hg hf]
  ring

private theorem annularMetricLeakageTrace_at
    (P C : Packet →L[ℝ] Packet) (G S D : ℝ → Packet →L[ℝ] Packet)
    (U w : ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (s : Packet) (t : ℝ) :
    affineMetricLeakageFamilyTrace P C (fun _ => G t) (fun _ => S t) (fun _ => D t)
      (fun _ => U t) (fun _ => s) (fun (_ : Unit) _ => w t) (fun _ => ρ t) () t =
      affineMetricLeakageFamilyTrace P C G S D U (fun _ => s) (fun (_ : Unit) => w) ρ () t := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- On the actual preprojected annular trajectory, the last-lower work is the
    signed high force, the projected cutoff shell, the five metric terms,
    and the low-frequency projection commutator. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance_with_driftCutoff
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {Dcap Ecap : ℝ} (hDcap : 0 ≤ Dcap) (hEcap : 0 ≤ Ecap)
    (hρ : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ Dcap)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ Ecap)
    (Dop : ℝ → Packet →L[ℝ] Packet)
    (hDop : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (hformula : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∀ t ∈ Icc a b, (A t).adjoint (z t) = Dop t (z t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
              (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P (z t)))) +
          (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t)
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P (z t))))))) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ ((chart).symm x)
    let ζS (x : Space) := ζ ((chart).symm x)
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let Vcut : Velocity := fun x => χS x.1 • W x
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients ζ hζ hζc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp (F t).toContinuousLinearMap)
    let D (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    ∃ (U : ℝ → Packet) (Ψ : V × ℝ → C³) (s : ℝ → Packet),
      ContinuousOn U (Icc a b) ∧ ContinuousOn Ψ (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) ∧
      let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t))
      let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u (chart y, t))
      let low (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
      let leak := affineMetricLeakageFamilyTrace P C G S D U s (fun (_ : Unit) => w) ρ ()
      ContinuousOn high (Icc a b) ∧ ContinuousOn shell (Icc a b) ∧ ContinuousOn low (Icc a b) ∧
      ContinuousOn leak (Icc a b) ∧
      (∀ t ∈ Icc a b, |leak t| ≤
        (((‖S t‖ + ‖D t‖) * (1 + 3 * ‖G t‖)) + 2 * ((9 * (2 * Real.pi) * Dcap) * ‖C‖ + Ecap)) *
          ‖w t‖ * ‖U t‖) ∧
      ∀ r ∈ Icc a b, ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ =
        (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ((∫ t in r..b, leak t) + ∫ t in r..b, low t) := by
  classical
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L w G clock B χS ζS W Vcut ρ S D
  let J := Icc a b
  obtain ⟨U, Ψ, Ψ', hUcon, hΨ, _, hU, hRep, hRep', hRaw, hBalance⟩ :=
    hu.exists_periodicTerminalAnnular_cutoff_projectedAdjoint_trajectory hK hν hM hab scale O F center
      hclock hchart χ hχ hc A hA z hz hband
  let work (H : Spacetime → Space) (t : ℝ) (y : V) :=
    dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (H (chart y, t))
  let sh := periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u
  let hi := periodicTerminalAnnularCutoffHigh M scale origin O F center χS u
  let lo := periodicTerminalAnnularCutoffLowError M scale origin O F center χS u
  let raw (t : ℝ) := periodicTerminalAnnularCutoffNonPressurePairing ν M scale origin O F center χ u
    (fun y => Ψ (y, t)) (fun y => Ψ' (y, t)) t
  let shell (t : ℝ) := ∫ y : V, work sh t y
  let high (t : ℝ) := ∫ y : V, work hi t y
  let low (t : ℝ) := ∫ y : V, work lo t y
  have hCenter : ContinuousOn center J := fun t ht => (hchart t ht).1.continuousWithinAt
  have hF : ContinuousOn (fun t => (F t).toContinuousLinearMap) J :=
    fun t ht => (hchart t ht).2.continuousWithinAt
  obtain ⟨hSh, hShInt⟩ := hu.continuousOn_periodicTerminalAnnular_shellSource_work_with_driftCutoff hν.le hM hab.le
    scale O F center hclock hchart χ hχ hc ζ hζ.continuous Ψ hΨ
  obtain ⟨hLoInt, hLo⟩ := hu.integrable_terminalAnnularCutoffLowError_pairing (M := M) hab.le
    scale O F center hclock hF hCenter χ hχ.continuous hc Ψ hΨ
  obtain ⟨hHi, hHiInt⟩ := hu.continuousOn_periodicTerminalAnnularCutoffHigh_work (M := M) hab.le
    scale O F center hclock hF hCenter χ hχ.continuous hc Ψ hΨ
  have hDotAdd (H₁ H₂ : Spacetime → Space) (t : ℝ) (y : V) :
      work (fun q => H₁ q + H₂ q) t y = work H₁ t y + work H₂ t y := by
    simp only [work, dotVelocity, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hJoin (t : ℝ) (ht : t ∈ J) :
      Integrable (fun y => work (fun q => sh q + hi q + lo q) t y) ∧
      (∫ y : V, work (fun q => sh q + hi q + lo q) t y) = shell t + high t + low t := by
    have hA : Integrable (fun y : V => work sh t y) := hShInt t ht
    have hB : Integrable (fun y : V => work hi t y) := hHiInt t ht
    have hC : Integrable (fun y : V => work lo t y) := hLoInt t ht
    have hEq : (fun y : V => work (fun q => sh q + hi q + lo q) t y) =
        fun y : V => (work sh t y + work hi t y) + work lo t y := by
      funext y
      exact (hDotAdd (fun q => sh q + hi q) lo t y).trans
        (congrArg (fun x : ℝ => x + work lo t y) (hDotAdd sh hi t y))
    rw [hEq]
    have hAB : Integrable (fun y : V => work sh t y + work hi t y) := hA.add hB
    refine ⟨hAB.add hC, ?_⟩
    rw [integral_add hAB hC, integral_add hA hB]
  let leakage (s : ℝ → Packet) := affineMetricLeakageFamilyTrace P C G S D U s (fun (_ : Unit) => w) ρ ()
  have hEach (t : ℝ) (ht : t ∈ J) : ∃ s : Packet,
      RepresentsFourierSobolev 1 (U t) s ∧
      raw t = shell t + high t + low t + leakage (fun _ => s) t := by
    have hTail := (hJoin t ht).1
    obtain ⟨s, s₂, hs, hs₂, hSlice⟩ := periodicTerminalAnnular_cutoffAdjoint_uncancelled_slice_with_driftCutoff
      hK ν M origin t scale O F center u χ hχ hc ζ hζ hζc (A t) C (U t) (z t)
      (fun y => Ψ (y, t)) (fun y => Ψ' (y, t)) (hband t ht) (hU t ht) (hRep t ht) (hRep' t ht) hTail
    refine ⟨s, hs, ?_⟩
    let lin := annularProjectedLinearWork (affineEuclideanFrame (F t)) ν (A t) (S t) (D t) (U t) s₂ (z t) -
      annularOffBandDriftWork P C (ρ t) (U t) s (z t)
    have hRaw : raw t = shell t + high t + low t + lin :=
      hSlice.trans (congrArg (fun x : ℝ => x + lin) (hJoin t ht).2)
    have hCancellation := annularProjectedLinearWork_sub_off_eq_metricLeakage hK.isClosed.measurableSet
      (affineEuclideanFrame (F t)) ν (affineFrameInverseTranspose (F t)) (A t) (Dop t) (S t) (D t) C
      (hDop t ht) (U t) s s₂ (z t) hs₂ (hband t ht) (ρ t) t (hformula t ht)
    have hMetric := annularMetricLeakageTrace_at P C G S D U w ρ s t
    exact hRaw.trans (congrArg (fun x : ℝ => shell t + high t + low t + x) (hCancellation.trans hMetric))
  choose sc hsc hEq using hEach
  let s (t : ℝ) := if ht : t ∈ J then sc t ht else 0
  let leak := leakage s
  have hs (t : ℝ) (ht : t ∈ J) : RepresentsFourierSobolev 1 (U t) (s t) := by
    simpa only [s, dif_pos ht] using hsc t ht
  have hPoint (t : ℝ) (ht : t ∈ J) : raw t = shell t + high t + low t + leak t := by
    have h := hEq t ht
    have hsEq : leakage (fun _ => sc t ht) t = leak t := by
      simp only [leak, leakage, affineMetricLeakageFamilyTrace, s, dif_pos ht]
    exact h.trans (congrArg (fun l : ℝ => shell t + high t + low t + l) hsEq)
  have hRawC : ContinuousOn raw J := hRaw
  have hShellC : ContinuousOn shell J := hSh
  have hHighC : ContinuousOn high J := hHi
  have hLowC : ContinuousOn low J := hLo
  have hLeakC : ContinuousOn leak J := by
    apply (hRawC.sub ((hShellC.add hHighC).add hLowC)).congr
    intro t ht
    change leak t = raw t - (shell t + high t + low t)
    linarith only [hPoint t ht]
  have hLeakBound (t : ℝ) (ht : t ∈ J) : |leak t| ≤
      (((‖S t‖ + ‖D t‖) * (1 + 3 * ‖G t‖)) + 2 * ((9 * (2 * Real.pi) * Dcap) * ‖C‖ + Ecap)) *
        ‖w t‖ * ‖U t‖ :=
    affineMetricLeakageFamilyTrace_le_cutoff_norm hK C hC G S D U s (fun (_ : Unit) => w) ρ () t
      hDcap hEcap (hρ t ht) (hdiv t ht) (hs t ht) (affinePhysicalLeray_mem_packetFourierBand _ K (hband t ht))
  refine ⟨U, Ψ, s, hUcon, hΨ, hU, hRep, hs, hHighC, hShellC, hLowC, hLeakC, hLeakBound, ?_⟩
  intro r hr
  have hSub : Icc r b ⊆ J := Icc_subset_Icc_left hr.1
  have hi : IntervalIntegrable high volume r b := (hHighC.mono hSub).intervalIntegrable_of_Icc hr.2
  have hj : IntervalIntegrable shell volume r b := (hShellC.mono hSub).intervalIntegrable_of_Icc hr.2
  have hk : IntervalIntegrable leak volume r b := (hLeakC.mono hSub).intervalIntegrable_of_Icc hr.2
  have hl : IntervalIntegrable low volume r b := (hLowC.mono hSub).intervalIntegrable_of_Icc hr.2
  calc
    _ = ∫ t in r..b, raw t := hBalance r hr
    _ = ∫ t in r..b, ((shell t + high t) + low t) + leak t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact hPoint t (hSub (by simpa only [uIcc_of_le hr.2] using ht))
    _ = _ := annular_integral_force_sum hi hj hk hl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- On the actual preprojected annular trajectory, the last-lower work is the
    signed high force, the projected cutoff shell, the five metric terms,
    and the low-frequency projection commutator. -/
theorem SolvesOn.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance
    {K : Set V} (hK : IsCompact K) {T ν M origin a b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a < b) (scale : ℝˣ)
    (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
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
    {Dcap Ecap : ℝ} (hDcap : 0 ≤ Dcap) (hEcap : 0 ≤ Ecap)
    (hρ : ∀ t ∈ Icc a b, ∀ i y,
      |periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t)) i y| ≤ Dcap)
    (hdiv : ∀ t ∈ Icc a b, ∀ y,
      |schwartzDriftDivergence (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
        (fun x => u (x, physicalTime scale origin t))) y| ≤ Ecap)
    (Dop : ℝ → Packet →L[ℝ] Packet)
    (hDop : ∀ t ∈ Icc a b, ∀ v ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
      (𝓕 (Dop t v) : Packet) ξ =
        ((ν * (-affineMetricDiffusionSymbol (affineEuclideanFrame (F t)) ξ) : ℝ) : ℂ) • (𝓕 v : Packet) ξ)
    (hformula : letI : CompleteSpace (packetFourierBand K) :=
        (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
      let P := (packetFourierBand K).starProjection
      let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
      ∀ t ∈ Icc a b, (A t).adjoint (z t) = Dop t (z t) + P (L
        (-(affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
              (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
                (center t)).comp (F t).toContinuousLinearMap)).adjoint (L (P (z t)))) +
          (affinePhysicalLeray (affineFrameInverseTranspose (F t))).adjoint
            ((affineCompactBandDrift hK C (periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
              (fun x => u (x, physicalTime scale origin t)))).adjoint (L (P (z t))))))) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let G (t : ℝ) := affinePhysicalLeray (affineFrameInverseTranspose (F t))
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS (x : Space) := χ ((chart).symm x)
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let Vcut : Velocity := fun x => χS x.1 • W x
    let ρ (t : ℝ) := periodicLowCutoffTaylorCoefficients χ hχ hc scale M (F t) (center t)
      (fun x => u (x, clock t))
    let S (t : ℝ) := affineFramePacketStretch (F t) ((scale : ℝ)⁻¹ ^ 2 •
      (fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)).comp (F t).toContinuousLinearMap)
    let D (t : ℝ) := affineCompactBandDrift hK C (ρ t)
    ∃ (U : ℝ → Packet) (Ψ : V × ℝ → C³) (s : ℝ → Packet),
      ContinuousOn U (Icc a b) ∧ ContinuousOn Ψ (univ ×ˢ Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (chart y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) ∧
      let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t))
      let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffShellSource ν M scale origin O F center χS u (chart y, t))
      let low (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
        (periodicTerminalAnnularCutoffLowError M scale origin O F center χS u (chart y, t))
      let leak := affineMetricLeakageFamilyTrace P C G S D U s (fun (_ : Unit) => w) ρ ()
      ContinuousOn high (Icc a b) ∧ ContinuousOn shell (Icc a b) ∧ ContinuousOn low (Icc a b) ∧
      ContinuousOn leak (Icc a b) ∧
      (∀ t ∈ Icc a b, |leak t| ≤
        (((‖S t‖ + ‖D t‖) * (1 + 3 * ‖G t‖)) + 2 * ((9 * (2 * Real.pi) * Dcap) * ‖C‖ + Ecap)) *
          ‖w t‖ * ‖U t‖) ∧
      ∀ r ∈ Icc a b, ⟪U b, w b⟫_ℝ - ⟪U r, w r⟫_ℝ =
        (∫ t in r..b, high t) + (∫ t in r..b, shell t) + ((∫ t in r..b, leak t) + ∫ t in r..b, low t) := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P L w G clock B χS W Vcut ρ S D
  exact hu.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance_with_driftCutoff hK hν hM hab scale
    O F center hclock hchart χ hχ hc χ hχ hc A hA z hz hband C hC hDcap hEcap hρ hdiv Dop hDop hformula

#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance_with_driftCutoff
#print axioms SolvesOn.exists_periodicTerminalAnnular_cutoff_adjoint_work_balance

end NavierStokes
