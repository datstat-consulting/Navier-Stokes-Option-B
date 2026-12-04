import AffineAnnularSymbolDerivative
import PeriodicRecordedAffineWeightedAnnularMovingMask

open MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 3200 in
/-- The complementary outer annular packet on the actual weighted path
    has the material rate obtained by differentiating the transported
    Fourier symbol and the already differentiated masked packet. -/
theorem SolvesOn.exists_periodicSampledAnnular_collar_materialDerivative
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (hvol : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (O : Finset WaveVector) (m : V → ℝ) (hm : ContDiff ℝ 1 m)
    (χ : V → ℝ) (hχ : ContDiff ℝ 1 χ) (hc : HasCompactSupport χ)
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (p : 𝓢(V, ℂ)) (hp : HasCompactSupport (⇑p)) (U : ℝ → Packet) :
    let J := Icc a b
    let E (t : ℝ) := F (projIcc a b hab t)
    let A (t : ℝ) := affineEuclideanFrame (E t)
    let D (t : ℝ) := affineFrameInverseTranspose (E t)
    let hdet (t : ℝ) : LinearMap.det (A t).toLinearEquiv.toLinearMap = 1 :=
      (det_affineEuclideanFrame_eq _).trans (hvol _ (projIcc a b hab t).property)
    let pull (t : ℝ) := affinePacketCovectorPullback (A t).symm
      (affine_frame_det_symm_eq_one _ (hdet t)) (D t).symm
    let push (t : ℝ) := affinePacketCovectorPullback (A t) (hdet t) (D t)
    let W (t : ℝ) := transportedAffineProjectedShortTimeAntiWick (A t) (hdet t) (D t) n ψ hψ (U t)
    let d (t : ℝ) := WeightedAnnularCutoffChart.ofSampledSymbol ν M scale origin t F center O m χ u
    let A' (t : ℝ) := chart.symm.toContinuousLinearMap.comp
      (((d t).frameRate t).comp chart.toContinuousLinearMap)
    let rate (t : ℝ) := schwartzAffineAnnularTransportSymbol ((A t).symm.toContinuousLinearMap.comp (A' t)) p
    (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity ((d t).slice (chart y))) →
    ∃ dU : ℝ → Packet, ContinuousOn dU J ∧ ∀ t ∈ J,
      (∀ᵐ y ∂vol, dU t y = complexAffineVelocity ((d t).referenceMomentum y)) ∧
      HasDerivWithinAt (fun s => pull s (U s)) (dU t) J t ∧
      HasDerivWithinAt (fun s => pull s (W s)) (referenceProjectedShortTimeAntiWick n ψ hψ (dU t)) J t ∧
      let v := push t (referenceProjectedShortTimeAntiWick n ψ hψ (dU t))
      HasDerivWithinAt (fun s => pull s (W s - affineAnnularVelocity p (W s)))
        (pull t (v - affineAnnularVelocity p v - affineAnnularVelocity (rate t) (W t))) J t := by
  intro J E A D hdet pull push W d A' rate hU
  obtain ⟨dU, hdU, hMasked⟩ := hu.exists_periodicSampledAnnular_movingMask_derivative
    hν hM hab scale F center hclock hchart hvol O m hm χ hχ hc n ψ hψ U hU
  refine ⟨dU, hdU, fun t ht => ?_⟩
  obtain ⟨hSource, hInput, hW⟩ := hMasked t ht
  have hFrame : HasDerivWithinAt (fun s => (F s).toContinuousLinearMap) ((d t).frameRate t) J t :=
    (hchart t ht).2
  have hRaw : HasDerivWithinAt (fun s => (affineEuclideanFrame (F s)).toContinuousLinearMap) (A' t) J t := by
    have h := (hasDerivWithinAt_const t J chart.symm.toContinuousLinearMap).clm_comp
      (hFrame.clm_comp (hasDerivWithinAt_const t J chart.toContinuousLinearMap))
    simpa only [A', ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, zero_add, add_zero] using h
  have hEq (s : ℝ) (hs : s ∈ J) : (A s).toContinuousLinearMap =
      (affineEuclideanFrame (F s)).toContinuousLinearMap := by
    have hE : E s = F s := congrArg F (congrArg Subtype.val (projIcc_of_mem hab hs))
    change (affineEuclideanFrame (E s)).toContinuousLinearMap = _
    rw [hE]
  have hA := hRaw.congr hEq (hEq t ht)
  refine ⟨hSource, hInput, hW, ?_⟩
  with_reducible exact
    (hasDerivWithinAt_affineAnnularComplement_in_reference (A := A) (D := D) (w := W)
      hdet p hp ht hA hW)

#print axioms SolvesOn.exists_periodicSampledAnnular_collar_materialDerivative

end NavierStokes
