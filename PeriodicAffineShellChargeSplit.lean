import PeriodicAffineShellWorkTransposition
import PeriodicAffineEuclideanShellPressurePayment
import PeriodicAffineShellWorkContinuity
import AffineBandContinuousRepresentative

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
/-- Separate the actual cutoff-shell charge of a compact-band forced
    detector into its velocity test and its physical pressure payment. -/
theorem SolvesOn.periodicAffine_shellCharge_velocity_or_pressurePayment
    {K : Set V} (hK : IsCompact K)
    {T ν M origin r s Eframe R E d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hM : 1 ≤ M)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hE : 0 ≤ E)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hlarge : 2 * (Eframe * R) < (scale : ℝ))
    (hEframe : 0 ≤ Eframe) (hR : 0 ≤ R)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (z : ℝ → Packet) (Ψ : V × ℝ → C³) (cell : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let χS := χ ∘ chart.symm
    let ΨS (t : ℝ) (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x, t))
    let W := affineOneForm clock center B u
    let low (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
    let profile (t : ℝ) (x : Space) : ℂ := (dotVelocity (ΨS t x) (g x) : ℝ)
    let detector (t : ℝ) := affineCutoffShellVelocityDetector (F t) ν χS (low t) (ΨS t)
    let velocityWork (t : ℝ) := ∫ x : Space, dotVelocity (detector t x) (W (x, t))
    let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t))
    SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M (fun x => u (x, clock t)))
      ((scale : ℝ)⁻¹ ^ 2) center F J →
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) → (∀ t ∈ J, z t ∈ packetFourierBand K) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe) →
    (∀ t ∈ J, velocityFourierCoeff (fun x => u (x, clock t)) 0 = 0) →
    (∀ t ∈ J, 2 * (∫ x, ‖profile t x‖) ^ 2 + (∫ x, ‖profile t x‖ ^ 2) ≤ E) →
    d ≤ |∫ t in a..b, shell t| →
    (∀ t ∈ J, Continuous (detector t) ∧ HasCompactSupport (detector t) ∧
      tsupport (detector t) ⊆ tsupport χS) ∧ ContinuousOn velocityWork J ∧
    (d / 2 ≤ |∫ t in a..b, velocityWork t| ∨
      ν * (d / 2) ≤ ((scale : ℝ) * Real.sqrt (360 * E)) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal) := by
  intro a b J clock B χS ΨS W low g profile detector velocityWork shell hchart hF hcenter hΨ hz hrep
    hdet hframe hmean henergy hcharge
  let P := affinePressure clock center B p
  let D := ContinuousLinearEquiv.refl ℂ C³
  let pressure (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    ((((scale : ℝ)⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
  have hl : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hclock : MapsTo clock J (Ico 0 T) := fun _ ht => physicalTime_mem_Ico hl.ne' hr hs ht
  have hΨc (t : ℝ) (ht : t ∈ J) : Continuous (fun y : V => Ψ (y, t)) := by
    apply continuousOn_univ.mp
    exact hΨ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
  have hΨsmooth (t : ℝ) (ht : t ∈ J) : ContDiff ℝ ∞ (fun y : V => Ψ (y, t)) := by
    have hband := affinePhysicalLeray_mem_packetFourierBand D K (hz t ht)
    exact continuous_representative_of_compact_packetBand_smooth hK hband (hΨc t ht) (hrep t ht)
  have hdetector (t : ℝ) (ht : t ∈ J) : Continuous (detector t) ∧ HasCompactSupport (detector t) ∧
      tsupport (detector t) ⊆ tsupport χS := by
    have hΨfull : ContDiff ℝ ∞ (ΨS t) := complexPacketRealVelocity.contDiff.comp
      ((hΨsmooth t ht).comp chart.symm.contDiff)
    have hlow : ContDiff ℝ 1 (low t) := contDiff_parabolicAffineRemainderDrift scale (F t)
      ((smooth_periodicLowFrequencyVelocity M _).of_le (by simp)) (center t)
    exact shellDetector_continuous_compact_support (F t) ν (hχ.comp chart.symm.contDiff)
      (hc.comp_homeomorph chart.symm.toHomeomorph) hlow (hΨfull.of_le (by simp))
  have hsplit (t : ℝ) (ht : t ∈ J) : shell t = velocityWork t + pressure t := by
    have hrepAdj : (fun y => Ψ (y, t)) =ᵐ[vol] ((affinePhysicalLeray D).adjoint (z t) : V → C³) := by
      rw [show (affinePhysicalLeray D).adjoint = affinePhysicalLeray D from affineEuclideanLeray_selfAdjoint]
      exact hrep t ht
    have hsh := hu.periodicAffine_shellWork_eq_detector_add_stress (M := M) hν scale F center (hclock ht) χ hχ hc
      D (z t) (fun y => Ψ (y, t)) ((hΨsmooth t ht).of_le (by simp)) hrepAdj
    have hP := hu.affineCutoffShellPressure_work_eq_stressModes hν scale F center (hclock ht) χ hχ hc
      D (z t) (fun y => Ψ (y, t)) (hΨc t ht) hrepAdj
    exact hsh.trans (congrArg (velocityWork t + ·) hP.symm)
  have hshell : ContinuousOn shell J := (hu.continuousOn_periodicAffine_shellSource_work hν.le hM hab
    scale F center hclock hchart χ hχ hc Ψ hΨ).1
  have hpressure : ContinuousOn pressure J := by
    obtain ⟨_, hP, _⟩ := hu.continuousOn_periodicAffine_fields_and_directionalDerivative
      scale F center hclock hchart
    have hg : Continuous g := continuous_pi fun i =>
      ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
    have hgrad : ContinuousOn (fun q : ℝ × V => g (chart q.2)) (J ×ˢ univ) :=
      (hg.comp (chart.continuous.comp continuous_snd)).continuousOn
    have hΨc : ContinuousOn (fun q : ℝ × V => complexPacketRealVelocity (Ψ (q.2, q.1))) (J ×ˢ univ) :=
      complexPacketRealVelocity.continuous.comp_continuousOn
        (hΨ.comp continuous_swap.continuousOn (fun q hq => ⟨mem_univ _, hq.1⟩))
    let field (q : ℝ × V) := (((scale : ℝ)⁻¹ ^ 2) * P (chart q.2, q.1)) • g (chart q.2)
    have hpress : ContinuousOn field (J ×ˢ univ) := (hP.const_mul ((scale : ℝ)⁻¹ ^ 2)).smul hgrad
    have hpair : ContinuousOn (fun q => dotVelocity (complexPacketRealVelocity (Ψ (q.2, q.1))) (field q))
        (J ×ˢ univ) :=
      (continuous_dotVelocity continuous_fst continuous_snd).comp_continuousOn (hΨc.prodMk hpress)
    have hsup : tsupport χS ⊆ chart.symm ⁻¹' tsupport χ :=
      closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage chart.symm.continuous)
    apply continuousOn_integral_of_compact_support hc hpair
    intro t y _ hy
    have hy' : chart y ∉ tsupport χS := fun hm => hy (by simpa only [mem_preimage, chart.symm_apply_apply] using hsup hm)
    have hgzero : fderiv ℝ χS (chart y) = 0 := fderiv_of_notMem_tsupport ℝ hy'
    simp [g, hgzero, dotVelocity]
  have hvel : ContinuousOn velocityWork J := (hshell.sub hpressure).congr fun t ht => by
    rw [hsplit t ht, add_sub_cancel_right]
  have htime : (∫ t in a..b, shell t) = (∫ t in a..b, velocityWork t) + ∫ t in a..b, pressure t := by
    calc
      _ = ∫ t in a..b, velocityWork t + pressure t := by
        apply intervalIntegral.integral_congr
        intro t ht
        exact hsplit t (by simpa only [uIcc_of_le hab] using ht)
      _ = _ := intervalIntegral.integral_add (hvel.intervalIntegrable_of_Icc hab)
        (hpressure.intervalIntegrable_of_Icc hab)
  refine ⟨hdetector, hvel, ?_⟩
  by_cases h : d / 2 ≤ |∫ t in a..b, velocityWork t|
  · exact Or.inl h
  · apply Or.inr
    have hchargeSum : d ≤ |∫ t in a..b, velocityWork t| + |∫ t in a..b, pressure t| := by
      rw [htime] at hcharge
      exact hcharge.trans (abs_add_le _ _)
    have hpcharge : d / 2 ≤ |∫ t in a..b, pressure t| := by linarith [lt_of_not_ge h]
    exact hu.affineEuclidean_shellPressure_charge_pays_dissipation hν hr hrs hs hE scale hscale hlarge
      hEframe hR F center χ hχ hc hsupp z Ψ cell hF hcenter hΨ hrep hdet hframe hmean henergy hpcharge

end NavierStokes

