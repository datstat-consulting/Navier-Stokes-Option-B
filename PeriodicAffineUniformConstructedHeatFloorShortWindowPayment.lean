import PeriodicAffineUniformConstructedHeatFloorShortWindow
import PeriodicAffineRecurrentShellPayment

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology Classical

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

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- On the selected short window, the constructed endpoint and strict
    parent alternatives are supplemented by a uniform physical payment
    for the actual charged cutoff shell. -/
theorem SolvesOn.exists_periodicAffine_uniformConstructedForced_shortWindow_parent_or_payment
    {K : Set V} (hK : IsCompact K) {T ν reset : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hresetreg : reset ∈ Ico 0 T)
    {rin rout : ℝ} (hrin : 0 < rin) (hrout : 0 ≤ rout)
    (hinner : ∀ ξ ∈ K, rin ≤ ‖ξ‖) (houter : ∀ ξ ∈ K, ‖ξ‖ ≤ rout)
    (hball : K ⊆ Metric.closedBall (0 : V) rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ x, |χ x| ≤ 1)
    {R K₀ cutCap H Eframe δ detectorBound : ℝ}
    (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀) (hcutCap : 0 ≤ cutCap) (hH : 0 < H)
    (hEframe : 0 ≤ Eframe) (hδ : 0 < δ)
    (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (hdetectorBound : 0 ≤ detectorBound)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v)) :
    ∃ generatorBound ≥ (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∃ forcedCap > (0 : ℝ),
    ∃ sourceC ≥ (0 : ℝ), CutoffAdjointHighSourceBound K Eframe χ sourceC ∧
    ∃ bound > (0 : ℝ),
      RecurrentBlockBandExit.RegeneratedRetest.HighFirstRegisteredStageWithFloor hu reset ((δ / 4) / 2) bound ∧
    ∃ length ∈ Ioc 0 H, ∃ payment > (0 : ℝ),
    ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
    ∀ (M origin a b : ℝ), 1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) →
      a < b → b - a ≤ length →
    ∀
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (_ : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (_ : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (Uref : ℝ → Packet)
    (_ : ∀ t ∈ Icc a b, ∀ᵐ y ∂vol, Uref t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (g : ℝ → Packet) (_ : ContinuousOn g (Icc a b))
    (_ : ∀ t ∈ Icc a b, g t ∈ annularEuclideanSolenoidalBand K)
    (_ : ∀ t ∈ Icc a b, ‖g t‖ ≤ detectorBound)
    {current horizon level : ℝ}
    (_ : ContinuousOn (fun t => (F t).toContinuousLinearMap) (Icc a b))
    (_ : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b))
    (_ : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe)
    (_ : ∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (_ : ContinuousOn center (Icc a b))
    (_ : ∀ t ∈ Icc a b, velocityFourierCoeff
      (fun x => u (x, physicalTime scale origin t)) 0 = 0)
    (_ : physicalTime scale origin b ≤ current) (_ : physicalTime scale origin b ≤ horizon)
    (J : Finset OwnershipSpatialSourceIndex) (events active : Finset FloorTaylorEvent)
    (_ : ∀ x ∈ events, ∀ n ∈ ownershipInputClusterModes x.1,
      RecurrentBlockBandExit.heatInputFloor (scale : ℝ) ≤ frequencyMagnitude n)
    (_ : UnrestrictedPhysicalL2SourceCoverage hu horizon ((δ / 4) / 2) bound J)
    (_ : RegisteredHighWindowResolution (reset := reset) (scale := (scale : ℝ))
      (d := (((δ / 4) / 2) / (4 * bound)) / Real.sqrt 2) (level := level) hu J events active current),
    let cap := 1 + Real.exp ((generatorBound + 1) * (b - a)) * (detectorBound * Real.sqrt (b - a))
    let clock := physicalTime scale origin
    cap ≤ forcedCap ∧ 0 < cap ∧
    ∀ r ∈ Ico a b, reset ≤ clock r → δ ≤ |∫ t in r..b, ⟪Uref t, g t⟫_ℝ| →
      (∃ φ : Packet, ‖φ‖ = 1 ∧ φ ∈ annularEuclideanSolenoidalBand K ∧
        δ / (2 * cap) ≤ |⟪Uref r, φ⟫_ℝ|) ∨
      payment * (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν 0 u (Ioc (clock r) (clock b))).toReal ∨
      ∃ packets : Finset OwnershipInteractionPacketIndex,
        (∀ j ∈ packets, j.2 ∈ J) ∧
        (((δ / 4) / 2) / (4 * bound)) ^ 2 ≤ affineBundleChargeSq hu (clock r) (clock b) packets ∧
        ∃ second : Bool, ∃ Psub ⊆ packets,
          (((δ / 4) / 2) / (4 * bound)) ^ 2 / 4 ≤ affineBundleChargeSq hu (clock r) (clock b) Psub ∧
          ∃ x ∈ events, x ∈ active ∧ x.1 = Psub.image (fun j => if second then j.2.2 else j.2.1) ∧
            AffineStrictParentAtLevel hu reset (clock b) level x ∧
            ∀ n ∈ ownershipInputClusterModes x.1,
              RecurrentBlockBandExit.heatInputFloor (scale : ℝ) ≤ frequencyMagnitude n := by
  obtain ⟨generatorBound, hgeneratorBound, Λ, hΛ, forcedCap, hforcedCap, sourceC, hsourceC,
      hsourceBound, bound, hbound, hstage, length, hlength, hwindow⟩ :=
    hu.exists_periodicAffine_uniformConstructedForced_shortWindow_parent_or_shell
      hK hν hresetreg hrin hrout hinner houter hball χ hχ hc hχ₁ hR hK₀ hcutCap hH
      hEframe hδ hχ' hsupp hdetectorBound C hC
  obtain ⟨Cp, hCp, Cv, hCv, hpay⟩ := hu.exists_periodicAffine_recurrentShell_dissipation_payment
    hK hν hEframe hcutCap hR hK₀ hrout hball χ hχ hc hχ₁ hχ' hsupp
  let Λ' := max Λ (1 + 2 * (Eframe * R))
  let d := (δ / 4) / 2
  let pressure := ν * (d / 2) / (1 + Real.sqrt (360 * (Cp * forcedCap ^ 2)))
  let velocity := ν * (d / 2) ^ 2 / (length * (1 + 3 * (Cv * forcedCap ^ 2)))
  let payment := min pressure velocity
  have hd : 0 < d := by dsimp only [d]; positivity
  have hp : 0 < pressure := by dsimp only [pressure]; positivity
  have hv : 0 < velocity := by
    have hLength : 0 < length := hlength.1
    dsimp only [velocity]
    positivity
  refine ⟨generatorBound, hgeneratorBound, Λ', hΛ.trans (le_max_left _ _), forcedCap, hforcedCap,
    sourceC, hsourceC, hsourceBound, bound, hbound, hstage, length, hlength, payment,
    lt_min hp hv, ?_⟩
  intro scale hscale M origin a b hM hcut hab hshort F center hclock hchart Uref hUref g hg hgband hgnorm
    current horizon level hFc hFic hframes hdet hcenter hmean hcurrent hhorizon J events active hevents hregistry hresolution
    cap clock
  have hscale' : Λ ≤ (scale : ℝ) := (le_max_left _ _).trans hscale
  have hscale₁ : 1 ≤ (scale : ℝ) := hΛ.trans hscale'
  have hlarge : 2 * (Eframe * R) < (scale : ℝ) :=
    (show 2 * (Eframe * R) < 1 + 2 * (Eframe * R) by linarith).trans_le ((le_max_right _ _).trans hscale)
  have hscale₀ : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale₁
  have hclockStrict : StrictMono clock := by
    intro x y hxy
    change (scale : ℝ)⁻¹ ^ 2 * x + origin < (scale : ℝ)⁻¹ ^ 2 * y + origin
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hscale₀))) le_rfl
  have hinv (t : ℝ) : normalizedTime scale origin (clock t) = t :=
    hclockStrict.injective (physicalTime_normalizedTime hscale₀.ne' origin (clock t))
  obtain ⟨_, _, _, _, _, _, _, hcap, hcap₀, z, _, _, hz, hznorm,
      _, Ψ, _, _, _, hΨ, _, _, hrep, _, _, _, _, _, _, hresult⟩ :=
    hwindow scale hscale' M origin a b hM hcut hab hshort F center hclock hchart Uref hUref
      g hg hgband hgnorm hFc hFic hframes hdet hcenter hmean hcurrent hhorizon J events active
      hevents hregistry hresolution
  refine ⟨hcap, hcap₀, ?_⟩
  intro r hr hreset hcharge
  rcases hresult r hr hreset hcharge with hend | hshell | hparent
  · exact Or.inl hend
  · refine Or.inr (Or.inl ?_)
    let J' := Icc (normalizedTime scale origin (clock r)) (normalizedTime scale origin (clock b))
    have hJ' : J' = Icc r b := by dsimp only [J']; rw [hinv, hinv]
    have hJ : J' ⊆ Icc a b := by rw [hJ']; exact Icc_subset_Icc_left hr.1
    have hrclock : clock r ∈ Ico 0 T := hclock (Ico_subset_Icc_self hr)
    have hbclock : clock b ∈ Ico 0 T := hclock ⟨hab.le, le_rfl⟩
    have hpf := hpay (M := M) (origin := origin) (r := clock r) (s := clock b) (d := d) (cap := forcedCap)
      hrclock.1 (hclockStrict hr.2) hbclock.2 hd hforcedCap.le scale hscale₁ hlarge hM hcut F center z Ψ 0
      (hchart.mono hJ) (hFc.mono hJ) (hcenter.mono hJ)
      (hΨ.mono fun y hy => ⟨hy.1, hJ hy.2⟩)
      (fun t ht => (mem_annularEuclideanSolenoidalBand.mp (hz t (hJ ht))).1)
      (fun t ht => (hznorm t (hJ ht)).trans hcap)
      (fun t ht => hrep t (hJ ht)) (fun t ht => hdet t (hJ ht))
      (fun t ht => hframes t (hJ ht)) (fun t ht => hmean t (hJ ht))
      (by simpa only [hinv] using hshell)
    have hpf' : min pressure (ν * (d / 2) ^ 2 / ((b - r) * (1 + 3 * (Cv * forcedCap ^ 2)))) *
        (scale : ℝ)⁻¹ ≤ (dissipationMeasure T ν 0 u (Ioc (clock r) (clock b))).toReal := by
      simpa only [hinv, pressure] using hpf
    have hwidth : b - r ≤ length := (sub_le_sub_left hr.1 b).trans hshort
    have hV : velocity ≤ ν * (d / 2) ^ 2 / ((b - r) * (1 + 3 * (Cv * forcedCap ^ 2))) := by
      dsimp only [velocity]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity [sub_pos.mpr hr.2])
        (mul_le_mul_of_nonneg_right hwidth (by positivity))
    exact (mul_le_mul_of_nonneg_right (min_le_min le_rfl hV) (inv_nonneg.mpr hscale₀.le)).trans hpf'
  · exact Or.inr (Or.inr hparent)

end NavierStokes
