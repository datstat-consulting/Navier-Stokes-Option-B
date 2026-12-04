import PeriodicLowFrequencyCutoffResidual
import AffineDiffusionEnergyWork

/-!
# The drift and diffusion commutators in the annular core

The outer Fourier cutoff acts on the sum of the two commutators and
on the projected velocity. The frequency bound for the resulting
core velocity supplies the Sobolev control of the metric energy test.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

private theorem representsFourierSobolev_sub_smul {s : ℝ} {u v z w : Packet} (c : ℂ)
    (hu : RepresentsFourierSobolev s u z) (hv : RepresentsFourierSobolev s v w) :
    RepresentsFourierSobolev s (u - c • v) (z - c • w) := by
  let F := Lp.fourierTransformₗᵢ V C³
  have hF : (𝓕 (u - c • v) : Packet) = 𝓕 u - c • 𝓕 v := by
    change F (u - c • v) = F u - c • F v
    rw [map_sub, map_smul]
  change ∀ᵐ ξ ∂vol, (z - c • w) ξ = annularSobolevWeight s ξ • (𝓕 (u - c • v)) ξ
  rw [hF]
  filter_upwards [hu, hv, Lp.coeFn_sub z (c • w), Lp.coeFn_smul c w,
    Lp.coeFn_sub (𝓕 u : Packet) (c • 𝓕 v), Lp.coeFn_smul c (𝓕 v : Packet)] with ξ huξ hvξ hzw hwξ hFuv hFv
  change (z - c • w) ξ = z ξ - (c • w) ξ at hzw
  change (c • w) ξ = c • w ξ at hwξ
  change ((𝓕 u : Packet) - c • 𝓕 v) ξ = (𝓕 u : Packet) ξ - (c • 𝓕 v : Packet) ξ at hFuv
  change (c • 𝓕 v : Packet) ξ = c • (𝓕 v : Packet) ξ at hFv
  rw [hzw, hwξ, hFuv, hFv, huξ, hvξ]
  let b := annularSobolevWeight s ξ
  let uξ := (𝓕 u : Packet) ξ
  let vξ := (𝓕 v : Packet) ξ
  have hcomm : c • (b • vξ) = b • (c • vξ) := by
    apply PiLp.ext
    intro i
    change c * (b • vξ i) = b • (c * vξ i)
    simp only [Complex.real_smul]
    ring
  exact (congrArg (fun x : C³ => b • uξ - x) hcomm).trans (smul_sub b uξ (c • vξ)).symm

private theorem memLp_and_tendsto_eLpNorm_sub_smul_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (c : ℂ)
    {d₁ d₂ : ℕ → X → Packet} (h₁ : ∀ n, MemLp (d₁ n) (4 / 3) μ)
    (h₂ : ∀ n, MemLp (d₂ n) (4 / 3) μ)
    (hlim₁ : Tendsto (fun n => (eLpNorm (d₁ n) (4 / 3) μ).toReal) atTop (𝓝 0))
    (hlim₂ : Tendsto (fun n => (eLpNorm (d₂ n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    let d (n : ℕ) (t : X) := d₁ n t - c • d₂ n t
    (∀ n, MemLp (d n) (4 / 3) μ) ∧ Tendsto (fun n => (eLpNorm (d n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro d
  let p : ℝ≥0∞ := 4 / 3
  have hp : 1 ≤ p := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [p, ENNReal.toReal_div]
  have hs (n : ℕ) : MemLp (c • d₂ n) p μ := (h₂ n).const_smul c
  have hslim : Tendsto (fun n => (eLpNorm (c • d₂ n) p μ).toReal) atTop (𝓝 0) := by
    have h := hlim₂.const_mul (‖c‖ₑ.toReal)
    simpa only [p, eLpNorm_const_smul, ENNReal.toReal_mul, mul_zero] using h
  refine ⟨fun n => (h₁ n).sub (hs n), squeeze_zero'
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall fun n => ?_)
    (by simpa only [add_zero] using hlim₁.add hslim)⟩
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨(h₁ n).eLpNorm_lt_top.ne, (hs n).eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le (h₁ n).aestronglyMeasurable (hs n).aestronglyMeasurable hp)
  rwa [ENNReal.toReal_add (h₁ n).eLpNorm_lt_top.ne (hs n).eLpNorm_lt_top.ne] at ht

set_option maxHeartbeats 1150000 in
set_option maxRecDepth 3000 in
/-- The outer annular projection of the periodic Taylor drift commutator
    minus viscosity times the metric diffusion commutator tends to zero.
    Its physical energy work is integrable against the localized core. -/
theorem SolvesOn.integrable_and_tendsto_periodicCoreDriftDiffusionWork_zero
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {L I P Le Ie : ℝ} (hI₀ : 0 ≤ I) (hIe : 0 ≤ Ie)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAi : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    (hAb : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hAib : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGb : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {a : ℕ → ℝ} (ha : ∀ n, 1 ≤ a n) (ha_tendsto : Tendsto a atTop atTop)
    {θ : ℕ → ℝ} (hθ : ∀ n, θ n ∈ Icc (0 : ℝ) (4 / 5))
    {s : ℕ → ℝ} (hs : ∀ n, s n < T)
    {clock : ℕ → X → ℝ} (hclock : ∀ n, Continuous (clock n)) (hclock_mem : ∀ n t, clock n t ∈ Icc 0 (s n))
    {e : ℕ → X → Space ≃L[ℝ] Space}
    (he : ∀ n, Continuous (fun t => (e n t).toContinuousLinearMap))
    (hei : ∀ n, Continuous (fun t => (e n t).symm.toContinuousLinearMap))
    (heb : ∀ n t, ‖(e n t).toContinuousLinearMap‖ ≤ Le)
    (heib : ∀ n t, ‖(e n t).symm.toContinuousLinearMap‖ ≤ Ie)
    {center : ℕ → X → Space} (hcenter : ∀ n, Continuous (center n))
    {B : Set V} (hB : IsCompact B) (χV : 𝓢(V, ℂ)) {Rᵥ : ℕ → ℝ} (hRᵥ : ∀ n, 1 ≤ Rᵥ n)
    {w : ℕ → X → Packet} {M : ℝ} (hM : 0 ≤ M)
    (hw : ∀ n, AEStronglyMeasurable (w n) μ) (hwBound : ∀ n, ∀ᵐ t ∂μ, ‖w n t‖ ≤ M)
    (hband : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ B → (𝓕 (w n t)) ξ = 0)
    {B₂ : Set V} (hB₂ : IsCompact B₂) (p₂ : ℕ → 𝓢(V, ℂ))
    (hp₂ : ∀ n ξ, ξ ∉ B₂ → p₂ n ξ = 0) {P₂ : ℝ} (hP₂ : 0 ≤ P₂)
    (hp₂bound : ∀ n, SchwartzMap.seminorm ℂ 0 0 (p₂ n) ≤ P₂)
    (χE : 𝓢(V, ℂ)) {Rₑ : ℝ} (hRₑ : 1 ≤ Rₑ) {D : ℝ} (hD : 0 ≤ D)
    {gInv : ℕ → X → C³ →L[ℂ] C³}
    (hgInv : ∀ n, AEStronglyMeasurable (gInv n) μ) (hgInvBound : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ D) :
    let v (n : ℕ) (t : X) := schwartzCutoffL2
      (dilatedSpatialCutoff χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne') (w n t)
    let W (n : ℕ) (t : X) := transportedAffineProjectedShortTimeAntiWick
      (A n t) (hdet n t) (G n t) (m n) ψ hψ (v n t)
    let Y (n : ℕ) (t : X) := affineAnnularVelocity (p₂ n) (W n t)
    let drift (n : ℕ) (t : X) := periodicLowCutoffTaylorDriftCommutator σ hσ
      (A n t) (hdet n t) (G n t) (m n) ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
      (fun y => u (y, clock n t)) (v n t)
    ∃ zσ z₁ z₂ : ℕ → X → Packet,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev σ (v n t) (zσ n t) ∧
        RepresentsFourierSobolev 1 (v n t) (z₁ n t) ∧ RepresentsFourierSobolev 2 (v n t) (z₂ n t)) ∧
      let dCore (n : ℕ) (t : X) := schwartzCutoffL2 (p₂ n) (drift n t - (ν : ℂ) •
        transportedAffineProjectedBesselDiffusion σ hσ (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₁ n t))
      let r (n : ℕ) (t : X) := transportedAffinePhysicalDriftCommutator σ hσ
        (A n t) (hdet n t) (G n t) (m n) ψ hψ
        (periodicLowCutoffTaylorCoefficients χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
          (fun y => u (y, clock n t))) (zσ n t) - (ν : ℂ) • transportedAffineProjectedPhysicalDiffusion
            (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₂ n t)
      let work (n : ℕ) (t : X) := (⟪affineAnnularVelocity (p₂ n) (r n t),
        affineLocalizedEnergyVelocity χE Rₑ (zero_lt_one.trans_le hRₑ).ne' (gInv n t) (Y n t)⟫_ℂ).re
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-σ) (affineAnnularVelocity (p₂ n) (r n t)) (dCore n t)) ∧
        (∀ n, MemLp (dCore n) (4 / 3) μ) ∧
        Tendsto (fun n => (eLpNorm (dCore n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
        (∀ n, Integrable (work n) μ) ∧ Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  intro v W Y drift
  obtain ⟨hDr, hDrLim, zσ, _, hσrep, _⟩ :=
    hu.tendsto_periodicLowCutoffTaylorDrift_projectedEnergyWork_zero
      hν hσ ψ hψ hIe χ hχ hc hK hR hχ₁ hχ' hsupp hdet hA hAi hG hGi hAb hAib hGb
      m ha ha_tendsto hθ hs hclock hclock_mem he hei heb heib hcenter
      hB χV hRᵥ hM hw hwBound hband χE hRₑ hD hgInv hgInvBound
  obtain ⟨z₁, z₂, hDiffRep, hDiff, hDiffLim, _⟩ :=
    tendsto_transportedAffineProjectedDiffusion_localizedEnergyWork_zero
      hB χV hRᵥ χE hRₑ hσ hdet hA hAi hG hGi hI₀ hAb hAib hGb hm ψ hψ
      hM hD hw hwBound hband hgInv hgInvBound
  refine ⟨zσ, z₁, z₂, fun n => (hσrep n).and (hDiffRep n), ?_⟩
  let dDiff (n : ℕ) (t : X) := transportedAffineProjectedBesselDiffusion σ hσ
    (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₁ n t)
  let r (n : ℕ) (t : X) := transportedAffinePhysicalDriftCommutator σ hσ
    (A n t) (hdet n t) (G n t) (m n) ψ hψ
    (periodicLowCutoffTaylorCoefficients χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t)
      (fun y => u (y, clock n t))) (zσ n t) - (ν : ℂ) •
      transportedAffineProjectedPhysicalDiffusion (A n t) (hdet n t) (G n t) (m n) ψ hψ (z₂ n t)
  let d (n : ℕ) (t : X) := drift n t - (ν : ℂ) • dDiff n t
  obtain ⟨hd, hdlim⟩ := memLp_and_tendsto_eLpNorm_sub_smul_zero
    (ν : ℂ) (d₁ := drift) (d₂ := dDiff) hDr hDiff hDrLim hDiffLim
  have hr (n : ℕ) : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-σ) (r n t) (d n t) := by
    filter_upwards [hσrep n, hDiffRep n] with t htσ htDiff
    exact representsFourierSobolev_sub_smul (ν : ℂ)
      (represents_periodicLowCutoffTaylorPhysicalDriftCommutator hσ (A n t) (hdet n t) (G n t) (m n)
        ψ hψ χ hχ hc (a n) (a n ^ θ n) (e n t) (center n t) (fun y => u (y, clock n t)) htσ)
      (represents_transportedAffineProjectedPhysicalDiffusion hσ (A n t) (hdet n t) (G n t) (m n)
        ψ hψ htDiff.1 htDiff.2)
  have hv (n : ℕ) : AEStronglyMeasurable (v n) μ := by
    let C := schwartzCutoffL2CLM (F := C³)
      (dilatedSpatialCutoff χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne')
    exact C.continuous.comp_aestronglyMeasurable (hw n)
  have hW (n : ℕ) : AEStronglyMeasurable (W n) μ :=
    aestronglyMeasurable_transportedAffineProjectedShortTimeAntiWick (hdet n) (hA n) (hAi n)
      (hAb n) (hAib n) (hG n) (hGi n) (m n) ψ hψ (hv n)
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χV
  have hCχ : 0 ≤ Cχ := apply_nonneg _ _
  have hWBound (n : ℕ) : ∀ᵐ t ∂μ, ‖W n t‖ ≤ P ^ 2 * (Cχ * M) := (hwBound n).mono fun t ht => by
    let Q := transportedAffineProjectedShortTimeAntiWick (A n t) (hdet n t) (G n t) (m n) ψ hψ
    let J := ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖
    have hJ : 0 ≤ J := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hQ : ‖Q‖ ≤ J ^ 2 := norm_affineProjectedShortTimeAntiWick_le _ _ _ _ _ _
    have hcap : ‖v n t‖ ≤ Cχ * M :=
      (norm_dilatedSpatialCutoffL2_le χV (Rᵥ n) (zero_lt_one.trans_le (hRᵥ n)).ne' _).trans
        (mul_le_mul_of_nonneg_left ht hCχ)
    exact (Q.le_of_opNorm_le (hQ.trans (pow_le_pow_left₀ hJ (hGb n t) 2)) (v n t)).trans
      (mul_le_mul_of_nonneg_left hcap (sq_nonneg P))
  refine ⟨fun n => (hr n).mono fun t ht => ?_, ?_⟩
  · exact @RepresentsFourierSobolev.affineAnnularVelocity C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
      _ _ _ ht (p₂ n)
  exact @integrable_and_tendsto_annularCoreEnergyWork_zero C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    B₂ hB₂ p₂ hp₂ P₂ hP₂ hp₂bound χE Rₑ hRₑ σ (zero_le_one.trans hσ)
    X _ μ _ W r d (P ^ 2 * (Cχ * M)) D (mul_nonneg (sq_nonneg P) (mul_nonneg hCχ hM)) hD
    hW hWBound gInv hgInv hgInvBound hr hd hdlim

end NavierStokes
