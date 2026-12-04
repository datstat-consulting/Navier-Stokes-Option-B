import PeriodicAffineCutoffAdjointSourceBound
import PeriodicAffineHighBundleTimeMeasurable
import PeriodicAffineHighClampedBundle
import AffineCutoffAdjointJointContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 12000000 in
/-- The cutoff adjoint produces one measurable physical-time source family
    with a uniform packet-energy bound and high-input support. -/
theorem exists_cutoffRealAdjoint_measurable_highSource
    {K : Set V} (hK : IsCompact K) {r E a b : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E) (hab : a ≤ b)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (origin lower : ℝ)
    (e : ℝ → Space ≃L[ℝ] Space)
    (hec : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc a b))
    (heic : ContinuousOn (fun t => (e t).symm.toContinuousLinearMap) (Icc a b))
    (hframe : ∀ t ∈ Icc a b, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc a b, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (center : ℝ → Space) (hcenter : ContinuousOn center (Icc a b)) (corner : Space)
    (hcore : ∀ t ∈ Icc a b, tsupport (fun x : Space => χ (chart.symm x)) ⊆
      affinePosition (scale : ℝ) (center t) (e t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (u : ℝ → Packet) (hu : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc a b))
    (hrep : ∀ t ∈ Icc a b, (fun y => Φ (y, t)) =ᵐ[vol] (u t : V → C³))
    (S : Set WaveVector) (hS : ∀ n ∈ S, lower ≤ frequencyMagnitude n)
    (μ : Measure ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ g : ℝ → PhysicalPeriodicSource,
      (∀ t ∈ Icc a b, (scale : ℝ) ^ 2 * ‖g t‖ ^ 2 ≤ C * ‖u t‖ ^ 2) ∧
      (∀ t ∈ Icc a b, ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower →
        physicalPeriodicSourceBasis.repr (g t) m = 0) ∧
      AEStronglyMeasurable (fun q => (((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin q)) μ ∧
      (∀ t ∈ Icc a b, ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight
        (affineHighDerivativeKernel (scale : ℝ) (e t) (center t)
          (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x, t))) S j i)),
        g t = ∑ k : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel (scale : ℝ) (e t) (center t)
            (fun x => χ (chart.symm x) • complexPacketRealVelocity (Φ (chart.symm x, t))) S k.1 k.2)
          (hk k.1 k.2)) := by
  classical
  obtain ⟨C, hC, hsource⟩ := exists_cutoffRealAdjoint_highBundle_uniform_bound hK hr hball hE χ hχ hc
  let clamp := affineTimeClamp a b
  have hclamp : Continuous clamp := continuous_affineTimeClamp a b
  have hmem (t : ℝ) : clamp t ∈ Icc a b := affineTimeClamp_mem hab t
  let e' (t : ℝ) := e (clamp t)
  let c' (t : ℝ) := center (clamp t)
  let G' (p : ℝ × Space) := χ (chart.symm p.2) • complexPacketRealVelocity (Φ (chart.symm p.2, clamp p.1))
  have he' : Continuous (fun t => (e' t).toContinuousLinearMap) := by
    apply continuousOn_univ.mp
    exact hec.comp hclamp.continuousOn (fun t _ => hmem t)
  have hei' : Continuous (fun t => (e' t).symm.toContinuousLinearMap) := by
    apply continuousOn_univ.mp
    exact heic.comp hclamp.continuousOn (fun t _ => hmem t)
  have hc' : Continuous c' := by
    apply continuousOn_univ.mp
    exact hcenter.comp hclamp.continuousOn (fun t _ => hmem t)
  have hG' : Continuous G' := by
    apply continuousOn_univ.mp
    exact (continuousOn_cutoffRealAdjoint χ hχ.continuous Φ hΦ).comp
      ((hclamp.comp continuous_fst).prodMk continuous_snd).continuousOn
      (fun p _ => ⟨hmem p.1, mem_univ _⟩)
  have hdata (t : ℝ) : ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight
      (affineHighDerivativeKernel (scale : ℝ) (e' t) (c' t) (fun x => G' (t, x)) S j i)),
      let g : PhysicalPeriodicSource := ∑ k : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel (scale : ℝ) (e' t) (c' t) (fun x => G' (t, x)) S k.1 k.2) (hk k.1 k.2)
      (scale : ℝ) ^ 2 * ‖g‖ ^ 2 ≤ C * ‖u (clamp t)‖ ^ 2 ∧
      ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr g m = 0 := by
    have ht := hmem t
    have hslice : Continuous (fun y : V => Φ (y, clamp t)) := by
      apply continuousOn_univ.mp
      exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ _, ht⟩)
    exact hsource hscale (e (clamp t)) (hframe _ ht).1 (hframe _ ht).2 (hdet _ ht)
      (center (clamp t)) corner (hcore _ ht) (u (clamp t)) (hu _ ht)
      (fun y => Φ (y, clamp t)) hslice (hrep _ ht) S hS
  choose hk hnorm hsupport using hdata
  let g (t : ℝ) : PhysicalPeriodicSource := ∑ k : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
    (affineHighDerivativeKernel (scale : ℝ) (e' t) (c' t) (fun x => G' (t, x)) S k.1 k.2) (hk t k.1 k.2)
  refine ⟨C, hC, g, ?_, ?_, ?_, ?_⟩
  · intro t ht
    calc
      _ ≤ C * ‖u (clamp t)‖ ^ 2 := hnorm t
      _ = _ := by
        have ht' : clamp t = t := affineTimeClamp_eq ht
        rw [ht']
  · intro t ht m hm
    exact hsupport t m hm
  · exact aestronglyMeasurable_physicalTime_affineHighKernelBundle (scale : ℝ) origin e' he' hei' c' hc' G' hG' S
      (Finset.univ : Finset (Fin 3 × Fin 3)) hk
  · intro t ht
    have ht' : clamp t = t := affineTimeClamp_eq ht
    have hkt := hk t
    have hg : g t = ∑ k : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
        (affineHighDerivativeKernel (scale : ℝ) (e' t) (c' t) (fun x => G' (t, x)) S k.1 k.2) (hkt k.1 k.2) := rfl
    simp only [e', c', G', ht'] at hkt hg
    exact ⟨hkt, hg⟩

end NavierStokes
