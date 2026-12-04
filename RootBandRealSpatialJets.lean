import RootCompactBandSpatialHessian
import RootBandRealVelocityRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

private theorem rootBandRealEvaluation_eq_bandSpatialValue
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    (fun x => rootBandRealEvaluation K hK x u) =
      fun x => complexPacketRealVelocity (bandSpatialValue K hK u (chart.symm x)) := by
  let f (y : V) := rootBandRealEvaluation K hK (chart y) u
  let g (y : V) := complexPacketRealVelocity (bandSpatialValue K hK u y)
  have hf : Continuous f := (contDiff_rootBandRealEvaluation K hK u).continuous.comp chart.continuous
  have hg : Continuous g := complexPacketRealVelocity.continuous.comp (contDiff_bandSpatialValue hK hu).continuous
  have hfr : f =ᵐ[vol] fun y => complexPacketRealVelocity (u y) :=
    (ae_rootBandRealEvaluation hK hu).mono fun _ h => h.symm
  have hgr : g =ᵐ[vol] fun y => complexPacketRealVelocity (u y) :=
    (ae_bandReconstruction_fourier_eq hK u hu).mono fun _ h =>
      congrArg complexPacketRealVelocity h
  have hEq : f = g := (hf.ae_eq_iff_eq vol hg).mp (hfr.trans hgr.symm)
  funext x
  simpa only [f, g, chart.apply_symm_apply] using congrFun hEq (chart.symm x)

private noncomputable abbrev spatialChart : Space →L[ℝ] V := chart.symm.toContinuousLinearMap

set_option maxHeartbeats 650000 in
private theorem spatialFDeriv_rootBandRealVelocity_eq
    {K : Set V} (hK : IsCompact K) {u : ℝ → Packet} {t : ℝ}
    (ht : u t ∈ packetFourierBand K) (x : Space) :
    spatialFDeriv (rootBandRealVelocity K hK u) (x, t) =
      complexPacketRealVelocity.comp ((fderiv ℝ (bandSpatialValue K hK (u t)) (spatialChart x)).comp spatialChart) := by
  let f : V → C³ := bandSpatialValue K hK (u t)
  let g : Space → Space := complexPacketRealVelocity ∘ f ∘ spatialChart
  let A : V →L[ℝ] C³ := fderiv ℝ f (spatialChart x)
  let D : Space →L[ℝ] Space := complexPacketRealVelocity.comp (A.comp spatialChart)
  have hValue : (fun y : Space => rootBandRealEvaluation K hK y (u t)) = g :=
    rootBandRealEvaluation_eq_bandSpatialValue hK ht
  have hf : Differentiable ℝ f := (contDiff_bandSpatialValue hK ht).differentiable (by simp)
  have hF : HasFDerivAt f A (spatialChart x) := (hf (spatialChart x)).hasFDerivAt
  have hFC : HasFDerivAt (f ∘ spatialChart) (A.comp spatialChart) x :=
    hF.comp x spatialChart.hasFDerivAt
  have hD : HasFDerivAt g D x := complexPacketRealVelocity.hasFDerivAt.comp x hFC
  have hResult : fderiv ℝ (fun y : Space => rootBandRealEvaluation K hK y (u t)) x = D :=
    (congrArg (fun k : Space → Space => fderiv ℝ k x) hValue).trans hD.fderiv
  exact hResult

set_option maxHeartbeats 650000 in
private theorem spatialFDeriv_directional_spatialFDeriv_rootBandRealVelocity_eq
    {K : Set V} (hK : IsCompact K) {u : ℝ → Packet} {t : ℝ}
    (ht : u t ∈ packetFourierBand K) (x d : Space) :
    spatialFDeriv (fun y => spatialFDeriv (rootBandRealVelocity K hK u) y d) (x, t) d =
      complexPacketRealVelocity
        (fderiv ℝ (fderiv ℝ (bandSpatialValue K hK (u t))) (spatialChart x) (spatialChart d) (spatialChart d)) := by
  let f : V → C³ := bandSpatialValue K hK (u t)
  let d₀ : V := spatialChart d
  let E : (V →L[ℝ] C³) →L[ℝ] Space := complexPacketRealVelocity.comp (ContinuousLinearMap.apply ℝ C³ d₀)
  let g : Space → Space := E ∘ fderiv ℝ f ∘ spatialChart
  let A : V →L[ℝ] (V →L[ℝ] C³) := fderiv ℝ (fderiv ℝ f) (spatialChart x)
  have hSlice : (fun y => spatialFDeriv (rootBandRealVelocity K hK u) (y, t) d) =
      g := by
    funext y
    exact congrArg (fun L : Space →L[ℝ] Space => L d)
      (spatialFDeriv_rootBandRealVelocity_eq hK (u := u) (t := t) ht y)
  have hdF : ContDiff ℝ ∞ (fderiv ℝ f) := (contDiff_bandSpatialValue hK ht).fderiv_right (by simp)
  have hDF : HasFDerivAt (fderiv ℝ f) A (spatialChart x) :=
    (hdF.differentiable (by simp) (spatialChart x)).hasFDerivAt
  have hD : HasFDerivAt g (E.comp (A.comp spatialChart)) x :=
    E.hasFDerivAt.comp x (hDF.comp x spatialChart.hasFDerivAt)
  have hResult : fderiv ℝ (fun y => spatialFDeriv (rootBandRealVelocity K hK u) (y, t) d) x =
      E.comp (A.comp spatialChart) :=
    (congrArg (fun k : Space → Space => fderiv ℝ k x) hSlice).trans hD.fderiv
  exact congrArg (fun L : Space →L[ℝ] Space => L d) hResult

set_option maxHeartbeats 1000000 in
/-- The real velocity of a continuous compact-band packet path has
    continuous spatial derivatives and metric diffusion on the strip.
    Each slice is smooth in space. -/
theorem rootBandRealVelocity_spatialJets_on_strip
    {K : Set V} (hK : IsCompact K) {J : Set ℝ} (u : ℝ → Packet)
    (hu : ContinuousOn u J) (hBand : ∀ t ∈ J, u t ∈ packetFourierBand K)
    (F : ℝ → Space ≃L[ℝ] Space) (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J) :
    let w := rootBandRealVelocity K hK u
    ContinuousOn w (univ ×ˢ J) ∧ ContinuousOn (spatialFDeriv w) (univ ×ˢ J) ∧
      ContinuousOn (fun z => affineDiffusion (F z.2) w z) (univ ×ˢ J) ∧
      ∀ t ∈ J, ContDiff ℝ ∞ (fun x => w (x, t)) := by
  intro w
  let S : Set Spacetime := univ ×ˢ J
  let q (z : Spacetime) : Packet × V := (u z.2, spatialChart z.1)
  let G (r : Packet × V) : V →L[ℝ] C³ := fderiv ℝ (bandSpatialValue K hK r.1) r.2
  let H (r : Packet × V) : V →L[ℝ] (V →L[ℝ] C³) := fderiv ℝ (fderiv ℝ (bandSpatialValue K hK r.1)) r.2
  have ht : MapsTo (fun z : Spacetime => z.2) S J := fun _ hz => hz.2
  have hq : ContinuousOn q S := (hu.comp continuous_snd.continuousOn ht).prodMk
    (spatialChart.continuous.comp continuous_fst).continuousOn
  have hqMaps : MapsTo q S ((packetFourierBand K : Set Packet) ×ˢ univ) := fun z hz =>
    ⟨hBand z.2 hz.2, mem_univ _⟩
  have hG₀ : ContinuousOn G ((packetFourierBand K : Set Packet) ×ˢ univ) := continuousOn_bandSpatialDerivative hK
  have hH₀ : ContinuousOn H ((packetFourierBand K : Set Packet) ×ˢ univ) := continuousOn_bandSpatialHessian hK
  have hG : ContinuousOn (G ∘ q) S := hG₀.comp hq hqMaps
  have hH : ContinuousOn (H ∘ q) S := hH₀.comp hq hqMaps
  let L (A : V →L[ℝ] C³) : Space →L[ℝ] Space := complexPacketRealVelocity.comp (A.comp spatialChart)
  have hL : Continuous L := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  have hGradCont : ContinuousOn (spatialFDeriv w) S :=
    (hL.comp_continuousOn hG).congr (fun z hz => spatialFDeriv_rootBandRealVelocity_eq hK (hBand z.2 hz.2) z.1)
  let d (i : Fin 3) (z : Spacetime) := (F z.2).symm (basis i)
  have hInv : ContinuousOn (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) S :=
    hF.comp continuous_snd.continuousOn ht
  have hDir (i : Fin 3) : ContinuousOn (fun z => spatialChart (d i z)) S :=
    spatialChart.continuous.comp_continuousOn (hInv.clm_apply (continuousOn_const (c := basis i)))
  refine ⟨continuousOn_rootBandRealVelocity hK hu, hGradCont, ?_,
    fun t _ => contDiff_rootBandRealEvaluation K hK (u t)⟩
  have hDiffCont (i : Fin 3) : ContinuousOn (fun z => complexPacketRealVelocity
      (H (q z) (spatialChart (d i z)) (spatialChart (d i z)))) S :=
    complexPacketRealVelocity.continuous.comp_continuousOn ((hH.clm_apply (hDir i)).clm_apply (hDir i))
  apply (continuousOn_finset_sum Finset.univ (fun i _ => hDiffCont i)).congr
  intro z hz
  unfold affineDiffusion
  exact Finset.sum_congr rfl fun i _ =>
    spatialFDeriv_directional_spatialFDeriv_rootBandRealVelocity_eq hK (hBand z.2 hz.2) z.1 (d i z)

end NavierStokes
