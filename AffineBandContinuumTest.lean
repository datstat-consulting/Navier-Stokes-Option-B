import AffineBandPointwise
import AffineBandlimitedHilbert
import AffineFrameFrontier

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def packetAsRealMap {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] (A : E →L[ℂ] F) : E →L[ℝ] F :=
  A.restrictScalars ℝ

private theorem reconstruction_eq_inverse_cutoff {K : Set V} (hK : IsCompact K)
    (f : Packet) (x : V) :
    bandReconstruction K hK x f = (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet f : V → C³)) x := by
  rw [Real.fourierInv_eq]
  change (∫ ξ in K, ((𝐞 ⟪ξ, x⟫_ℝ : Circle) : ℂ) • f ξ) =
    ∫ ξ, 𝐞 ⟪ξ, x⟫_ℝ • cutoffL2 hK.isClosed.measurableSet f ξ
  rw [← integral_indicator hK.isClosed.measurableSet]
  apply integral_congr_ae
  filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet f] with ξ hξ
  rw [hξ, Circle.smul_def]
  by_cases h : ξ ∈ K <;> simp [h]

/-- The compact-band reconstruction is continuous in position for each
    square-integrable spectrum. -/
theorem continuous_bandReconstruction {K : Set V} (hK : IsCompact K) (f : Packet) :
    Continuous (fun x => bandReconstruction K hK x f) := by
  let v := cutoffL2 hK.isClosed.measurableSet f
  letI : IsFiniteMeasure ((volume : Measure V).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hf : IntegrableOn f K :=
    ((Lp.memLp f).mono_measure Measure.restrict_le_self).integrable (by norm_num)
  have hv : Integrable (v : V → C³) :=
    ((integrable_indicator_iff hK.isClosed.measurableSet).2 hf).congr
      (ae_cutoffL2_eq hK.isClosed.measurableSet f).symm
  have hB : Continuous (fun z : V × V => ((-innerₗ V) z.1) z.2) := by
    simpa only [LinearMap.neg_apply, innerₗ_apply_apply] using
      (continuous_inner.neg : Continuous (fun z : V × V => -⟪z.1, z.2⟫_ℝ))
  have hcont : Continuous (𝓕⁻ (v : V → C³)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar hB hv
  exact hcont.congr (fun x => (reconstruction_eq_inverse_cutoff hK f x).symm)

/-- The reconstruction is jointly continuous in spectrum and position;
    the spectrum dependence has one uniform bound over all positions. -/
theorem continuous_bandReconstruction_joint {K : Set V} (hK : IsCompact K) :
    Continuous (fun q : Packet × V => bandReconstruction K hK q.2 q.1) := by
  let U (q : Packet × V) := bandReconstruction K hK q.2 q.1
  let C : ℝ≥0 := ⟨Real.sqrt (vol K).toReal, Real.sqrt_nonneg _⟩
  have hU : ContinuousOn U ((univ : Set Packet) ×ˢ (univ : Set V)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith U C ?_ ?_
    · intro f _
      exact (continuous_bandReconstruction hK f).continuousOn
    · intro x _
      refine LipschitzOnWith.of_dist_le_mul fun f _ g _ => ?_
      have h := (bandReconstruction K hK x).le_of_opNorm_le (norm_bandReconstruction_le hK x) (f - g)
      simpa only [U, C, dist_eq_norm, ← map_sub] using h
  apply continuousOn_univ.mp
  simpa only [univ_prod_univ] using hU

set_option maxHeartbeats 3000000 in
/-- A differentiable compact-band packet curve has canonical jointly
    continuous representatives, with the time derivative represented by
    applying the same bounded Fourier reconstruction. -/
theorem exists_compactBand_trajectory_representatives {K : Set V} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) (u u' : ℝ → Packet)
    (hu : ContinuousOn u (Icc a b)) (hu' : ContinuousOn u' (Icc a b))
    (hderiv : ∀ t ∈ Icc a b, HasDerivWithinAt u (u' t) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K) :
    ∃ Φ Φ' : V × ℝ → C³,
      ContinuousOn Φ (univ ×ˢ Icc a b) ∧ ContinuousOn Φ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (fun y => Φ (y, t)) =ᵐ[vol] (u t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Φ' (y, t)) =ᵐ[vol] (u' t : V → C³)) := by
  let W := packetFourierBand K
  letI : CompleteSpace W := (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  let P := W.starProjection
  have hfixed (t : ℝ) (ht : t ∈ Icc a b) : P (u t) = u t :=
    (Submodule.starProjection_eq_self_iff).2 (hband t ht)
  have hband' (t : ℝ) (ht : t ∈ Icc a b) : u' t ∈ W := by
    have hp := P.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
    have hu0 : HasDerivWithinAt (fun s => P (u s)) (u' t) (Icc a b) t :=
      (hderiv t ht).congr (fun s hs => hfixed s hs) (hfixed t ht)
    have heq := (uniqueDiffOn_Icc hab).eq ht hp hu0
    have heval := congrArg (fun L : ℝ →L[ℝ] Packet => L 1) heq
    have hderivEq : P (u' t) = u' t := by
      simpa only [ContinuousLinearMap.toSpanSingleton_apply, one_smul] using heval
    rw [← hderivEq]
    exact W.starProjection_apply_mem _
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Φ (q : V × ℝ) := bandReconstruction K hK q.1 (T (u q.2))
  let Φ' (q : V × ℝ) := bandReconstruction K hK q.1 (T (u' q.2))
  have hcont (z : ℝ → Packet) (hz : ContinuousOn z (Icc a b)) :
      ContinuousOn (fun q : V × ℝ => bandReconstruction K hK q.1 (T (z q.2))) (univ ×ˢ Icc a b) := by
    have htime : ContinuousOn (fun q : V × ℝ => z q.2) (univ ×ˢ Icc a b) :=
      hz.comp continuous_snd.continuousOn (fun q hq => hq.2)
    have hpair : ContinuousOn (fun q : V × ℝ => (T (z q.2), q.1)) (univ ×ˢ Icc a b) :=
      (T.continuous.comp_continuousOn htime).prodMk continuous_fst.continuousOn
    have hcomp : ContinuousOn
        ((fun q : Packet × V => bandReconstruction K hK q.2 q.1) ∘
          (fun q : V × ℝ => (T (z q.2), q.1))) (univ ×ˢ Icc a b) :=
      (continuous_bandReconstruction_joint hK).comp_continuousOn hpair
    simpa only [Function.comp_def] using hcomp
  refine ⟨Φ, Φ', hcont u hu, hcont u' hu', ?_, ?_, ?_⟩
  · intro y t ht
    let R := (@packetAsRealMap Packet C³ _ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ Packet) (IsScalarTower.restrictScalars ℝ ℂ C³)
      (bandReconstruction K hK y)).comp T
    exact R.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)
  · intro t ht
    exact ae_bandReconstruction_fourier_eq hK (u t) (hband t ht)
  · intro t ht
    exact ae_bandReconstruction_fourier_eq hK (u' t) (hband' t ht)

private theorem continuousOn_realAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {J : Set ℝ}
    (Z : ℝ → H →L[ℝ] H) (hZ : ContinuousOn Z J) :
    ContinuousOn (fun t => (Z t).adjoint) J :=
  ContinuousLinearMap.adjoint.continuous.comp_continuousOn hZ

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 3000000 in
/-- The continuum backward adjoint and its time derivative admit the
    jointly continuous representatives used in the weak equation. -/
theorem exists_compactBand_backwardAdjoint_representatives {K : Set V} (hK : IsCompact K)
    {a b : ℝ} (hab : a < b) (A : ℝ → Packet →L[ℝ] Packet)
    (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K) :
    ∃ Φ Φ' : V × ℝ → C³,
      ContinuousOn Φ (univ ×ˢ Icc a b) ∧ ContinuousOn Φ' (univ ×ˢ Icc a b) ∧
      (∀ y t, t ∈ Icc a b → HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, (fun y => Φ (y, t)) =ᵐ[vol] (z t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Φ' (y, t)) =ᵐ[vol] ((A t).adjoint (z t) : V → C³)) := by
  let z' (t : ℝ) := (A t).adjoint (z t)
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hz'c : ContinuousOn z' (Icc a b) := (continuousOn_realAdjoint A hA).clm_apply hzc
  exact exists_compactBand_trajectory_representatives hK hab z z' hzc hz'c hz hband

end NavierStokes
