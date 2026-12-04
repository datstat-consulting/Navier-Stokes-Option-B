import RootMaskedCollarForce
import RootPressureFreeStressActiveWindow
import RootProjectedStressForce

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "StressTwo" => Lp ComplexPressureStress 2 vol

private theorem abs_collarIndicator_le (K : Set V) (ξ : V) :
    |K.indicator (fun _ => (1 : ℝ)) ξ| ≤ 1 := by
  classical
  by_cases hξ : ξ ∈ K
  · rw [indicator_of_mem hξ, abs_one]
  · rw [indicator_of_notMem hξ, abs_zero]
    exact zero_le_one

set_option maxHeartbeats 1500000 in
/-- The active-window self-convection has a physical realization on the
    common input collar. Applying the actual finite phase mask minus
    the identity and then the outer Fourier symbol gives a force in the
    outer band. Its child norm uses bounds fixed by the two compact bands. -/
theorem exists_rootActiveWindowSignedMaskStress
    {Kvel Kin Kout : Set V} (hKvel : IsCompact Kvel) (hKin : IsCompact Kin) (hSub : Kout ⊆ Kin)
    {s : ℝ} (hs : 1 ≤ s)
    {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
    (hOuter : ∀ ξ ∉ Kout, pOuter ξ = 0) :
    ∃ H ≥ (0 : ℝ), ∃ B : Packet →L[ℝ] Packet,
      ∀ {ι : Type} {μ : Measure ℝ} [IsFiniteMeasure μ] (I : Finset ι)
      (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
      (_ : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
      (_ : ∀ j ∈ I, ∀ ξ ∉ Kin, p j ξ = 0)
      (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
      (a : ℝ → ι → V × V → ℝ) (_ : ∀ j ∈ I, Measurable (fun z : ℝ × (V × V) => a z.1 j z.2))
      (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
      (_ : ∀ t j z, 0 ≤ a t j z)
      {J : Set ℝ} (_ : MeasurableSet J)
      (w : ℝ → Packet) (_ : AEStronglyMeasurable w (μ.restrict J))
      (_ : ∀ t ∈ J, w t ∈ packetFourierBand Kvel)
      {E : ℝ} (_ : 0 ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖w t‖ ≤ E)
      (gInv : ℝ → C³ →L[ℂ] C³) (_ : AEStronglyMeasurable gInv μ)
      {M L : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ L) (_ : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
      (G : ℝ → C³ ≃L[ℂ] C³)
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L),
      let W := J.indicator w
      let S (t : ℝ) := velocityPressureStressL1 (W t) ((gInv t).compLpL 2 vol (W t))
      let U := (SNormLESNormFDerivOfEqConst C³ vol 2 : ℝ) *
        Real.sqrt (3 * (H ^ 2 * E ^ 2 * (μ J).toReal))
      let C := (L * (3 * (2 * Real.pi))) * (M * (Real.sqrt (E * U) * U))
      let F (t : ℝ) (v : Packet) := rootFrequencyProjectedForce pOuter hpOuter hbOuter
        (finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) v - v)
      ∃ T : ℝ → StressTwo,
        let c := Kin.indicator (fun _ => (1 : ℝ))
        let hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
        let z (t : ℝ) := rootVectorFrequencyMultiplier c hc (abs_collarIndicator_le Kin)
          (affineBesselStressDivergence (G t) s hs (T t))
        let u (t : ℝ) := B (z t)
        let Fchild (t : ℝ) := F t (u t)
        (∀ t, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) ∧
        (∀ t ∉ J, T t = 0) ∧
        (∀ t, u t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot s (zero_le_one.trans hs) (u t) = z t) ∧
        (∀ t (v : Packet), (∀ᵐ ξ ∂vol, ξ ∈ Kin →
          negativeBesselSnapshot s (zero_le_one.trans hs) v ξ =
            affineBesselStressDivergence (G t) s hs (T t) ξ) → F t v = Fchild t) ∧
        (∀ t, Fchild t ∈ packetFourierBand Kout) ∧
        MemLp Fchild (4 / 3) μ ∧
        (eLpNorm Fchild (4 / 3) μ).toReal ≤ 2 * ‖B‖ * C := by
  classical
  obtain ⟨H, hH, hSource⟩ := exists_rootPressureFreeStress_source_coordinates_of_activeWindow hKvel
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hKin s (zero_le_one.trans hs)
  refine ⟨H, hH, B, ?_⟩
  intro ι μ _ I p hp hb hpart hKinP ψ hψ a hJoint ha hab ha₀ J hJ w hw hBand E hE hEnergy
    gInv hInv M L hM hL hMetric G hG hGi hFrame W S U C F
  let c := Kin.indicator (fun _ => (1 : ℝ))
  have hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
  have hcJoint : Measurable (Function.uncurry (fun _ : ℝ => c)) := hc.comp measurable_snd
  obtain ⟨T, hST, hZero, _, _, hz, _, _, hZcap⟩ :=
    hSource hJ w hw hBand hE hEnergy gInv hInv hM hL hMetric G hG hGi hFrame hs
      (fun _ => c) hcJoint (fun _ => abs_collarIndicator_le Kin)
  let f (t : ℝ) := affineBesselStressDivergence (G t) s hs (T t)
  let z (t : ℝ) := rootVectorFrequencyMultiplier c hc (abs_collarIndicator_le Kin) (f t)
  let u (t : ℝ) := B (z t)
  let Fchild (t : ℝ) := F t (u t)
  have hU (t : ℝ) : u t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot s (zero_le_one.trans hs) (u t) = z t := by
    refine hB (z t) ?_
    filter_upwards [coeFn_rootVectorFrequencyMultiplier hc (abs_collarIndicator_le Kin) (f t)]
      with ξ hξ hOutside
    change z t ξ = 0
    rw [hξ, show c ξ = 0 from indicator_of_notMem hOutside _, Complex.ofReal_zero, zero_smul]
  have hExact (t : ℝ) (v : Packet) (hv : ∀ᵐ ξ ∂vol, ξ ∈ Kin →
      negativeBesselSnapshot s (zero_le_one.trans hs) v ξ = f t ξ) : F t v = Fchild t := by
    refine rootSignedMaskForce_eq_of_negativeCoordinate_eq_on_collar I (zero_le_one.trans hs)
      p hp hb ψ hψ (a t) (ha t) (hab t) hKinP hpOuter hbOuter
      (fun ξ ho => hOuter ξ (fun hk => ho (hSub hk))) ?_
    rw [(hU t).2]
    filter_upwards [hv, coeFn_rootVectorFrequencyMultiplier hc (abs_collarIndicator_le Kin) (f t)]
      with ξ hv hξ hInside
    have hOn : c ξ = 1 := indicator_of_mem hInside _
    rw [hv hInside, show z t ξ = _ from hξ, hOn, Complex.ofReal_one, one_smul]
  have hFband (t : ℝ) : Fchild t ∈ packetFourierBand Kout :=
    rootFrequencyProjectedForce_mem_packetFourierBand hpOuter hbOuter hOuter _
  have hUs : AEStronglyMeasurable u μ :=
    B.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hQ := aestronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hb ψ hψ a hJoint ha hab hUs
  have hFs : AEStronglyMeasurable Fchild μ :=
    (continuous_rootFrequencyProjectedForce hpOuter hbOuter).comp_aestronglyMeasurable (hQ.sub hUs)
  let m : ℝ := 2 * ‖B‖
  have hm : 0 ≤ m := mul_nonneg (by norm_num) (norm_nonneg _)
  let majorant := m • (fun t => ‖z t‖)
  have hMajorant : MemLp majorant (4 / 3) μ := hz.norm.const_smul m
  have hpoint : ∀ᵐ t ∂μ, ‖Fchild t‖ ≤ ‖majorant t‖ := Eventually.of_forall fun t => by
    have hQbound := norm_finiteRootVelocity_le I p hp hb hpart ψ hψ (a t) (ha t) (hab t) (ha₀ t) (u t)
    calc
      _ ≤ ‖finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) (u t) - u t‖ :=
        norm_rootFrequencyProjectedForce_le hpOuter hbOuter _
      _ ≤ ‖finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (hab t) (u t)‖ + ‖u t‖ := norm_sub_le _ _
      _ ≤ 2 * ‖u t‖ := (add_le_add hQbound le_rfl).trans_eq (two_mul _).symm
      _ ≤ m * ‖z t‖ := by
        rw [show m = 2 * ‖B‖ from rfl, mul_assoc]
        exact mul_le_mul_of_nonneg_left (B.le_opNorm (z t)) (by norm_num)
      _ = ‖majorant t‖ := (Real.norm_of_nonneg (mul_nonneg hm (norm_nonneg _))).symm
  have hF := hMajorant.of_le hFs hpoint
  have hBound : (eLpNorm Fchild (4 / 3) μ).toReal ≤ m * C := by
    calc
      _ ≤ (eLpNorm majorant (4 / 3) μ).toReal :=
        ENNReal.toReal_mono hMajorant.eLpNorm_lt_top.ne (eLpNorm_mono_ae hpoint)
      _ = m * (eLpNorm z (4 / 3) μ).toReal := by
        dsimp only [majorant]
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hm, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal hm, eLpNorm_norm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hZcap hm
  exact ⟨T, hST, hZero, hU, hExact, hFband, hF, hBound⟩

end NavierStokes
