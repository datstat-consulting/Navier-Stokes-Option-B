import RootForcePacketAffineBound
import Mathlib.MeasureTheory.Group.Measure

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

private theorem continuous_rootVectorSignalTransport_apply (U : Signal →L[ℂ] Signal) :
    Continuous (rootVectorSignalTransport U) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  have h : Continuous (fun u : Packet => fun i : Fin 3 => U (C u i)) :=
    continuous_pi fun i => U.continuous.comp ((continuous_apply i).comp (P.continuous.comp C.continuous))
  exact (C.symm.continuous.comp P.symm.continuous).comp h

private theorem measurePreserving_rootForceAffineShift
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (c : V) :
    MeasurePreserving (fun x : V => A x + c) vol vol :=
  (measurePreserving_add_right vol c).comp (affine_measurePreserving_of_det_one A hdet)

private theorem rootParabolicForcePacket_eq_dilated_affineShift
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (b : V) (D : C³ →L[ℂ] C³) (u : Packet) :
    let c := q⁻¹ • b
    let L := (((q ^ (3 : ℕ) : ℝ) : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D
    let W := rootVectorSignalTransport (rootScalarDilationL2 q hq).toContinuousLinearMap u
    rootParabolicForcePacket q hq A hdet b D u =
      L.compLpL 2 vol (Lp.compMeasurePreserving (fun x : V => A x + c)
        (measurePreserving_rootForceAffineShift A hdet c) W) := by
  intro c L W
  let hA := measurePreserving_rootForceAffineShift A hdet c
  let v := Lp.compMeasurePreserving (fun x : V => A x + c) hA W
  have hW := coeFn_rootVectorSignalTransport_of_weighted_pullback
    (rootScalarDilationL2 q hq).toContinuousLinearMap (fun x => q • x)
    (quasiMeasurePreserving_rootScalarDilation q hq) (Real.sqrt (q ^ 3) : ℂ)
    (coeFn_rootScalarDilationL2 q hq) u
  have hcomp := hW.comp_tendsto hA.quasiMeasurePreserving.tendsto_ae
  have hsq : (↑(Real.sqrt (q ^ 3)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (pow_pos hq _)).ne'
  apply Lp.ext
  filter_upwards [coeFn_rootParabolicForcePacket q hq A hdet b D u, L.coeFn_compLpL (p := 2) (μ := vol) v,
    Lp.coeFn_compMeasurePreserving W hA, hcomp] with x h₁ h₂ h₃ h₄
  change W (A x + c) = (Real.sqrt (q ^ 3) : ℂ) • u (q • (A x + c)) at h₄
  change rootParabolicForcePacket q hq A hdet b D u x = L.compLpL 2 vol v x
  rw [h₁, h₂, h₃, Function.comp_apply, h₄]
  have harg : q • (A x + c) = A (q • x) + b := by
    rw [smul_add, ← map_smul A]
    change A (q • x) + q • (q⁻¹ • b) = _
    rw [smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
  rw [harg]
  change ((q ^ (3 : ℕ) : ℝ) : ℂ) • D (u (A (q • x) + b)) =
    (((q ^ (3 : ℕ) : ℝ) : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) •
      D ((Real.sqrt (q ^ 3) : ℂ) • (u (A (q • x) + b)))
  rw [map_smul D, smul_smul, div_mul_cancel₀ _ hsq]

set_option maxHeartbeats 1000000 in
/-- The spatial pullback and value map of the affine force are jointly
    continuous in time and in the unscaled `L²` force. -/
theorem continuous_rootParabolicForcePacket_uncurry
    {q : ℝ} (hq : 0 < q)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (b : ℝ → V) (hb : Continuous b) (D : ℝ → C³ →L[ℂ] C³) (hD : Continuous D) :
    Continuous (fun z : ℝ × Packet => rootParabolicForcePacket q hq
      (A z.1) (hdet z.1) (b z.1) (D z.1) z.2) := by
  let c (t : ℝ) : V := q⁻¹ • b t
  let M (t : ℝ) : C(V, V) := ⟨fun x => A t x + c t, (A t).continuous.add continuous_const⟩
  let L (t : ℝ) := (((q ^ (3 : ℕ) : ℝ) : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D t
  let W := rootVectorSignalTransport (rootScalarDilationL2 q hq).toContinuousLinearMap
  have hM : Continuous M := ContinuousMap.continuous_of_continuous_uncurry M
    (((hA.comp continuous_fst).clm_apply continuous_snd).add ((hb.const_smul q⁻¹).comp continuous_fst))
  have hMP (t : ℝ) : MeasurePreserving (M t) vol vol := measurePreserving_rootForceAffineShift (A t) (hdet t) (c t)
  have hW : Continuous W := continuous_rootVectorSignalTransport_apply _
  have hspace₀ : Continuous (fun z : ℝ × Packet =>
      Lp.compMeasurePreserving (M z.1) (hMP z.1) z.2) :=
    continuous_snd.compMeasurePreservingLp (hM.comp continuous_fst)
      (fun z : ℝ × Packet => hMP z.1) ENNReal.ofNat_ne_top
  have hpair : Continuous (fun z : ℝ × Packet => (z.1, W z.2)) :=
    continuous_fst.prodMk (hW.comp continuous_snd)
  have hspace : Continuous (fun z : ℝ × Packet =>
      Lp.compMeasurePreserving (M z.1) (hMP z.1) (W z.2)) := hspace₀.comp hpair
  have hL : Continuous (fun z : ℝ × Packet => (L z.1).compLpL 2 vol) :=
    (continuous_affineCoefficientLpLift (F := C³)).comp ((hD.const_smul _).comp continuous_fst)
  exact (hL.clm_apply hspace).congr fun z =>
    (rootParabolicForcePacket_eq_dilated_affineShift q hq (A z.1) (hdet z.1) (b z.1) (D z.1) z.2).symm

set_option maxHeartbeats 600000 in
/-- The negative Bessel coordinate of the actual affine force is strongly
    measurable for an a.e. strongly measurable `L²` force path. -/
theorem aestronglyMeasurable_negativeBesselSnapshot_rootParabolicForcePacket
    {μ : Measure ℝ} {q s : ℝ} (hq : 0 < q) (hs : 0 ≤ s)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    (b : ℝ → V) (hb : Continuous b) (D : ℝ → C³ →L[ℂ] C³) (hD : Continuous D)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => negativeBesselSnapshot s hs
      (rootParabolicForcePacket q hq (A t) (hdet t) (b t) (D t) (u t))) μ := by
  let F (z : ℝ × Packet) : Packet := rootParabolicForcePacket q hq (A z.1) (hdet z.1) (b z.1) (D z.1) z.2
  let B : Packet → Packet := negativeBesselSnapshot s hs
  let U (t : ℝ) : ℝ × Packet := (t, u t)
  have hF : Continuous F := continuous_rootParabolicForcePacket_uncurry hq A hdet hA b hb D hD
  have hB : Continuous B := continuous_negativeBesselSnapshot s hs
  have htime : AEStronglyMeasurable (id : ℝ → ℝ) μ := continuous_id.aestronglyMeasurable
  have hU : AEStronglyMeasurable U μ := htime.prodMk hu
  have hFU : AEStronglyMeasurable (F ∘ U) μ := hF.comp_aestronglyMeasurable hU
  change AEStronglyMeasurable (B ∘ (F ∘ U)) μ
  exact hB.comp_aestronglyMeasurable hFU

end NavierStokes
