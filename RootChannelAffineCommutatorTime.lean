import RootChannelAffineCommutator
import RootChannelMovingMaskMeasurability

open Filter MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVol

private theorem adjoint_moment_factor
    (A : Signal →L[ℂ] PhasePacket) (D : PhasePacket →L[ℂ] Signal)
    (R : PhasePacket →L[ℂ] PhasePacket) (hR : R.adjoint = R) :
    (D.comp (R.comp A)).adjoint = A.adjoint.comp (R.comp D.adjoint) :=
  calc
    _ = (R.comp A).adjoint.comp D.adjoint := ContinuousLinearMap.adjoint_comp D (R.comp A)
    _ = (A.adjoint.comp R.adjoint).comp D.adjoint := congrArg
      (fun L : PhasePacket →L[ℂ] Signal => L.comp D.adjoint) (ContinuousLinearMap.adjoint_comp R A)
    _ = (A.adjoint.comp R).comp D.adjoint := congrArg
      (fun L : PhasePacket →L[ℂ] PhasePacket => (A.adjoint.comp L).comp D.adjoint) hR
    _ = _ := rfl

set_option maxHeartbeats 1200000 in
/-- The transport commutator is measurable for moving phase masks because
each of its three factorizations uses the same real multiplier between
fixed bounded operators. -/
theorem aestronglyMeasurable_rootRankOneChannelCommutator_of_joint_mask
    {T : Type*} [MeasurableSpace T] {μ : Measure T}
    (A : Signal →L[ℂ] PhasePacket) (D : PhasePacket →L[ℂ] Signal) (c : ℝ)
    (a : T → V × V → ℝ) (hjoint : Measurable (Function.uncurry a))
    (ha : ∀ t, Measurable (a t)) (hab : ∀ t z, |a t z| ≤ 1)
    {f : T → Signal} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => rootRankOneChannelCommutator A D (realL2Multiplier (a t) (ha t) (hab t)) c (f t)) μ := by
  letI : MeasurableSpace.CountablyGenerated (V × V) := BorelSpace.countablyGenerated
  letI : IsSeparable phaseVol := isSeparable_of_sigmaFinite phaseVol
  let R (t : T) : PhasePacket →L[ℂ] PhasePacket := realL2Multiplier (a t) (ha t) (hab t)
  have hSelf (t : T) : (R t).adjoint = R t := realL2Multiplier_adjoint_eq (μ := phaseVol) (a t) (ha t) (hab t)
  have hMask (L : Signal →L[ℂ] PhasePacket) : AEStronglyMeasurable (fun t => R t (L (f t))) μ := by
    have h₀ : StronglyMeasurable (fun t => R t (L (hf.mk f t))) :=
      stronglyMeasurable_realL2Multiplier_apply_of_joint_mask (ν := phaseVol) a hjoint ha hab
        (L.continuous.comp_stronglyMeasurable hf.stronglyMeasurable_mk)
    exact h₀.aestronglyMeasurable.congr (hf.ae_eq_mk.symm.mono fun t ht => congrArg (fun x => R t (L x)) ht)
  have hForward : AEStronglyMeasurable (fun t => D (R t (A (f t)))) μ :=
    D.continuous.comp_aestronglyMeasurable (hMask A)
  have hBackward : AEStronglyMeasurable (fun t => A.adjoint (R t (D.adjoint (f t)))) μ :=
    A.adjoint.continuous.comp_aestronglyMeasurable (hMask D.adjoint)
  have hChannel : AEStronglyMeasurable (fun t => A.adjoint (R t (A (f t)))) μ :=
    A.adjoint.continuous.comp_aestronglyMeasurable (hMask A)
  have hSum : AEStronglyMeasurable (fun t => D (R t (A (f t))) + A.adjoint (R t (D.adjoint (f t))) +
      (c : ℂ) • A.adjoint (R t (A (f t)))) μ :=
    (hForward.add hBackward).add (hChannel.const_smul (c : ℂ))
  refine hSum.congr (Eventually.of_forall fun t => ?_)
  have hAdj := adjoint_moment_factor A D (R t) (hSelf t)
  change D (R t (A (f t))) + A.adjoint (R t (D.adjoint (f t))) + (c : ℂ) • A.adjoint (R t (A (f t))) =
    D (R t (A (f t))) + (D.comp ((R t).comp A)).adjoint (f t) + (c : ℂ) • A.adjoint (R t (A (f t)))
  exact congrArg (fun L : Signal →L[ℂ] Signal => D (R t (A (f t))) + L (f t) +
    (c : ℂ) • A.adjoint (R t (A (f t)))) hAdj.symm

end NavierStokes
