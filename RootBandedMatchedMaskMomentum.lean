import RootBandRealVelocityRegularity
import RootMatchedMaskMomentum

/-!
# Momentum of matched compact-band packet paths

The signed momentum identity applies to the real Fourier reconstruction of the
predecessor and enlarged packets on their respective strips.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- On a common root strip, match the two packets separately by the same
    affine change of variables. Their compact-band real readouts satisfy the
    signed momentum derivative, with the child time derivatives reconstructed
    from the child packet derivatives. -/
theorem hasDerivWithinAt_rootBandedMatchedMaskMomentumIncrement
    {t q ν : ℝ} (hq : 0 < q) {J Jchild : Set ℝ} (ht : t ∈ J)
    {Kchild Kroot : Set V} (hKchild : IsCompact Kchild) (hKroot : IsCompact Kroot)
    (wPacket uPacket : Fin 2 → ℝ → Packet) (wPacket' : Fin 2 → Packet)
    (hwband : ∀ i s, s ∈ Jchild → wPacket i s ∈ packetFourierBand Kchild)
    (huband : ∀ i s, s ∈ J → uPacket i s ∈ packetFourierBand Kroot)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (σ : ℝ → ℝ)
    (hdet : ∀ s ∈ J, LinearMap.det (E s).toLinearEquiv.toLinearMap = 1)
    (hmatch : ∀ i s (hs : s ∈ J),
      uPacket i s = rootRelativeVelocityPacket q hq (E s) (hdet s hs) (d s) (wPacket i (σ s)))
    (rootFrame childFrame : Space ≃L[ℝ] Space)
    (hframe : E t = relativeParabolicFrame rootFrame childFrame)
    (y : Space) {E' : Space →L[ℝ] Space} {d' : Space}
    (hE : HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) E' J t)
    (hd : HasDerivWithinAt d d' J t) (hσ : HasDerivWithinAt σ (q ^ 2) J t)
    (hclock : MapsTo σ J Jchild)
    (hwd : ∀ i, HasDerivWithinAt (wPacket i) (wPacket' i) Jchild (σ t)) :
    let w (i : Fin 2) := rootBandRealVelocity Kchild hKchild (wPacket i)
    let u (i : Fin 2) := rootBandRealVelocity Kroot hKroot (uPacket i)
    let p : Spacetime := (q • E t y + d t, σ t)
    let v := q • E' y + d'
    let D (i : Fin 2) : Spacetime →L[ℝ] Space :=
      (spatialFDeriv (w i) p).comp (ContinuousLinearMap.fst ℝ Space ℝ) +
      (ContinuousLinearMap.toSpanSingleton ℝ (rootBandRealEvaluation Kchild hKchild p.1 (wPacket' i))).comp
        (ContinuousLinearMap.snd ℝ Space ℝ)
    let R (i : Fin 2) := D i (0, 1) - ν • affineDiffusion childFrame (w i) p +
      spatialFDeriv (w i) p (affineSharp childFrame (w i p))
    let L (i : Fin 2) := ν • affineDiffusion rootFrame (u i) (y, t) -
      spatialFDeriv (u i) (y, t) (affineSharp rootFrame (u i (y, t)))
    HasDerivWithinAt (fun s => u 1 (y, s) - u 0 (y, s))
      (q • spatialTranspose E' (w 1 p - w 0 p) +
        q • spatialTranspose (E t).toContinuousLinearMap ((D 1 - D 0) (v, 0)) +
        (L 1 - L 0 + q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R 1 - R 0))) J t := by
  intro w u p v D R L
  have hwsmooth (i : Fin 2) (s : ℝ) : ContDiff ℝ ∞ (fun x => w i (x, s)) :=
    contDiff_rootBandRealEvaluation Kchild hKchild (wPacket i s)
  have husmooth (i : Fin 2) (s : ℝ) : ContDiff ℝ ∞ (fun x => u i (x, s)) :=
    contDiff_rootBandRealEvaluation Kroot hKroot (uPacket i s)
  have hwrep (i : Fin 2) (s : ℝ) (hs : s ∈ J) :
      ∀ᵐ x ∂vol, complexPacketRealVelocity (wPacket i (σ s) x) = w i (chart x, σ s) :=
    ae_rootBandRealEvaluation hKchild (hwband i (σ s) (hclock hs))
  have hurep (i : Fin 2) (s : ℝ) (hs : s ∈ J) :
      ∀ᵐ x ∂vol, complexPacketRealVelocity (uPacket i s x) = u i (chart x, s) :=
    ae_rootBandRealEvaluation hKroot (huband i s hs)
  have hw (i : Fin 2) :
      HasFDerivWithinAt (w i) (D i) (univ ×ˢ Jchild) (q • E t y + d t, σ t) :=
    HasDerivWithinAt.hasFDerivWithinAt_rootBandRealVelocity hKchild (hwd i) p.1
  exact HasFDerivWithinAt.rootMatchedMaskMomentumIncrement hq ht w u wPacket uPacket E d σ
    hdet hmatch (fun i s _ => (hwsmooth i (σ s)).continuous)
    (fun i s _ => (husmooth i s).continuous) hwrep hurep rootFrame childFrame hframe y
    hE hd hσ hclock hw (fun i => hwsmooth i (σ t))

end NavierStokes
