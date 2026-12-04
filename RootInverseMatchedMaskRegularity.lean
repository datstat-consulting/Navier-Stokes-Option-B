import RootBandedMatchedMaskMomentum

/-!
# Child differentiability from a matched root packet path

The inverse chart acts on the continuous real representatives. A derivative
of the root packet path therefore gives a child spacetime derivative even
when the child band and window move with the inverse chart.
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

private theorem relativeParabolicTime_swap_apply
    (rootScale childScale : ℝˣ) (rootOrigin childOrigin s : ℝ) :
    relativeParabolicTime childScale rootScale childOrigin rootOrigin
      (relativeParabolicTime rootScale childScale rootOrigin childOrigin s) = s := by
  unfold relativeParabolicTime
  rw [physicalTime_normalizedTime childScale.ne_zero]
  unfold normalizedTime physicalTime
  field_simp [rootScale.ne_zero]
  ring

private theorem differentiableWithinAt_child_of_pointwise_match
    {q t : ℝ} (hq : 0 < q) {J Jchild : Set ℝ}
    {w u : Velocity} (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space)
    (σ τ : ℝ → ℝ) (hclock : MapsTo τ Jchild J)
    (hστ : ∀ s, σ (τ s) = s) (hτσ : τ (σ t) = t) (ht : σ t ∈ Jchild)
    {τ' : ℝ} (hτ : HasDerivWithinAt τ τ' Jchild (σ t))
    {A' : Space →L[ℝ] Space} {b' : Space}
    (hA : HasDerivWithinAt (fun s => (E (τ s)).symm.toContinuousLinearMap) A' Jchild (σ t))
    (hb : HasDerivWithinAt (fun s => -(q⁻¹ • (E (τ s)).symm (d (τ s)))) b' Jchild (σ t))
    (hmatch : ∀ s ∈ J, ∀ y : Space, u (y, s) =
      q • spatialTranspose (E s).toContinuousLinearMap (w (q • E s y + d s, σ s)))
    (hu : ∀ y : Space, DifferentiableWithinAt ℝ u (univ ×ˢ J) (y, t)) (x : Space) :
    DifferentiableWithinAt ℝ w (univ ×ˢ Jchild) (x, σ t) := by
  let S : Set Spacetime := univ ×ˢ Jchild
  let p : Spacetime := (x, σ t)
  let A (s : ℝ) := (E (τ s)).symm.toContinuousLinearMap
  let b (s : ℝ) := -(q⁻¹ • A s (d (τ s)))
  let back (z : Spacetime) : Spacetime := (q⁻¹ • A z.2 z.1 + b z.2, τ z.2)
  let child (z : Spacetime) : Space := q⁻¹ • spatialTranspose (A z.2) (u (back z))
  have hfst : DifferentiableWithinAt ℝ (fun z : Spacetime => z.1) S p :=
    (ContinuousLinearMap.fst ℝ Space ℝ).differentiableAt.differentiableWithinAt
  have hsnd : DifferentiableWithinAt ℝ (fun z : Spacetime => z.2) S p :=
    (ContinuousLinearMap.snd ℝ Space ℝ).differentiableAt.differentiableWithinAt
  have hmaps : MapsTo (fun z : Spacetime => z.2) S Jchild := fun _ hz => hz.2
  have hA₀ : DifferentiableWithinAt ℝ A Jchild p.2 := hA.differentiableWithinAt
  have hb₀ : DifferentiableWithinAt ℝ b Jchild p.2 := hb.differentiableWithinAt
  have hAp : DifferentiableWithinAt ℝ (fun z : Spacetime => A z.2) S p :=
    DifferentiableWithinAt.comp (f := fun z : Spacetime => z.2) (g := A) p hA₀ hsnd hmaps
  have hbp : DifferentiableWithinAt ℝ (fun z : Spacetime => b z.2) S p :=
    DifferentiableWithinAt.comp (f := fun z : Spacetime => z.2) (g := b) p hb₀ hsnd hmaps
  have hτp : DifferentiableWithinAt ℝ (fun z : Spacetime => τ z.2) S p :=
    hτ.differentiableWithinAt.comp p hsnd hmaps
  have hback : DifferentiableWithinAt ℝ back S p :=
    (((hAp.clm_apply hfst).const_smul q⁻¹).add hbp).prodMk hτp
  have hp : back p = ((back p).1, t) := Prod.ext rfl hτσ
  have hroot : DifferentiableWithinAt ℝ u (univ ×ˢ J) (back p) := by
    rw [hp]
    exact hu _
  have hcomp : DifferentiableWithinAt ℝ (fun z => u (back z)) S p :=
    hroot.comp p hback (fun z hz => ⟨mem_univ _, hclock hz.2⟩)
  have htranspose : DifferentiableWithinAt ℝ (fun z : Spacetime => spatialTranspose (A z.2)) S p :=
    spatialTranspose.differentiableAt.comp_differentiableWithinAt p hAp
  have hchild : DifferentiableWithinAt ℝ child S p :=
    (htranspose.clm_apply hcomp).const_smul q⁻¹
  have heq : EqOn w child S := by
    intro z hz
    let s := τ z.2
    have hy : q • E s (back z).1 + d s = z.1 := by
      change q • E s (q⁻¹ • (E s).symm z.1 + -(q⁻¹ • (E s).symm (d s))) + d s = z.1
      simp only [map_add, map_neg, map_smul, ContinuousLinearEquiv.apply_symm_apply,
        smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hq.ne', one_smul]
      abel
    have hm : u (back z) = q • spatialTranspose (E s).toContinuousLinearMap (w z) := by
      have h := hmatch s (hclock hz.2) (back z).1
      change u (back z) = _ at h
      rw [hy, hστ z.2] at h
      exact h
    change w z = q⁻¹ • spatialTranspose (E s).symm.toContinuousLinearMap (u (back z))
    rw [hm, map_smul, smul_smul, inv_mul_cancel₀ hq.ne', one_smul, spatialTranspose_symm_apply]
  exact hchild.congr heq (heq (show p ∈ S from ⟨mem_univ _, ht⟩))

/-- Each canonical child readout has a joint derivative on the child strip
    when the matched root packet has a within-derivative. The inverse frame
    and displacement are differentiated on the child clock. -/
theorem hasFDerivWithinAt_childBandRealVelocity_of_matched_root
    (rootScale childScale : ℝˣ) (rootOrigin childOrigin : ℝ)
    (hq : 0 < (childScale : ℝ) / (rootScale : ℝ))
    {t : ℝ} {J Jchild : Set ℝ} (ht : t ∈ J)
    {Kchild Kroot : Set V} (hKchild : IsCompact Kchild) (hKroot : IsCompact Kroot)
    (wPacket uPacket : Fin 2 → ℝ → Packet) (uPacket' : Fin 2 → Packet)
    (hwband : ∀ i s, s ∈ Jchild → wPacket i s ∈ packetFourierBand Kchild)
    (huband : ∀ i s, s ∈ J → uPacket i s ∈ packetFourierBand Kroot)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) :
    let q := (childScale : ℝ) / (rootScale : ℝ)
    let σ := relativeParabolicTime rootScale childScale rootOrigin childOrigin
    let τ := relativeParabolicTime childScale rootScale childOrigin rootOrigin
    ∀ (hdet : ∀ s ∈ J, LinearMap.det (E s).toLinearEquiv.toLinearMap = 1)
      (_ : ∀ i s (hs : s ∈ J),
        uPacket i s = rootRelativeVelocityPacket q hq (E s) (hdet s hs) (d s) (wPacket i (σ s)))
      (_ : MapsTo σ J Jchild) (_ : MapsTo τ Jchild J)
      {A' : Space →L[ℝ] Space} {b' : Space},
      HasDerivWithinAt (fun s => (E (τ s)).symm.toContinuousLinearMap) A' Jchild (σ t) →
      HasDerivWithinAt (fun s => -(q⁻¹ • (E (τ s)).symm (d (τ s)))) b' Jchild (σ t) →
      (∀ i, HasDerivWithinAt (uPacket i) (uPacket' i) J t) →
      ∀ (i : Fin 2) (x : Space),
        let w := rootBandRealVelocity Kchild hKchild (wPacket i)
        HasFDerivWithinAt w (fderivWithin ℝ w (univ ×ˢ Jchild) (x, σ t))
          (univ ×ˢ Jchild) (x, σ t) := by
  intro q σ τ hdet hmatch hσmaps hτmaps A' b' hA hb hu i x w
  let u := rootBandRealVelocity Kroot hKroot (uPacket i)
  have hstrips (s : ℝ) (hs : s ∈ J) :
      ∀ y : Space, u (y, s) =
        q • spatialTranspose (E s).toContinuousLinearMap (w (q • E s y + d s, σ s)) := by
    have hwsmooth := contDiff_rootBandRealEvaluation Kchild hKchild (wPacket i (σ s))
    have husmooth := contDiff_rootBandRealEvaluation Kroot hKroot (uPacket i s)
    have hwrep : ∀ᵐ y ∂vol, complexPacketRealVelocity (wPacket i (σ s) y) = w (chart y, σ s) :=
      ae_rootBandRealEvaluation hKchild (hwband i (σ s) (hσmaps hs))
    have hurep : ∀ᵐ y ∂vol, complexPacketRealVelocity (uPacket i s y) = u (chart y, s) :=
      ae_rootBandRealEvaluation hKroot (huband i s hs)
    exact eq_of_rootRelativeVelocityPacket_real_representatives q hq (E s) (hdet s hs) (d s)
      (wPacket i (σ s)) (uPacket i s) (hmatch i s hs) hwsmooth.continuous husmooth.continuous hwrep hurep
  have hroot (y : Space) : DifferentiableWithinAt ℝ u (univ ×ˢ J) (y, t) :=
    (HasDerivWithinAt.hasFDerivWithinAt_rootBandRealVelocity hKroot (hu i) y).differentiableWithinAt
  have hτ : HasDerivWithinAt τ (((rootScale : ℝ) / (childScale : ℝ)) ^ 2) Jchild (σ t) :=
    (relativeParabolicTime_hasDerivAt childScale rootScale childOrigin rootOrigin (σ t)).hasDerivWithinAt
  have hw := differentiableWithinAt_child_of_pointwise_match hq E d σ τ hτmaps
    (relativeParabolicTime_swap_apply childScale rootScale childOrigin rootOrigin)
    (relativeParabolicTime_swap_apply rootScale childScale rootOrigin childOrigin t)
    (hσmaps ht) hτ hA hb hstrips hroot x
  exact hw.hasFDerivWithinAt

end NavierStokes
