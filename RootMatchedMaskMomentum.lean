import RootParabolicMaskTransport
import RootRelativeParabolicMomentum
import AffineLerayTransport
import PeriodicAffineComplexMovingWeak

/-!
# Momentum changes from matched root and child masks

The real readout of the transported packet determines the pointwise
velocity once the spatial representatives are continuous. Apply that
identity to the predecessor and enlarged masks on the same time strip.
-/

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

theorem complexPacketRealVelocity_complexAffineOperator (M : Space →L[ℝ] Space) (z : C³) :
    complexPacketRealVelocity (complexAffineOperator M z) = M (complexPacketRealVelocity z) := by
  let x := complexPacketRealVelocity z
  let y : Space := fun i => (z i).im
  have hz : z = complexAffineVelocity x + Complex.I • complexAffineVelocity y := by
    apply PiLp.ext
    intro i
    change z i = ((z i).re : ℂ) + Complex.I * ((z i).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  change complexPacketRealVelocity (complexAffineOperator M z) = M x
  conv_lhs => rw [hz]
  rw [map_add, map_smul, complexAffineOperator_apply_real, complexAffineOperator_apply_real]
  funext i
  change (((M x i : ℝ) : ℂ) + Complex.I * ((M y i : ℝ) : ℂ)).re = _
  simp [Complex.mul_re]

private theorem complexPacketRealVelocity_ofReal_smul (r : ℝ) (z : C³) :
    complexPacketRealVelocity ((r : ℂ) • z) = r • complexPacketRealVelocity z := by
  funext i
  change ((r : ℂ) * z i).re = r * (z i).re
  simp [Complex.mul_re]

theorem det_affineEuclideanFrame_eq (E : Space ≃L[ℝ] Space) :
    LinearMap.det (affineEuclideanFrame E).toLinearEquiv.toLinearMap =
      LinearMap.det E.toLinearEquiv.toLinearMap := by
  change LinearMap.det (chart.symm.toLinearEquiv.toLinearMap ∘ₗ
    E.toLinearEquiv.toLinearMap ∘ₗ chart.toLinearEquiv.toLinearMap) = _
  exact LinearMap.det_conj E.toLinearEquiv.toLinearMap chart.symm.toLinearEquiv

/-- Spatial transport with the relative parabolic velocity amplitude
    and covector action. -/
noncomputable def rootRelativeVelocityPacket (q : ℝ) (hq : 0 < q)
    (E : Space ≃L[ℝ] Space) (hdet : LinearMap.det E.toLinearEquiv.toLinearMap = 1)
    (d : Space) (u : Packet) : Packet :=
  let A := affineEuclideanFrame E
  let hA := (det_affineEuclideanFrame_eq E).trans hdet
  let U := rootParabolicSignalTransport q hq A hA (chart.symm d)
  let P := complexAffineOperator (spatialTranspose E.toContinuousLinearMap)
  let L := ((q : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • P
  L.compLpL 2 vol (rootVectorSignalTransport U u)

/-- Continuous real representatives of two matched packets agree
    pointwise after the physical chart change. -/
theorem eq_of_rootRelativeVelocityPacket_real_representatives
    (q : ℝ) (hq : 0 < q) (E : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det E.toLinearEquiv.toLinearMap = 1) (d : Space)
    (u uRoot : Packet) (hmatch : uRoot = rootRelativeVelocityPacket q hq E hdet d u)
    {f fRoot : Space → Space} (hf : Continuous f) (hfRoot : Continuous fRoot)
    (hrep : ∀ᵐ x ∂vol, complexPacketRealVelocity (u x) = f (chart x))
    (hrepRoot : ∀ᵐ x ∂vol, complexPacketRealVelocity (uRoot x) = fRoot (chart x)) :
    ∀ y : Space, fRoot y =
      q • spatialTranspose E.toContinuousLinearMap (f (q • E y + d)) := by
  let A := affineEuclideanFrame E
  let hA := (det_affineEuclideanFrame_eq E).trans hdet
  let b := chart.symm d
  let P := spatialTranspose E.toContinuousLinearMap
  let F (x : V) := A (q • x) + b
  have hF := quasiMeasurePreserving_rootParabolicSignalArgument hq A hA b
  have hcoords (x : V) : chart (F x) = q • E (chart x) + d := by
    simp only [F, b, A, affineEuclideanFrame, ContinuousLinearEquiv.trans_apply, map_add,
      ContinuousLinearEquiv.apply_symm_apply, map_smul]
  have htransport := coeFn_rootParabolicVelocityTransport q hq A hA b (q : ℂ)
    (complexAffineOperator P) u
  change ((rootRelativeVelocityPacket q hq E hdet d u : Packet) : V → C³) =ᵐ[vol]
    fun x => (q : ℂ) • complexAffineOperator P (u (F x)) at htransport
  have hrep' : (fun x : V => complexPacketRealVelocity (u x)) =ᵐ[vol] fun x => f (chart x) :=
    hrep
  have hchild := hrep'.comp_tendsto hF.tendsto_ae
  have he : (fun x : V => fRoot (chart x)) =ᵐ[vol]
      fun x => q • P (f (q • E (chart x) + d)) := by
    filter_upwards [hrepRoot, htransport, hchild] with x hr ht hc
    change complexPacketRealVelocity (u (F x)) = f (chart (F x)) at hc
    rw [← hr, hmatch, ht, complexPacketRealVelocity_ofReal_smul,
      complexPacketRealVelocity_complexAffineOperator, hc, hcoords]
  have hc : Continuous (fun x : V => q • P (f (q • E (chart x) + d))) := by
    exact (P.continuous.comp (hf.comp (((E.continuous.comp chart.continuous).const_smul q).add
      continuous_const))).const_smul q
  have heq := ((hfRoot.comp chart.continuous).ae_eq_iff_eq vol hc).mp he
  intro y
  simpa only [ContinuousLinearEquiv.apply_symm_apply] using congrFun heq (chart.symm y)

/-- Transport the signed physical momentum change between the two
    actual masked representatives. The packet equalities hold separately
    for the predecessor and enlarged masks throughout the root time strip. -/
theorem HasFDerivWithinAt.rootMatchedMaskMomentumIncrement
    {t q ν : ℝ} (hq : 0 < q) {J Jchild : Set ℝ} (ht : t ∈ J)
    (w u : Fin 2 → Velocity) (wPacket uPacket : Fin 2 → ℝ → Packet)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (σ : ℝ → ℝ)
    (hdet : ∀ s ∈ J, LinearMap.det (E s).toLinearEquiv.toLinearMap = 1)
    (hmatch : ∀ i s (hs : s ∈ J),
      uPacket i s = rootRelativeVelocityPacket q hq (E s) (hdet s hs) (d s) (wPacket i (σ s)))
    (hchild : ∀ i s, s ∈ J → Continuous (fun x => w i (x, σ s)))
    (hroot : ∀ i s, s ∈ J → Continuous (fun x => u i (x, s)))
    (hwrep : ∀ i s, s ∈ J → ∀ᵐ x ∂vol,
      complexPacketRealVelocity (wPacket i (σ s) x) = w i (chart x, σ s))
    (hurep : ∀ i s, s ∈ J → ∀ᵐ x ∂vol, complexPacketRealVelocity (uPacket i s x) = u i (chart x, s))
    (rootFrame childFrame : Space ≃L[ℝ] Space)
    (hframe : E t = relativeParabolicFrame rootFrame childFrame)
    (y : Space) {E' : Space →L[ℝ] Space} {d' : Space}
    (hE : HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) E' J t)
    (hd : HasDerivWithinAt d d' J t) (hσ : HasDerivWithinAt σ (q ^ 2) J t)
    (hclock : MapsTo σ J Jchild) {D : Fin 2 → Spacetime →L[ℝ] Space}
    (hw : ∀ i, HasFDerivWithinAt (w i) (D i) (univ ×ˢ Jchild) (q • E t y + d t, σ t))
    (hslice : ∀ i, ContDiff ℝ ∞ (fun x => w i (x, σ t))) :
    let p : Spacetime := (q • E t y + d t, σ t)
    let v := q • E' y + d'
    let R (i : Fin 2) := D i (0, 1) - ν • affineDiffusion childFrame (w i) p +
      spatialFDeriv (w i) p (affineSharp childFrame (w i p))
    let L (i : Fin 2) := ν • affineDiffusion rootFrame (u i) (y, t) -
      spatialFDeriv (u i) (y, t) (affineSharp rootFrame (u i (y, t)))
    HasDerivWithinAt (fun s => u 1 (y, s) - u 0 (y, s))
      (q • spatialTranspose E' (w 1 p - w 0 p) +
        q • spatialTranspose (E t).toContinuousLinearMap ((D 1 - D 0) (v, 0)) +
        (L 1 - L 0 + q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R 1 - R 0))) J t := by
  intro p v R L
  let U (i : Fin 2) (z : Spacetime) := q • spatialTranspose (E z.2).toContinuousLinearMap
    (w i (q • E z.2 z.1 + d z.2, σ z.2))
  have hpoint (i : Fin 2) (s : ℝ) (hs : s ∈ J) (x : Space) : u i (x, s) = U i (x, s) :=
    eq_of_rootRelativeVelocityPacket_real_representatives q hq (E s) (hdet s hs) (d s)
      (wPacket i (σ s)) (uPacket i s) (hmatch i s hs)
      (hchild i s hs) (hroot i s hs) (hwrep i s hs) (hurep i s hs) x
  have hAtSlice (i : Fin 2) : (fun x => u i (x, t)) = fun x => U i (x, t) :=
    funext (hpoint i t ht)
  have hL (i : Fin 2) : L i = ν • affineDiffusion rootFrame (U i) (y, t) -
      spatialFDeriv (U i) (y, t) (affineSharp rootFrame (U i (y, t))) := by
    have hdiff : affineDiffusion rootFrame (u i) (y, t) = affineDiffusion rootFrame (U i) (y, t) := by
      unfold affineDiffusion
      apply Finset.sum_congr rfl
      intro j _
      let b := rootFrame.symm (basis j)
      change fderiv ℝ (fun x => fderiv ℝ (fun z => u i (z, t)) x b) y b =
        fderiv ℝ (fun x => fderiv ℝ (fun z => U i (z, t)) x b) y b
      rw [hAtSlice i]
    have hconv : spatialFDeriv (u i) (y, t) (affineSharp rootFrame (u i (y, t))) =
        spatialFDeriv (U i) (y, t) (affineSharp rootFrame (U i (y, t))) := by
      unfold spatialFDeriv
      rw [hAtSlice i, hpoint i t ht y]
    dsimp only [L]
    rw [hdiff, hconv]
  have h := HasFDerivWithinAt.relativeParabolicMomentumResidual_sub (ν := ν)
    (w 0) (w 1) E d σ rootFrame childFrame hframe y hE hd hσ hclock
    (hw 0) (hw 1) (hslice 0) (hslice 1)
  change HasDerivWithinAt (fun s => U 1 (y, s) - U 0 (y, s))
    (q • spatialTranspose E' (w 1 p - w 0 p) +
      q • spatialTranspose (E t).toContinuousLinearMap ((D 1 - D 0) (v, 0)) +
      ((ν • affineDiffusion rootFrame (U 1) (y, t) -
        spatialFDeriv (U 1) (y, t) (affineSharp rootFrame (U 1 (y, t)))) -
        (ν • affineDiffusion rootFrame (U 0) (y, t) -
          spatialFDeriv (U 0) (y, t) (affineSharp rootFrame (U 0 (y, t)))) +
        q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R 1 - R 0))) J t at h
  rw [← hL 1, ← hL 0] at h
  have htime (s : ℝ) (hs : s ∈ J) :
      u 1 (y, s) - u 0 (y, s) = U 1 (y, s) - U 0 (y, s) := by
    rw [hpoint 1 s hs y, hpoint 0 s hs y]
  exact h.congr htime (htime t ht)

end NavierStokes
