import RootBandedMatchedMaskMomentum
import RootRelativeParabolicTestPullback

open MeasureTheory Set

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- The spatial momentum terms on a single time slice of the chart. -/
noncomputable def chartMomentumSpatial (ν : ℝ) (frame : ℝ → Space ≃L[ℝ] Space)
    (w : Velocity) (z : Spacetime) : Space :=
  ν • affineDiffusion (frame z.2) w z - spatialFDeriv w z (affineSharp (frame z.2) (w z))

/-- In the weak pairing, the signed physical momentum increment of two
    matched packet masks transforms with the exact child clock factor. The
    root residual includes the relative stretching and drift corrections. -/
theorem integral_rootBandedMatchedMaskMomentumIncrement
    {q ν origin a b : ℝ} (hq : 0 < q) (hab : a < b)
    {Kchild Kroot : Set V} (hKchild : IsCompact Kchild) (hKroot : IsCompact Kroot)
    (wPacket uPacket wPacket' : Fin 2 → ℝ → Packet)
    (E rootFrame childFrame : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space)
    (E' : ℝ → Space →L[ℝ] Space) (d' : ℝ → Space) (φ : Velocity) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc a b
    let Jchild := Icc (σ a) (σ b)
    ∀ (hdet : ∀ t ∈ J, LinearMap.det (E t).toLinearEquiv.toLinearMap = 1)
      (_ : ∀ i t (ht : t ∈ J),
        uPacket i t = rootRelativeVelocityPacket q hq (E t) (hdet t ht) (d t) (wPacket i (σ t)))
      (_ : ∀ i s, s ∈ Jchild → wPacket i s ∈ packetFourierBand Kchild)
      (_ : ∀ i t, t ∈ J → uPacket i t ∈ packetFourierBand Kroot)
      (_ : ∀ t ∈ J, E t = relativeParabolicFrame (rootFrame t) (childFrame (σ t)))
      (_ : ∀ t ∈ J, HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) (E' t) J t)
      (_ : ∀ t ∈ J, HasDerivWithinAt d (d' t) J t)
      (_ : ∀ i s, s ∈ Jchild → HasDerivWithinAt (wPacket i) (wPacket' i s) Jchild s),
      let w (i : Fin 2) := rootBandRealVelocity Kchild hKchild (wPacket i)
      let u (i : Fin 2) := rootBandRealVelocity Kroot hKroot (uPacket i)
      let F (z : Spacetime) :=
        rootBandRealEvaluation Kchild hKchild z.1 (wPacket' 1 z.2 - wPacket' 0 z.2) -
          (chartMomentumSpatial ν childFrame (w 1) z - chartMomentumSpatial ν childFrame (w 0) z)
      let R (x : Space) (t : ℝ) :=
        let p : Spacetime := (q • E t x + d t, σ t)
        let v := q • E' t x + d' t
        derivWithin (fun s => u 1 (x, s) - u 0 (x, s)) J t -
          (q • spatialTranspose (E' t) (w 1 p - w 0 p) +
            q • spatialTranspose (E t).toContinuousLinearMap
              (spatialFDeriv (w 1) p v - spatialFDeriv (w 0) p v) +
            (chartMomentumSpatial ν rootFrame (u 1) (x, t) -
              chartMomentumSpatial ν rootFrame (u 0) (x, t)))
      (∫ t in a..b, ∫ x : Space, dotVelocity (R x t) (φ (x, t))) =
        (q ^ 2)⁻¹ * (∫ s in σ a..σ b, ∫ y : Space,
          dotVelocity (F (y, s)) (relativeParabolicDualTest q origin E d φ (y, s))) := by
  intro σ J Jchild hdet hmatch hwband huband hframe hE hd hwderiv w u F R
  have hclock : MapsTo σ J Jchild := by
    intro t ht
    exact ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 _) (sq_nonneg q),
      mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) (sq_nonneg q)⟩
  have hdet' : ∀ t ∈ uIcc a b, LinearMap.det (E t).toLinearEquiv.toLinearMap = 1 := by
    rw [uIcc_of_le hab.le]
    exact hdet
  have hR (t : ℝ) (ht : t ∈ J) (x : Space) :
      R x t = q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (F (q • E t x + d t, σ t)) := by
    have hσ : HasDerivWithinAt σ (q ^ 2) J t := by
      simpa only [σ, id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const origin).const_mul (q ^ 2)).hasDerivWithinAt (s := J)
    have h := hasDerivWithinAt_rootBandedMatchedMaskMomentumIncrement
      (ν := ν) hq ht hKchild hKroot wPacket uPacket (fun i => wPacket' i (σ t))
      hwband huband E d σ hdet hmatch (rootFrame t) (childFrame (σ t)) (hframe t ht) x
      (hE t ht) (hd t ht) hσ hclock (fun i => hwderiv i (σ t) (hclock ht))
    have hderiv := h.derivWithin (uniqueDiffOn_Icc hab t ht)
    dsimp only [R, F]
    rw [hderiv]
    have hfst (z : Spacetime) : ContinuousLinearMap.fst ℝ Space ℝ z = z.1 := rfl
    have hsnd (z : Spacetime) : ContinuousLinearMap.snd ℝ Space ℝ z = z.2 := rfl
    simp only [chartMomentumSpatial, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.comp_apply, hfst, hsnd,
      ContinuousLinearMap.toSpanSingleton_apply, map_zero, one_smul, add_zero, zero_add,
      map_sub, map_add, smul_sub, smul_add, w, u]
    abel
  calc
    _ = ∫ t in a..b, ∫ x : Space,
        dotVelocity (q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (F (q • E t x + d t, σ t)))
          (φ (x, t)) := by
      apply intervalIntegral.integral_congr
      intro t ht
      have ht' : t ∈ J := by simpa only [uIcc_of_le hab.le] using ht
      exact integral_congr_ae (Filter.Eventually.of_forall fun x =>
        congrArg (fun v => dotVelocity v (φ (x, t))) (hR t ht' x))
    _ = _ := integral_relativeParabolicForcePairing q hq origin a b E d hdet' F φ

end NavierStokes
