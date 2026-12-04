import RootRelativeMovingDerivative
import RootRelativeParabolicConvection
import RootRelativeParabolicDiffusion

open Set
open scoped ContDiff

namespace NavierStokes

/-- An actual child momentum residual transports as a force after
    accounting for the relative frame drift and stretching. This is the
    equation for the same field in the two charts, including for a
    localized child field. -/
theorem HasFDerivWithinAt.relativeParabolicMomentumResidual
    {t q ν : ℝ} {J Jchild : Set ℝ}
    (w : Velocity) (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (σ : ℝ → ℝ)
    (rootFrame childFrame : Space ≃L[ℝ] Space)
    (hframe : E t = relativeParabolicFrame rootFrame childFrame)
    (y : Space) {E' : Space →L[ℝ] Space} {d' : Space}
    (hE : HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) E' J t)
    (hd : HasDerivWithinAt d d' J t) (hσ : HasDerivWithinAt σ (q ^ 2) J t)
    (hclock : MapsTo σ J Jchild) {D : Spacetime →L[ℝ] Space}
    (hw : HasFDerivWithinAt w D (univ ×ˢ Jchild) (q • E t y + d t, σ t))
    (hslice : ContDiff ℝ ∞ (fun x => w (x, σ t))) :
    let p : Spacetime := (q • E t y + d t, σ t)
    let U (z : Spacetime) := q • spatialTranspose (E z.2).toContinuousLinearMap
      (w (q • E z.2 z.1 + d z.2, σ z.2))
    let v := q • E' y + d'
    let R := D (0, 1) - ν • affineDiffusion childFrame w p +
      spatialFDeriv w p (affineSharp childFrame (w p))
    HasDerivWithinAt (fun s => U (y, s))
      (q • spatialTranspose E' (w p) +
        q • spatialTranspose (E t).toContinuousLinearMap (D (v, 0)) +
        (ν • affineDiffusion rootFrame U (y, t) -
          spatialFDeriv U (y, t) (affineSharp rootFrame (U (y, t))) +
          q ^ 3 • spatialTranspose (E t).toContinuousLinearMap R)) J t := by
  intro p U v R
  let f (x : Space) := w (x, σ t)
  let P := spatialTranspose (E t).toContinuousLinearMap
  have hdiff' := affineDiffusion_relativeParabolicFrame q rootFrame childFrame (d t) y t f hslice
  dsimp only at hdiff'
  rw [← hframe] at hdiff'
  have hdiff : affineDiffusion rootFrame U (y, t) = q ^ 3 • P (affineDiffusion childFrame w p) :=
    hdiff'
  have hadv' := fderiv_relativeParabolicConvection q rootFrame childFrame f f
    (hslice.differentiable (by simp)) (d t) y
  dsimp only at hadv'
  rw [← hframe] at hadv'
  have hadv : spatialFDeriv U (y, t) (affineSharp rootFrame (U (y, t))) =
      q ^ 3 • P (spatialFDeriv w p (affineSharp childFrame (w p))) := hadv'
  have hsum : ν • affineDiffusion rootFrame U (y, t) -
      spatialFDeriv U (y, t) (affineSharp rootFrame (U (y, t))) + q ^ 3 • P R =
      q ^ 3 • P (D (0, 1)) := by
    rw [hdiff, hadv]
    dsimp only [R]
    simp only [map_add, map_sub, map_smul, smul_add, smul_sub, smul_smul]
    rw [mul_comm ν (q ^ 3)]
    abel
  change HasDerivWithinAt _ (q • spatialTranspose E' (w p) + q • P (D (v, 0)) +
    (ν • affineDiffusion rootFrame U (y, t) -
      spatialFDeriv U (y, t) (affineSharp rootFrame (U (y, t))) + q ^ 3 • P R)) J t
  rw [hsum]
  exact HasFDerivWithinAt.relativeParabolicOneForm w E d σ y hE hd hσ hclock hw

/-- The signed change between two transported velocities has the same
    force factor as each momentum residual. The diffusion, convection,
    drift and stretching differences retain their signs. -/
theorem HasFDerivWithinAt.relativeParabolicMomentumResidual_sub
    {t q ν : ℝ} {J Jchild : Set ℝ}
    (w₀ w₁ : Velocity) (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (σ : ℝ → ℝ)
    (rootFrame childFrame : Space ≃L[ℝ] Space)
    (hframe : E t = relativeParabolicFrame rootFrame childFrame)
    (y : Space) {E' : Space →L[ℝ] Space} {d' : Space}
    (hE : HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) E' J t)
    (hd : HasDerivWithinAt d d' J t) (hσ : HasDerivWithinAt σ (q ^ 2) J t)
    (hclock : MapsTo σ J Jchild) {D₀ D₁ : Spacetime →L[ℝ] Space}
    (hw₀ : HasFDerivWithinAt w₀ D₀ (univ ×ˢ Jchild) (q • E t y + d t, σ t))
    (hw₁ : HasFDerivWithinAt w₁ D₁ (univ ×ˢ Jchild) (q • E t y + d t, σ t))
    (hslice₀ : ContDiff ℝ ∞ (fun x => w₀ (x, σ t)))
    (hslice₁ : ContDiff ℝ ∞ (fun x => w₁ (x, σ t))) :
    let p : Spacetime := (q • E t y + d t, σ t)
    let U (w : Velocity) (z : Spacetime) := q • spatialTranspose (E z.2).toContinuousLinearMap
      (w (q • E z.2 z.1 + d z.2, σ z.2))
    let v := q • E' y + d'
    let R (w : Velocity) (D : Spacetime →L[ℝ] Space) :=
      D (0, 1) - ν • affineDiffusion childFrame w p + spatialFDeriv w p (affineSharp childFrame (w p))
    let L (u : Velocity) := ν • affineDiffusion rootFrame u (y, t) -
      spatialFDeriv u (y, t) (affineSharp rootFrame (u (y, t)))
    HasDerivWithinAt (fun s => U w₁ (y, s) - U w₀ (y, s))
      (q • spatialTranspose E' (w₁ p - w₀ p) +
        q • spatialTranspose (E t).toContinuousLinearMap ((D₁ - D₀) (v, 0)) +
        (L (U w₁) - L (U w₀) + q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R w₁ D₁ - R w₀ D₀)))
      J t := by
  intro p U v R L
  have h₀ := HasFDerivWithinAt.relativeParabolicMomentumResidual (ν := ν)
    w₀ E d σ rootFrame childFrame hframe y hE hd hσ hclock hw₀ hslice₀
  have h₁ := HasFDerivWithinAt.relativeParabolicMomentumResidual (ν := ν)
    w₁ E d σ rootFrame childFrame hframe y hE hd hσ hclock hw₁ hslice₁
  change HasDerivWithinAt (fun s => U w₀ (y, s))
    (q • spatialTranspose E' (w₀ p) + q • spatialTranspose (E t).toContinuousLinearMap (D₀ (v, 0)) +
      (L (U w₀) + q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R w₀ D₀))) J t at h₀
  change HasDerivWithinAt (fun s => U w₁ (y, s))
    (q • spatialTranspose E' (w₁ p) + q • spatialTranspose (E t).toContinuousLinearMap (D₁ (v, 0)) +
      (L (U w₁) + q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (R w₁ D₁))) J t at h₁
  convert h₁.sub h₀ using 1
  simp only [ContinuousLinearMap.sub_apply, map_sub, smul_sub]
  abel

end NavierStokes
