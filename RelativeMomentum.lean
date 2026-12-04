import PeriodicTime
import SpatialEnergy

/-!
# The equation for a velocity difference

The sliced spatial operators agree with the spacetime derivatives in
`SolvesOn`. Subtracting the two momentum equations leaves transport of
the difference and one strain term.
-/

open Filter Set
open scoped ContDiff

namespace NavierStokes

theorem squaredSpeed_hasDerivWithinAt {t : ℝ} {J : Set ℝ} {v : ℝ → Space} {v' : Space}
    (hvel : HasDerivWithinAt v v' J t) :
    HasDerivWithinAt (fun r => squaredSpeed (v r)) (2 * dotVelocity (v t) v') J t := by
  have hcomp (i : Fin 3) : HasDerivWithinAt (fun r => v r i) (v' i) J t :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt t hvel
  have hs := HasDerivWithinAt.fun_sum (u := (Finset.univ : Finset (Fin 3)))
    (fun i _ => (hcomp i).fun_pow 2)
  convert hs using 1
  simp only [dotVelocity, Fin.sum_univ_three, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ring

theorem hasDerivWithinAt_squaredSpeed {T t : ℝ} {u : Velocity}
    (hu : DifferentiableOn ℝ u (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    HasDerivWithinAt (fun r => squaredSpeed (u (x, r)))
      (2 * dotVelocity (u (x, t)) (timePartial u (x, t) (before T))) (Ico 0 T) t :=
  squaredSpeed_hasDerivWithinAt (time_slice_hasDerivWithinAt hu ht x)

private theorem fderiv_sub_before {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f g : Spacetime → F} (hf : DifferentiableOn ℝ f (before T))
    (hg : DifferentiableOn ℝ g (before T)) {z : Spacetime} (hz : z ∈ before T) :
    fderivWithin ℝ (fun y => f y - g y) (before T) z =
      fderivWithin ℝ f (before T) z - fderivWithin ℝ g (before T) z :=
  fderivWithin_fun_sub (uniqueDiffOn_before T z hz) (hf z hz) (hg z hz)

private theorem spacePartial_sub_before {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {T : ℝ} {f g : Spacetime → F} (hf : DifferentiableOn ℝ f (before T))
    (hg : DifferentiableOn ℝ g (before T)) {z : Spacetime} (hz : z ∈ before T) (j : Fin 3) :
    spacePartial j (fun y => f y - g y) z (before T) =
      spacePartial j f z (before T) - spacePartial j g z (before T) :=
  congrArg (fun L : Spacetime →L[ℝ] F => L (basis j, 0)) (fderiv_sub_before hf hg hz)

private theorem laplacian_sub_before {T : ℝ} {u v : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hv : ContDiffOn ℝ ∞ v (before T))
    {z : Spacetime} (hz : z ∈ before T) :
    laplacian (fun y => u y - v y) z (before T) =
      laplacian u z (before T) - laplacian v z (before T) := by
  let D := before T
  have hdu := hu.differentiableOn (by simp)
  have hdv := hv.differentiableOn (by simp)
  unfold laplacian
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  let f : Velocity := fun y => spacePartial j u y D
  let g : Velocity := fun y => spacePartial j v y D
  have heq : EqOn (fun y => spacePartial j (fun x => u x - v x) y D) (fun y => f y - g y) D :=
    fun _ hy => spacePartial_sub_before hdu hdv hy j
  calc
    spacePartial j (fun y => spacePartial j (fun x => u x - v x) y D) z D =
        spacePartial j (fun y => f y - g y) z D :=
      congrArg (fun L : Spacetime →L[ℝ] Space => L (basis j, 0)) (fderivWithin_congr' heq hz)
    _ = spacePartial j f z D - spacePartial j g z D :=
      spacePartial_sub_before ((smooth_spacePartial_before hu j).differentiableOn (by simp))
        ((smooth_spacePartial_before hv j).differentiableOn (by simp)) hz j

theorem spatialDivergence_slice {T t : ℝ} {u : Velocity}
    (hu : DifferentiableOn ℝ u (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialDivergence (fun y => u (y, t)) x = divergence u (x, t) (before T) := by
  unfold spatialDivergence divergence
  exact Finset.sum_congr rfl fun j _ => coordinateDerivative_vector_slice hu ht j j x

private theorem spatialLaplacian_slice {T t : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialLaplacian (fun y => u (y, t)) x = laplacian u (x, t) (before T) := by
  funext i
  simp only [spatialLaplacian, laplacian, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  have hfun : coordinateDerivative j (fun y => u (y, t) i) =
      (fun y => spacePartial j u (y, t) (before T) i) :=
    funext (coordinateDerivative_vector_slice (hu.differentiableOn (by simp)) ht i j)
  rw [hfun]
  exact coordinateDerivative_vector_slice ((smooth_spacePartial_before hu j).differentiableOn (by simp)) ht i j x

private theorem spatialGradient_slice {T t : ℝ} {p : Pressure}
    (hp : DifferentiableOn ℝ p (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialGradient (fun y => p (y, t)) x = gradient p (x, t) (before T) := by
  funext i
  exact coordinateDerivative_scalar_slice hp ht i x

private theorem transport_slice {T t : ℝ} {u v : Velocity}
    (hv : DifferentiableOn ℝ v (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    transportVelocity (fun y => u (y, t)) (fun y => v (y, t)) x =
      fderivWithin ℝ v (before T) (x, t) (u (x, t), 0) := by
  let z : Spacetime := (x, t)
  have hdecompose : (u z, (0 : ℝ)) = ∑ j : Fin 3, u z j • ((basis j, 0) : Spacetime) := by
    apply Prod.ext
    · ext i
      simp [Prod.fst_sum, Finset.sum_apply, basis, Pi.single_apply]
    · simp [Prod.snd_sum]
  funext i
  change (∑ j, u z j * coordinateDerivative j (fun y => v (y, t) i) x) =
    (fderivWithin ℝ v (before T) z (u z, 0)) i
  conv_rhs => rw [hdecompose, map_sum]
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => congrArg (fun a => u z j * a)
    (coordinateDerivative_vector_slice hv ht i j x)

theorem spatial_momentum {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) (x : Space) :
    let U := fun y => u (y, t)
    timePartial u (x, t) (before T) = ν • spatialLaplacian U x -
      transportVelocity U U x - spatialGradient (fun y => p (y, t)) x := by
  dsimp only
  rw [spatialLaplacian_slice hu.velocitySmooth ht,
    transport_slice (hu.velocitySmooth.differentiableOn (by simp)) ht,
    spatialGradient_slice (hu.pressureSmooth.differentiableOn (by simp)) ht]
  change timePartial u (x, t) (before T) = _ - advection u (x, t) (before T) - _
  have h := hu.momentum (x, t) ((mem_before (x, t) T).mpr ht)
  calc
    _ = (timePartial u (x, t) (before T) + advection u (x, t) (before T)) -
        advection u (x, t) (before T) := by abel
    _ = _ := by rw [h]; abel

/-- Classical momentum equation for the difference of two solutions on a common prefix. -/
theorem relative_momentum {T t ν : ℝ} {u₀ : Space → Space} {u v : Velocity} {p q : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hv : SolvesOn (before T) ν u₀ v q)
    (ht : t ∈ Ico 0 T) (x : Space) :
    let w := fun z => u z - v z
    let W := fun y => w (y, t)
    let U := fun y => u (y, t)
    let V := fun y => v (y, t)
    let r := fun y => p (y, t) - q (y, t)
    timePartial w (x, t) (before T) =
      ν • spatialLaplacian W x - transportVelocity U W x - transportVelocity W V x - spatialGradient r x := by
  dsimp only
  let w : Velocity := fun z => u z - v z
  let z : Spacetime := (x, t)
  let D := before T
  have hz : z ∈ D := (mem_before z T).mpr ht
  have hdu := hu.velocitySmooth.differentiableOn (by simp)
  have hdv := hv.velocitySmooth.differentiableOn (by simp)
  have hw : ContDiffOn ℝ ∞ w D := hu.velocitySmooth.sub hv.velocitySmooth
  have hr := hu.pressureSmooth.sub hv.pressureSmooth
  have hdt : timePartial w z D = timePartial u z D - timePartial v z D :=
    congrArg (fun L : Spacetime →L[ℝ] Space => L (0, 1)) (fderiv_sub_before hdu hdv hz)
  have hg : gradient (fun y => p y - q y) z D = gradient p z D - gradient q z D := by
    funext i
    exact spacePartial_sub_before (hu.pressureSmooth.differentiableOn (by simp))
      (hv.pressureSmooth.differentiableOn (by simp)) hz i
  have htransport : transportVelocity (fun y => u (y, t)) (fun y => w (y, t)) x +
      transportVelocity (fun y => w (y, t)) (fun y => v (y, t)) x =
        advection u z D - advection v z D := by
    rw [transport_slice (hw.differentiableOn (by simp)) ht, transport_slice hdv ht]
    change (fderivWithin ℝ w D z) (u z, 0) + (fderivWithin ℝ v D z) (w z, 0) = _
    have hdecomp : (w z, (0 : ℝ)) = (u z, 0) - (v z, 0) := by simp [w]
    rw [show fderivWithin ℝ w D z = _ from fderiv_sub_before hdu hdv hz,
      ContinuousLinearMap.sub_apply, hdecomp, map_sub]
    unfold advection
    abel
  have hduEq := hu.momentum z hz
  have hdvEq := hv.momentum z hz
  have hdiff : timePartial w z D + (advection u z D - advection v z D) =
      ν • (laplacian u z D - laplacian v z D) - (gradient p z D - gradient q z D) := by
    rw [hdt, smul_sub]
    calc
      _ = (timePartial u z D + advection u z D) - (timePartial v z D + advection v z D) := by abel
      _ = _ := by rw [hduEq, hdvEq]; abel
  have hcombined : timePartial w z D = ν • laplacian w z D -
      (transportVelocity (fun y => u (y, t)) (fun y => w (y, t)) x +
       transportVelocity (fun y => w (y, t)) (fun y => v (y, t)) x) -
      gradient (fun y => p y - q y) z D := by
    rw [htransport, hg, show laplacian w z D = _ from laplacian_sub_before hu.velocitySmooth hv.velocitySmooth hz]
    calc
      _ = (timePartial w z D + (advection u z D - advection v z D)) -
          (advection u z D - advection v z D) := by abel
      _ = _ := by rw [hdiff]; abel
  rw [← spatialLaplacian_slice hw ht, ← spatialGradient_slice (hr.differentiableOn (by simp)) ht] at hcombined
  simpa only [w, z, D, sub_sub] using hcombined

theorem relative_spatial_divergence_zero {T t ν : ℝ} {u₀ : Space → Space}
    {u v : Velocity} {p q : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hv : SolvesOn (before T) ν u₀ v q) (ht : t ∈ Ico 0 T) (x : Space) :
    spatialDivergence (fun y => u (y, t) - v (y, t)) x = 0 := by
  let w : Velocity := fun z => u z - v z
  have hdu := hu.velocitySmooth.differentiableOn (by simp)
  have hdv := hv.velocitySmooth.differentiableOn (by simp)
  have hw : DifferentiableOn ℝ w (before T) := hdu.sub hdv
  rw [show spatialDivergence (fun y => u (y, t) - v (y, t)) x = _ from spatialDivergence_slice hw ht x]
  have hz := (mem_before (x, t) T).mpr ht
  have hD : divergence w (x, t) (before T) =
      divergence u (x, t) (before T) - divergence v (x, t) (before T) := by
    simp only [divergence, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => congrFun (spacePartial_sub_before hdu hdv hz j) j
  rw [hD, hu.solenoidal _ hz, hv.solenoidal _ hz, sub_self]

end NavierStokes
