import AffineMetricEnergy
import AffineTransportWork

/-!
# Spatial fluxes in the localized affine energy balance

The test `χ² g⁻¹ W` leaves fluxes where the cutoff varies. The identities
below retain the pressure flux when the pressure gradient is present.
-/

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem dot_comm (u v : Space) : dotVelocity u v = dotVelocity v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem continuous_dot {f g : Space → Space} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => dotVelocity (f x) (g x)) :=
  continuous_finset_sum _ fun j _ => (continuous_apply j |>.comp hf).mul (continuous_apply j |>.comp hg)

private theorem dot_sharp (e : Space ≃L[ℝ] Space) (v w : Space) :
    dotVelocity (affineSharp e v) w =
      dotVelocity (spatialTranspose e.symm.toContinuousLinearMap v)
        (spatialTranspose e.symm.toContinuousLinearMap w) := by
  let L := spatialTranspose e.symm.toContinuousLinearMap
  calc
    _ = dotVelocity w (e.symm (L v)) := dot_comm _ _
    _ = dotVelocity (L w) (L v) := (dotVelocity_spatialTranspose e.symm.toContinuousLinearMap w (L v)).symm
    _ = _ := dot_comm _ _

private theorem fderiv_postcomp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Space → E} (hf : Differentiable ℝ f) (L : E →L[ℝ] Space) (x v : Space) :
    fderiv ℝ (fun y => L (f y)) x v = L (fderiv ℝ f x v) := by
  exact congrArg (fun D : Space →L[ℝ] Space => D v) (L.hasFDerivAt.comp x (hf x).hasFDerivAt).fderiv

private theorem fderiv_cutoff_square {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (x v : Space) :
    fderiv ℝ (fun y => χ y ^ 2) x v = (2 * χ x) * fderiv ℝ χ x v := by
  simp only [pow_two]
  rw [fderiv_fun_mul (hχ x) (hχ x)]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private theorem dot_basis_smul (a b : ℝ) :
    dotVelocity (a • basis (0 : Fin 3)) (b • basis (0 : Fin 3)) = a * b := by
  simp [dotVelocity, basis, Fin.sum_univ_three]

private theorem integral_cutoff_directional_eq_neg {χ p : Space → ℝ} {v : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hp : ContDiff ℝ ∞ p)
    (hv : ContDiff ℝ ∞ v) (hdiv : ∀ x, spatialDivergence v x = 0) :
    (∫ x, χ x ^ 2 * fderiv ℝ p x (v x)) =
      -(∫ x, (2 * χ x * fderiv ℝ χ x (v x)) * p x) := by
  let b := basis (0 : Fin 3)
  let W (x : Space) := p x • b
  let Ψ (x : Space) := χ x ^ 2 • b
  have hW : ContDiff ℝ 1 W := (hp.smul contDiff_const).of_le (by simp)
  have hΨ : ContDiff ℝ 1 Ψ := ((hχ.pow 2).smul contDiff_const).of_le (by simp)
  have hΨc : HasCompactSupport Ψ := hχc.of_isClosed_subset (isClosed_tsupport _) <|
    closure_mono fun x hx hz => hx (by simp [Ψ, hz])
  have h := integral_dotVelocity_transport_eq_neg_of_divergence_zero hW hΨ
    (hv.of_le (by simp)) hΨc hdiv
  have hW' (x : Space) : fderiv ℝ W x (v x) = fderiv ℝ p x (v x) • b :=
    fderiv_postcomp (hp.differentiable (by simp)) ((ContinuousLinearMap.id ℝ ℝ).smulRight b) x (v x)
  have hΨ' (x : Space) : fderiv ℝ Ψ x (v x) = (2 * χ x * fderiv ℝ χ x (v x)) • b := by
    have hh := fderiv_postcomp ((hχ.pow 2).differentiable (by simp))
      ((ContinuousLinearMap.id ℝ ℝ).smulRight b) x (v x)
    change fderiv ℝ Ψ x (v x) = fderiv ℝ (fun y => χ y ^ 2) x (v x) • b at hh
    rw [hh, fderiv_cutoff_square (hχ.differentiable (by simp))]
  simpa only [hW', hΨ', W, Ψ, b, dot_basis_smul] using h

private theorem apply_eq_dot_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : Space →L[ℝ] E) (v : Space) : A v = ∑ i : Fin 3, v i • A (basis i) := by
  have hv : (∑ i : Fin 3, v i • basis i) = v := by
    ext j
    simp [basis, Pi.single_apply, Finset.sum_apply]
  simp only [← map_smul, ← map_sum, hv]

/-- A pressure gradient contributes a cutoff-shell flux in the energy test. -/
theorem integral_affinePressure_cutoff_work {χ : Space → ℝ} {W : Velocity} {p : Pressure}
    (e : Space ≃L[ℝ] Space) (τ : ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ (fun x => W (x, τ))) (hp : ContDiff ℝ ∞ (fun x => p (x, τ)))
    (hdiv : ∀ x, spatialDivergence (fun y => affineSharp e (W (y, τ))) x = 0) :
    (∫ x, χ x ^ 2 * dotVelocity (affineSharp e (W (x, τ))) (spatialPressureGradient p (x, τ))) =
      -(∫ x, (2 * χ x * fderiv ℝ χ x (affineSharp e (W (x, τ)))) * p (x, τ)) := by
  have h := integral_cutoff_directional_eq_neg hχ hχc hp ((affineSharp e).contDiff.comp hW) hdiv
  have hpoint (x : Space) : fderiv ℝ (fun y => p (y, τ)) x (affineSharp e (W (x, τ))) =
      dotVelocity (affineSharp e (W (x, τ))) (spatialPressureGradient p (x, τ)) := by
    rw [apply_eq_dot_basis]
    rfl
  simpa only [Function.comp_apply, hpoint] using h

private theorem fderiv_half_squaredSpeed {w : Space → Space} (hw : ContDiff ℝ ∞ w) (x v : Space) :
    fderiv ℝ (fun y => (1 / 2 : ℝ) * squaredSpeed (w y)) x v = dotVelocity (w x) (fderiv ℝ w x v) := by
  have hh (i j : Fin 3) : coordinateDerivative i (fun y => w y j) x = fderiv ℝ w x (basis i) j := by
    exact congrArg (fun D : Space →L[ℝ] ℝ => D (basis i))
      ((ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        ((hw.differentiable (by simp)) x).hasFDerivAt).fderiv
  have hcoord (i : Fin 3) : fderiv ℝ (fun y => squaredSpeed (w y)) x (basis i) =
      2 * dotVelocity (w x) (fderiv ℝ w x (basis i)) := by
    have h := coordinateDerivative_squaredSpeed hw i x
    simp_rw [hh] at h
    exact h
  have hderiv := ((smooth_squaredSpeed.comp hw).differentiable (by simp)) x
  have hmul : fderiv ℝ (fun y => (1 / 2 : ℝ) * squaredSpeed (w y)) x =
      (1 / 2 : ℝ) • fderiv ℝ (fun y => squaredSpeed (w y)) x := fderiv_const_mul hderiv (1 / 2 : ℝ)
  rw [hmul, ContinuousLinearMap.smul_apply, smul_eq_mul,
    apply_eq_dot_basis (fderiv ℝ (fun y => squaredSpeed (w y)) x) v, apply_eq_dot_basis (fderiv ℝ w x) v]
  simp only [hcoord, smul_eq_mul, dotVelocity, Finset.sum_apply, Pi.smul_apply, Fin.sum_univ_three]
  ring

/-- The metric transport work is the flux of the metric kinetic energy. The
    advecting field can be the raised velocity or another solenoidal drift. -/
theorem integral_affineTransport_cutoff_work {χ : Space → ℝ} {W : Velocity} {v : Space → Space}
    (e : Space ≃L[ℝ] Space) (τ : ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ (fun x => W (x, τ))) (hv : ContDiff ℝ ∞ v)
    (hdiv : ∀ x, spatialDivergence v x = 0) :
    (∫ x, χ x ^ 2 * dotVelocity (affineSharp e (W (x, τ))) (spatialFDeriv W (x, τ) (v x))) =
      -(∫ x, (2 * χ x * fderiv ℝ χ x (v x)) * affineOneFormEnergy e (W (x, τ))) := by
  let L := spatialTranspose e.symm.toContinuousLinearMap
  let V (x : Space) := L (W (x, τ))
  have hV : ContDiff ℝ ∞ V := L.contDiff.comp hW
  have hE : ContDiff ℝ ∞ (fun x => affineOneFormEnergy e (W (x, τ))) :=
    (contDiff_const (c := (1 / 2 : ℝ))).mul (smooth_squaredSpeed.comp hV)
  have hpoint (x : Space) : fderiv ℝ (fun y => affineOneFormEnergy e (W (y, τ))) x (v x) =
      dotVelocity (affineSharp e (W (x, τ))) (spatialFDeriv W (x, τ) (v x)) := by
    change fderiv ℝ (fun y => (1 / 2 : ℝ) * squaredSpeed (V y)) x (v x) = _
    rw [fderiv_half_squaredSpeed hV, dot_sharp]
    exact congrArg (dotVelocity (V x)) (fderiv_postcomp (hW.differentiable (by simp)) L x (v x))
  simpa only [hpoint] using integral_cutoff_directional_eq_neg hχ hχc hE hv hdiv

private theorem integral_directional_diffusion_cutoff {χ : Space → ℝ} {V : Space → Space}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hV : ContDiff ℝ ∞ V) (d : Space) :
    let D (x : Space) := fderiv ℝ V x d
    (∫ x, χ x ^ 2 * dotVelocity (V x) (fderiv ℝ D x d)) =
      -(∫ x, χ x ^ 2 * squaredSpeed (D x) +
        (2 * χ x * fderiv ℝ χ x d) * dotVelocity (V x) (D x)) := by
  intro D
  let Ψ (x : Space) := χ x ^ 2 • V x
  have hD : ContDiff ℝ ∞ D := (hV.fderiv_right (by simp)).clm_apply contDiff_const
  have hΨ : ContDiff ℝ 1 Ψ := ((hχ.pow 2).smul hV).of_le (by simp)
  have hΨc : HasCompactSupport Ψ := hχc.of_isClosed_subset (isClosed_tsupport _) <|
    closure_mono fun x hx hz => hx (by simp [Ψ, hz])
  have h := integral_dotVelocity_transport_eq_neg_of_divergence_zero (W := D) (Ψ := Ψ)
    (v := fun _ => d) (hD.of_le (by simp)) hΨ contDiff_const hΨc (fun x => by
      simp [spatialDivergence, coordinateDerivative])
  have hleft (x : Space) : dotVelocity (Ψ x) (fderiv ℝ D x d) =
      χ x ^ 2 * dotVelocity (V x) (fderiv ℝ D x d) := by
    simp only [Ψ, dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hright (x : Space) : dotVelocity (fderiv ℝ Ψ x d) (D x) =
      χ x ^ 2 * squaredSpeed (D x) + (2 * χ x * fderiv ℝ χ x d) * dotVelocity (V x) (D x) := by
    have hχ₂ := ((hχ.pow 2).differentiable (by simp)) x
    have hdV := (hV.differentiable (by simp)) x
    rw [show fderiv ℝ Ψ x = _ from fderiv_fun_smul hχ₂ hdV,
      ContinuousLinearMap.add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.smul_apply,
      fderiv_cutoff_square (hχ.differentiable (by simp))]
    change dotVelocity (χ x ^ 2 • D x + (2 * χ x * fderiv ℝ χ x d) • V x) (D x) = _
    simp only [dotVelocity, squaredSpeed, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
      Finset.sum_add_distrib, Finset.mul_sum, mul_assoc, pow_two]
  simpa only [hleft, hright] using h

/-- After integrating the affine diffusion by parts, the interior term is
    the exact metric dissipation and the error is supported where the cutoff
    varies. -/
theorem integral_affineDiffusion_cutoff_work {χ : Space → ℝ} {W : Velocity}
    (e : Space ≃L[ℝ] Space) (τ : ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ (fun x => W (x, τ))) :
    let L := spatialTranspose e.symm.toContinuousLinearMap
    let d (i : Fin 3) := e.symm (basis i)
    (∫ x, χ x ^ 2 * dotVelocity (affineSharp e (W (x, τ))) (affineDiffusion e W (x, τ))) =
      -(∫ x, χ x ^ 2 * affineOneFormDissipation e W (x, τ) +
        ∑ i : Fin 3, (2 * χ x * fderiv ℝ χ x (d i)) *
          dotVelocity (L (W (x, τ))) (L (spatialFDeriv W (x, τ) (d i)))) := by
  intro L d
  let V (x : Space) := L (W (x, τ))
  let D (i : Fin 3) (x : Space) := fderiv ℝ V x (d i)
  have hV : ContDiff ℝ ∞ V := L.contDiff.comp hW
  have hD (i : Fin 3) : ContDiff ℝ ∞ (D i) := (hV.fderiv_right (by simp)).clm_apply contDiff_const
  have hD_eq (i : Fin 3) (x : Space) : D i x = L (spatialFDeriv W (x, τ) (d i)) :=
    fderiv_postcomp (hW.differentiable (by simp)) L x (d i)
  let a (i : Fin 3) (x : Space) := χ x ^ 2 * dotVelocity (V x) (fderiv ℝ (D i) x (d i))
  let b (i : Fin 3) (x : Space) := χ x ^ 2 * squaredSpeed (D i x) +
    (2 * χ x * fderiv ℝ χ x (d i)) * dotVelocity (V x) (D i x)
  have hia (i : Fin 3) : Integrable (a i) := by
    have hc : Continuous (a i) := (hχ.continuous.pow 2).mul (continuous_dot hV.continuous
      (((hD i).continuous_fderiv (by simp)).clm_apply continuous_const))
    exact hc.integrable_of_hasCompactSupport (hχc.of_isClosed_subset (isClosed_tsupport _) <|
      closure_mono fun x hx hz => hx (by simp [a, hz]))
  have hib (i : Fin 3) : Integrable (b i) := by
    have hc : Continuous (b i) := ((hχ.continuous.pow 2).mul (smooth_squaredSpeed.continuous.comp (hD i).continuous)).add
      (((continuous_const.mul hχ.continuous).mul ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const)).mul
        (continuous_dot hV.continuous (hD i).continuous))
    exact hc.integrable_of_hasCompactSupport (hχc.of_isClosed_subset (isClosed_tsupport _) <|
      closure_mono fun x hx hz => hx (by simp [b, hz]))
  have hL (x : Space) : L (affineDiffusion e W (x, τ)) = ∑ i : Fin 3, fderiv ℝ (D i) x (d i) := by
    rw [affineDiffusion, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hs : ContDiff ℝ ∞ (fun y => spatialFDeriv W (y, τ) (d i)) :=
      (hW.fderiv_right (by simp)).clm_apply contDiff_const
    have hu := hs.differentiable (by simp)
    rw [show D i = fun y => L (spatialFDeriv W (y, τ) (d i)) from funext (hD_eq i)]
    exact (fderiv_postcomp hu L x (d i)).symm
  have heq₁ (x : Space) : χ x ^ 2 * dotVelocity (affineSharp e (W (x, τ))) (affineDiffusion e W (x, τ)) =
      ∑ i : Fin 3, a i x := by
    rw [dot_sharp]
    change χ x ^ 2 * dotVelocity (V x) (L (affineDiffusion e W (x, τ))) = _
    rw [hL]
    simp only [a, dotVelocity, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_comm
  have heq₂ (x : Space) : χ x ^ 2 * affineOneFormDissipation e W (x, τ) +
      (∑ i : Fin 3, (2 * χ x * fderiv ℝ χ x (d i)) *
        dotVelocity (V x) (L (spatialFDeriv W (x, τ) (d i)))) = ∑ i : Fin 3, b i x := by
    change χ x ^ 2 * (∑ i : Fin 3, squaredSpeed (L (spatialFDeriv W (x, τ) (d i)))) + _ = _
    simp only [b, hD_eq, Finset.sum_add_distrib, Finset.mul_sum]
  calc
    _ = ∫ x, ∑ i : Fin 3, a i x := integral_congr_ae (Eventually.of_forall heq₁)
    _ = -(∫ x, ∑ i : Fin 3, b i x) := by
      rw [integral_finset_sum _ (fun i _ => hia i), integral_finset_sum _ (fun i _ => hib i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => integral_directional_diffusion_cutoff hχ hχc hV (d i)
    _ = _ := congrArg Neg.neg (integral_congr_ae (Eventually.of_forall fun x => (heq₂ x).symm))

/-- Test the spatial part of the forced affine equation against `χ² g⁻¹ W`.
    `Q` is the time derivative after the metric stretching cancels. -/
theorem integral_affineCutoff_energy_rate {χ : Space → ℝ} {W : Velocity} {p : Pressure}
    {v Q R : Space → Space} (e : Space ≃L[ℝ] Space) (τ ν γ : ℝ)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ (fun x => W (x, τ))) (hp : ContDiff ℝ ∞ (fun x => p (x, τ)))
    (hv : ContDiff ℝ ∞ v) (hR : Continuous R) (hdiv : ∀ x, spatialDivergence v x = 0)
    (hsharp : ∀ x, spatialDivergence (fun y => affineSharp e (W (y, τ))) x = 0)
    (heq : ∀ x, Q x = ν • affineDiffusion e W (x, τ) - spatialFDeriv W (x, τ) (v x) -
      γ • spatialPressureGradient p (x, τ) + R x) :
    let L := spatialTranspose e.symm.toContinuousLinearMap
    let d (i : Fin 3) := e.symm (basis i)
    let Z (x : Space) := affineSharp e (W (x, τ))
    (∫ x, χ x ^ 2 * dotVelocity (Z x) (Q x)) +
      ν * (∫ x, χ x ^ 2 * affineOneFormDissipation e W (x, τ) +
        ∑ i : Fin 3, (2 * χ x * fderiv ℝ χ x (d i)) *
          dotVelocity (L (W (x, τ))) (L (spatialFDeriv W (x, τ) (d i)))) =
      (∫ x, χ x ^ 2 * dotVelocity (Z x) (R x)) +
      (∫ x, (2 * χ x * fderiv ℝ χ x (v x)) * affineOneFormEnergy e (W (x, τ))) +
      γ * (∫ x, (2 * χ x * fderiv ℝ χ x (Z x)) * p (x, τ)) := by
  intro L d Z
  have hZ : Continuous Z := (affineSharp e).continuous.comp hW.continuous
  let I (g : Space → Space) (x : Space) := χ x ^ 2 * dotVelocity (Z x) (g x)
  have hi {g : Space → Space} (hg : Continuous g) : Integrable (I g) :=
    ((hχ.continuous.pow 2).mul (continuous_dot hZ hg)).integrable_of_hasCompactSupport
      (hχc.of_isClosed_subset (isClosed_tsupport _) <| closure_mono fun x hx hz => hx (by simp [hz]))
  let vis (x : Space) := affineDiffusion e W (x, τ)
  let adv (x : Space) := spatialFDeriv W (x, τ) (v x)
  let prs (x : Space) := spatialPressureGradient p (x, τ)
  have hvis : Continuous vis := by
    apply continuous_finset_sum
    intro i _
    have hs : ContDiff ℝ ∞ (fun x => spatialFDeriv W (x, τ) (d i)) :=
      (hW.fderiv_right (by simp)).clm_apply contDiff_const
    exact (hs.continuous_fderiv (by simp)).clm_apply continuous_const
  have hadv : Continuous adv := (hW.continuous_fderiv (by simp)).clm_apply hv.continuous
  have hprs : Continuous prs := continuous_pi fun i =>
    (hp.continuous_fderiv (by simp)).clm_apply continuous_const
  let G (x : Space) := ν * I vis x
  let P (x : Space) := γ * I prs x
  have hG : Integrable G := (hi hvis).const_mul ν
  have hP : Integrable P := (hi hprs).const_mul γ
  have hI : I Q = G - I adv - P + I R := by
    funext x
    simp only [G, P, I, heq, vis, adv, prs, dotVelocity, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Fin.sum_univ_three]
    ring
  have hsplit : (∫ x, I Q x) = ν * (∫ x, I vis x) - (∫ x, I adv x) - γ * (∫ x, I prs x) +
      (∫ x, I R x) := by
    have h₁ : (∫ x, (G - I adv) x) = (∫ x, G x) - ∫ x, I adv x := integral_sub hG (hi hadv)
    have h₂ : (∫ x, (G - I adv - P) x) = (∫ x, (G - I adv) x) - ∫ x, P x :=
      integral_sub (hG.sub (hi hadv)) hP
    calc
      _ = (∫ x, (G - I adv - P + I R) x) := congrArg (fun f : Space → ℝ => ∫ x, f x) hI
      _ = (∫ x, (G - I adv - P) x) + ∫ x, I R x := integral_add ((hG.sub (hi hadv)).sub hP) (hi hR)
      _ = _ := by
        rw [h₂, h₁]
        simp only [G, P, integral_const_mul]
  change (∫ x, I Q x) + _ = _
  rw [hsplit]
  have hdif := integral_affineDiffusion_cutoff_work e τ hχ hχc hW
  have htra := integral_affineTransport_cutoff_work e τ hχ hχc hW hv hdiv
  have hpre := integral_affinePressure_cutoff_work e τ hχ hχc hW hp hsharp
  change (∫ x, I vis x) = _ at hdif
  change (∫ x, I adv x) = _ at htra
  change (∫ x, I prs x) = _ at hpre
  rw [hdif, htra, hpre]
  ring

end NavierStokes
