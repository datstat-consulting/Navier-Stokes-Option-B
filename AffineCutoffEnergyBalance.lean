import AffineCutoff
import AffineLocalizedEnergy
import AffineMetricLp
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time-integrated energy of a smooth affine cutoff field

The time derivative of the inverse metric cancels the affine stretching.
Testing the remaining equation leaves the cutoff fluxes identified in
`AffineLocalizedEnergy` and the work of the residual.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

private theorem integral_time_change_of_compact_support {K : Set Space} {a b : ℝ}
    {f D : Spacetime → ℝ} (hab : a ≤ b) (hK : IsCompact K)
    (hf : ContinuousOn f (univ ×ˢ Icc a b)) (hD : ContinuousOn D (univ ×ˢ Icc a b))
    (hfK : ∀ t ∈ Icc a b, ∀ x ∉ K, f (x, t) = 0)
    (hDK : ∀ t ∈ Icc a b, ∀ x ∉ K, D (x, t) = 0)
    (hderiv : ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun r => f (x, r)) (D (x, t)) (Icc a b) t) :
    (∫ x, f (x, b)) - (∫ x, f (x, a)) = ∫ t in a..b, ∫ x, D (x, t) := by
  have hFTC (x : Space) : (∫ t in a..b, D (x, t)) = f (x, b) - f (x, a) := by
    have hm : MapsTo (fun t => (x, t)) (Icc a b) (univ ×ˢ Icc a b) := fun _ ht => ⟨mem_univ _, ht⟩
    have hc : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hf.comp hc.continuousOn hm) ?_
      ((hD.comp hc.continuousOn hm).intervalIntegrable_of_Icc hab)
    intro t ht
    exact (hderiv t (Ioo_subset_Icc_self ht) x).hasDerivAt
      (mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self)
  have hInt : IntegrableOn D (K ×ˢ Icc a b) ((volume : Measure Space).prod (volume : Measure ℝ)) :=
    (hD.mono fun _ hz => ⟨mem_univ _, hz.2⟩).integrableOn_compact (hK.prod isCompact_Icc)
  have hi (t : ℝ) (ht : t ∈ Icc a b) : IntegrableOn (fun x => f (x, t)) K :=
    (hf.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun x _ => ⟨mem_univ x, ht⟩)).integrableOn_compact hK
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  calc
    _ = (∫ x in K, f (x, b) - f (x, a)) := by
      rw [integral_sub (hi b hb) (hi a ha), setIntegral_eq_integral_of_forall_compl_eq_zero (hfK b hb),
        setIntegral_eq_integral_of_forall_compl_eq_zero (hfK a ha)]
    _ = ∫ x in K, ∫ t in Icc a b, D (x, t) := by
      simp_rw [← hFTC, intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ = ∫ z in K ×ˢ Icc a b, D z ∂(volume : Measure Space).prod (volume : Measure ℝ) :=
      (setIntegral_prod _ hInt).symm
    _ = ∫ z in Icc a b ×ˢ K, D z.swap ∂(volume : Measure ℝ).prod (volume : Measure Space) :=
      (setIntegral_prod_swap _ _ _).symm
    _ = _ := by
      rw [setIntegral_prod (fun z : ℝ × Space => D z.swap) hInt.swap,
        intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
      exact setIntegral_congr_fun measurableSet_Icc fun t ht =>
        setIntegral_eq_integral_of_forall_compl_eq_zero (hDK t ht)

private theorem spatialFDeriv_eq_comp_inl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (hf : Differentiable ℝ f) (z : Spacetime) :
    spatialFDeriv f z = (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ Space ℝ) := by
  have hline : HasFDerivAt (fun y : Space => (y, z.2)) (ContinuousLinearMap.inl ℝ Space ℝ) z.1 := by
    simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using
      (ContinuousLinearMap.inl ℝ Space ℝ).hasFDerivAt.add_const ((0 : Space), z.2)
  exact ((hf z).hasFDerivAt.comp z.1 hline).fderiv

theorem contDiff_spatialFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Spacetime → E} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (spatialFDeriv f) := by
  have heq : spatialFDeriv f = fun z => (fderiv ℝ f z).comp (ContinuousLinearMap.inl ℝ Space ℝ) :=
    funext (spatialFDeriv_eq_comp_inl (hf.differentiable (by simp)))
  rw [heq]
  exact ((ContinuousLinearMap.compL ℝ Space Spacetime E).flip
    (ContinuousLinearMap.inl ℝ Space ℝ)).contDiff.comp (hf.fderiv_right (by simp))

private theorem continuousOn_affineDiffusion_strip {F : ℝ → Space ≃L[ℝ] Space}
    {J : Set ℝ} {W : Velocity} (hW : ContDiff ℝ ∞ W)
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J) :
    ContinuousOn (fun z => affineDiffusion (F z.2) W z) (univ ×ˢ J) := by
  have hS := contDiff_spatialFDeriv hW
  let d (i : Fin 3) (z : Spacetime) := (F z.2).symm (basis i)
  have hd (i : Fin 3) : ContinuousOn (d i) (univ ×ˢ J) :=
    (hF.comp continuous_snd.continuousOn (fun _ hz => hz.2)).clm_apply continuousOn_const
  have hterm (i : Fin 3) (z : Spacetime) :
      spatialFDeriv (fun q => spatialFDeriv W q (d i z)) z (d i z) =
        fderiv ℝ (spatialFDeriv W) z (d i z, 0) (d i z) := by
    let E := ContinuousLinearMap.apply ℝ Space (d i z)
    have hh : HasFDerivAt (fun q => E (spatialFDeriv W q))
        (E.comp (fderiv ℝ (spatialFDeriv W) z)) z :=
      E.hasFDerivAt.comp z ((hS.differentiable (by simp)) z).hasFDerivAt
    have hdiff : Differentiable ℝ (fun q => E (spatialFDeriv W q)) :=
      (E.contDiff.comp hS).differentiable (by simp)
    calc
      _ = fderiv ℝ (fun q => E (spatialFDeriv W q)) z (d i z, 0) := by
        exact congrArg (fun A : Space →L[ℝ] Space => A (d i z)) (spatialFDeriv_eq_comp_inl hdiff z)
      _ = _ := by rw [hh.fderiv]; rfl
  simp only [affineDiffusion]
  change ContinuousOn (fun z : Spacetime => ∑ i : Fin 3,
    spatialFDeriv (fun q => spatialFDeriv W q (d i z)) z (d i z)) (univ ×ˢ J)
  simp_rw [hterm]
  exact continuousOn_finset_sum _ fun i _ =>
    (((hS.continuous_fderiv (by simp)).continuousOn).clm_apply ((hd i).prodMk continuousOn_const)).clm_apply (hd i)

noncomputable def affineCutoffEnergy (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W : Velocity) (t : ℝ) : ℝ :=
  ∫ x, χ x ^ 2 * affineOneFormEnergy (F t) (W (x, t))

private noncomputable def diffusionFlux (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W : Velocity) (z : Spacetime) : ℝ :=
  let L := spatialTranspose (F z.2).symm.toContinuousLinearMap
  ∑ i : Fin 3, (2 * χ z.1 * fderiv ℝ χ z.1 ((F z.2).symm (basis i))) *
    dotVelocity (L (W z)) (L (spatialFDeriv W z ((F z.2).symm (basis i))))

private noncomputable def transportFlux (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W v : Velocity) (z : Spacetime) : ℝ :=
  (2 * χ z.1 * fderiv ℝ χ z.1 (v z)) * affineOneFormEnergy (F z.2) (W z)

private noncomputable def pressureFlux (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W : Velocity) (p : Pressure) (z : Spacetime) : ℝ :=
  (2 * χ z.1 * fderiv ℝ χ z.1 (affineSharp (F z.2) (W z))) * p z

/-- The signed work of transport, pressure, and diffusion at the cutoff. -/
noncomputable def affineCutoffBoundaryWork (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W v : Velocity) (p : Pressure) (ν γ : ℝ) (z : Spacetime) : ℝ :=
  transportFlux χ F W v z + γ * pressureFlux χ F W p z - ν * diffusionFlux χ F W z

private theorem continuousOn_dot {J : Set Spacetime} {v w : Spacetime → Space}
    (hv : ContinuousOn v J) (hw : ContinuousOn w J) :
    ContinuousOn (fun z => dotVelocity (v z) (w z)) J :=
  continuousOn_finset_sum _ fun i _ =>
    ((continuous_apply i).comp_continuousOn hv).mul ((continuous_apply i).comp_continuousOn hw)

private theorem continuousOn_affineCutoffFluxes {J : Set ℝ} {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure}
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hW : ContinuousOn W (univ ×ˢ J)) (hDW : ContinuousOn (spatialFDeriv W) (univ ×ˢ J))
    (hv : ContinuousOn v (univ ×ˢ J)) (hp : ContinuousOn p (univ ×ˢ J)) :
    ContinuousOn (diffusionFlux χ F W) (univ ×ˢ J) ∧
      ContinuousOn (transportFlux χ F W v) (univ ×ˢ J) ∧
      ContinuousOn (pressureFlux χ F W p) (univ ×ˢ J) := by
  let S : Set Spacetime := univ ×ˢ J
  let A (z : Spacetime) := (F z.2).symm.toContinuousLinearMap
  let L (z : Spacetime) := spatialTranspose (A z)
  let d (i : Fin 3) (z : Spacetime) := A z (basis i)
  have hA : ContinuousOn A S := hF.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hL : ContinuousOn L S := spatialTranspose.continuous.comp_continuousOn hA
  have hd (i : Fin 3) : ContinuousOn (d i) S := hA.clm_apply continuousOn_const
  have hZ : ContinuousOn (fun z => affineSharp (F z.2) (W z)) S := (hA.clm_comp hL).clm_apply hW
  have hV : ContinuousOn (fun z => L z (W z)) S := hL.clm_apply hW
  have hχS : ContinuousOn (fun z : Spacetime => χ z.1) S :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hχD : ContinuousOn (fun z : Spacetime => fderiv ℝ χ z.1) S :=
    ((hχ.continuous_fderiv (by simp)).comp continuous_fst).continuousOn
  have hEnergy : ContinuousOn (fun z => affineOneFormEnergy (F z.2) (W z)) S :=
    continuousOn_const.mul (smooth_squaredSpeed.continuous.comp_continuousOn hV)
  have hGrad (i : Fin 3) : ContinuousOn (fun z => L z (spatialFDeriv W z (d i z))) S :=
    hL.clm_apply (hDW.clm_apply (hd i))
  have hDiff : ContinuousOn (diffusionFlux χ F W) S := continuousOn_finset_sum _ fun i _ =>
    (((continuousOn_const.mul hχS).mul (hχD.clm_apply (hd i))).mul (continuousOn_dot hV (hGrad i)))
  have hTrans : ContinuousOn (transportFlux χ F W v) S :=
    ((continuousOn_const.mul hχS).mul (hχD.clm_apply hv)).mul hEnergy
  have hPressure : ContinuousOn (pressureFlux χ F W p) S :=
    ((continuousOn_const.mul hχS).mul (hχD.clm_apply hZ)).mul hp
  exact ⟨hDiff, hTrans, hPressure⟩

/-- The physical cutoff flux is continuous on a strip from the velocity,
    its spatial derivative, the inverse frame and the recovered pressure. -/
theorem continuousOn_affineCutoffBoundaryWork {J : Set ℝ} {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ : ℝ}
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J)
    (hW : ContinuousOn W (univ ×ˢ J)) (hDW : ContinuousOn (spatialFDeriv W) (univ ×ˢ J))
    (hv : ContinuousOn v (univ ×ˢ J)) (hp : ContinuousOn p (univ ×ˢ J)) :
    ContinuousOn (affineCutoffBoundaryWork χ F W v p ν γ) (univ ×ˢ J) := by
  obtain ⟨hDiff, hTrans, hPressure⟩ := continuousOn_affineCutoffFluxes hχ hF hW hDW hv hp
  exact (hTrans.add (continuousOn_const.mul hPressure)).sub (continuousOn_const.mul hDiff)

theorem affineCutoffBoundaryWork_congr_pressure (χ : Space → ℝ) (F : ℝ → Space ≃L[ℝ] Space)
    (W v : Velocity) {p q : Pressure} (ν γ : ℝ) {z : Spacetime} (h : p z = q z) :
    affineCutoffBoundaryWork χ F W v p ν γ z = affineCutoffBoundaryWork χ F W v q ν γ z := by
  unfold affineCutoffBoundaryWork pressureFlux
  rw [h]

/-- Magnitudes of the transport, pressure, and diffusion fluxes before
    contraction with the derivative of the cutoff. -/
noncomputable def affineBoundaryFluxMagnitude (F : ℝ → Space ≃L[ℝ] Space)
    (W v : Velocity) (p : Pressure) (ν γ : ℝ) (z : Spacetime) : ℝ :=
  let L := spatialTranspose (F z.2).symm.toContinuousLinearMap
  ‖v z‖ * affineOneFormEnergy (F z.2) (W z) +
    |γ| * (‖affineSharp (F z.2) (W z)‖ * |p z|) +
    |ν| * ∑ i : Fin 3, ‖(F z.2).symm (basis i)‖ *
      |dotVelocity (L (W z)) (L (spatialFDeriv W z ((F z.2).symm (basis i))))|

/-- All three signed boundary terms carry the same inverse-radius factor. -/
theorem abs_affineCutoffBoundaryWork_scaledCutoff_le
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (hχb : ∀ x, |χ x| ≤ 1)
    {D R : ℝ} (hR : 0 < R) (hgrad : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    (F : ℝ → Space ≃L[ℝ] Space) (W v : Velocity) (p : Pressure) (ν γ : ℝ) (z : Spacetime) :
    |affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ z| ≤
      (2 * (R⁻¹ * D)) * affineBoundaryFluxMagnitude F W v p ν γ z := by
  let η := scaledCutoff R χ
  let C := 2 * (R⁻¹ * D)
  let L := spatialTranspose (F z.2).symm.toContinuousLinearMap
  let a (i : Fin 3) := (F z.2).symm (basis i)
  let q (i : Fin 3) := dotVelocity (L (W z)) (L (spatialFDeriv W z (a i)))
  have hder (w : Space) : |fderiv ℝ η z.1 w| ≤ (R⁻¹ * D) * ‖w‖ := by
    change |fderiv ℝ (scaledCutoff R χ) z.1 w| ≤ _
    rw [fderiv_scaledCutoff_apply hχ, abs_mul, abs_of_nonneg (inv_nonneg.mpr hR.le), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((fderiv ℝ χ (R⁻¹ • z.1)).le_of_opNorm_le (hgrad _) w)
      (inv_nonneg.mpr hR.le)
  have hcoeff (w : Space) : |2 * η z.1 * fderiv ℝ η z.1 w| ≤ C * ‖w‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * 1) * ((R⁻¹ * D) * ‖w‖) :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hχb (R⁻¹ • z.1)) (by norm_num))
          (hder w) (abs_nonneg _) (by norm_num)
      _ = _ := by dsimp [C]; ring
  have hE : 0 ≤ affineOneFormEnergy (F z.2) (W z) :=
    mul_nonneg (by norm_num) (squaredSpeed_nonneg _)
  have htransport : |transportFlux η F W v z| ≤ C * (‖v z‖ * affineOneFormEnergy (F z.2) (W z)) := by
    rw [transportFlux, abs_mul, abs_of_nonneg hE, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoeff (v z)) hE
  have hpressure : |pressureFlux η F W p z| ≤ C * (‖affineSharp (F z.2) (W z)‖ * |p z|) := by
    rw [pressureFlux, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoeff _) (abs_nonneg _)
  have hdiffusion : |diffusionFlux η F W z| ≤ C * ∑ i : Fin 3, ‖a i‖ * |q i| := by
    change |∑ i : Fin 3, (2 * η z.1 * fderiv ℝ η z.1 (a i)) * q i| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hcoeff (a i)) (abs_nonneg _)
  unfold affineCutoffBoundaryWork affineBoundaryFluxMagnitude
  calc
    _ ≤ (|transportFlux η F W v z| + |γ| * |pressureFlux η F W p z|) + |ν| * |diffusionFlux η F W z| := by
      rw [sub_eq_add_neg]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · simpa only [abs_mul] using abs_add_le (transportFlux η F W v z) (γ * pressureFlux η F W p z)
      · rw [abs_neg, abs_mul]
    _ ≤ C * (‖v z‖ * affineOneFormEnergy (F z.2) (W z)) +
        |γ| * (C * (‖affineSharp (F z.2) (W z)‖ * |p z|)) +
        |ν| * (C * ∑ i : Fin 3, ‖a i‖ * |q i|) := by
      exact add_le_add (add_le_add htransport (mul_le_mul_of_nonneg_left hpressure (abs_nonneg _)))
        (mul_le_mul_of_nonneg_left hdiffusion (abs_nonneg _))
    _ = _ := by
      change _ = C * (‖v z‖ * affineOneFormEnergy (F z.2) (W z) +
        |γ| * (‖affineSharp (F z.2) (W z)‖ * |p z|) + |ν| * ∑ i : Fin 3, ‖a i‖ * |q i|)
      ring

/-- A finite spacetime flux budget controls the entire signed cutoff
    boundary work. -/
theorem integrable_and_abs_integral_affineCutoffBoundaryWork_le {μ : Measure Spacetime}
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (hχb : ∀ x, |χ x| ≤ 1)
    {D R : ℝ} (hR : 0 < R) (hgrad : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    {F : ℝ → Space ≃L[ℝ] Space} {W v : Velocity} {p : Pressure} {ν γ : ℝ}
    (hmeas : AEStronglyMeasurable (affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ) μ)
    (hflux : Integrable (affineBoundaryFluxMagnitude F W v p ν γ) μ) :
    Integrable (affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ) μ ∧
      |∫ z, affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ z ∂μ| ≤
        (2 * (R⁻¹ * D)) * (∫ z, affineBoundaryFluxMagnitude F W v p ν γ z ∂μ) := by
  let b := affineCutoffBoundaryWork (scaledCutoff R χ) F W v p ν γ
  let d := affineBoundaryFluxMagnitude F W v p ν γ
  let C := 2 * (R⁻¹ * D)
  have hbound : ∀ᵐ z ∂μ, ‖b z‖ ≤ C * d z := Eventually.of_forall fun z =>
    abs_affineCutoffBoundaryWork_scaledCutoff_le hχ hχb hR hgrad F W v p ν γ z
  have hC : Integrable (fun z => C * d z) μ := hflux.const_mul C
  have hb : Integrable b μ := hC.mono' hmeas hbound
  refine ⟨hb, ?_⟩
  calc
    _ ≤ ∫ z, ‖b z‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * d z ∂μ := integral_mono_ae hb.norm hC hbound
    _ = _ := integral_const_mul _ _

/-- The cutoff energy equality uses smooth spatial slices and continuity
    of the spatial jets on the time strip. The sole velocity time
    derivative used is the derivative in the affine momentum equation. -/
theorem affineCutoffEnergy_balance_of_spatiallySmoothFields
    {a b ν γ : ℝ} {χ : Space → ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : ℝ → Space →L[ℝ] Space}
    {W v R : Velocity} {p : Pressure} (hab : a ≤ b)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContinuousOn W (univ ×ˢ Icc a b))
    (hWsp : ContinuousOn (spatialFDeriv W) (univ ×ˢ Icc a b))
    (hWdiffusion : ContinuousOn (fun z => affineDiffusion (F z.2) W z) (univ ×ˢ Icc a b))
    (hWslice : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => W (x, t)))
    (hv : ContinuousOn v (univ ×ˢ Icc a b))
    (hvslice : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => v (x, t)))
    (hR : ContinuousOn R (univ ×ˢ Icc a b))
    (hp : ContinuousOn p (univ ×ˢ Icc a b))
    (hpgrad : ContinuousOn (spatialPressureGradient p) (univ ×ˢ Icc a b))
    (hpslice : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => p (x, t)))
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => v (y, t)) x = 0)
    (hsharp : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => affineSharp (F t) (W (y, t))) x = 0)
    (hEq : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => W (x, r))
      (spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (W (x, t))) +
        (ν • affineDiffusion (F t) W (x, t) - spatialFDeriv W (x, t) (v (x, t)) -
          γ • spatialPressureGradient p (x, t) + R (x, t))) (Icc a b) t) :
    affineCutoffEnergy χ F W b +
      ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) =
      affineCutoffEnergy χ F W a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R (x, t))) +
        (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F W v p ν γ (x, t)) := by
  let J := Icc a b
  let S : Set Spacetime := univ ×ˢ J
  let K := tsupport χ
  let L (z : Spacetime) := spatialTranspose (F z.2).symm.toContinuousLinearMap
  let d (i : Fin 3) (z : Spacetime) := (F z.2).symm (basis i)
  let Z (z : Spacetime) := affineSharp (F z.2) (W z)
  let Q (z : Spacetime) := ν • affineDiffusion (F z.2) W z - spatialFDeriv W z (v z) -
    γ • spatialPressureGradient p z + R z
  let energy (z : Spacetime) := χ z.1 ^ 2 * affineOneFormEnergy (F z.2) (W z)
  let rate (z : Spacetime) := χ z.1 ^ 2 * dotVelocity (Z z) (Q z)
  let diss (z : Spacetime) := χ z.1 ^ 2 * affineOneFormDissipation (F z.2) W z
  let res (z : Spacetime) := χ z.1 ^ 2 * dotVelocity (Z z) (R z)
  let bd := affineCutoffBoundaryWork χ F W v p ν γ
  have h0 (x : Space) (hx : x ∉ K) : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
  have hFi : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  have hFiS : ContinuousOn (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) S :=
    hFi.comp continuous_snd.continuousOn fun _ hz => hz.2
  have hL : ContinuousOn L S := spatialTranspose.continuous.comp_continuousOn hFiS
  have hd (i : Fin 3) : ContinuousOn (d i) S := hFiS.clm_apply continuousOn_const
  have hZ : ContinuousOn Z S := (hFiS.clm_comp hL).clm_apply hW
  have hV : ContinuousOn (fun z => L z (W z)) S := hL.clm_apply hW
  have hχS : ContinuousOn (fun z : Spacetime => χ z.1) S :=
    (hχ.continuous.comp continuous_fst).continuousOn
  have hQ : ContinuousOn Q S :=
    ((hWdiffusion.const_smul ν).sub (hWsp.clm_apply hv) |>.sub (hpgrad.const_smul γ)).add hR
  have hE : ContinuousOn (fun z => affineOneFormEnergy (F z.2) (W z)) S :=
    continuousOn_const.mul (smooth_squaredSpeed.continuous.comp_continuousOn hV)
  have henergy : ContinuousOn energy S := (hχS.pow 2).mul hE
  have hrate : ContinuousOn rate S := (hχS.pow 2).mul (continuousOn_dot hZ hQ)
  have hres : ContinuousOn res S := (hχS.pow 2).mul (continuousOn_dot hZ hR)
  have hgrad (i : Fin 3) : ContinuousOn (fun z => L z (spatialFDeriv W z (d i z))) S :=
    hL.clm_apply (hWsp.clm_apply (hd i))
  have hdiss : ContinuousOn diss S := (hχS.pow 2).mul (continuousOn_finset_sum _ fun i _ =>
    smooth_squaredSpeed.continuous.comp_continuousOn (hgrad i))
  obtain ⟨hdiff, htrans, hpress⟩ := continuousOn_affineCutoffFluxes hχ hFi hW hWsp hv hp
  have hbd : ContinuousOn bd S :=
    (htrans.add (continuousOn_const.mul hpress)).sub (continuousOn_const.mul hdiff)
  have hderiv (t : ℝ) (ht : t ∈ J) (x : Space) :
      HasDerivWithinAt (fun r => energy (x, r)) (rate (x, t)) J t := by
    have hW' := affineOneFormEnergy_hasDerivWithinAt (hF t ht) (hEq t ht x)
    change HasDerivWithinAt (fun r => affineOneFormEnergy (F r) (W (x, r)))
      (dotVelocity ((spatialTranspose (F' t) (L (x, t) (W (x, t))) + Q (x, t)) -
        spatialTranspose (F' t) (L (x, t) (W (x, t)))) (Z (x, t))) J t at hW'
    rw [add_sub_cancel_left] at hW'
    have heq : dotVelocity (Q (x, t)) (Z (x, t)) = dotVelocity (Z (x, t)) (Q (x, t)) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [heq] at hW'
    exact hW'.const_mul (χ x ^ 2)
  have hchange := integral_time_change_of_compact_support hab hχc henergy hrate
    (fun t _ x hx => by simp [energy, h0 x hx]) (fun t _ x hx => by simp [rate, h0 x hx]) hderiv
  have sliceInt {G : Spacetime → ℝ} (hG : ContinuousOn G S)
      (hs : ∀ t ∈ J, ∀ x ∉ K, G (x, t) = 0) (t : ℝ) (ht : t ∈ J) : Integrable (fun x => G (x, t)) := by
    have hi : IntegrableOn (fun x => G (x, t)) K :=
      (hG.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun x _ => ⟨mem_univ x, ht⟩)).integrableOn_compact hχc
    refine ((integrable_indicator_iff hχc.isClosed.measurableSet).2 hi).congr (Eventually.of_forall fun x => ?_)
    by_cases hx : x ∈ K
    · exact indicator_of_mem hx _
    · exact (indicator_of_notMem hx _).trans (hs t ht x hx).symm
  have hrate' (t : ℝ) (ht : t ∈ J) : (∫ x, rate (x, t)) =
      (∫ x, res (x, t)) + (∫ x, bd (x, t)) - ν * (∫ x, diss (x, t)) := by
    have hRslice : Continuous (fun x => R (x, t)) :=
      continuousOn_univ.mp (hR.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, ht⟩))
    have hh := integral_affineCutoff_energy_rate (F t) t ν γ hχ hχc
      (hWslice t ht) (hpslice t ht) (hvslice t ht) hRslice
      (hdiv t ht) (hsharp t ht) (fun x => rfl : ∀ x, Q (x, t) = _)
    have hiD := sliceInt hdiss (fun t _ x hx => by simp [diss, h0 x hx]) t ht
    have hiF := sliceInt hdiff (fun t _ x hx => by simp [diffusionFlux, h0 x hx]) t ht
    have hiT := sliceInt htrans (fun t _ x hx => by simp [transportFlux, h0 x hx]) t ht
    have hiP := sliceInt hpress (fun t _ x hx => by simp [pressureFlux, h0 x hx]) t ht
    have hsplit : (∫ x, bd (x, t)) = (∫ x, transportFlux χ F W v (x, t)) +
        γ * (∫ x, pressureFlux χ F W p (x, t)) - ν * (∫ x, diffusionFlux χ F W (x, t)) := by
      calc
        _ = (∫ x, transportFlux χ F W v (x, t) + γ * pressureFlux χ F W p (x, t)) -
              ∫ x, ν * diffusionFlux χ F W (x, t) :=
          integral_sub (hiT.add (hiP.const_mul γ)) (hiF.const_mul ν)
        _ = _ := by rw [integral_add hiT (hiP.const_mul γ), integral_const_mul, integral_const_mul]
    change (∫ x, rate (x, t)) + ν * (∫ x, diss (x, t) + diffusionFlux χ F W (x, t)) =
      (∫ x, res (x, t)) + (∫ x, transportFlux χ F W v (x, t)) +
        γ * (∫ x, pressureFlux χ F W p (x, t)) at hh
    rw [hsplit]
    rw [integral_add hiD hiF] at hh
    linarith [hh]
  have timeInt {G : Spacetime → ℝ} (hG : ContinuousOn G S)
      (hs : ∀ t ∈ J, ∀ x ∉ K, G (x, t) = 0) : IntervalIntegrable (fun t => ∫ x, G (x, t)) volume a b := by
    let f (t : ℝ) (x : Space) := G (x, t)
    have hmap : MapsTo (fun z : ℝ × Space => z.swap) (J ×ˢ univ) S := fun _ hz => ⟨mem_univ _, hz.1⟩
    have hc : ContinuousOn (Function.uncurry f) (J ×ˢ univ) :=
      hG.comp (continuous_snd.prodMk continuous_fst).continuousOn hmap
    exact (continuousOn_integral_of_compact_support hχc hc
      (fun t x ht hx => hs t ht x hx)).intervalIntegrable_of_Icc hab
  have htiRes := timeInt hres (fun t _ x hx => by simp [res, h0 x hx])
  have htiDiss := timeInt hdiss (fun t _ x hx => by simp [diss, h0 x hx])
  have htiBd := timeInt hbd (fun t _ x hx => by
    simp [bd, affineCutoffBoundaryWork, transportFlux, pressureFlux, diffusionFlux, h0 x hx])
  have htime : (∫ t in a..b, ∫ x, rate (x, t)) =
      (∫ t in a..b, (∫ x, res (x, t)) + (∫ x, bd (x, t)) - ν * (∫ x, diss (x, t))) :=
    intervalIntegral.integral_congr (by simpa only [EqOn, uIcc_of_le hab] using hrate')
  rw [intervalIntegral.integral_sub (htiRes.add htiBd) (htiDiss.const_mul ν),
    intervalIntegral.integral_add htiRes htiBd, intervalIntegral.integral_const_mul] at htime
  change affineCutoffEnergy χ F W b - affineCutoffEnergy χ F W a = _ at hchange
  change affineCutoffEnergy χ F W b + ν * (∫ t in a..b, ∫ x, diss (x, t)) =
    affineCutoffEnergy χ F W a + (∫ t in a..b, ∫ x, res (x, t)) + (∫ t in a..b, ∫ x, bd (x, t))
  linarith [hchange, htime]

/-- With smooth velocity fields, the pressure and its spatial gradient
    only need time continuity, with smooth spatial slices. -/
theorem affineCutoffEnergy_balance_of_spatiallySmoothPressure
    {a b ν γ : ℝ} {χ : Space → ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : ℝ → Space →L[ℝ] Space}
    {W v R : Velocity} {p : Pressure} (hab : a ≤ b)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v)
    (hR : ContinuousOn R (univ ×ˢ Icc a b))
    (hp : ContinuousOn p (univ ×ˢ Icc a b))
    (hpgrad : ContinuousOn (spatialPressureGradient p) (univ ×ˢ Icc a b))
    (hpslice : ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun x => p (x, t)))
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => v (y, t)) x = 0)
    (hsharp : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => affineSharp (F t) (W (y, t))) x = 0)
    (hEq : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => W (x, r))
      (spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (W (x, t))) +
        (ν • affineDiffusion (F t) W (x, t) - spatialFDeriv W (x, t) (v (x, t)) -
          γ • spatialPressureGradient p (x, t) + R (x, t))) (Icc a b) t) :
    affineCutoffEnergy χ F W b +
      ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) =
      affineCutoffEnergy χ F W a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R (x, t))) +
        (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F W v p ν γ (x, t)) := by
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b) :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  exact affineCutoffEnergy_balance_of_spatiallySmoothFields hab hχ hχc
    hW.continuous.continuousOn (contDiff_spatialFDeriv hW).continuous.continuousOn
    (continuousOn_affineDiffusion_strip hW hInv)
    (fun _ _ => hW.comp (contDiff_id.prodMk contDiff_const))
    hv.continuous.continuousOn (fun _ _ => hv.comp (contDiff_id.prodMk contDiff_const))
    hR hp hpgrad hpslice hF hdiv hsharp hEq

/-- The energy equality on a fixed cylinder for a smooth forced affine
    equation. `γ` is the pressure coefficient in the normalized chart. -/
theorem affineCutoffEnergy_balance {a b ν γ : ℝ} {χ : Space → ℝ}
    {F : ℝ → Space ≃L[ℝ] Space} {F' : ℝ → Space →L[ℝ] Space}
    {W v R : Velocity} {p : Pressure} (hab : a ≤ b)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ContDiff ℝ ∞ W) (hv : ContDiff ℝ ∞ v) (hp : ContDiff ℝ ∞ p) (hR : Continuous R)
    (hF : ∀ t ∈ Icc a b, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) (Icc a b) t)
    (hdiv : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => v (y, t)) x = 0)
    (hsharp : ∀ t ∈ Icc a b, ∀ x, spatialDivergence (fun y => affineSharp (F t) (W (y, t))) x = 0)
    (hEq : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun r => W (x, r))
      (spatialTranspose (F' t) (spatialTranspose (F t).symm.toContinuousLinearMap (W (x, t))) +
        (ν • affineDiffusion (F t) W (x, t) - spatialFDeriv W (x, t) (v (x, t)) -
          γ • spatialPressureGradient p (x, t) + R (x, t))) (Icc a b) t) :
    affineCutoffEnergy χ F W b +
      ν * (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) =
      affineCutoffEnergy χ F W a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F t) (W (x, t))) (R (x, t))) +
        (∫ t in a..b, ∫ x, affineCutoffBoundaryWork χ F W v p ν γ (x, t)) := by
  refine affineCutoffEnergy_balance_of_spatiallySmoothPressure hab hχ hχc hW hv hR.continuousOn
    hp.continuous.continuousOn ?_ (fun _ _ => hp.comp (contDiff_id.prodMk contDiff_const))
    hF hdiv hsharp hEq
  exact continuousOn_pi.mpr fun i =>
    (contDiff_spatialFDeriv hp).continuous.continuousOn.clm_apply continuousOn_const

/-- The cylinder measure uses the support of the cutoff and the interval
    between the energy endpoints. -/
noncomputable def affineCutoffCylinderMeasure (χ : Space → ℝ) (a b : ℝ) : Measure Spacetime :=
  ((volume : Measure Space).restrict (tsupport χ)).prod ((volume : Measure ℝ).restrict (Ioc a b))

private theorem memLp_affineCutoffGradient {χ : Space → ℝ} {W : Velocity}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ContDiff ℝ ∞ W) (a b : ℝ) :
    MemLp (fun z : Spacetime => χ z.1 • spatialGradientTensor (spatialFDeriv W z)) 2
      (affineCutoffCylinderMeasure χ a b) := by
  have hc : Continuous (fun z : Spacetime => χ z.1 • spatialGradientTensor (spatialFDeriv W z)) :=
    (hχ.comp continuous_fst).smul (spatialGradientTensor.continuous.comp (contDiff_spatialFDeriv hW).continuous)
  apply (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
  rw [affineCutoffCylinderMeasure, Measure.prod_restrict]
  exact ((hc.norm.pow 2).continuousOn.integrableOn_compact (hχc.prod isCompact_Icc)).mono_set
    (fun _ hz => ⟨hz.1, Ioc_subset_Icc_self hz.2⟩)

/-- The gradient in the cutoff energy balance is `χ ∇W` in Euclidean tensor
    coordinates. The derivatives of `χ` occur in the boundary work. -/
noncomputable def affineCutoffGradientLp {χ : Space → ℝ} {W : Velocity}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ContDiff ℝ ∞ W) (a b : ℝ) :
    Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b) :=
  (memLp_affineCutoffGradient hχ hχc hW a b).toLp _

theorem ae_affineCutoffGradientLp_eq {χ : Space → ℝ} {W : Velocity}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ContDiff ℝ ∞ W) (a b : ℝ) :
    (fun z => affineCutoffGradientLp hχ hχc hW a b z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv W z) :=
  (memLp_affineCutoffGradient hχ hχc hW a b).coeFn_toLp

/-- The time-integrated cutoff dissipation is exactly the squared metric
    norm density of the `L²` gradient on the cylinder used for the weak limit. -/
theorem affineCutoffDissipation_eq_integral_metricGradient {χ : Space → ℝ} {W : Velocity}
    {F : ℝ → Space ≃L[ℝ] Space} {a b : ℝ} (hab : a ≤ b)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ContDiff ℝ ∞ W)
    (hF : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) (Icc a b)) :
    (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F t) W (x, t)) =
      ∫ z, ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap
        (affineCutoffGradientLp hχ hχc hW a b z)‖ ^ 2 ∂affineCutoffCylinderMeasure χ a b := by
  let K := tsupport χ
  let μ := affineCutoffCylinderMeasure χ a b
  let d (z : Spacetime) := χ z.1 ^ 2 * affineOneFormDissipation (F z.2) W z
  let T (z : Spacetime) := affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap
  let g (z : Spacetime) := χ z.1 • spatialGradientTensor (spatialFDeriv W z)
  have heq (z : Spacetime) : d z = ‖T z (g z)‖ ^ 2 := by
    simp only [d, T, g, affineOneFormDissipation_eq_norm_affineGradientTensor, map_smul, norm_smul,
      Real.norm_eq_abs, mul_pow, sq_abs]
  have hT : ContinuousOn T (univ ×ˢ Icc a b) :=
    continuous_affineGradientTensorOperator.comp_continuousOn
      (hF.comp continuous_snd.continuousOn (fun _ hz => hz.2))
  have hg : Continuous g := (hχ.comp continuous_fst).smul
    (spatialGradientTensor.continuous.comp (contDiff_spatialFDeriv hW).continuous)
  have hc : ContinuousOn d (univ ×ˢ Icc a b) :=
    ((hT.clm_apply hg.continuousOn).norm.pow 2).congr fun z _ => heq z
  have hi : IntegrableOn d (K ×ˢ Ioc a b) ((volume : Measure Space).prod (volume : Measure ℝ)) :=
    ((hc.mono fun _ hz => ⟨mem_univ _, hz.2⟩).integrableOn_compact (hχc.prod isCompact_Icc)).mono_set
      (fun _ hz => ⟨hz.1, Ioc_subset_Icc_self hz.2⟩)
  change (∫ t in a..b, ∫ x, d (x, t)) = ∫ z, ‖T z (affineCutoffGradientLp hχ hχc hW a b z)‖ ^ 2 ∂μ
  calc
    _ = ∫ t in Ioc a b, ∫ x in K, d (x, t) := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_congr_fun measurableSet_Ioc fun _ _ =>
        (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
          simp [d, image_eq_zero_of_notMem_tsupport (show x ∉ tsupport χ from hx)]).symm
    _ = ∫ z in Ioc a b ×ˢ K, d z.swap ∂(volume : Measure ℝ).prod (volume : Measure Space) :=
      (setIntegral_prod _ hi.swap).symm
    _ = ∫ z, d z ∂μ := by
      rw [setIntegral_prod_swap]
      simp only [μ, K, affineCutoffCylinderMeasure, Measure.prod_restrict]
    _ = _ := integral_congr_ae ((ae_affineCutoffGradientLp_eq hχ hχc hW a b).mono fun z hz =>
      (heq z).trans (congrArg (fun v : SpatialGradientTensor => ‖T z v‖ ^ 2) hz.symm))

local notation "V₂" => EuclideanSpace ℝ (Fin 3)

private theorem memLp_affineCutoffSnapshot {χ : Space → ℝ} {w : Space → Space}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hw : Continuous w) :
    MemLp (fun x => (EuclideanSpace.equiv (Fin 3) ℝ).symm (χ x • w x)) 2
      ((volume : Measure Space).restrict (tsupport χ)) := by
  have hc := (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (hχ.smul hw)
  exact (memLp_two_iff_integrable_sq_norm hc.aestronglyMeasurable).2
    ((hc.norm.pow 2).continuousOn.integrableOn_compact hχc)

/-- A cutoff snapshot represented in the spatial `L²` space of the metric
    energy convergence theorem. -/
noncomputable def affineCutoffSnapshotLp {χ : Space → ℝ} {w : Space → Space}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hw : Continuous w) :
    Lp V₂ 2 ((volume : Measure Space).restrict (tsupport χ)) :=
  (memLp_affineCutoffSnapshot hχ hχc hw).toLp _

theorem affineCutoffEnergy_eq_integral_metricSnapshot {χ : Space → ℝ} {W : Velocity}
    (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ) (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hW : Continuous (fun x => W (x, t))) :
    affineCutoffEnergy χ F W t = ∫ x in tsupport χ, affineOneFormEnergy (F t)
      (EuclideanSpace.equiv (Fin 3) ℝ (affineCutoffSnapshotLp hχ hχc hW x)) := by
  unfold affineCutoffEnergy
  have hs : ∀ x ∉ tsupport χ, χ x ^ 2 * affineOneFormEnergy (F t) (W (x, t)) = 0 :=
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hs]
  apply integral_congr_ae
  filter_upwards [(memLp_affineCutoffSnapshot hχ hχc hW).coeFn_toLp] with x hx
  rw [show affineCutoffSnapshotLp hχ hχc hW x = _ from hx, ContinuousLinearEquiv.apply_symm_apply]
  simp only [affineOneFormEnergy, map_smul, squaredSpeed, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

/-- The endpoint energy of the classical cutoff fields converges along their
    strong `L²` snapshots. The limit snapshot may be rough. -/
theorem tendsto_affineCutoffEnergy_of_snapshotLp {χ : Space → ℝ} {W : ℕ → Velocity}
    {F : ℕ → ℝ → Space ≃L[ℝ] Space} {t : ℝ} {e : Space ≃L[ℝ] Space}
    {w : Lp V₂ 2 ((volume : Measure Space).restrict (tsupport χ))}
    (hχ : Continuous χ) (hχc : HasCompactSupport χ) (hW : ∀ n, Continuous (fun x => W n (x, t)))
    (he : Tendsto (fun n => (F n t).symm.toContinuousLinearMap) atTop (𝓝 e.symm.toContinuousLinearMap))
    (hw : Tendsto (fun n => affineCutoffSnapshotLp hχ hχc (hW n)) atTop (𝓝 w)) :
    Tendsto (fun n => affineCutoffEnergy χ (F n) (W n) t) atTop
      (𝓝 (∫ x in tsupport χ, affineOneFormEnergy e (EuclideanSpace.equiv (Fin 3) ℝ (w x)))) := by
  exact (tendsto_integral_affineOneFormEnergy he hw).congr' (Eventually.of_forall fun n =>
    (affineCutoffEnergy_eq_integral_metricSnapshot (F n) t hχ hχc (hW n)).symm)

end NavierStokes
