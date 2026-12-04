import DissipationScaling
import GradientPlancherel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Wavelength payment from a charged source test

The Hilbert-space estimate uses a norm bound on the complete detector. The
upper dissipation scaling estimate then gives the physical payment at the
chosen root frequency.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

theorem pointwise_cluster_test_bound {ι 𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [NormedSpace 𝕜 H] {cluster active : Finset ι} {N M : ℕ} {C : ℝ}
    (hactive : active ⊆ cluster) (hM : active.card ≤ M) (hC : 0 ≤ C)
    (c : ι → 𝕜) (detector : ι → Fin N → H)
    (hc : ∑ j ∈ cluster, ‖c j‖ ^ 2 ≤ 1) (hdetector : ∀ j ∈ active, ∀ k, ‖detector j k‖ ≤ C) :
    ‖∑ j ∈ active, c j • ∑ k, detector j k‖ ≤ (N : ℝ) * C * Real.sqrt (M : ℝ) := by
  have hcoeff : (∑ j ∈ active, ‖c j‖ ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hactive (fun j _ _ => sq_nonneg ‖c j‖)).trans hc
  have hl1 : (∑ j ∈ active, ‖c j‖) ≤ Real.sqrt (M : ℝ) := by
    have h := Real.sum_mul_le_sqrt_mul_sqrt active (fun j => ‖c j‖) (fun _ => 1)
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
    have h1 : Real.sqrt (∑ j ∈ active, ‖c j‖ ^ 2) ≤ 1 :=
      (Real.sqrt_le_sqrt hcoeff).trans_eq Real.sqrt_one
    have h2 : Real.sqrt (active.card : ℝ) ≤ Real.sqrt (M : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast hM)
    exact h.trans (by simpa using mul_le_mul h1 h2 (Real.sqrt_nonneg _) zero_le_one)
  have hsector (j : ι) (hj : j ∈ active) : ‖∑ k, detector j k‖ ≤ (N : ℝ) * C := calc
    _ ≤ ∑ k, ‖detector j k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin N, C := Finset.sum_le_sum fun k _ => hdetector j hj k
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ∑ j ∈ active, ‖c j • ∑ k, detector j k‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ active, ((N : ℝ) * C) * ‖c j‖ := Finset.sum_le_sum fun j hj => by
      rw [norm_smul, mul_comm ((N : ℝ) * C)]
      exact mul_le_mul_of_nonneg_left (hsector j hj) (norm_nonneg _)
    _ = ((N : ℝ) * C) * ∑ j ∈ active, ‖c j‖ := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hl1 (mul_nonneg (Nat.cast_nonneg N) hC)

theorem root_payment_of_work_charge {𝕜 : Type*} [RCLike 𝕜] {I : Set ℝ} {W : ℝ → 𝕜} {D : ℝ → ℝ}
    {T ν : ℝ} {a : Space} {u : Velocity} {owned : Set ℝ} {d K C scale : ℝ}
    (hν : 0 < ν) (hK : 0 < K) (hC : 0 < C) (hscale : 0 < scale)
    (hW : IntegrableOn W I) (hD : IntegrableOn D I) (hbound : ∀ᵐ t ∂volume.restrict I, ‖W t‖ ≤ K * D t)
    (hcharge : d ≤ ‖∫ t in I, W t‖)
    (hscaling : (∫ t in I, D t) ≤
      C * scale * ((dissipationMeasure T ν a u owned).toReal / ν)) :
    (ν * d / (C * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u owned).toReal := by
  have hb : (∫ t in I, ‖W t‖) ≤ ∫ t in I, K * D t := integral_mono_ae hW.norm (hD.const_mul K) hbound
  rw [integral_const_mul] at hb
  have hscaled : d ≤ (C * K * scale) * ((dissipationMeasure T ν a u owned).toReal / ν) := calc
    d ≤ ‖∫ t in I, W t‖ := hcharge
    _ ≤ ∫ t in I, ‖W t‖ := norm_integral_le_integral_norm _
    _ ≤ K * (∫ t in I, D t) := hb
    _ ≤ K * (C * scale * ((dissipationMeasure T ν a u owned).toReal / ν)) :=
      mul_le_mul_of_nonneg_left hscaling hK.le
    _ = _ := by ring
  have hs : d / (C * K * scale) ≤ (dissipationMeasure T ν a u owned).toReal / ν :=
    (div_le_iff₀ (by positivity)).mpr (hscaled.trans_eq (mul_comm _ _))
  have hp := (le_div_iff₀ hν).mp hs
  convert hp using 1
  field_simp [hC.ne', hK.ne', hscale.ne']

private theorem square_work_charge_le_integrated_bound {𝕜 : Type*} [RCLike 𝕜]
    {A Z d K : ℝ} (hAZ : A < Z) (hd : 0 < d)
    {W : ℝ → 𝕜} {D : ℝ → ℝ} (hW : IntegrableOn W (Ioc A Z)) (hD : IntegrableOn D (Ioc A Z))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc A Z), ‖W t‖ ^ 2 ≤ K * D t)
    (hcharge : d ≤ ‖∫ t in Ioc A Z, W t‖) :
    d ^ 2 ≤ (Z - A) * K * (∫ t in Ioc A Z, D t) := by
  let ℓ := Z - A
  let α := d / ℓ
  have hℓ : 0 < ℓ := sub_pos.mpr hAZ
  have hα : 0 < α := div_pos hd hℓ
  have hαℓ : α * ℓ = d := div_mul_cancel₀ _ hℓ.ne'
  have hconst : IntegrableOn (fun _ : ℝ => α ^ 2) (Ioc A Z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hAZ.le).mp intervalIntegrable_const
  have hi : (∫ t in Ioc A Z, (2 * α) * ‖W t‖) ≤ ∫ t in Ioc A Z, α ^ 2 + K * D t := by
    apply integral_mono_ae (hW.norm.const_mul _) (hconst.add (hD.const_mul K))
    filter_upwards [hbound] with t ht
    change 2 * α * ‖W t‖ ≤ α ^ 2 + K * D t
    nlinarith only [ht, sq_nonneg (‖W t‖ - α)]
  have hmass : (∫ _ in Ioc A Z, α ^ 2) = ℓ * α ^ 2 := by
    rw [← intervalIntegral.integral_of_le hAZ.le, intervalIntegral.integral_const, smul_eq_mul]
  rw [integral_const_mul, integral_add hconst (hD.const_mul K), integral_const_mul, hmass] at hi
  have h := (mul_le_mul_of_nonneg_left (hcharge.trans (norm_integral_le_integral_norm _))
    (show 0 ≤ 2 * α by positivity)).trans hi
  have hm : (2 * α * d) * ℓ ≤ (ℓ * α ^ 2 + K * (∫ t in Ioc A Z, D t)) * ℓ :=
    mul_le_mul_of_nonneg_right h hℓ.le
  have hleft : (2 * α * d) * ℓ = 2 * d ^ 2 := calc
    _ = 2 * d * (α * ℓ) := by ring
    _ = _ := by rw [hαℓ]; ring
  have hright : (ℓ * α ^ 2 + K * (∫ t in Ioc A Z, D t)) * ℓ =
      d ^ 2 + ℓ * K * (∫ t in Ioc A Z, D t) := calc
    _ = (α * ℓ) ^ 2 + ℓ * K * (∫ t in Ioc A Z, D t) := by ring
    _ = _ := by rw [hαℓ]
  rw [hleft, hright] at hm
  linarith only [hm]

/-- A detector bounded in squared norm by normalized gradient energy pays
    at the physical wavelength, with one factor of the normalized interval length. -/
theorem root_payment_of_square_work_charge {𝕜 : Type*} [RCLike 𝕜]
    {T ν scale A Z K d : ℝ} {a : Space} {u : Velocity} {owned : Set ℝ}
    {W : ℝ → 𝕜} {D : ℝ → ℝ} (hν : 0 < ν) (hscale : 0 < scale) (hAZ : A < Z)
    (hK : 0 < K) (hd : 0 < d) (hW : IntegrableOn W (Ioc A Z)) (hD : IntegrableOn D (Ioc A Z))
    (hbound : ∀ᵐ t ∂volume.restrict (Ioc A Z), ‖W t‖ ^ 2 ≤ K * D t)
    (hcharge : d ≤ ‖∫ t in Ioc A Z, W t‖)
    (hscaling : (∫ t in Ioc A Z, D t) = scale * ((dissipationMeasure T ν a u owned).toReal / ν)) :
    (ν * d ^ 2 / ((Z - A) * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u owned).toReal := by
  have hbnd := square_work_charge_le_integrated_bound hAZ hd hW hD hbound hcharge
  rw [hscaling, ← mul_assoc] at hbnd
  have hp : 0 < (Z - A) * K * scale := mul_pos (mul_pos (sub_pos.mpr hAZ) hK) hscale
  have hlin := (le_div_iff₀ hν).mp ((div_le_iff₀ hp).mpr (hbnd.trans_eq (mul_comm _ _)))
  convert hlin using 1
  field_simp [hν.ne', hscale.ne', hK.ne', (sub_pos.mpr hAZ).ne']

theorem root_payment_of_source_charge {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {I : Set ℝ} {F G : ℝ → H} {D : ℝ → ℝ}
    {T ν : ℝ} {a : Space} {u : Velocity} {owned : Set ℝ} {d K C scale : ℝ}
    (hν : 0 < ν) (hK : 0 < K) (hC : 0 < C) (hscale : 0 < scale)
    (hpair : IntegrableOn (fun t => ⟪F t, G t⟫_𝕜) I) (hD : IntegrableOn D I)
    (hF : ∀ᵐ t ∂volume.restrict I, ‖F t‖ = D t) (hG : ∀ᵐ t ∂volume.restrict I, ‖G t‖ ≤ K)
    (hcharge : d ≤ ‖∫ t in I, ⟪F t, G t⟫_𝕜‖)
    (hscaling : (∫ t in I, D t) ≤
      C * scale * ((dissipationMeasure T ν a u owned).toReal / ν)) :
    (ν * d / (C * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u owned).toReal := by
  apply root_payment_of_work_charge hν hK hC hscale hpair hD _ hcharge hscaling
  filter_upwards [hF, hG] with t ht hg
  calc
    ‖⟪F t, G t⟫_𝕜‖ ≤ ‖F t‖ * ‖G t‖ := norm_inner_le_norm (𝕜 := 𝕜) _ _
    _ ≤ K * D t := by rw [← ht, mul_comm K]; exact mul_le_mul_of_nonneg_left hg (norm_nonneg _)

/-- A charged source test on the normalized chart pays at the physical root wavelength. -/
theorem root_payment_of_affine_source_charge {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {F G : ℝ → H} {T ν scale origin r s C K d : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (center : ℝ → Space) (A : ℝ → Space ≃L[ℝ] Space)
    (hdet : ∀ τ, LinearMap.det (A τ).toLinearEquiv.toLinearMap = 1)
    (hC : 0 < C) (hK : 0 < K)
    (hbound : ∀ τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      affineGradientBound (A τ) ≤ C) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let D := normalizedGradientIntegral scale origin a center A u
    IntegrableOn (fun t => ⟪F t, G t⟫_𝕜) I → IntegrableOn D I →
    (∀ᵐ t ∂volume.restrict I, ‖F t‖ = D t) → (∀ᵐ t ∂volume.restrict I, ‖G t‖ ≤ K) →
    d ≤ ‖∫ t in I, ⟪F t, G t⟫_𝕜‖ →
    (ν * d / (C * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I D hpair hD hF hG hcharge
  exact root_payment_of_source_charge hν hK hC hscale hpair hD hF hG hcharge
    (normalizedDissipation_le hu hν hscale hr hrs hs a center A hdet hbound hD)

/-- A pairing with the actual two-frequency periodic source gives the physical payment in the
    isotropic chart. The source norm and dissipation scaling follow from the regular solution. -/
theorem root_payment_of_periodic_source_charge {T ν scale origin r s K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (hK : 0 < K)
    (G : ℝ → Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale))) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let F := normalizedFourierSourceAt hu hscale origin
    IntegrableOn (fun t => ⟪F t, G t⟫_ℂ) I →
    (∀ᵐ t ∂volume.restrict I, ‖G t‖ ≤ K) → d ≤ ‖∫ t in I, ⟪F t, G t⟫_ℂ‖ →
    (ν * d / K) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I F hpair hG hcharge
  let center : ℝ → Space := fun _ => 0
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hF : ∀ᵐ τ ∂volume.restrict I, ‖F τ‖ = D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    exact norm_normalizedFourierSourceAt hu hscale (physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)) a center
  have hD := normalizedGradientIntegral_integrableOn_refl (origin := origin) hu.velocitySmooth hscale hr hrs hs a center
  have hscaling : (∫ t in I, D t) ≤ 1 * scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) := by
    rw [one_mul]
    exact (normalizedDissipation_integral_eq_refl (origin := origin) hu.velocitySmooth hν hscale hr hrs hs a center).le
  simpa only [one_mul] using root_payment_of_source_charge hν hK zero_lt_one hscale hpair hD hF hG hcharge hscaling

end NavierStokes
