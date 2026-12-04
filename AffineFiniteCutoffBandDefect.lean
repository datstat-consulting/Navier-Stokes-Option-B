import AffineDilatedCutoffSquaredTail
import FourierMeasurableBandComplement

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- A finite affine Fourier section acquires a small off-band velocity after
    applying the exact dilated spatial cutoff. The modal mass and buffer
    distance are explicit, independently of the number of retained modes. -/
theorem norm_sq_packetFourierBand_defect_le_of_finite_cutoff_modes
    {ι : Type*} (J : Finset ι) (a : ι → C³) (η : ι → V)
    (χ : 𝓢(V, ℂ)) {R d : ℝ} (hR : 0 < R) (hd : 0 < d) (m : ℕ)
    {K : Set V} (hK : MeasurableSet K) (hGap : ∀ j ∈ J, ∀ ξ ∉ K, d ≤ ‖ξ - η j‖)
    (U : Packet)
    (hU : ∀ᵐ ξ ∂(volume : Measure V), (𝓕 U : Packet) ξ =
      ∑ j ∈ J, (𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ)) (ξ - η j) • a j) :
    letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ‖U - P U‖ ^ 2 ≤ (∑ j ∈ J, ‖a j‖) ^ 2 * ((R ^ 3 / (R * d) ^ (2 * m)) *
      ∫ z : V, ‖z‖ ^ (2 * m) * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖ ^ 2) := by
  letI : CompleteSpace (packetFourierBand K) := (isClosed_packetFourierBand hK).completeSpace_coe
  intro P
  let φ := (𝓕 (dilatedSpatialCutoff χ R hR.ne') : 𝓢(V, ℂ))
  let F := Lp.fourierTransformₗᵢ V C³
  let u := F (U - P U)
  let A := ∑ j ∈ J, ‖a j‖
  let f (j : ι) (ξ : V) := ‖φ (ξ - η j)‖ ^ 2
  let q (ξ : V) := A * ∑ j ∈ J, ‖a j‖ * f j ξ
  let C := (R ^ 3 / (R * d) ^ (2 * m)) * ∫ z : V, ‖z‖ ^ (2 * m) * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖ ^ 2
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hArg (ξ : V) : ‖∑ j ∈ J, φ (ξ - η j) • a j‖ ^ 2 ≤ q ξ := by
    let s (j : ι) := Real.sqrt ‖a j‖
    let t (j : ι) := Real.sqrt ‖a j‖ * ‖φ (ξ - η j)‖
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq J s t
    have hst (j : ι) : s j * t j = ‖φ (ξ - η j)‖ * ‖a j‖ := by
      trans (Real.sqrt ‖a j‖) ^ 2 * ‖φ (ξ - η j)‖
      · dsimp only [s, t]; ring
      · rw [Real.sq_sqrt (norm_nonneg _)]; ring
    have hs (j : ι) : s j ^ 2 = ‖a j‖ := Real.sq_sqrt (norm_nonneg _)
    have ht (j : ι) : t j ^ 2 = ‖a j‖ * f j ξ := by
      dsimp only [t, f]
      rw [mul_pow, Real.sq_sqrt (norm_nonneg _)]
    simp_rw [hst, hs, ht] at hCS
    have hNorm : ‖∑ j ∈ J, φ (ξ - η j) • a j‖ ≤ ∑ j ∈ J, ‖φ (ξ - η j)‖ * ‖a j‖ := by
      simpa only [norm_smul] using norm_sum_le J (fun j => φ (ξ - η j) • a j)
    exact (pow_le_pow_left₀ (norm_nonneg _) hNorm 2).trans hCS
  have hUout : ∀ᵐ ξ ∂(volume.restrict Kᶜ : Measure V), ‖u ξ‖ ^ 2 ≤ q ξ := by
    have hPout := (packetFourierBand K).starProjection_apply_mem U
    have hOut : (𝓕 (P U) : Packet) =ᵐ[volume.restrict Kᶜ] 0 := by
      filter_upwards [hPout.filter_mono ae_restrict_le, ae_restrict_mem hK.compl] with ξ hξ hz
      exact hξ hz
    have he : u = F U - F (P U) := F.map_sub _ _
    filter_upwards [hOut, hU.filter_mono ae_restrict_le,
      (Lp.coeFn_sub (F U) (F (P U))).filter_mono (ae_restrict_le (s := Kᶜ))] with ξ hzero hrep hsub
    change (F (P U)) ξ = 0 at hzero
    change F U ξ = ∑ j ∈ J, φ (ξ - η j) • a j at hrep
    rw [he, hsub, Pi.sub_apply, hzero, sub_zero, hrep]
    exact hArg ξ
  have hFint (j : ι) : Integrable (f j) := by
    let D := SchwartzMap.seminorm ℂ 0 0 φ
    have hφ : Integrable (fun z : V => ‖φ z‖ ^ 2) := by
      refine (φ.integrable.norm.const_mul D).mono' (φ.continuous.norm.pow 2).aestronglyMeasurable ?_
      filter_upwards [] with z
      rw [Real.norm_of_nonneg (sq_nonneg _), pow_two, mul_comm D]
      exact mul_le_mul_of_nonneg_left (SchwartzMap.norm_le_seminorm ℂ φ z) (norm_nonneg _)
    exact hφ.comp_sub_right _
  have hInt : Integrable q := (integrable_finset_sum J fun j _ => (hFint j).const_mul _).const_mul A
  have huInt := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hZero := packetFourierBand_projection_complement_support_measurable hK U
  have hNorm : ‖U - P U‖ ^ 2 = ∫ ξ in Kᶜ, ‖u ξ‖ ^ 2 := by
    rw [← F.norm_map, ← integral_sq_norm_lp_eq, ← integral_indicator hK.compl]
    apply integral_congr_ae
    filter_upwards [hZero] with ξ hz
    by_cases hξ : ξ ∈ Kᶜ
    · rw [indicator_of_mem hξ]
    · rw [indicator_of_notMem hξ, show u ξ = 0 from hz hξ, norm_zero, zero_pow (by norm_num)]
  calc
    _ = ∫ ξ in Kᶜ, ‖u ξ‖ ^ 2 := hNorm
    _ ≤ ∫ ξ in Kᶜ, q ξ := integral_mono_ae huInt.integrableOn hInt.integrableOn hUout
    _ = A * ∑ j ∈ J, ‖a j‖ * ∫ ξ in Kᶜ, f j ξ := by
      dsimp only [q]
      rw [integral_const_mul, integral_finset_sum J (fun j _ => ((hFint j).const_mul _).integrableOn)]
      simp only [integral_const_mul]
    _ ≤ A * ∑ j ∈ J, ‖a j‖ * C := by
      apply mul_le_mul_of_nonneg_left _ hA
      exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
        (integral_sq_norm_shiftedFourier_dilatedSpatialCutoff_le χ hR hd m (η j) hK.compl (hGap j hj)) (norm_nonneg _)
    _ = _ := by rw [← Finset.sum_mul]; change A * (A * C) = A ^ 2 * C; ring

#print axioms norm_sq_packetFourierBand_defect_le_of_finite_cutoff_modes

end NavierStokes
