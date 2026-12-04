import AffineC1FourierGradient
import AffineCutoffDerivativeBound
import AffineLerayAdjointRange
import PeriodicAffineOwnedReceiverCaps
import RootCompactBandGradientTime

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A compact Fourier band fixes the (L^2) derivative energy of each
    actual continuous spatial representative. -/
theorem exists_compactBand_fderiv_energy_cap {K : Set V} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ (z : Packet), z ∈ packetFourierBand K →
      ∀ (Φ : V → C³), Continuous Φ → Φ =ᵐ[vol] (z : V → C³) →
      Integrable (fun x : V => ‖fderiv ℝ Φ x‖ ^ 2) vol ∧
      (∫ x : V, ‖fderiv ℝ Φ x‖ ^ 2) ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨H, hH, Q, hQ, hGrad⟩ := exists_radialFourierGradient_operator hK
  refine ⟨3 * H ^ 2, by positivity, fun z hz Φ hΦ hrep => ?_⟩
  have hsmooth := continuous_representative_of_compact_packetBand_smooth hK hz hΦ hrep
  have hG := hGrad z hz
  have hmem : MemLp (radialFourierGradient z) 2 vol := (Lp.memLp (Q z)).ae_eq hG
  obtain ⟨hInt, henergy⟩ := integrable_and_integral_fderiv_normSq_le_radialFourierGradient_C1
    (hsmooth.of_le (by simp)) hrep.symm hmem
  have hnorm : (∫ x, ‖radialFourierGradient z x‖ ^ 2) = ‖Q z‖ ^ 2 :=
    (integral_congr_ae (hG.symm.mono fun _ hx => congrArg (fun v : C³ => ‖v‖ ^ 2) hx)).trans
      (integral_sq_norm_lp_eq _)
  have hcap := pow_le_pow_left₀ (norm_nonneg _) (Q.le_of_opNorm_le hQ z) 2
  refine ⟨hInt, henergy.trans ?_⟩
  rw [hnorm, mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_left hcap (by norm_num)

/-- Evaluating the actual compact-band derivative on a fixed direction
    costs only the squared length of that direction in the energy bound. -/
theorem exists_compactBand_directional_fderiv_energy_cap {K : Set V} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ (z : Packet), z ∈ packetFourierBand K →
      ∀ (Φ : V → C³), Continuous Φ → Φ =ᵐ[vol] (z : V → C³) → ∀ d : V,
      Integrable (fun x : V => ‖fderiv ℝ Φ x d‖ ^ 2) vol ∧
      (∫ x : V, ‖fderiv ℝ Φ x d‖ ^ 2) ≤ C * ‖d‖ ^ 2 * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := exists_compactBand_fderiv_energy_cap hK
  refine ⟨C, hC, fun z hz Φ hΦ hrep d => ?_⟩
  obtain ⟨hI, hE⟩ := hEnergy z hz Φ hΦ hrep
  have hs := continuous_representative_of_compact_packetBand_smooth hK hz hΦ hrep
  let f (x : V) := ‖fderiv ℝ Φ x d‖ ^ 2
  let g (x : V) := ‖d‖ ^ 2 * ‖fderiv ℝ Φ x‖ ^ 2
  have hdom : f ≤ g := fun x => by
    simpa only [f, g, mul_pow, mul_comm] using
      pow_le_pow_left₀ (norm_nonneg _) ((fderiv ℝ Φ x).le_opNorm d) 2
  have hg : Integrable g vol := hI.const_mul _
  have hf : Integrable f vol := hg.mono'
    (((hs.continuous_fderiv (by simp)).clm_apply continuous_const).norm.pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (show 0 ≤ f x from sq_nonneg _)]
      exact hdom x)
  refine ⟨hf, (integral_mono hf hg hdom).trans ?_⟩
  dsimp only [g]
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hE (sq_nonneg _)).trans_eq (by ring)

/-- The real cutoff adjoint's exact spatial derivative has a single energy
    cap across all radii at least one. -/
theorem exists_cutoffRealAdjoint_fderiv_energy_cap
    {K : Set V} (hK : IsCompact K) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχb : ∀ x, |χ x| ≤ 1) {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ (z : Packet), z ∈ packetFourierBand K →
      ∀ (Φ : V → C³), Continuous Φ → Φ =ᵐ[vol] (z : V → C³) →
      let θ (x : Space) := scaledCutoff R χ x • complexPacketRealVelocity (Φ (chart.symm x))
      Integrable (fun x => ‖fderiv ℝ θ x‖ ^ 2) ∧ (∫ x, ‖fderiv ℝ θ x‖ ^ 2) ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨B, hB, hEnergy⟩ := exists_compactBand_fderiv_energy_cap hK
  let L := chart.symm.toContinuousLinearMap
  let P := complexPacketRealVelocity
  let C₀ := D * ‖P‖
  let C₁ := ‖P‖ * ‖L‖
  refine ⟨2 * (C₀ ^ 2 + C₁ ^ 2 * B), by positivity, ?_⟩
  intro R hR z hz Φ hΦ hrep θ
  let Ψ (x : Space) := P (Φ (L x))
  let a := scaledCutoff R χ
  let S : Space →L[ℝ] Space := R⁻¹ • ContinuousLinearMap.id ℝ Space
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hΦs := continuous_representative_of_compact_packetBand_smooth hK hz hΦ hrep
  have hΦ₁ : ContDiff ℝ 1 Φ := hΦs.of_le (by simp)
  have hΨ : ContDiff ℝ 1 Ψ := P.contDiff.comp (hΦ₁.comp L.contDiff)
  have ha : ContDiff ℝ 1 a := hχ.comp S.contDiff
  have hθ : ContDiff ℝ 1 θ := ha.smul hΨ
  have ha₀ (x : Space) : ‖a x‖ ≤ 1 := hχb _
  have ha₁ (x : Space) : ‖fderiv ℝ a x‖ ≤ D :=
    (norm_fderiv_scaledCutoff_le (hχ.differentiable one_ne_zero) hD₀ hD hR₀ x).trans
      (mul_le_of_le_one_left hD₀ (inv_le_one_of_one_le₀ hR))
  have hL (x : V) : L (chart x) = x := chart.symm_apply_apply x
  have hDΨ (x : V) : ‖fderiv ℝ Ψ (chart x)‖ ≤ C₁ * ‖fderiv ℝ Φ x‖ := by
    have hderiv := P.hasFDerivAt.comp (chart x)
      (((hΦ₁.differentiable one_ne_zero (L (chart x))).hasFDerivAt).comp (chart x) L.hasFDerivAt)
    change HasFDerivAt Ψ (P.comp ((fderiv ℝ Φ (L (chart x))).comp L)) (chart x) at hderiv
    rw [hderiv.fderiv, hL]
    calc
      _ ≤ ‖P‖ * ‖(fderiv ℝ Φ x).comp L‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P‖ * (‖fderiv ℝ Φ x‖ * ‖L‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ = _ := by dsimp only [C₁]; ring
  let major (x : V) := 2 * (C₀ ^ 2 * ‖z x‖ ^ 2 + C₁ ^ 2 * ‖fderiv ℝ Φ x‖ ^ 2)
  have hdom : ∀ᵐ x : V ∂vol, ‖fderiv ℝ θ (chart x)‖ ^ 2 ≤ major x := by
    filter_upwards [hrep] with x hx
    have hP : ‖Ψ (chart x)‖ ≤ ‖P‖ * ‖z x‖ := by
      change ‖P (Φ (L (chart x)))‖ ≤ _
      rw [hL, hx]
      exact P.le_opNorm _
    have hpoint : ‖fderiv ℝ θ (chart x)‖ ≤ C₀ * ‖z x‖ + C₁ * ‖fderiv ℝ Φ x‖ := by
      calc
        _ ≤ ‖a (chart x)‖ * ‖fderiv ℝ Ψ (chart x)‖ +
            ‖fderiv ℝ a (chart x)‖ * ‖Ψ (chart x)‖ :=
          norm_fderiv_real_smul_le (ha.differentiable one_ne_zero _) (hΨ.differentiable one_ne_zero _)
        _ ≤ 1 * (C₁ * ‖fderiv ℝ Φ x‖) + D * (‖P‖ * ‖z x‖) :=
          add_le_add (mul_le_mul (ha₀ _) (hDΨ x) (norm_nonneg _) zero_le_one)
            (mul_le_mul (ha₁ _) hP (norm_nonneg _) hD₀)
        _ = _ := by dsimp only [C₀]; ring
    refine (pow_le_pow_left₀ (norm_nonneg _) hpoint 2).trans ?_
    dsimp only [major]
    nlinarith only [sq_nonneg (C₀ * ‖z x‖ - C₁ * ‖fderiv ℝ Φ x‖)]
  obtain ⟨hFi, hFB⟩ := hEnergy z hz Φ hΦ hrep
  have hZi : Integrable (fun x : V => ‖z x‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable z)).mp (Lp.memLp z)
  have hM : Integrable major vol := ((hZi.const_mul _).add (hFi.const_mul _)).const_mul _
  have hc := (hθ.continuous_fderiv one_ne_zero).norm.pow 2
  have hcomposed : Integrable (fun x : V => ‖fderiv ℝ θ (chart x)‖ ^ 2) vol :=
    hM.mono' (hc.comp chart.continuous).aestronglyMeasurable (hdom.mono fun x hx => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hx)
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  refine ⟨(hchart.integrable_comp hc.aestronglyMeasurable).mp hcomposed, ?_⟩
  rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding]
  refine (integral_mono_ae hcomposed hM hdom).trans ?_
  dsimp only [major]
  rw [integral_const_mul, integral_add (hZi.const_mul _) (hFi.const_mul _),
    integral_const_mul, integral_const_mul, integral_sq_norm_lp_eq z]
  calc
    _ ≤ 2 * (C₀ ^ 2 * ‖z‖ ^ 2 + C₁ ^ 2 * (B * ‖z‖ ^ 2)) := by gcongr
    _ = _ := by ring

/-- The same cutoff energy cap applies to the actual Euclidean Leray
    adjoint representative, in terms of its original packet norm. -/
theorem exists_cutoffProjectedAdjoint_fderiv_energy_cap
    {K : Set V} (hK : IsCompact K) {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ)
    (hχb : ∀ x, |χ x| ≤ 1) {D : ℝ} (hD₀ : 0 ≤ D) (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R → ∀ (z : Packet), z ∈ packetFourierBand K →
      ∀ (Φ : V → C³), Continuous Φ →
      Φ =ᵐ[vol] (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z : V → C³) →
      let θ (x : Space) := scaledCutoff R χ x • complexPacketRealVelocity (Φ (chart.symm x))
      Integrable (fun x => ‖fderiv ℝ θ x‖ ^ 2) ∧ (∫ x, ‖fderiv ℝ θ x‖ ^ 2) ≤ C * ‖z‖ ^ 2 := by
  obtain ⟨C, hC, hEnergy⟩ := exists_cutoffRealAdjoint_fderiv_energy_cap hK hχ hχb hD₀ hD
  refine ⟨C, hC, ?_⟩
  intro R hR z hz Φ hΦ hrep θ
  let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
  have hband : L z ∈ packetFourierBand K := affinePhysicalLeray_mem_packetFourierBand _ K hz
  obtain ⟨hI, hE⟩ := hEnergy hR (L z) hband Φ hΦ hrep
  have hL : ‖L z‖ ≤ ‖z‖ := by
    simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one z
  exact ⟨hI, hE.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hL 2) hC)⟩

end NavierStokes
