import AffineCompactSupportL1L2
import AffineCutoffShellVelocityProfile
import AffineCutoffPacketGradient

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Spatial support and a pointwise vector bound control the three
    scalar energies used by the all-mode velocity-shell estimate. -/
theorem affineShellVelocityProfile_energy_le_of_sup_bound
    {K : Set Space} (hK : IsCompact K) {Φ : Space → Space} (hΦ : Continuous Φ)
    (hsupp : tsupport Φ ⊆ K) {Eframe cap : ℝ} (hE : 0 ≤ Eframe)
    (hΦcap : ∀ x ∈ K, ‖Φ x‖ ≤ cap)
    (e : Space ≃L[ℝ] Space) (he : ‖e.toContinuousLinearMap‖ ≤ Eframe) :
    let φ (i : Fin 3) (x : Space) := e (Φ x) i
    (∑ i : Fin 3, (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2)) ≤
      3 * (2 * (volume K).toReal + 1) * (volume K).toReal * (Eframe * cap) ^ 2 := by
  intro φ
  let V₀ := (volume K).toReal
  let L := Eframe * cap
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  have hφ (i : Fin 3) : Continuous (φ i) := (continuous_apply i).comp (e.continuous.comp hΦ)
  have hφK (i : Fin 3) : tsupport (φ i) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (by simp [φ, image_eq_zero_of_notMem_tsupport (fun hm => hn (hsupp hm))])
  have hL₂ (i : Fin 3) : (∫ x, ‖φ i x‖ ^ 2) ≤ V₀ * L ^ 2 := by
    let μ : Measure Space := volume.restrict K
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hc : HasCompactSupport (fun x => ‖φ i x‖ ^ 2) := hK.of_isClosed_subset (isClosed_tsupport _) (by
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hn
      exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun hm => hn (hφK i hm))]))
    have hI : Integrable (fun x => ‖φ i x‖ ^ 2) := (hφ i).norm.pow 2 |>.integrable_of_hasCompactSupport hc
    have heq : (∫ x in K, ‖φ i x‖ ^ 2) = ∫ x, ‖φ i x‖ ^ 2 :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
        simp [image_eq_zero_of_notMem_tsupport (fun hm => hx (hφK i hm))]
    rw [← heq]
    calc
      _ ≤ ∫ _ : Space in K, L ^ 2 := by
        apply integral_mono_ae (hI.mono_measure Measure.restrict_le_self) (integrable_const _)
        filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with x hx
        have hp : ‖φ i x‖ ≤ L := (norm_le_pi_norm (e (Φ x)) i).trans
          (((e.toContinuousLinearMap.le_of_opNorm_le he) (Φ x)).trans
            (mul_le_mul_of_nonneg_left (hΦcap x hx) hE))
        exact pow_le_pow_left₀ (norm_nonneg _) hp 2
      _ = _ := by rw [setIntegral_const, smul_eq_mul]; rfl
  have hterm (i : Fin 3) : 2 * (∫ x, ‖φ i x‖) ^ 2 + (∫ x, ‖φ i x‖ ^ 2) ≤
      (2 * V₀ + 1) * (V₀ * L ^ 2) := by
    have h1 := sq_integral_norm_le_support_volume_mul_integral_sq (hφ i) hK hK.isClosed.measurableSet (hφK i)
    calc
      _ ≤ 2 * (V₀ * ∫ x, ‖φ i x‖ ^ 2) + (∫ x, ‖φ i x‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) le_rfl
      _ = (2 * V₀ + 1) * ∫ x, ‖φ i x‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hL₂ i) (by positivity)
  calc
    _ ≤ ∑ _ : Fin 3, (2 * V₀ + 1) * (V₀ * L ^ 2) := Finset.sum_le_sum fun i _ => hterm i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The actual velocity-shell detector profiles have a uniform energy
    bound from bounded cutoff coefficients and the compact-band packet. -/
theorem exists_affineShellVelocityDetector_profile_energy_le_packetNorm
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 ≤ r) (hball : K ⊆ Metric.closedBall (0 : V) r)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {Eframe A B G D : ℝ} (hE : 0 ≤ Eframe) (hA : 0 ≤ A) (hB : 0 ≤ B) (hG : 0 ≤ G) :
    ∃ C ≥ (0 : ℝ), ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ Eframe →
      ∀ (ν : ℝ) (low : Space → Space), ContDiff ℝ 1 low →
      let χS := χ ∘ chart.symm
      let a := affineCutoffShellVelocityCoefficient e ν χS low
      let b := affineCutoffShellDirectionalCoefficient e ν χS low
      let d := affineCutoffShellDirection e
      (∀ x ∈ tsupport χS, ‖a x‖ ≤ A) →
      (∀ i : Fin 3 ⊕ Fin 3, ∀ x ∈ tsupport χS, ‖b i x‖ ≤ B) →
      (∀ i : Fin 3 ⊕ Fin 3, ∀ x ∈ tsupport χS, ‖fderiv ℝ (b i) x (d i)‖ ≤ G) →
      (∀ i, ‖d i‖ ≤ D) →
      ∀ (w : Packet), w ∈ packetFourierBand K → ∀ (Ψ : V → C³),
      Continuous Ψ → Ψ =ᵐ[vol] (w : V → C³) →
      let ΨS (x : Space) := complexPacketRealVelocity (Ψ (chart.symm x))
      let Φ := affineCutoffShellVelocityDetector e ν χS low ΨS
      let φ (i : Fin 3) (x : Space) := e (Φ x) i
      (∑ i : Fin 3, (2 * (∫ x, ‖φ i x‖) ^ 2 + ∫ x, ‖φ i x‖ ^ 2)) ≤ C * ‖w‖ ^ 2 := by
  let χS := χ ∘ chart.symm
  let U := tsupport χS
  let V₀ := (volume U).toReal
  have hU : IsCompact U := hc.comp_homeomorph chart.symm.toHomeomorph
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  let J := chart.symm.toContinuousLinearMap
  let C₀ := ‖complexPacketRealVelocity‖ * Real.sqrt (vol K).toReal
  let C₁ := ‖complexPacketRealVelocity‖ * ((2 * Real.pi) * r * Real.sqrt (vol (Metric.closedBall 0 r)).toReal) * ‖J‖
  let L := A * C₀ + 6 * (B * (C₁ * D) + G * C₀)
  refine ⟨3 * (2 * V₀ + 1) * V₀ * (Eframe * L) ^ 2, by positivity, ?_⟩
  intro e he ν low hlow χS' a b d ha hb hbd hd w hw Ψ hΨ hrep ΨS Φ φ
  have hχS : ContDiff ℝ ∞ χS' := hχ.comp chart.symm.contDiff
  have hΨsmooth := continuous_representative_of_compact_packetBand_smooth hK hw hΨ hrep
  have hΨS : ContDiff ℝ ∞ ΨS := complexPacketRealVelocity.contDiff.comp (hΨsmooth.comp chart.symm.contDiff)
  have hΨS₁ : ContDiff ℝ 1 ΨS := hΨS.of_le (by simp)
  have hgradSmooth : ContDiff ℝ ∞ (fderiv ℝ χS') := hχS.fderiv_right (by simp)
  have hgrad : ContDiff ℝ 1 (fderiv ℝ χS') := hgradSmooth.of_le (by simp)
  have hbDiff (i : Fin 3 ⊕ Fin 3) : ContDiff ℝ 1 (b i) := by
    rcases i with i | i
    · exact (contDiff_const (c := -2 * ν)).mul (hgrad.clm_apply (contDiff_const (c := e.symm (basis i))))
    · have hχ₁ : ContDiff ℝ 1 χS' := hχS.of_le (by simp)
      exact ((hχ₁.mul (contDiff_const.sub hχ₁)).mul ((contDiff_apply ℝ ℝ i).comp hlow)).neg
  have hAcont : Continuous a :=
    (hχS.continuous.mul (hgrad.continuous.clm_apply hlow.continuous)).sub
      ((cutoffShell_metricLaplacian_contDiff e hχS).continuous.const_mul ν)
  have hΦc : Continuous Φ := (hAcont.smul hΨS.continuous).sub (continuous_finset_sum _ (fun i _ =>
    (((hbDiff i).smul hΨS₁).continuous_fderiv one_ne_zero).clm_apply continuous_const))
  have hΦsup : tsupport Φ ⊆ U := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    have hnear : χS' =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [(isClosed_tsupport χS').isOpen_compl.mem_nhds hn] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (affineCutoffShellVelocityDetector_zero_of_locally_constant e ν (Or.inl rfl) hnear)
  have hval (x : Space) : ‖ΨS x‖ ≤ C₀ * ‖w‖ := by
    have h := norm_continuous_packetRepresentative_le hK hw hΨ hrep (chart.symm x)
    exact ((complexPacketRealVelocity.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left h (norm_nonneg _))).trans_eq (by dsimp only [C₀]; ring)
  have hder (x : Space) : ‖fderiv ℝ ΨS x‖ ≤ C₁ * ‖w‖ := by
    have h := norm_fderiv_cutoff_compactBand_le hK hr hball hw hΨ hrep J complexPacketRealVelocity
      (a := fun _ => (1 : ℝ)) (x := x) (differentiableAt_const (1 : ℝ)) (A := 1) (B := 0)
      zero_le_one le_rfl (by simp) (by simp)
    simpa only [one_smul, one_mul, zero_mul, zero_add, add_zero, C₁] using h
  have hΦcap (x : Space) (hx : x ∈ U) : ‖Φ x‖ ≤ L * ‖w‖ := by
    have h := norm_affineCutoffShellVelocityDetector_le_coefficients e ν hχS hlow hΨS₁ x
    dsimp only at h
    calc
      _ ≤ ‖a x‖ * ‖ΨS x‖ + (∑ i, (‖b i x‖ * (‖fderiv ℝ ΨS x‖ * ‖d i‖) +
          ‖fderiv ℝ (b i) x (d i)‖ * ‖ΨS x‖)) := h
      _ ≤ A * (C₀ * ‖w‖) + (∑ i : Fin 3 ⊕ Fin 3, (B * ((C₁ * ‖w‖) * D) + G * (C₀ * ‖w‖))) := by
        apply add_le_add (mul_le_mul (ha x hx) (hval x) (norm_nonneg _) hA)
        apply Finset.sum_le_sum
        intro i _
        exact add_le_add (mul_le_mul (hb i x hx)
          (mul_le_mul (hder x) (hd i) (norm_nonneg _) (by positivity)) (by positivity) hB)
          (mul_le_mul (hbd i x hx) (hval x) (norm_nonneg _) hG)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul, L]
        ring
  have henergy := affineShellVelocityProfile_energy_le_of_sup_bound hU hΦc hΦsup hE hΦcap e he
  exact henergy.trans_eq (by dsimp only [V₀]; ring)

end NavierStokes
