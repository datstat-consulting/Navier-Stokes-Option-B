import PeriodicConvectionSynthesis

/-!
# Off-relation bounds for signed coefficient integrals

The Schur estimates on shell coefficients bound the actual signed
convection form on any subset of the phase tail.
-/

open MeasureTheory
open scoped ENNReal

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

private def packetTriplePhases (z : PacketTriple) : Fin 3 → PacketPoint :=
  ![z.1, z.2.1, z.2.2]

private theorem measurable_packetTriplePhases : Measurable packetTriplePhases := by
  apply measurable_pi_lambda
  intro i
  fin_cases i
  · exact measurable_fst
  · exact measurable_fst.comp measurable_snd
  · exact measurable_snd.comp measurable_snd

theorem lintegral_sq_periodicPhaseL2 (F : PeriodicPhaseL2) :
    (∫⁻ z, ‖F z‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) = ‖F‖ₑ ^ (2 : ℕ) := by
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← ENNReal.rpow_natCast ((∫⁻ w, ‖F w‖ₑ ^ (2 : ℕ) ∂periodicPacketMeasure) ^ (1 / (2 : ℝ))) 2,
    ← ENNReal.rpow_mul]
  norm_num

private noncomputable def periodicConvectionTailDensity (L : ℝ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) (z : PacketTriple) : ℝ≥0∞ :=
  periodicDyadicConvectionTailNorm L k e (packetTriplePhases z) *
    (‖F 0 z.1‖ₑ * ‖F 1 z.2.1‖ₑ * ‖F 2 z.2.2‖ₑ)

private theorem measurable_periodicConvectionTailDensity (L : ℝ) (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) :
    Measurable (periodicConvectionTailDensity L k e F) := by
  have h₀ : Measurable (fun z : PacketTriple => ‖F 0 z.1‖ₑ) :=
    continuous_enorm.measurable.comp ((Lp.stronglyMeasurable (F 0)).measurable.comp measurable_fst)
  have h₁ : Measurable (fun z : PacketTriple => ‖F 1 z.2.1‖ₑ) :=
    continuous_enorm.measurable.comp ((Lp.stronglyMeasurable (F 1)).measurable.comp
      (measurable_fst.comp measurable_snd))
  have h₂ : Measurable (fun z : PacketTriple => ‖F 2 z.2.2‖ₑ) :=
    continuous_enorm.measurable.comp ((Lp.stronglyMeasurable (F 2)).measurable.comp
      (measurable_snd.comp measurable_snd))
  exact ((measurable_periodicDyadicConvectionTailNorm L k e).comp measurable_packetTriplePhases).mul
    ((h₀.mul h₁).mul h₂)

private theorem lintegral_convectionTailDensity_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L →
      let μ := periodicPacketMeasure
      (∫⁻ z, periodicConvectionTailDensity L k e F z ∂μ.prod (μ.prod μ)) ≤
        ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m) *
          (‖F 0‖ₑ * ‖F 1‖ₑ * ‖F 2‖ₑ) := by
  obtain ⟨B, hB, h⟩ := lintegral_periodicDyadicConvectionTailNorm_trilinear_sq_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e F L hL μ
  let b := ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m)
  let W := periodicConvectionTailDensity L k e F
  let g (i : Fin 3) (z : PacketPoint) := ‖F i z‖ₑ
  let z₀ : Fin 3 → PacketPoint := fun _ => (0, 0)
  have hW : Measurable W := measurable_periodicConvectionTailDensity L k e F
  have hg (i : Fin 3) : Measurable (g i) := continuous_enorm.measurable.comp (Lp.stronglyMeasurable (F i)).measurable
  have hordered (i j l : Fin 3) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
      (hj : k j ≤ k i) (hl : k l ≤ k i)
      (φ : PacketTriple → PacketTriple) (hφ : MeasurePreserving φ (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)))
      (hφz : ∀ w : PacketTriple, packetTriplePhases (φ w) =
        Function.update (Function.update (Function.update z₀ i w.1) j w.2.1) l w.2.2) :
      (∫⁻ z, W z ∂μ.prod (μ.prod μ)) ≤ b * (‖F 0‖ₑ * ‖F 1‖ₑ * ‖F 2‖ₑ) := by
    have hsq := h k hk e hij hil hjl hj hl hL z₀ g hg
    let Z (x u v : PacketPoint) := Function.update (Function.update (Function.update z₀ i x) j u) l v
    let H (x u v : PacketPoint) := periodicDyadicConvectionTailNorm L k e (Z x u v) * (g j u * g l v)
    have heval (x u v : PacketPoint) : W (φ (x, u, v)) = g i x * H x u v := by
      change periodicDyadicConvectionTailNorm L k e (packetTriplePhases (φ (x, u, v))) *
        (g 0 (packetTriplePhases (φ (x, u, v)) 0) * g 1 (packetTriplePhases (φ (x, u, v)) 1) *
          g 2 (packetTriplePhases (φ (x, u, v)) 2)) = _
      rw [hφz]
      dsimp only [H, Z]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact (hij rfl).elim
        | exact (hil rfl).elim
        | exact (hjl rfl).elim
        | simp [Function.update]; ring
    have heq :
        (∫⁻ z, W z ∂μ.prod (μ.prod μ)) =
          ∫⁻ x, g i x * (∫⁻ u, ∫⁻ v, H x u v ∂μ ∂μ) ∂μ := by
      calc
        _ = ∫⁻ z, W (φ z) ∂μ.prod (μ.prod μ) := (hφ.lintegral_comp hW).symm
        _ = ∫⁻ x, ∫⁻ u, ∫⁻ v, W (φ (x, u, v)) ∂μ ∂μ ∂μ := by
          rw [lintegral_prod (fun p => W (φ p)) (hW.comp hφ.measurable).aemeasurable]
          apply lintegral_congr
          intro x
          exact lintegral_prod (fun p => W (φ (x, p)))
            ((hW.comp hφ.measurable).comp (measurable_const.prodMk measurable_id)).aemeasurable
        _ = _ := by
          simp_rw [heval]
          apply lintegral_congr
          intro x
          have hfin : g i x ≠ ⊤ := enorm_ne_top
          simp_rw [lintegral_const_mul' _ _ hfin]
    have hmass (i : Fin 3) : (∫⁻ z, g i z ^ (2 : ℕ) ∂μ) = ‖F i‖ₑ ^ (2 : ℕ) :=
      lintegral_sq_periodicPhaseL2 (F i)
    have hmul : b ^ (2 : ℕ) * (‖F i‖ₑ ^ (2 : ℕ)) * (‖F j‖ₑ ^ (2 : ℕ)) * (‖F l‖ₑ ^ (2 : ℕ)) =
        (b * (‖F 0‖ₑ * ‖F 1‖ₑ * ‖F 2‖ₑ)) ^ (2 : ℕ) := by
      rw [mul_pow, mul_pow, mul_pow]
      fin_cases i <;> fin_cases j <;> fin_cases l <;>
        first
        | exact (hij rfl).elim
        | exact (hil rfl).elim
        | exact (hjl rfl).elim
        | ac_rfl
    have hh : (∫⁻ z, W z ∂μ.prod (μ.prod μ)) ^ (2 : ℕ) ≤ (b * (‖F 0‖ₑ * ‖F 1‖ₑ * ‖F 2‖ₑ)) ^ (2 : ℕ) := by
      rw [heq]
      exact hsq.trans_eq (by rw [hmass i, hmass j, hmass l]; exact hmul)
    by_contra! hh'
    exact (not_lt_of_ge hh) (ENNReal.pow_lt_pow_left (by decide : (2 : ℕ) ≠ 0) hh')
  have h012 : MeasurePreserving (id : PacketTriple → PacketTriple) (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    MeasurePreserving.id _
  have h102 : MeasurePreserving (fun z : PacketTriple => (z.2.1, z.1, z.2.2))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) := by
    have hassoc := measurePreserving_prodAssoc μ μ μ
    have hrev := MeasurePreserving.symm MeasurableEquiv.prodAssoc hassoc
    have hswap := (Measure.measurePreserving_swap (μ := μ) (ν := μ)).prod (MeasurePreserving.id μ)
    exact hassoc.comp (hswap.comp hrev)
  have h201 : MeasurePreserving (fun z : PacketTriple => (z.2.1, z.2.2, z.1))
      (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    (measurePreserving_prodAssoc μ μ μ).comp (Measure.measurePreserving_swap (μ := μ) (ν := μ.prod μ))
  by_cases h₁₀ : k 1 ≤ k 0
  · by_cases h₂₀ : k 2 ≤ k 0
    · exact hordered 0 1 2 (by decide) (by decide) (by decide) h₁₀ h₂₀ id h012 (by
        intro w
        funext i
        fin_cases i <;> rfl)
    · exact hordered 2 0 1 (by decide) (by decide) (by decide) (le_of_not_ge h₂₀)
        (h₁₀.trans (le_of_not_ge h₂₀)) _ h201 (by intro w; funext i; fin_cases i <;> rfl)
  · by_cases h₂₁ : k 2 ≤ k 1
    · exact hordered 1 0 2 (by decide) (by decide) (by decide) (le_of_not_ge h₁₀) h₂₁ _ h102
        (by intro w; funext i; fin_cases i <;> rfl)
    · exact hordered 2 0 1 (by decide) (by decide) (by decide)
        ((le_of_not_ge h₁₀).trans (le_of_not_ge h₂₁)) (le_of_not_ge h₂₁) _ h201
        (by intro w; funext i; fin_cases i <;> rfl)

private theorem enorm_centeredPeriodicSynthesisCoefficient (F : PeriodicPhaseL2) (z : PacketPoint) :
    ‖centeredPeriodicSynthesisCoefficient F z‖ₑ = ‖F z‖ₑ := by
  rw [← ofReal_norm, centeredPeriodicSynthesisCoefficient, norm_mul, norm_periodicCharacter, one_mul, ofReal_norm]

/-- The coefficient interaction selected by a multiplier on the triple
    of phase variables. -/
noncomputable def periodicDyadicSelectedConvectionForm (k : Fin 3 → ℤ) (e : Fin 3 → ComplexVelocity)
    (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ) : ℂ :=
  let μ := periodicPacketMeasure
  ∫ z, w z * (periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) *
    (centeredPeriodicSynthesisCoefficient (F 0) z.1 * centeredPeriodicSynthesisCoefficient (F 1) z.2.1 *
      (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2))) ∂μ.prod (μ.prod μ)

/-- Any bounded selector supported on the phase tail gives a signed
    coefficient integral with the same all-order Schur bound. -/
theorem enorm_integral_periodicDyadicConvection_selected_le (m : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L → ∀ w : PacketTriple → ℂ,
      (∀ z, ‖w z‖ ≤ 1) →
      (∀ z, periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 < L → w z = 0) →
      ‖periodicDyadicSelectedConvectionForm k e F w‖ₑ ≤
        ENNReal.ofReal (B * periodicDyadicConvectionSliceWeight k e / (1 + L) ^ m) *
          (‖F 0‖ₑ * ‖F 1‖ₑ * ‖F 2‖ₑ) := by
  obtain ⟨B, hB, h⟩ := lintegral_convectionTailDensity_le m
  refine ⟨B, hB, ?_⟩
  intro k hk e F L hL w hw htail
  unfold periodicDyadicSelectedConvectionForm
  refine (enorm_integral_le_lintegral_enorm _).trans ((lintegral_mono ?_).trans (h k hk e F hL))
  intro z
  by_cases ht : L ≤ periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2
  · have hselect : ‖w z‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hw z)
    have hconj : ‖(starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2)‖ₑ = ‖F 2 z.2.2‖ₑ := by
      rw [← ofReal_norm, Complex.norm_conj, ofReal_norm, enorm_centeredPeriodicSynthesisCoefficient]
    simp only [enorm_mul, enorm_centeredPeriodicSynthesisCoefficient, hconj]
    change _ ≤ (if L ≤ periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 then
      ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2)‖ₑ else 0) *
        (‖F 0 z.1‖ₑ * ‖F 1 z.2.1‖ₑ * ‖F 2 z.2.2‖ₑ)
    rw [if_pos ht]
    exact (mul_le_mul' hselect le_rfl).trans_eq (one_mul _)
  · dsimp only
    rw [htail z (lt_of_not_ge ht), zero_mul, enorm_zero]
    exact zero_le _

set_option maxHeartbeats 1000000 in
/-- Exchanging the differentiated input and the test field in the
    absolute kernel bound gives the second-input scale to the power (5/2).
    The selector only needs a uniform norm bound. -/
theorem norm_periodicDyadicSelectedConvectionForm_le_second_scale :
    ∃ C ≥ (0 : ℝ), ∀ (k : Fin 3 → ℤ), (∀ i, 0 ≤ k i) → ∀ (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ), (∀ z, ‖w z‖ ≤ 1) →
      let R := periodicDyadicScale (k 1)
      ‖periodicDyadicSelectedConvectionForm k e F w‖ ≤
        C * (R ^ 2 * Real.sqrt R) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) * (‖F 0‖ * ‖F 1‖ * ‖F 2‖) := by
  obtain ⟨C, hC, hbound⟩ := lintegral_convectionTailDensity_le 0
  refine ⟨C, hC, ?_⟩
  intro k hk e F w hw R
  let μ := periodicPacketMeasure
  let ρ (z : PacketPoint) : PacketPoint := (z.1, -z.2)
  have hρ : MeasurePreserving ρ μ μ := periodicPacketFrequencyReflection_preserving
  let φ (z : PacketTriple) : PacketTriple := (ρ z.1, z.2.2, z.2.1)
  have hφ : MeasurePreserving φ (μ.prod (μ.prod μ)) (μ.prod (μ.prod μ)) :=
    hρ.prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  have hρρ (z : PacketPoint) : ρ (ρ z) = z := Prod.ext rfl (neg_neg _)
  let k' : Fin 3 → ℤ := ![k 0, k 2, k 1]
  let e' : Fin 3 → ComplexVelocity := ![conjugateVelocity (e 0), e 2, e 1]
  let G : PeriodicPhaseL2 := Lp.compMeasurePreserving ρ hρ (F 0)
  let F' : Fin 3 → PeriodicPhaseL2 := ![G, F 2, F 1]
  have hk' (i : Fin 3) : 0 ≤ k' i := by
    fin_cases i
    · exact hk 0
    · exact hk 2
    · exact hk 1
  have hGnorm : ‖G‖ = ‖F 0‖ := (Lp.compMeasurePreservingₗᵢ ℂ ρ hρ).norm_map (F 0)
  have hGae : ∀ᵐ z : PacketTriple ∂μ.prod (μ.prod μ), G (ρ z.1) = F 0 z.1 := by
    have hrepr := (Lp.coeFn_compMeasurePreserving (F 0) hρ).comp_tendsto hρ.quasiMeasurePreserving.tendsto_ae
    have hproj := (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).tendsto_ae
    filter_upwards [hrepr.comp_tendsto hproj] with z hz
    change G (ρ z.1) = F 0 (ρ (ρ z.1)) at hz
    rwa [hρρ] at hz
  have htail (j : Fin 3 → ℤ) (p : Fin 3 → ComplexVelocity)
      (z : Fin 3 → PacketPoint) :
      periodicDyadicConvectionTailNorm 0 j p z =
        ‖periodicDyadicConvectionKernel (j 0) (j 1) (j 2) (z 0) (z 1) (z 2) (p 0) (p 1) (p 2)‖ₑ := by
    apply Set.indicator_of_mem
    exact periodicDyadicConvectionPhaseDistance_nonneg j z
  have hdensity :
      (periodicConvectionTailDensity 0 k' e' F' ∘ φ) =ᶠ[ae (μ.prod (μ.prod μ))]
        periodicConvectionTailDensity 0 k e F := by
    filter_upwards [hGae] with z hz
    simp only [Function.comp_apply, periodicConvectionTailDensity, htail]
    change ‖periodicDyadicConvectionKernel (k 0) (k 2) (k 1) (ρ z.1) z.2.2 z.2.1
        (conjugateVelocity (e 0)) (e 2) (e 1)‖ₑ * (‖G (ρ z.1)‖ₑ * ‖F 2 z.2.2‖ₑ * ‖F 1 z.2.1‖ₑ) =
      ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2)‖ₑ *
        (‖F 0 z.1‖ₑ * ‖F 1 z.2.1‖ₑ * ‖F 2 z.2.2‖ₑ)
    have hswap := congrArg norm (periodicDyadicConvectionKernel_swap_output
      (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2))
    simp only [norm_neg, Complex.norm_conj] at hswap
    rw [show ‖periodicDyadicConvectionKernel (k 0) (k 1) (k 2) z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2)‖ₑ =
      ‖periodicDyadicConvectionKernel (k 0) (k 2) (k 1) (ρ z.1) z.2.2 z.2.1
        (conjugateVelocity (e 0)) (e 2) (e 1)‖ₑ by
          simpa only [ofReal_norm, ρ] using congrArg ENNReal.ofReal hswap,
      hz, mul_right_comm (‖F 0 z.1‖ₑ)]
  have hintegrand (z : PacketTriple) :
      ‖w z * (periodicDyadicConvectionKernel (k 0) (k 1) (k 2)
        z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) *
          (centeredPeriodicSynthesisCoefficient (F 0) z.1 * centeredPeriodicSynthesisCoefficient (F 1) z.2.1 *
            (starRingEnd ℂ) (centeredPeriodicSynthesisCoefficient (F 2) z.2.2)))‖ₑ ≤
        periodicConvectionTailDensity 0 k e F z := by
    have hwz : ‖w z‖ₑ ≤ 1 := by rw [← ofReal_norm, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (hw z)
    have hconj (v : ℂ) : ‖(starRingEnd ℂ) v‖ₑ = ‖v‖ₑ := by rw [← ofReal_norm, Complex.norm_conj, ofReal_norm]
    simp only [enorm_mul, hconj, enorm_centeredPeriodicSynthesisCoefficient, periodicConvectionTailDensity,
      htail, packetTriplePhases, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    exact (mul_le_mul' hwz le_rfl).trans_eq (one_mul _)
  have hslice := hbound k' hk' e' F' (L := 0) le_rfl
  simp only [pow_zero, div_one] at hslice
  have hnorm_e (v : ComplexVelocity) : ‖conjugateVelocity v‖ = ‖v‖ := by
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa only [conjugateVelocity, Complex.norm_conj] using norm_le_pi_norm v i
    · apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
      intro i
      simpa only [conjugateVelocity, Complex.norm_conj] using norm_le_pi_norm (conjugateVelocity v) i
  have hW : periodicDyadicConvectionSliceWeight k' e' ≤
      (R ^ 2 * Real.sqrt R) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) := by
    refine (periodicDyadicConvectionSliceWeight_le_output k' e').trans_eq ?_
    change (R ^ 2 * Real.sqrt R) * (‖conjugateVelocity (e 0)‖ * ‖e 2‖ * ‖e 1‖) = _
    rw [hnorm_e]
    ring
  have hR : 0 < R := periodicDyadicScale_pos _
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_norm, ENNReal.ofReal_mul (by positivity :
    0 ≤ C * (R ^ 2 * Real.sqrt R) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)),
    ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _)]
  simp only [ofReal_norm]
  calc
    _ ≤ ∫⁻ z, periodicConvectionTailDensity 0 k e F z ∂μ.prod (μ.prod μ) :=
      (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono hintegrand)
    _ = ∫⁻ z, periodicConvectionTailDensity 0 k' e' F' z ∂μ.prod (μ.prod μ) :=
      (lintegral_congr_ae hdensity).symm.trans
        (hφ.lintegral_comp (measurable_periodicConvectionTailDensity 0 k' e' F'))
    _ ≤ ENNReal.ofReal (C * periodicDyadicConvectionSliceWeight k' e') *
        (‖F' 0‖ₑ * ‖F' 1‖ₑ * ‖F' 2‖ₑ) := hslice
    _ ≤ _ := by
      have hGₑ : ‖G‖ₑ = ‖F 0‖ₑ := by rw [← ofReal_norm, hGnorm, ofReal_norm]
      change ENNReal.ofReal (C * periodicDyadicConvectionSliceWeight k' e') * (‖G‖ₑ * ‖F 2‖ₑ * ‖F 1‖ₑ) ≤ _
      rw [hGₑ, mul_right_comm (‖F 0‖ₑ)]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal
        (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hW hC)) le_rfl

/-- Summing the signed off-relation interaction over finite shell lists
    preserves the tail factor and uses two weighted input square sums
    and the unweighted output square sum. -/
theorem norm_sum_periodicDyadicSelectedConvectionForm_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (e : Fin 3 → ComplexVelocity)
      (F : Fin 3 → ℕ → PeriodicPhaseL2) {L : ℝ}, 0 ≤ L →
      ∀ w : ℕ → ℕ → ℕ → PacketTriple → ℂ,
      (∀ (a b c : ℕ) (z : PacketTriple), ‖w a b c z‖ ≤ 1) →
      (∀ (a b c : ℕ) (z : PacketTriple),
        periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L →
        w a b c z = 0) →
      ‖∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂,
        periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c)‖ ≤
        (C / (1 + L) ^ m) * (‖e 0‖ * ‖e 1‖ * ‖e 2‖) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * ‖F 0 a‖) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * ‖F 1 b‖) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, ‖F 2 c‖ ^ 2) := by
  obtain ⟨C, hC, h⟩ := enorm_integral_periodicDyadicConvection_selected_le m
  refine ⟨16 * C, by positivity, ?_⟩
  intro S₀ S₁ S₂ e F L hL w hw htail
  let T (a b c : ℕ) :=
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)] e ![F 0 a, F 1 b, F 2 c] (w a b c)
  let W (a b c : ℕ) := periodicDyadicConvectionSliceWeight ![(a : ℤ), (b : ℤ), (c : ℤ)] e
  let B (i : Fin 3) (n : ℕ) := ‖F i n‖
  let G := C / (1 + L) ^ m
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hterm (a b c : ℕ) : ‖T a b c‖ ≤ (G * B 0 a) * B 1 b * (W a b c * B 2 c) := by
    have hk : ∀ i : Fin 3, 0 ≤ (![↑a, ↑b, ↑c] : Fin 3 → ℤ) i := by
      intro i
      fin_cases i <;> exact Int.natCast_nonneg _
    have hW : 0 ≤ W a b c := periodicDyadicConvectionSliceWeight_nonneg _ _
    have hV : 0 ≤ C * W a b c / (1 + L) ^ m := by positivity
    have hnonneg : 0 ≤ (C * W a b c / (1 + L) ^ m) * (B 0 a * B 1 b * B 2 c) := by
      dsimp only [B]
      positivity
    have hbound : ENNReal.ofReal ‖T a b c‖ ≤ ENNReal.ofReal
        ((C * W a b c / (1 + L) ^ m) * (B 0 a * B 1 b * B 2 c)) := by
      rw [ofReal_norm, ENNReal.ofReal_mul hV]
      dsimp only [B]
      rw [ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (norm_nonneg _)), ENNReal.ofReal_mul (norm_nonneg _)]
      simp only [ofReal_norm]
      exact h _ hk e ![F 0 a, F 1 b, F 2 c] hL (w a b c) (hw a b c) (htail a b c)
    exact ((ENNReal.ofReal_le_ofReal_iff hnonneg).mp hbound).trans_eq (by dsimp only [G]; ring)
  have hzero (a b c : ℕ) (hc : ¬ c ≤ max a b + 2) : T a b c = 0 := by
    have hgap : max (a : ℤ) (b : ℤ) + 3 ≤ (c : ℤ) := by
      have hn : max a b + 3 ≤ c := by omega
      exact_mod_cast hn
    unfold T periodicDyadicSelectedConvectionForm
    apply integral_eq_zero_of_ae
    filter_upwards with z
    change w a b c z * (periodicDyadicConvectionKernel (a : ℤ) (b : ℤ) (c : ℤ)
      z.1 z.2.1 z.2.2 (e 0) (e 1) (e 2) * _) = 0
    rw [periodicDyadicConvectionKernel_eq_zero_of_scale_gap (Or.inr (Or.inr hgap)), zero_mul, mul_zero]
  calc
    _ ≤ ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ‖T a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => norm_sum_le _ _))
    _ = ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2), ‖T a b c‖ := by
      apply Finset.sum_congr rfl
      intro a _
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun c _ => by
        by_cases hc : c ≤ max a b + 2
        · rw [if_pos hc]
        · rw [if_neg hc, hzero a b c hc, norm_zero]
    _ ≤ G * (∑ a ∈ S₀, B 0 a * ∑ b ∈ S₁, B 1 b * ∑ c ∈ S₂.filter (fun c => c ≤ max a b + 2),
        W a b c * B 2 c) := by
      simp only [Finset.mul_sum]
      exact Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ =>
        (hterm a b c).trans_eq (by ring)
    _ ≤ G * ((16 * (‖e 0‖ * ‖e 1‖ * ‖e 2‖)) *
          Real.sqrt (∑ a ∈ S₀, (((2 : ℝ) ^ a) ^ 2 * ‖F 0 a‖) ^ 2) *
          Real.sqrt (∑ b ∈ S₁, (((2 : ℝ) ^ b) ^ 2 * ‖F 1 b‖) ^ 2) *
          Real.sqrt (∑ c ∈ S₂, ‖F 2 c‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (sum_periodicDyadicConvectionSliceWeight_le S₀ S₁ S₂ e
        (B 0) (B 1) (B 2) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)) hG
    _ = _ := by dsimp only [G]; ring

/-- Unmasked analysis coefficients on a single dyadic shell. -/
noncomputable def periodicDyadicUnmaskedShellCoefficients (k : ℤ) (f : PeriodicSignalL2) : PeriodicPhaseL2 :=
  (periodicPacketIsometry (periodicGaussianWindow (periodicDyadicScale k))
    (lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k)))
      (periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) f)

theorem periodicDyadicSelectedConvectionForm_realMultipliers (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (F : Fin 3 → PeriodicPhaseL2) (w : PacketTriple → ℂ)
    (a : Fin 3 → PacketPoint → ℝ) (ha : ∀ i, Measurable (a i)) (ha₁ : ∀ i z, |a i z| ≤ 1) :
    periodicDyadicSelectedConvectionForm k e (fun i => realL2Multiplier (a i) (ha i) (ha₁ i) (F i)) w =
      periodicDyadicSelectedConvectionForm k e F
        (fun z => w z * ((a 0 z.1 : ℂ) * (a 1 z.2.1 : ℂ) * (a 2 z.2.2 : ℂ))) := by
  let μ := periodicPacketMeasure
  have hF (i : Fin 3) : (realL2Multiplier (a i) (ha i) (ha₁ i) (F i) : PacketPoint → ℂ)
      =ᶠ[ae μ] fun z => (a i z : ℂ) * F i z := coeFn_realL2Multiplier (ha i) (ha₁ i) (F i)
  have h₀ := (hF 0).comp_tendsto
    (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ.prod μ)).tendsto_ae
  have h₁ := ((hF 1).comp_tendsto (Measure.quasiMeasurePreserving_fst (μ := μ) (ν := μ)).tendsto_ae).comp_tendsto
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).tendsto_ae
  have h₂ := ((hF 2).comp_tendsto (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ)).tendsto_ae).comp_tendsto
    (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := μ.prod μ)).tendsto_ae
  unfold periodicDyadicSelectedConvectionForm
  apply integral_congr_ae
  filter_upwards [h₀, h₁, h₂] with z hz₀ hz₁ hz₂
  simp only [Function.comp_apply] at hz₀ hz₁ hz₂
  simp only [centeredPeriodicSynthesisCoefficient, hz₀, hz₁, hz₂, map_mul, Complex.conj_ofReal]
  ring

/-- The masks in the three synthesized inputs can be applied directly as
    one selector in the signed coefficient form. -/
theorem periodicDyadicConvectionCoefficientForm_masked_eq_selected (k : Fin 3 → ℤ)
    (e : Fin 3 → ComplexVelocity) (f : Fin 3 → PeriodicSignalL2)
    (a : Fin 3 → PeriodicFramePhase → ℝ) (ha : ∀ i, Measurable (a i)) (ha₁ : ∀ i z, |a i z| ≤ 1) :
    let F (i : Fin 3) := periodicDyadicMaskedShellCoefficients (a i) (ha i) (ha₁ i) (k i) (f i)
    let G (i : Fin 3) := periodicDyadicUnmaskedShellCoefficients (k i) (f i)
    periodicDyadicConvectionCoefficientForm (k 0) (k 1) (k 2) (F 0) (F 1) (F 2) (e 0) (e 1) (e 2) =
      periodicDyadicSelectedConvectionForm k e G
        (fun z => (a 0 (k 0, z.1) : ℂ) * (a 1 (k 1, z.2.1) : ℂ) * (a 2 (k 2, z.2.2) : ℂ)) := by
  intro F G
  let b (i : Fin 3) (z : PacketPoint) := a i (k i, z)
  have hb (i : Fin 3) : Measurable (b i) := (ha i).comp (measurable_const.prodMk measurable_id)
  have hb₁ (i : Fin 3) (z : PacketPoint) : |b i z| ≤ 1 := ha₁ i (k i, z)
  have h := periodicDyadicSelectedConvectionForm_realMultipliers k e G (fun _ => 1) b hb hb₁
  simpa only [periodicDyadicSelectedConvectionForm, one_mul] using h

/-- Separate the three finite polarization sums from the shell sums and
    move the anti-Wick masks into a single selector on each shell triple. -/
theorem periodicDyadicConvectionCoefficientSum_masked_eq_selected (S : Finset ℕ)
    (f₀ f₁ f₂ : Fin 3 → PeriodicSignalL2) (a : Fin 3 → PeriodicFramePhase → ℝ)
    (ha : ∀ i, Measurable (a i)) (ha₁ : ∀ i z, |a i z| ≤ 1) :
    let K := S.map (⟨Int.ofNat, fun _ _ h => Int.ofNat.inj h⟩ : ℕ ↪ ℤ)
    let F (i : Fin 3) (f : Fin 3 → PeriodicSignalL2) (s : ℤ × Fin 3) :=
      periodicDyadicMaskedShellCoefficients (a i) (ha i) (ha₁ i) s.1 (f s.2)
    let G (f : Fin 3 → PeriodicSignalL2) (k : ℕ) (i : Fin 3) :=
      periodicDyadicUnmaskedShellCoefficients k (f i)
    periodicDyadicConvectionCoefficientSum K (F 0 f₀) (F 1 f₁) (F 2 f₂) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ r ∈ S, ∑ s ∈ S, ∑ t ∈ S,
        periodicDyadicSelectedConvectionForm ![(r : ℤ), (s : ℤ), (t : ℤ)]
          ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)] ![G f₀ r i, G f₁ s j, G f₂ t l]
          (fun z => (a 0 (r, z.1) : ℂ) * (a 1 (s, z.2.1) : ℂ) * (a 2 (t, z.2.2) : ℂ)) := by
  intro K F G
  have hterm (r s t : ℕ) (i j l : Fin 3) :
      periodicDyadicConvectionCoefficientForm (Int.ofNat r) (Int.ofNat s) (Int.ofNat t)
        (F 0 f₀ (Int.ofNat r, i)) (F 1 f₁ (Int.ofNat s, j)) (F 2 f₂ (Int.ofNat t, l))
        (Pi.single i 1) (Pi.single j 1) (Pi.single l 1) =
      periodicDyadicSelectedConvectionForm ![(r : ℤ), (s : ℤ), (t : ℤ)]
        ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)] ![G f₀ r i, G f₁ s j, G f₂ t l]
        (fun z => (a 0 (r, z.1) : ℂ) * (a 1 (s, z.2.1) : ℂ) * (a 2 (t, z.2.2) : ℂ)) := by
    have heq : (fun q : Fin 3 => periodicDyadicUnmaskedShellCoefficients
        ((![↑r, ↑s, ↑t] : Fin 3 → ℤ) q) (![f₀ i, f₁ j, f₂ l] q)) = ![G f₀ r i, G f₁ s j, G f₂ t l] := by
      funext q
      fin_cases q <;> rfl
    rw [← heq]
    exact periodicDyadicConvectionCoefficientForm_masked_eq_selected
      ![(r : ℤ), (s : ℤ), (t : ℤ)] ![Pi.single i 1, Pi.single j 1, Pi.single l 1]
      ![f₀ i, f₁ j, f₂ l] a ha ha₁
  simp only [periodicDyadicConvectionCoefficientSum, Finset.sum_product, K, Finset.sum_map,
    Function.Embedding.coeFn_mk, hterm, Finset.sum_comm (s := S) (t := (Finset.univ : Finset (Fin 3)))]

end NavierStokes
