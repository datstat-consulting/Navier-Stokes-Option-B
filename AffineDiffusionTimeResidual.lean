import AffineProjectedBesselDiffusion

/-!
# The diffusion residual on an affine time strip

The projected operator with the transported window depends strongly
continuously on the frame. Its uniform inverse-radius bound gives
vanishing residual work in the time norm of the affine momentum equation.
-/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

/-- The projected diffusion residual with the window and the mask
    transported by the same frame. -/
noncomputable def transportedAffineProjectedBesselDiffusion (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) : Packet →L[ℝ] Packet :=
  affineProjectedBesselDiffusion σ hσ A G m (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ)

theorem continuous_transportedAffineProjectedBesselDiffusion {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap))
    (hI : Continuous (fun x => (A x).symm.toContinuousLinearMap))
    {G : X → C³ ≃L[ℂ] C³}
    (hG : Continuous (fun x => (G x).toContinuousLinearMap))
    (hGi : Continuous (fun x => (G x).symm.toContinuousLinearMap))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {z : X → Packet} (hz : Continuous z) :
    Continuous (fun x => transportedAffineProjectedBesselDiffusion σ hσ (A x) (hdet x)
      (G x) m ψ hψ (z x)) := by
  have hP : Continuous (fun x => affineBesselLerayCoordinate (G x)) :=
    continuous_iff_continuousAt.mpr fun x =>
      tendsto_affineBesselLerayCoordinate (hG.tendsto x) (hGi.tendsto x)
  exact hP.clm_apply (continuous_vectorAffineExpandingBesselDiffusion hσ hdet hA hI m ψ hψ
    (hP.clm_apply hz))

/-- The diffusion bound uses one constant for the entire bounded frame class. -/
theorem exists_uniform_norm_transportedAffineProjectedBesselDiffusion_le {M N : ℝ}
    (hM : 0 ≤ M) :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V)
      (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (G : C³ ≃L[ℂ] C³)
      (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1),
      ‖A.symm.toContinuousLinearMap‖ ≤ M →
      ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ ≤ N →
      ‖transportedAffineProjectedBesselDiffusion σ hσ A hdet G m ψ hψ‖ ≤
        C / antiWickMaskRadius m * M * N ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_norm_affineProjectedBesselDiffusion_le
  refine ⟨C, hC, fun σ hσ A hdet G m ψ hψ hA hG => ?_⟩
  have hc : 0 ≤ C / antiWickMaskRadius m := div_nonneg hC.le (pow_nonneg (by norm_num) _)
  refine (hbound σ hσ A G m (affineAntiWickWindow A ψ)
    (affineAntiWickWindow_normalized A hdet ψ hψ)).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_left hA hc)
    (pow_le_pow_left₀ (by positivity) hG 2) (sq_nonneg _) (mul_nonneg hc hM)

section TimeNorm

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
  (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous (fun x => (A x).toContinuousLinearMap))
  (hI : Continuous (fun x => (A x).symm.toContinuousLinearMap))
  {G : X → C³ ≃L[ℂ] C³}
  (hG : Continuous (fun x => (G x).toContinuousLinearMap))
  (hGi : Continuous (fun x => (G x).symm.toContinuousLinearMap))
  (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
  {z : X → Packet}

include hA hI hG hGi

theorem aestronglyMeasurable_transportedAffineProjectedBesselDiffusion (m : ℕ)
    (hz : AEStronglyMeasurable z μ) :
    AEStronglyMeasurable (fun t => transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t)
      (G t) m ψ hψ (z t)) μ := by
  let F (p : X × Packet) := transportedAffineProjectedBesselDiffusion σ hσ (A p.1) (hdet p.1)
    (G p.1) m ψ hψ p.2
  have hF : Continuous F := continuous_transportedAffineProjectedBesselDiffusion hσ
    (fun p : X × Packet => hdet p.1) (hA.comp continuous_fst) (hI.comp continuous_fst)
    (hG.comp continuous_fst) (hGi.comp continuous_fst) m ψ hψ continuous_snd
  have hpair : AEStronglyMeasurable (fun t : X => (t, z t)) μ :=
    (aestronglyMeasurable_id (μ := μ)).prodMk hz
  simpa only [F, Function.comp_apply] using hF.comp_aestronglyMeasurable hpair

/-- A bound holding almost everywhere on the operator gives the corresponding time bound. -/
theorem memLp_eLpNorm_transportedAffineProjectedBesselDiffusion_le_of_norm_le {p : ℝ≥0∞}
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hz : MemLp z p μ)
    (hT : ∀ᵐ t ∂μ, ‖transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t)
      (G t) m ψ hψ‖ ≤ C) :
    let R (t : X) := transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ (z t)
    MemLp R p μ ∧ eLpNorm R p μ ≤ ENNReal.ofReal C * eLpNorm z p μ := by
  intro R
  have hR : AEStronglyMeasurable R μ :=
    aestronglyMeasurable_transportedAffineProjectedBesselDiffusion hσ hdet hA hI hG hGi ψ hψ m
      hz.aestronglyMeasurable
  have hle : ∀ᵐ t ∂μ, ‖R t‖ ≤ ‖(C • z) t‖ := hT.mono fun t ht => by
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC]
    let T := transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ
    exact T.le_of_opNorm_le ht (z t)
  refine ⟨(hz.const_smul C).of_le hR hle, ?_⟩
  have h := eLpNorm_mono_ae (p := p) hle
  rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at h

variable {M N : ℝ} (hM : 0 ≤ M)
  (hAinv : ∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ M)
  (hGbound : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ N)

include hM hAinv hGbound

/-- The inverse-radius bound passes to the time norm for any measurable
    order-one coordinate with finite time norm. -/
theorem exists_memLp_eLpNorm_transportedAffineProjectedBesselDiffusion_le {p : ℝ≥0∞}
    (hz : MemLp z p μ) :
    ∃ C > (0 : ℝ), ∀ m : ℕ,
      let R (t : X) := transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ (z t)
      MemLp R p μ ∧
        eLpNorm R p μ ≤ ENNReal.ofReal (C / antiWickMaskRadius m * M * N ^ 2) * eLpNorm z p μ := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_transportedAffineProjectedBesselDiffusion_le (N := N) hM
  refine ⟨C, hC, fun m => ?_⟩
  let B := C / antiWickMaskRadius m * M * N ^ 2
  have hc : 0 ≤ C / antiWickMaskRadius m := div_nonneg hC.le (pow_nonneg (by norm_num) _)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hc hM) (sq_nonneg _)
  refine memLp_eLpNorm_transportedAffineProjectedBesselDiffusion_le_of_norm_le
    hσ hdet hA hI hG hGi ψ hψ m hB hz ?_
  filter_upwards [hAinv, hGbound] with t ht htG
  exact hbound σ hσ (A t) (hdet t) (G t) m ψ hψ ht htG

/-- The residual tends to zero in the (L^{4/3}) time norm of the
    momentum equation for square-integrable order-one coordinates. -/
theorem tendsto_eLpNorm_transportedAffineProjectedBesselDiffusion_of_memLp_two
    [IsFiniteMeasure μ] (hz : MemLp z 2 μ) :
    (∀ m : ℕ, MemLp (fun t => transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t)
      (G t) m ψ hψ (z t)) (4 / 3) μ) ∧
      Tendsto (fun m : ℕ => (eLpNorm
        (fun t => transportedAffineProjectedBesselDiffusion σ hσ (A t) (hdet t) (G t) m ψ hψ (z t))
        (4 / 3) μ).toReal) atTop (𝓝 0) := by
  have hp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hz' := hz.mono_exponent hp
  obtain ⟨C, hC, hbound⟩ :=
    exists_memLp_eLpNorm_transportedAffineProjectedBesselDiffusion_le hσ hdet hA hI hG hGi
      ψ hψ hM hAinv hGbound hz'
  refine ⟨fun m => (hbound m).1, ?_⟩
  let B := (eLpNorm z (4 / 3) μ).toReal
  have hlim : Tendsto (fun m => C * (antiWickMaskRadius m)⁻¹ * M * N ^ 2 * B) atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (((tendsto_inv_antiWickMaskRadius.const_mul C).mul_const M).mul_const (N ^ 2)).mul_const B
  refine squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun m => ?_) hlim
  have hK : 0 ≤ C / antiWickMaskRadius m * M * N ^ 2 :=
    mul_nonneg (mul_nonneg (div_nonneg hC.le (pow_nonneg (by norm_num) _)) hM) (sq_nonneg _)
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz'.eLpNorm_lt_top.ne)
    (hbound m).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hK] at h
  simpa only [div_eq_mul_inv, B] using h

end TimeNorm

/-- The diffusion residual tends to zero along expanding masks for a
    sequence of affine frames and uniformly bounded order-one inputs. -/
theorem tendsto_eLpNorm_transportedAffineProjectedBesselDiffusion_sequence
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} {σ : ℝ} (hσ : 1 ≤ σ)
    {A : ℕ → X → V ≃L[ℝ] V} {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hAi : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {M N : ℝ} (hM : 0 ≤ M)
    (hAb : ∀ n, ∀ᵐ t ∂μ, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hGb : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ N)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {p : ℝ≥0∞} {z : ℕ → X → Packet} (hz : ∀ n, MemLp (z n) p μ)
    {E : ℝ} (hzBound : ∀ᶠ n in atTop, (eLpNorm (z n) p μ).toReal ≤ E) :
    let d (n : ℕ) (t : X) := transportedAffineProjectedBesselDiffusion σ hσ (A n t) (hdet n t)
      (G n t) (m n) ψ hψ (z n t)
    (∀ n, MemLp (d n) p μ) ∧ Tendsto (fun n => (eLpNorm (d n) p μ).toReal) atTop (𝓝 0) := by
  intro d
  obtain ⟨C, hC, hbound⟩ := exists_uniform_norm_transportedAffineProjectedBesselDiffusion_le (N := N) hM
  let B (n : ℕ) := C / antiWickMaskRadius (m n) * M * N ^ 2
  have hB (n : ℕ) : 0 ≤ B n :=
    mul_nonneg (mul_nonneg (div_nonneg hC.le (pow_nonneg (by norm_num) _)) hM) (sq_nonneg _)
  have hd (n : ℕ) : MemLp (d n) p μ ∧ eLpNorm (d n) p μ ≤ ENNReal.ofReal (B n) * eLpNorm (z n) p μ := by
    refine memLp_eLpNorm_transportedAffineProjectedBesselDiffusion_le_of_norm_le
      hσ (hdet n) (hA n) (hAi n) (hG n) (hGi n) ψ hψ (m n) (hB n) (hz n) ?_
    filter_upwards [hAb n, hGb n] with t ht htG
    exact hbound σ hσ (A n t) (hdet n t) (G n t) (m n) ψ hψ ht htG
  have hlim : Tendsto (fun n => B n * E) atTop (𝓝 0) := by
    simpa only [B, div_eq_mul_inv, mul_zero, zero_mul] using
      ((((tendsto_inv_antiWickMaskRadius.comp hm).const_mul C).mul_const M).mul_const (N ^ 2)).mul_const E
  refine ⟨fun n => (hd n).1, squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) ?_ hlim⟩
  filter_upwards [hzBound] with n hn
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hz n).eLpNorm_lt_top.ne) (hd n).2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hB n)] at h
  exact h.trans (mul_le_mul_of_nonneg_left hn (hB n))

end NavierStokes
