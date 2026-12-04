import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def reconstructionKernel (x ξ : V) : ℂ :=
  (𝐞 ⟪ξ, x⟫_ℝ : Circle)

private theorem continuous_reconstructionKernel :
    Continuous (fun z : V × V => reconstructionKernel z.1 z.2) :=
  continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_inner.comp (continuous_snd.prodMk continuous_fst)))

private noncomputable def reconstructionIntegral (K : Set V) (f : Packet) (x : V) : C³ :=
  ∫ ξ in K, reconstructionKernel x ξ • f ξ

private theorem integrableOn_packet {K : Set V} (hK : IsCompact K) (f : Packet) :
    IntegrableOn f K := by
  letI : IsFiniteMeasure ((volume : Measure V).restrict K) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  exact ((Lp.memLp f).mono_measure Measure.restrict_le_self).integrable (by norm_num)

private theorem integrableOn_reconstructionKernel {K : Set V} (hK : IsCompact K)
    (f : Packet) (x : V) :
    Integrable (fun ξ => reconstructionKernel x ξ • f ξ) ((volume : Measure V).restrict K) := by
  exact (integrableOn_packet hK f).bdd_smul 1
    ((continuous_reconstructionKernel.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Eventually.of_forall fun ξ => (show ‖reconstructionKernel x ξ‖ = 1 from Circle.norm_coe _).le)

private theorem integral_norm_packetOn_le {K : Set V} (hK : IsCompact K) (f : Packet) :
    (∫ ξ in K, ‖f ξ‖) ≤ ‖f‖ * Real.sqrt (vol K).toReal := by
  let m := (volume : Measure V).restrict K
  have hm : m univ = vol K := Measure.restrict_apply_univ _
  have hmem := (Lp.memLp f).mono_measure (ν := m) Measure.restrict_le_self
  have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    hmem.aestronglyMeasurable
  have hp : 1 / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) := by norm_num
  rw [hp, hm] at h
  have he := (eLpNorm_mono_measure (f := f) (p := (2 : ℝ≥0∞)) (ν := m) (μ := vol)
    Measure.restrict_le_self)
  have hle := h.trans (mul_le_mul_of_nonneg_right he (zero_le _))
  have htop : (vol K) ^ (1 / 2 : ℝ) ≠ (⊤ : ℝ≥0∞) :=
    ENNReal.rpow_ne_top_of_nonneg (by norm_num) hK.measure_lt_top.ne
  have hr := ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.memLp f).eLpNorm_lt_top.ne htop) hle
  rw [ENNReal.toReal_mul, ← Lp.norm_def f, ← ENNReal.toReal_rpow, ← Real.sqrt_eq_rpow] at hr
  calc
    _ = (eLpNorm f 1 m).toReal := by
      rw [eLpNorm_one_eq_lintegral_enorm, integral_norm_eq_lintegral_enorm hmem.aestronglyMeasurable]
    _ ≤ _ := hr

private theorem norm_reconstructionIntegral_le {K : Set V} (hK : IsCompact K)
    (f : Packet) (x : V) :
    ‖reconstructionIntegral K f x‖ ≤ Real.sqrt (vol K).toReal * ‖f‖ := by
  have h := norm_integral_le_integral_norm (μ := (volume : Measure V).restrict K)
    (fun ξ => reconstructionKernel x ξ • f ξ)
  have hk : ∀ ξ : V, ‖reconstructionKernel x ξ‖ = 1 := fun ξ => Circle.norm_coe _
  have h' : ‖reconstructionIntegral K f x‖ ≤ ∫ ξ in K, ‖f ξ‖ := by
    simpa only [reconstructionIntegral, norm_smul, hk, one_mul] using h
  exact h'.trans (by simpa only [mul_comm] using integral_norm_packetOn_le hK f)

/-- The inverse Fourier integral over a compact band is a bounded point
    evaluation on the ambient packet space. -/
noncomputable def bandReconstruction (K : Set V) (hK : IsCompact K) (x : V) :
    Packet →L[ℂ] C³ := by
  let L : Packet →ₗ[ℂ] C³ :=
    { toFun := fun f => reconstructionIntegral K f x
      map_add' := fun f g => by
        change (∫ ξ in K, reconstructionKernel x ξ • (f + g) ξ) =
          (∫ ξ in K, reconstructionKernel x ξ • f ξ) +
          (∫ ξ in K, reconstructionKernel x ξ • g ξ)
        rw [← integral_add (integrableOn_reconstructionKernel hK f x) (integrableOn_reconstructionKernel hK g x)]
        apply integral_congr_ae
        filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_add f g)] with ξ hξ
        rw [hξ, Pi.add_apply, smul_add]
      map_smul' := fun c f => by
        change reconstructionIntegral K (c • f) x = c • reconstructionIntegral K f x
        rw [show reconstructionIntegral K (c • f) x =
          ∫ ξ in K, reconstructionKernel x ξ • (c • f) ξ from rfl,
          show reconstructionIntegral K f x = ∫ ξ in K, reconstructionKernel x ξ • f ξ from rfl,
          ← integral_smul]
        apply integral_congr_ae
        filter_upwards [ae_mono Measure.restrict_le_self (Lp.coeFn_smul c f)] with ξ hξ
        rw [hξ, Pi.smul_apply, smul_comm] }
  exact L.mkContinuous (Real.sqrt (vol K).toReal) (fun f => norm_reconstructionIntegral_le hK f x)

theorem bandReconstruction_apply (K : Set V) (hK : IsCompact K) (x : V) (f : Packet) :
    bandReconstruction K hK x f = reconstructionIntegral K f x := rfl

theorem norm_bandReconstruction_le {K : Set V} (hK : IsCompact K) (x : V) :
    ‖bandReconstruction K hK x‖ ≤ Real.sqrt (vol K).toReal := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro f
  exact norm_reconstructionIntegral_le hK f x

/-- On packets supported in the band, reconstruction gives the original
    physical packet almost everywhere. -/
theorem ae_bandReconstruction_fourier_eq {K : Set V} (hK : IsCompact K)
    (f : Packet) (hf : f ∈ packetFourierBand K) :
    (fun x => bandReconstruction K hK x (𝓕 f)) =ᵐ[vol] (f : V → C³) := by
  have hint := integrable_of_compact_spectrum hK (𝓕 f) hf
  have hinv := ae_inverseFourierLp_eq_integral_of_integrable (𝓕 f) hint
  have heq : (𝓕⁻ (𝓕 f) : Packet) = f := (Lp.fourierTransformₗᵢ V C³).symm_apply_apply f
  rw [heq] at hinv
  filter_upwards [hinv, hf] with x hx hsupp
  have hcut : (𝓕⁻ (((𝓕 f : Packet) : V → C³))) x = reconstructionIntegral K (𝓕 f) x := by
    rw [Real.fourierInv_eq]
    dsimp only [reconstructionIntegral]
    rw [← integral_indicator hK.isClosed.measurableSet]
    apply integral_congr_ae
    filter_upwards [hf] with ξ hξ
    by_cases hmem : ξ ∈ K
    · simp only [indicator_of_mem hmem, reconstructionKernel, Circle.smul_def]
    · simp only [indicator_of_notMem hmem, hξ hmem, smul_zero]
  exact (hcut ▸ hx).symm

end NavierStokes
