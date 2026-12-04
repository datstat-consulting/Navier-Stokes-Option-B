import ShortTimeFourier
import LacunaryCompactness
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-!
# Coherent atoms for Euclidean short-time Fourier analysis

Translations and modulations act continuously on the window in `L²`.
Pairing with these atoms represents the extended short-time Fourier
analysis almost everywhere.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private noncomputable def atomPhase (ξ x : V) : ℂ :=
  (starRingEnd ℂ) (Complex.exp (↑(-2 * Real.pi * ⟪x, ξ⟫_ℝ) * Complex.I))

private theorem continuous_atomPhase : Continuous (fun p : V × V => atomPhase p.1 p.2) := by
  unfold atomPhase
  fun_prop

private theorem norm_atomPhase (ξ x : V) : ‖atomPhase ξ x‖ = 1 := by
  simp [atomPhase, Complex.norm_exp, Complex.mul_re]

private theorem memLp_atomModulation (ξ : V) (f : Signal) : MemLp (fun x => atomPhase ξ x * f x) 2 volume := by
  refine (Lp.memLp f).mono
    (((continuous_atomPhase.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable f)) ?_
  exact Eventually.of_forall fun x => by rw [norm_mul, norm_atomPhase, one_mul]

private noncomputable def atomModulation (ξ : V) (f : Signal) : Signal :=
  (memLp_atomModulation ξ f).toLp _

private theorem ae_atomModulation (ξ : V) (f : Signal) :
    (atomModulation ξ f : V → ℂ) =ᵐ[volume] fun x => atomPhase ξ x * f x :=
  (memLp_atomModulation ξ f).coeFn_toLp

private theorem dist_atomModulation (ξ : V) (f g : Signal) : dist (atomModulation ξ f) (atomModulation ξ g) = dist f g := by
  rw [dist_eq_norm, dist_eq_norm]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← integral_sq_norm_lp_eq, ← integral_sq_norm_lp_eq]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (atomModulation ξ f) (atomModulation ξ g), ae_atomModulation ξ f,
    ae_atomModulation ξ g, Lp.coeFn_sub f g] with x hfg hf hg h
  change (atomModulation ξ f - atomModulation ξ g) x = atomModulation ξ f x - atomModulation ξ g x at hfg
  change (f - g) x = f x - g x at h
  rw [hfg, hf, hg, h, ← mul_sub, norm_mul, norm_atomPhase, one_mul]

set_option maxHeartbeats 800000 in
private theorem continuous_atomModulation_frequency (f : Signal) : Continuous (fun ξ => atomModulation ξ f) := by
  rw [continuous_iff_continuousAt]
  intro ξ
  change Tendsto (fun η => atomModulation η f) (𝓝 ξ) (𝓝 (atomModulation ξ f))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  let g (η x : V) := ‖(atomPhase η x - atomPhase ξ x) * f x‖ ^ 2
  let G (x : V) := 4 * ‖f x‖ ^ 2
  have hG : Integrable G volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul _
  have hmm (η : V) : Continuous (fun x => atomPhase η x) := by
    unfold atomPhase
    fun_prop
  have hgm (η : V) : AEStronglyMeasurable (g η) volume :=
    (((hmm η).sub (hmm ξ)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).norm.pow 2
  have hbound (η x : V) : ‖g η x‖ ≤ G x := by
    change ‖‖(atomPhase η x - atomPhase ξ x) * f x‖ ^ 2‖ ≤ 4 * ‖f x‖ ^ 2
    rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, mul_pow]
    have hnorm : ‖atomPhase η x - atomPhase ξ x‖ ≤ 2 := by
      have h := norm_sub_le (atomPhase η x) (atomPhase ξ x)
      norm_num [norm_atomPhase] at h
      exact h
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    norm_num at hpow
    exact mul_le_mul_of_nonneg_right hpow (sq_nonneg _)
  have hlim (x : V) : Tendsto (fun η => g η x) (𝓝 ξ) (𝓝 0) := by
    have hc₀ : Continuous (fun η : V => atomPhase η x) := by
      unfold atomPhase
      fun_prop
    have hc : Continuous (fun η => g η x) := ((hc₀.sub continuous_const).mul continuous_const).norm.pow 2
    have ht : Tendsto (fun η => g η x) (𝓝 ξ) (𝓝 (g ξ x)) := hc.continuousAt.tendsto
    have hzero : g ξ x = 0 := by simp [g]
    rwa [hzero] at ht
  have hI := tendsto_integral_filter_of_dominated_convergence (l := 𝓝 ξ) (F := g) (f := fun _ : V => (0 : ℝ))
    G (Eventually.of_forall hgm) (Eventually.of_forall fun η => Eventually.of_forall (hbound η)) hG (Eventually.of_forall hlim)
  have hnorm (η : V) : ‖atomModulation η f - atomModulation ξ f‖ ^ 2 = ∫ x, g η x := by
    rw [← integral_sq_norm_lp_eq]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (atomModulation η f) (atomModulation ξ f), ae_atomModulation η f,
      ae_atomModulation ξ f] with x hsub hη hξ
    change (atomModulation η f - atomModulation ξ f) x = atomModulation η f x - atomModulation ξ f x at hsub
    change ‖(atomModulation η f - atomModulation ξ f) x‖ ^ 2 = ‖(atomPhase η x - atomPhase ξ x) * f x‖ ^ 2
    rw [hsub, hη, hξ, ← sub_mul]
  have hsq : Tendsto (fun η => ‖atomModulation η f - atomModulation ξ f‖ ^ 2) (𝓝 ξ) (𝓝 0) :=
    (by simpa only [integral_zero] using hI : Tendsto (fun η => ∫ x, g η x) (𝓝 ξ) (𝓝 0)).congr
      (fun η => (hnorm η).symm)
  have hroot : Tendsto (fun η => Real.sqrt (‖atomModulation η f - atomModulation ξ f‖ ^ 2)) (𝓝 ξ) (𝓝 (Real.sqrt 0)) :=
    (Real.continuous_sqrt.tendsto 0).comp hsq
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hroot

private theorem continuous_atomModulation : Continuous (fun p : V × Signal => atomModulation p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hδmod⟩ := Metric.continuousAt_iff.mp
    ((continuous_atomModulation_frequency p.2).continuousAt (x := p.1)) (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun q hq => ?_⟩
  have hq₁ : dist q.1 p.1 < δ :=
    ((le_max_left _ _).trans_lt (show max (dist q.1 p.1) (dist q.2 p.2) < _ from hq)).trans_le (min_le_left _ _)
  have hq₂ : dist q.2 p.2 < ε / 2 :=
    ((le_max_right _ _).trans_lt (show max (dist q.1 p.1) (dist q.2 p.2) < _ from hq)).trans_le (min_le_right _ _)
  change dist (atomModulation q.1 q.2) (atomModulation p.1 p.2) < ε
  calc
    _ ≤ dist (atomModulation q.1 q.2) (atomModulation q.1 p.2) + dist (atomModulation q.1 p.2) (atomModulation p.1 p.2) :=
      dist_triangle _ _ _
    _ < _ := by rw [dist_atomModulation]; linarith only [hq₂, hδmod hq₁]

private noncomputable def atomTranslation (y : V) (f : Signal) : Signal :=
  Lp.compMeasurePreserving (fun x => x - y) (measurePreserving_sub_right volume y) f

private theorem continuous_atomTranslation (f : Signal) : Continuous (fun y => atomTranslation y f) := by
  let g (y : V) : C(V, V) := ⟨fun x => x - y, continuous_id.sub continuous_const⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g (continuous_snd.sub continuous_fst)
  exact (continuous_const : Continuous fun _ : V => f).compMeasurePreservingLp hg
    (fun y => measurePreserving_sub_right volume y) ENNReal.ofNat_ne_top

/-- The coherent atom obtained by translating and modulating the window. -/
noncomputable def shortTimeFourierAtom (ψ : 𝓢(V, ℂ)) (z : V × V) : Signal :=
  atomModulation z.2 (atomTranslation z.1 (ψ.toLp 2 volume))

theorem continuous_shortTimeFourierAtom (ψ : 𝓢(V, ℂ)) : Continuous (shortTimeFourierAtom ψ) := by
  let f : Signal := ψ.toLp 2 volume
  let g (z : V × V) : V × Signal := (z.2, atomTranslation z.1 f)
  have h₀ : Continuous (fun z : V × V => atomTranslation z.1 f) := (continuous_atomTranslation f).comp continuous_fst
  have hg : Continuous g := continuous_snd.prodMk h₀
  change Continuous ((fun z : V × Signal => atomModulation z.1 z.2) ∘ g)
  exact continuous_atomModulation.comp hg

private theorem ae_shortTimeFourierAtom (ψ : 𝓢(V, ℂ)) (z : V × V) :
    (shortTimeFourierAtom ψ z : V → ℂ) =ᵐ[volume] fun x => atomPhase z.2 x * ψ (x - z.1) := by
  have hmp := measurePreserving_sub_right (volume : Measure V) z.1
  filter_upwards [ae_atomModulation z.2 (atomTranslation z.1 (ψ.toLp 2 volume)),
    Lp.coeFn_compMeasurePreserving (ψ.toLp 2 volume) hmp,
    hmp.quasiMeasurePreserving.ae (ψ.coeFn_toLp 2 (volume : Measure V))] with x ha ht hψ
  change atomModulation z.2 (atomTranslation z.1 (ψ.toLp 2 volume)) x = _
  rw [ha]
  change atomTranslation z.1 (ψ.toLp 2 volume) x = (ψ.toLp 2 volume) (x - z.1) at ht
  rw [ht, hψ]

/-- The coherent atom is the translated window with the positive Fourier phase. -/
theorem ae_shortTimeFourierAtom_eq_fourierChar (ψ : 𝓢(V, ℂ)) (z : V × V) :
    (shortTimeFourierAtom ψ z : V → ℂ) =ᵐ[volume]
      fun x => (𝐞 ⟪x, z.2⟫_ℝ : ℂ) * ψ (x - z.1) := by
  filter_upwards [ae_shortTimeFourierAtom ψ z] with x hx
  rw [hx]
  congr 1
  rw [atomPhase, Real.fourierChar_apply, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Modulation preserves the pointwise norm of the translated window. -/
theorem ae_norm_shortTimeFourierAtom (ψ : 𝓢(V, ℂ)) (z : V × V) :
    (fun x => ‖shortTimeFourierAtom ψ z x‖) =ᵐ[volume] fun x => ‖ψ (x - z.1)‖ := by
  filter_upwards [ae_shortTimeFourierAtom ψ z] with x hx
  rw [hx, norm_mul, norm_atomPhase, one_mul]

private theorem inner_shortTimeFourierAtom_schwartz (ψ f : 𝓢(V, ℂ)) (z : V × V) :
    ⟪shortTimeFourierAtom ψ z, f.toLp 2 volume⟫_ℂ = shortTimeFourier ψ f z := by
  rw [L2.inner_def, shortTimeFourier_integral]
  apply integral_congr_ae
  filter_upwards [ae_shortTimeFourierAtom ψ z, f.coeFn_toLp 2 (volume : Measure V)] with x hA hf
  change ⟪shortTimeFourierAtom ψ z x, (f.toLp 2 volume) x⟫_ℂ = _
  rw [hA, hf, RCLike.inner_apply']
  simp only [atomPhase, map_mul, starRingEnd_self_apply, mul_assoc]

set_option maxHeartbeats 650000 in
/-- The Schwartz packet formula represents the extended analysis on `L²`. -/
theorem ae_shortTimeFourierIsometry_eq_inner_atom (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (f : Signal) :
    (shortTimeFourierIsometry ψ hψ f : V × V → ℂ) =ᵐ[phaseVolume] fun z => ⟪shortTimeFourierAtom ψ z, f⟫_ℂ := by
  let B := SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure V)
  let A := shortTimeFourierIsometry ψ hψ
  have hd : DenseRange B := SchwartzMap.denseRange_toLpCLM (by simp)
  obtain ⟨seq, hseq, hlim⟩ := mem_closure_iff_seq_limit.mp (hd f)
  choose u hu using hseq
  have huLim : Tendsto (fun n => B (u n)) atTop (𝓝 f) := hlim.congr (fun n => (hu n).symm)
  have hV : Tendsto (fun n => A (B (u n))) atTop (𝓝 (A f)) := A.continuous.continuousAt.tendsto.comp huLim
  obtain ⟨φ, hφ, hv⟩ := (tendstoInMeasure_of_tendsto_Lp hV).exists_seq_tendsto_ae
  have hae (n : ℕ) : (A (B (u n)) : V × V → ℂ) =ᵐ[phaseVolume] shortTimeFourier ψ (u n) :=
    shortTimeFourierIsometry_toLp ψ hψ (u n)
  filter_upwards [hv, ae_all_iff.mpr hae] with z hz hsz
  have hpair : Tendsto (fun n => ⟪shortTimeFourierAtom ψ z, B (u (φ n))⟫_ℂ) atTop
      (𝓝 ⟪shortTimeFourierAtom ψ z, f⟫_ℂ) :=
    ((innerSL ℂ (shortTimeFourierAtom ψ z)).continuous.tendsto f).comp (huLim.comp hφ.tendsto_atTop)
  have hs : Tendsto (fun n => A (B (u (φ n))) z) atTop (𝓝 ⟪shortTimeFourierAtom ψ z, f⟫_ℂ) :=
    hpair.congr (fun n => (inner_shortTimeFourierAtom_schwartz ψ (u (φ n)) z).trans (hsz (φ n)).symm)
  exact tendsto_nhds_unique hz hs

end NavierStokes
