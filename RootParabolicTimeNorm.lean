import RootResidualTimeLp
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- In the root clock, the Jacobian cancels the slice amplitude
    `q^(3/2)` in the four-thirds time norm. The remaining factor in the
    slice estimate carries through unchanged. -/
theorem exists_memLp_parabolic_timeNorm_bound
    {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (origin : ℝ)
    (child : ℝ → H) (root : ℝ → K)
    (hc : AEStronglyMeasurable child volume) (hr : AEStronglyMeasurable root volume)
    (hi : Integrable (fun t => ‖child t‖ ^ (4 / 3 : ℝ)) volume)
    (hpoint : ∀ᵐ t ∂volume,
      ‖root t‖ ≤ q ^ (3 / 2 : ℝ) * C * ‖child (q ^ 2 * (t - origin))‖) :
    ∃ hc' : MemLp child (4 / 3) volume, ∃ hr' : MemLp root (4 / 3) volume,
      ‖hr'.toLp root‖ ≤ C * ‖hc'.toLp child‖ := by
  let p : ℝ := 4 / 3
  let J (t : ℝ) := ‖child t‖ ^ p
  let M : ℝ := q ^ (3 / 2 : ℝ) * C
  let Q := fun t : ℝ => q ^ 2 * (t - origin)
  have hp : 0 ≤ p := by norm_num [p]
  have hM : 0 ≤ M := mul_nonneg (Real.rpow_nonneg hq.le _) hC
  have hJ (t : ℝ) : 0 ≤ J t := Real.rpow_nonneg (norm_nonneg _) _
  have hq₂ : q ^ 2 ≠ 0 := pow_ne_zero 2 hq.ne'
  have hcomp : Integrable (J ∘ Q) volume :=
    ((show Integrable J volume from hi).comp_smul hq₂).comp_sub_right origin
  have hmajor : Integrable (fun t => M ^ p * J (Q t)) volume := hcomp.const_mul _
  have hpow : ∀ᵐ t ∂volume, ‖root t‖ ^ p ≤ M ^ p * J (Q t) := by
    filter_upwards [hpoint] with t ht
    exact (Real.rpow_le_rpow (norm_nonneg _) ht hp).trans_eq
      (Real.mul_rpow hM (norm_nonneg (child (Q t))))
  have hcont : Continuous (fun a : ℝ => a ^ p) :=
    continuous_iff_continuousAt.mpr fun a => Real.continuousAt_rpow_const a p (Or.inr hp)
  have hri : Integrable (fun t => ‖root t‖ ^ p) volume := by
    apply hmajor.mono' (hcont.comp_aestronglyMeasurable hr.norm)
    exact hpow.mono fun t ht => by simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using ht
  obtain ⟨hc', hcn⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow child hc hi
  obtain ⟨hr', hrn⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow root hr hri
  refine ⟨hc', hr', ?_⟩
  have hJQ : (∫ t, J (Q t)) = (q ^ 2)⁻¹ * ∫ t, J t := by
    calc
      _ = ∫ t : ℝ, J (q ^ 2 • t) := by
        simpa only [Q, sub_eq_add_neg, smul_eq_mul] using
          (integral_add_right_eq_self (fun t : ℝ => J (q ^ 2 • t)) (-origin))
      _ = _ := by
        rw [(volume : Measure ℝ).integral_comp_smul_of_nonneg J (q ^ 2) (hR := sq_nonneg q),
          Module.finrank_self, pow_one, smul_eq_mul]
  have hMpow : M ^ p = q ^ 2 * C ^ p := by
    dsimp only [M]
    rw [Real.mul_rpow (Real.rpow_nonneg hq.le _) hC, ← Real.rpow_mul hq.le,
      show (3 / 2 : ℝ) * p = 2 by norm_num [p], Real.rpow_two]
  have hintegral : (∫ t, M ^ p * J (Q t)) = C ^ p * ∫ t, J t := by
    rw [integral_const_mul, hJQ, hMpow, mul_comm (q ^ 2) (C ^ p), mul_assoc,
      ← mul_assoc (q ^ 2) ((q ^ 2)⁻¹), mul_inv_cancel₀ hq₂, one_mul]
  have hdom := integral_mono_ae hri hmajor hpow
  rw [hintegral] at hdom
  rw [hrn, hcn]
  change (∫ t, ‖root t‖ ^ p) ^ (3 / 4 : ℝ) ≤ C * (∫ t, J t) ^ (3 / 4 : ℝ)
  refine (Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) hdom (by norm_num)).trans_eq ?_
  rw [Real.mul_rpow (Real.rpow_nonneg hC _) (integral_nonneg hJ), ← Real.rpow_mul hC,
    show p * (3 / 4 : ℝ) = 1 by norm_num [p], Real.rpow_one]

/-- The four-thirds bound uses the actual time intervals of the root
    cylinder and its child chart. -/
theorem exists_memLp_parabolic_timeNorm_bound_on_Icc
    {H K : Type*} [NormedAddCommGroup H] [NormedAddCommGroup K]
    {q C : ℝ} (hq : 0 < q) (hC : 0 ≤ C) (origin a b : ℝ) (child : ℝ → H) (root : ℝ → K) :
    let I := Icc a b
    let Ichild := Icc (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin))
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict Ichild
    AEStronglyMeasurable child ν → AEStronglyMeasurable root μ →
    Integrable (fun t => ‖child t‖ ^ (4 / 3 : ℝ)) ν →
    (∀ᵐ t ∂μ, ‖root t‖ ≤ q ^ (3 / 2 : ℝ) * C * ‖child (q ^ 2 * (t - origin))‖) →
    ∃ hc : MemLp child (4 / 3) ν, ∃ hr : MemLp root (4 / 3) μ,
      ‖hr.toLp root‖ ≤ C * ‖hc.toLp child‖ := by
  intro I Ichild μ ν hc hr hi hpoint
  have hI : MeasurableSet I := measurableSet_Icc
  have hJ : MeasurableSet Ichild := measurableSet_Icc
  let child₀ := Ichild.indicator child
  let root₀ := I.indicator root
  obtain ⟨hcLp, _⟩ := exists_memLp_fourThirds_norm_eq_integral_rpow child hc hi
  have hc₀ : AEStronglyMeasurable child₀ volume :=
    ((memLp_indicator_iff_restrict hJ).mpr hcLp).aestronglyMeasurable
  have hr₀ : AEStronglyMeasurable root₀ volume := by
    refine ⟨I.indicator (hr.mk root), hr.stronglyMeasurable_mk.indicator hI, ?_⟩
    filter_upwards [(ae_restrict_iff' hI).mp hr.ae_eq_mk] with t ht
    by_cases h : t ∈ I
    · rw [show root₀ t = _ from indicator_of_mem h _, indicator_of_mem h]
      exact ht h
    · rw [show root₀ t = _ from indicator_of_notMem h _, indicator_of_notMem h]
  have hi₀ : Integrable (fun t => ‖child₀ t‖ ^ (4 / 3 : ℝ)) volume := by
    apply ((integrable_indicator_iff hJ).mpr hi).congr
    refine Eventually.of_forall fun t => ?_
    dsimp only [child₀]
    by_cases h : t ∈ Ichild
    · rw [indicator_of_mem h, indicator_of_mem h]
    · rw [indicator_of_notMem h, indicator_of_notMem h, norm_zero, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  have hpoint₀ : ∀ᵐ t ∂volume,
      ‖root₀ t‖ ≤ q ^ (3 / 2 : ℝ) * C * ‖child₀ (q ^ 2 * (t - origin))‖ := by
    filter_upwards [(ae_restrict_iff' hI).mp hpoint] with t ht
    by_cases h : t ∈ I
    · have hm : q ^ 2 * (t - origin) ∈ Ichild :=
        ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right h.1 origin) (sq_nonneg q),
          mul_le_mul_of_nonneg_left (sub_le_sub_right h.2 origin) (sq_nonneg q)⟩
      simpa only [root₀, child₀, indicator_of_mem h, indicator_of_mem hm] using ht h
    · rw [show root₀ t = _ from indicator_of_notMem h _, norm_zero]
      positivity
  obtain ⟨hc₁, hr₁, hb⟩ := exists_memLp_parabolic_timeNorm_bound hq hC origin child₀ root₀ hc₀ hr₀ hi₀ hpoint₀
  refine ⟨hcLp, (memLp_indicator_iff_restrict hI).mp hr₁, ?_⟩
  simpa only [Lp.norm_toLp, root₀, child₀, eLpNorm_indicator_eq_eLpNorm_restrict hI,
    eLpNorm_indicator_eq_eLpNorm_restrict hJ, μ, ν] using hb

end NavierStokes
