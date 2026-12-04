import GalerkinHeatEstimate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Uniform Galerkin mass bound

The modewise Duhamel formula and the integrable heat singularity yield an a priori
bound on the Fourier mass for every finite truncation, on a common time scale.
-/

open Set MeasureTheory

namespace NavierStokes

theorem integral_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    (∫ s in 0..t, (Real.sqrt (t - s))⁻¹) = 2 * Real.sqrt t := by
  rw [intervalIntegral.integral_comp_sub_left (fun s => (Real.sqrt s)⁻¹) t, sub_self, sub_zero]
  calc
    _ = ∫ s in 0..t, s ^ (-(1 / 2 : ℝ)) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le ht] at hs
      change (Real.sqrt s)⁻¹ = s ^ (-(1 / 2 : ℝ))
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hs.1]
    _ = _ := by
      rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
      have he : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
      rw [he, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0), sub_zero, ← Real.sqrt_eq_rpow]
      ring

theorem intervalIntegrable_inv_sqrt_sub {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => (Real.sqrt (t - s))⁻¹) volume 0 t := by
  rcases ht.eq_or_lt with rfl | h
  · exact IntervalIntegrable.refl
  by_contra hn
  have he := integral_inv_sqrt_sub h.le
  rw [intervalIntegral.integral_undef hn] at he
  exact (mul_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt_pos.2 h)).ne he

theorem modeMass_nonneg {S : Finset WaveVector} (a : ModeState S) : 0 ≤ modeMass S a :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem continuous_modeMass (S : Finset WaveVector) : Continuous (modeMass S) :=
  continuous_finset_sum S fun k _ => (smooth_modeValue (S := S) k).continuous.norm

/-- Duhamel bounds a weighted partial Fourier mass by its initial value and an integral majorant. -/
theorem galerkin_weighted_sum_modes_le {ν t : ℝ} {S P : Finset WaveVector} {a : ℝ → ModeState S}
    {g : ℝ → ℝ} (w : WaveVector → ℝ) (hw : ∀ k ∈ P, 0 ≤ w k)
    (hν : 0 ≤ ν) (ht : 0 ≤ t) (hP : P ⊆ S)
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hg : IntervalIntegrable g volume 0 t)
    (hmajor : ∀ s ∈ Ioo 0 t,
      (∑ k ∈ P, w k * ‖heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k‖) ≤ g s) :
    (∑ k ∈ P, w k * ‖modeValue S (a t) k‖) ≤
      (∑ k ∈ P, w k * ‖modeValue S (a 0) k‖) + ∫ s in 0..t, g s := by
  set F := fun k s => heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k
  have ha_cont : ContinuousOn a (Icc 0 t) :=
    fun s hs => (ha s hs).continuousAt.continuousWithinAt
  have hF (k : WaveVector) : ContinuousOn (F k) (Icc 0 t) :=
    continuousOn_heat_weighted k
      ((continuous_projectedConvection_diag S k).comp_continuousOn ha_cont)
  have hFi (k : WaveVector) : IntervalIntegrable (fun s => w k * ‖F k s‖) volume 0 t :=
    ((hF k).norm.intervalIntegrable_of_Icc ht).const_mul (w k)
  have hsum : IntervalIntegrable (fun s => ∑ k ∈ P, w k * ‖F k s‖) volume 0 t := by
    have he : (∑ k ∈ P, fun s => w k * ‖F k s‖) = (fun s => ∑ k ∈ P, w k * ‖F k s‖) := by
      funext s
      rw [Finset.sum_apply]
    rw [← he]
    exact IntervalIntegrable.sum P fun k _ => hFi k
  have hs : (∑ k ∈ P, w k * ‖modeValue S (a t) k‖) ≤
      ∑ k ∈ P, (w k * ‖modeValue S (a 0) k‖ + ∫ s in 0..t, w k * ‖F k s‖) := by
    apply Finset.sum_le_sum
    intro k hkP
    have hk := hP hkP
    rw [modeValue_of_mem _ hk, modeValue_of_mem _ hk, galerkin_mode_duhamel ht ha ⟨k, hk⟩]
    have hh : heatFactor ν t k ≤ 1 := Real.exp_le_one_iff.mpr <|
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν k)) ht
    rw [intervalIntegral.integral_const_mul, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw k hkP)
    refine (norm_sub_le _ _).trans (add_le_add ?_ (intervalIntegral.norm_integral_le_integral_norm ht))
    rw [norm_real_smul_complexVelocity, abs_of_pos (show 0 < heatFactor ν t k from Real.exp_pos _)]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (norm_nonneg (a 0 ⟨k, hk⟩))
  rw [Finset.sum_add_distrib, ← intervalIntegral.integral_finset_sum (fun k _ => hFi k)] at hs
  exact hs.trans (add_le_add le_rfl (intervalIntegral.integral_mono_on_of_le_Ioo ht hsum hg hmajor))

/-- Duhamel bounds a partial Fourier mass by its initial value and an integral majorant. -/
theorem galerkin_sum_modes_le {ν t : ℝ} {S P : Finset WaveVector} {a : ℝ → ModeState S}
    {g : ℝ → ℝ} (hν : 0 ≤ ν) (ht : 0 ≤ t) (hP : P ⊆ S)
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hg : IntervalIntegrable g volume 0 t)
    (hmajor : ∀ s ∈ Ioo 0 t,
      (∑ k ∈ P, ‖heatFactor ν (t - s) k • projectedConvection S (a s) (a s) k‖) ≤ g s) :
    (∑ k ∈ P, ‖modeValue S (a t) k‖) ≤
      (∑ k ∈ P, ‖modeValue S (a 0) k‖) + ∫ s in 0..t, g s := by
  simpa only [one_mul] using galerkin_weighted_sum_modes_le (fun _ => 1) (fun _ _ => zero_le_one)
    hν ht hP ha hg (fun s hs => by simpa only [one_mul] using hmajor s hs)

/-- Uniform Fourier mass estimate conditional on a bound over the preceding time interval. -/
theorem galerkin_modeMass_le {ν t B : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (hν : 0 < ν) (ht : 0 ≤ t) (hB : 0 ≤ B)
    (ha : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hbound : ∀ s ∈ Icc 0 t, modeMass S (a s) ≤ B) :
    modeMass S (a t) ≤ modeMass S (a 0) + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt t := by
  set C := 12 * B ^ 2 / Real.sqrt ν
  calc
    _ ≤ modeMass S (a 0) + ∫ s in 0..t, C * (Real.sqrt (t - s))⁻¹ := by
      refine galerkin_sum_modes_le hν.le ht (fun _ hk => hk) ha
        ((intervalIntegrable_inv_sqrt_sub ht).const_mul C) ?_
      intro s hs'
      have hm := hbound s ⟨hs'.1.le, hs'.2.le⟩
      refine (heated_projectedConvection_mass_le hν (sub_pos.mpr hs'.2) S (a s) (a s)).trans ?_
      calc
        _ ≤ (12 / Real.sqrt (ν * (t - s))) * B ^ 2 := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul hm hm (modeMass_nonneg _) hB) (by positivity)
        _ = _ := by
          simp only [C, Real.sqrt_mul hν.le, div_eq_mul_inv, mul_inv_rev]
          ring
    _ = _ := by
      rw [intervalIntegral.integral_const_mul, integral_inv_sqrt_sub ht]
      dsimp [C]
      ring

/-- A first crossing of the proposed mass bound is impossible on the indicated time scale. -/
theorem galerkin_modeMass_lt {ν T B : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (hν : 0 < ν) (hcont : ContinuousOn a (Icc 0 T))
    (ha : ∀ s ∈ Icc 0 T, modeMass S (a s) ≤ B → HasDerivAt a (galerkinRhs ν S (a s)) s)
    (hsmall : modeMass S (a 0) + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt T < B) :
    ∀ t ∈ Icc 0 T, modeMass S (a t) < B := by
  have hC : 0 ≤ 24 * B ^ 2 / Real.sqrt ν := by positivity
  have hinit : modeMass S (a 0) < B :=
    (le_add_of_nonneg_right (mul_nonneg hC (Real.sqrt_nonneg T))).trans_lt hsmall
  let M s := modeMass S (a s)
  have hM : ContinuousOn M (Icc 0 T) := (continuous_modeMass S).comp_continuousOn hcont
  have hclosed : IsClosed (Icc 0 T ∩ M ⁻¹' Ici B) :=
    hM.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  intro t ht
  by_contra! hbad
  have hcompact := isCompact_Icc.of_isClosed_subset hclosed inter_subset_left
  obtain ⟨r, hr, hleast⟩ := hcompact.exists_isLeast ⟨t, ht, hbad⟩
  have hrT : r ∈ Icc 0 T := hr.1
  have hrB : B ≤ M r := hr.2
  have hprior (s : ℝ) (hs : s ∈ Icc 0 r) : M s ≤ B := by
    by_contra! hsB
    obtain ⟨q, hq, hqB⟩ := intermediate_value_Icc hs.1 (hM.mono (Icc_subset_Icc_right
      (hs.2.trans hrT.2))) (show B ∈ Icc (M 0) (M s) from ⟨hinit.le, hsB.le⟩)
    have hqT : q ∈ Icc 0 T := ⟨hq.1, hq.2.trans (hs.2.trans hrT.2)⟩
    have hrq : r ≤ q := hleast ⟨hqT, hqB.ge⟩
    have hsq : s = q := le_antisymm (hs.2.trans hrq) hq.2
    exact hsB.ne (hsq ▸ hqB.symm)
  have hrMass := galerkin_modeMass_le hν hrT.1 ((modeMass_nonneg (a 0)).trans hinit.le)
    (fun s hs => ha s ⟨hs.1, hs.2.trans hrT.2⟩ (hprior s hs)) hprior
  exact (hrB.trans (hrMass.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrT.2) hC)))).not_gt hsmall

end NavierStokes
