import PeriodicRecordedAffineAnnularEnergyCapAlternative
import RecurrentFourierFrontier

open Set

namespace NavierStokes

set_option maxHeartbeats 3500000 in
private theorem exists_annular_frontier_dominating_fourierFrontier {ν : ℝ} (hν : 0 < ν) :
    ∃ δ > (0 : ℝ), fourierFrontierEnergy ν ≤ δ ^ 2 ∧
      ν * (ν / 8) / fourierCrossingDissipationConstant ≤ annularCorePayment ν δ := by
  let S := Real.log 2 / ν
  let Kᵢ := Real.sqrt (((4 : ℝ) / 1) ^ 4 * (360 * 4))
  let Kₗ := (0 + 2 * (ν * (4 : ℝ) ^ 2)) ^ 2 / (1 : ℝ) ^ 2
  let Kq := 2 * (Real.sqrt (17280 * 4) * (1 + 4 * ((4 : ℝ) / 1) ^ 2))
  let c := ν * (ν / 8) / fourierCrossingDissipationConstant
  have hS : 0 < S := div_pos (Real.log_pos (by norm_num)) hν
  have hKᵢ : 0 < Kᵢ := by dsimp only [Kᵢ]; positivity
  have hKₗ : 0 < Kₗ := by dsimp only [Kₗ]; positivity
  have hKq : 0 < Kq := by dsimp only [Kq]; positivity
  have hc : 0 < c := div_pos (mul_pos hν (div_pos hν (by norm_num))) fourierCrossingDissipationConstant_pos
  let v := Real.sqrt (fourierFrontierEnergy ν)
  let dᵢ := 4 * (c * Kᵢ / ν)
  let dₗ := 32 * Real.sqrt (c * (S * Kₗ) / ν)
  let dq := 32 * (c * Kq / ν)
  let δ := max v (max dᵢ (max dₗ dq))
  have hv : 0 < v := Real.sqrt_pos.mpr (fourierFrontierEnergy_pos hν)
  have hvδ : v ≤ δ := le_max_left _ _
  have hδ := hv.trans_le hvδ
  refine ⟨δ, hδ, ?_, ?_⟩
  · exact (Real.sq_sqrt (fourierFrontierEnergy_pos hν).le).symm.le.trans (pow_le_pow_left₀ hv.le hvδ 2)
  change c ≤ min (ν * (δ / 4) / Kᵢ) (min (ν * (δ / 32) ^ 2 / (S * Kₗ)) (ν * (δ / 32) / Kq))
  have hdᵢ : dᵢ ≤ δ := (le_max_left dᵢ (max dₗ dq)).trans (le_max_right _ _)
  have hdₗ : dₗ ≤ δ := (le_max_left dₗ dq).trans ((le_max_right dᵢ _).trans (le_max_right _ _))
  have hdq : dq ≤ δ := (le_max_right dₗ dq).trans ((le_max_right dᵢ _).trans (le_max_right _ _))
  refine le_min ?_ (le_min ?_ ?_)
  · have h := (div_le_iff₀ hν).mp ((le_div_iff₀ (by norm_num : (0 : ℝ) < 4)).mpr
      ((mul_comm _ _).le.trans hdᵢ) : c * Kᵢ / ν ≤ δ / 4)
    exact (le_div_iff₀ hKᵢ).mpr (h.trans_eq (mul_comm _ _))
  · have hroot : Real.sqrt (c * (S * Kₗ) / ν) ≤ δ / 32 :=
      (le_div_iff₀ (by norm_num)).mpr ((mul_comm _ _).le.trans hdₗ)
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hroot 2
    rw [Real.sq_sqrt (by positivity : 0 ≤ c * (S * Kₗ) / ν)] at hsq
    exact (le_div_iff₀ (mul_pos hS hKₗ)).mpr (((div_le_iff₀ hν).mp hsq).trans_eq (mul_comm _ _))
  · have h := (div_le_iff₀ hν).mp ((le_div_iff₀ (by norm_num : (0 : ℝ) < 32)).mpr
      ((mul_comm _ _).le.trans hdq) : c * Kq / ν ≤ δ / 32)
    exact (le_div_iff₀ hKq).mpr (h.trans_eq (mul_comm _ _))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5600000 in
/-- A failure of the selected annulus's uniform energy cap supplies the
    actual earlier Fourier-frontier record used to seed a recurrent hull.
    Its interval and output band are those of the comparable annular hit. -/
theorem SolvesOn.exists_annular_energyCap_or_earlier_fourierFrontier
    {T ν reset lo hi : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hreset : reset ∈ Ico 0 T) (hlo : 0 < lo) (hhi : lo ≤ hi) (base : Space) :
    ∃ B > (0 : ℝ), ∃ M ≥ (2 : ℝ), ∀ {scale q hit : ℝ}, M ≤ lo * scale → reset ≤ q → q < hit → hit < T →
      ∀ O : Finset WaveVector, (∀ k ∈ O, 4 * (lo * scale) ≤ frequencyMagnitude k ∧
        frequencyMagnitude k ≤ 4 * (hi * scale)) →
      (∀ t ∈ Icc reset q, scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k ≤ B ^ 2) ∨
        ∃ w : FourierFrontierInterval (T := T) (ν := ν) u base,
          reset < w.paid.left ∧ w.paid.right < q ∧ w.paid.right < hit ∧
          lo * scale ≤ w.paid.scale ∧ w.paid.scale ≤ 4 * (hi * scale) ∧
          ∃ j : ℤ, w.paid.scale = periodicDyadicScale j ∧ w.output = periodicDyadicBandModes j := by
  obtain ⟨δ, hδ, hEnergy, hPayment⟩ := exists_annular_frontier_dominating_fourierFrontier hν
  let B := Real.sqrt (8 * hi * δ ^ 2 / lo ^ 2)
  have hhi' : 0 < hi := hlo.trans_le hhi
  have hB : 0 < B := Real.sqrt_pos.mpr (by positivity)
  have hBudget : 128 * hi * δ ^ 2 ≤ 16 * lo ^ 2 * B ^ 2 := by
    dsimp only [B]
    rw [Real.sq_sqrt (by positivity)]
    exact le_of_eq (by field_simp [hlo.ne']; ring)
  obtain ⟨M₀, _, hAlt⟩ := hu.exists_annular_energyCap_or_comparable_paid_interval hν hmean hreset hlo hhi hδ hBudget base
  let M := max 2 M₀
  refine ⟨B, hB, M, le_max_left _ _, ?_⟩
  intro scale q hit hLarge hRq hQhit hHit O hO
  let e (t : ℝ) := scale * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, t)) k
  by_cases hCap : ∀ t ∈ Icc reset q, e t ≤ B ^ 2
  · exact Or.inl hCap
  push_neg at hCap
  obtain ⟨t, ht, hBad⟩ := hCap
  have hLarge₀ := (le_max_right 2 M₀).trans hLarge
  have heReset : e reset ≤ B ^ 2 := by
    rcases hAlt hLarge₀ le_rfl hreset.2 O hO with hgood | ⟨_, w, hwLeft, hwRight, _⟩
    · exact hgood reset ⟨le_rfl, le_rfl⟩
    · exact ((hwLeft.trans w.leftLtRight).not_ge hwRight).elim
  have hT : t < T := ht.2.trans_lt (hQhit.trans hHit)
  have he : ContinuousOn e (Icc reset t) := by
    apply ContinuousOn.const_mul
    refine continuousOn_finset_sum _ fun k _ => continuousOn_finset_sum _ fun i _ => ?_
    exact (((continuous_apply i).comp_continuousOn (hu.continuousOn_velocityFourierCoeff hT k)).mono
      (Icc_subset_Icc_left hreset.1)).norm.pow 2
  let m := (B ^ 2 + e t) / 2
  have hm₀ : B ^ 2 < m := by dsimp only [m]; linarith only [hBad]
  have hm₁ : m < e t := by dsimp only [m]; linarith only [hBad]
  obtain ⟨s, hs, hsE⟩ := intermediate_value_Icc ht.1 he ⟨heReset.trans hm₀.le, hm₁.le⟩
  have hsLt : s < t := lt_of_le_of_ne hs.2 (fun h => hm₁.ne (h ▸ hsE.symm))
  rcases hAlt hLarge₀ hs.1 (hsLt.trans hT) O hO with
    hgood | ⟨j, w, hwLeft, hwRight, hwLower, hwUpper, hwScale, hwEnergy⟩
  · have hSmall : e s ≤ B ^ 2 := hgood s ⟨hs.1, le_rfl⟩
    rw [hsE] at hSmall
    exact (hSmall.not_gt hm₀).elim
  let μ := w.scale
  let ρ := μ ^ (1 / 5 : ℝ)
  have hμ : 1 < μ := one_lt_two.trans_le ((le_max_left 2 M₀).trans (hLarge.trans hwLower))
  have hρ : 1 ≤ ρ := Real.one_le_rpow hμ.le (by norm_num)
  have hρ₅ : μ = ρ ^ (5 : ℕ) := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul w.scalePositive.le]
    norm_num [μ]
  have hρ₃ : ρ ^ (3 : ℕ) < μ := by
    dsimp only [ρ]
    rw [← Real.rpow_natCast, ← Real.rpow_mul w.scalePositive.le, ← Real.rpow_one μ]
    exact Real.rpow_lt_rpow_of_exponent_lt hμ (by norm_num)
  let paid : PaidStoppingInterval (dissipationMeasure T ν base u) T
      (ν * (ν / 8) / fourierCrossingDissipationConstant) :=
    ⟨w.left, w.right, μ, w.leftNonneg, w.leftLtRight, w.rightLtTerminal, w.scalePositive,
      (mul_le_mul_of_nonneg_right hPayment (inv_nonneg.mpr w.scalePositive.le)).trans w.payment⟩
  let f : FourierFrontierInterval (T := T) (ν := ν) u base :=
    ⟨paid, ρ, hρ, hρ₅, periodicDyadicBandModes j,
      fun k hk => hρ₃.trans (hwScale.trans_lt (mem_periodicDyadicBandModes.mp hk).1),
      fun k hk => (mem_periodicDyadicBandModes.mp hk).2.trans (by rw [← hwScale]; linarith only [w.scalePositive]),
      hEnergy.trans_eq hwEnergy⟩
  have hwBefore := hwRight.trans_lt (hsLt.trans_le ht.2)
  exact Or.inr ⟨f, hwLeft, hwBefore, hwBefore.trans hQhit, hwLower, hwUpper, j, hwScale, rfl⟩

#print axioms SolvesOn.exists_annular_energyCap_or_earlier_fourierFrontier

end NavierStokes
