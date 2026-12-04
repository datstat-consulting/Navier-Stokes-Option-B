import AnnularFourierFrontier
import RegularPrefixFourier
import PhysicalFourierEnergyDerivative
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Set
open scoped ComplexConjugate Topology

namespace NavierStokes

/-- The order-three energy of the physical dyadic Fourier section. -/
noncomputable def periodicH3BandEnergy (u : Velocity) (j : ℤ) (t : ℝ) : ℝ :=
  periodicDyadicScale j ^ (6 : ℕ) * ∑ k ∈ periodicDyadicBandModes j,
    velocityModeEnergy (fun x => u (x, t)) k

/-- The tilted shell energy at cutoff shell `K`. -/
noncomputable def periodicTiltedH3BandEnergy (u : Velocity) (θ : ℝ) (K j : ℤ) (t : ℝ) : ℝ :=
  (periodicDyadicScale j / periodicDyadicScale K) ^ θ * periodicH3BandEnergy u j t

private theorem normFrequency_pow_le_waveWeight (k : WaveVector) (m : ℕ) :
    frequencyMagnitude k ^ m ≤ (4 * Real.pi) ^ m * waveWeight m k := by
  have hs : Real.sqrt (waveLengthSq k) ≤ 2 * (1 + waveSize k) := by
    rw [← Real.sqrt_sq (show 0 ≤ 2 * (1 + waveSize k) by linarith [waveSize_nonneg k])]
    apply Real.sqrt_le_sqrt
    nlinarith [waveLengthSq_le_waveSize_sq k, waveSize_nonneg k, sq_nonneg (waveSize k)]
  have hmag : frequencyMagnitude k ≤ (4 * Real.pi) * (1 + waveSize k) := by
    unfold frequencyMagnitude
    linarith only [mul_le_mul_of_nonneg_left hs (show 0 ≤ 2 * Real.pi by positivity)]
  rw [waveWeight, ← mul_pow]
  exact pow_le_pow_left₀ (frequencyMagnitude_nonneg k) hmag _

private theorem SolvesOn.exists_dyadic_energy_orderEight_bound
    {T ν b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) :
    ∃ B ≥ (0 : ℝ), ∀ t ∈ Icc 0 b, ∀ j : ℤ,
      periodicDyadicScale j ^ (8 : ℕ) * ∑ k ∈ periodicDyadicBandModes j,
        velocityModeEnergy (fun x => u (x, t)) k ≤ B := by
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hb
  obtain ⟨A, hA, hmass⟩ := hdec.uniform_mass
  obtain ⟨M, hM, hmoment⟩ := hdec.uniform_moment 8
  let D := (4 * Real.pi) ^ (8 : ℕ)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨(3 * A * D) * M, by positivity, ?_⟩
  intro t ht j
  let w (x : Space) := u (x, t)
  let S := periodicDyadicBandModes j
  let a (k : WaveVector) := ‖velocityFourierCoeff w k‖
  have hc (k : WaveVector) : a k ≤ A := (norm_le_fourierMass (hmass t ht).1 k).trans (hmass t ht).2
  have hterm (k : WaveVector) : velocityModeEnergy w k ≤ 3 * A * a k := by
    change (∑ i : Fin 3, ‖velocityFourierCoeff w k i‖ ^ 2) ≤ 3 * A * a k
    calc
      _ ≤ ∑ _i : Fin 3, A * a k := Finset.sum_le_sum fun i _ => by
        have hi : ‖velocityFourierCoeff w k i‖ ≤ a k := norm_le_pi_norm _ i
        simpa only [pow_two] using mul_le_mul (hi.trans (hc k)) hi (norm_nonneg _) hA
      _ = _ := by simp [nsmul_eq_mul, mul_assoc]
  have hweighted (k : WaveVector) (hk : k ∈ S) :
      periodicDyadicScale j ^ (8 : ℕ) * velocityModeEnergy w k ≤ (3 * A * D) * (waveWeight 8 k * a k) := by
    have hscale : periodicDyadicScale j ^ (8 : ℕ) ≤ D * waveWeight 8 k :=
      (pow_le_pow_left₀ (periodicDyadicScale_pos j).le ((mem_periodicDyadicBandModes.mp hk).1.le) 8).trans
        (normFrequency_pow_le_waveWeight k 8)
    exact (mul_le_mul hscale (hterm k) (velocityModeEnergy_nonneg _ _)
      (mul_nonneg hD (waveWeight_nonneg _ _))).trans_eq (by ring)
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum hweighted).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left
    (((hmoment t ht).1.sum_le_tsum S (fun k _ => mul_nonneg (waveWeight_nonneg 8 k) (norm_nonneg _))).trans
      (hmoment t ht).2) (by positivity)

private theorem periodicTiltedH3BandEnergy_le_of_orderEight {u : Velocity} {θ : ℝ} {K j : ℤ} {t B : ℝ}
    (hθ : θ ≤ 1) (hK : 0 ≤ K) (hj : K ≤ j)
    (hB : periodicDyadicScale j ^ (8 : ℕ) * (∑ k ∈ periodicDyadicBandModes j,
      velocityModeEnergy (fun x => u (x, t)) k) ≤ B) :
    periodicTiltedH3BandEnergy u θ K j t ≤ B / periodicDyadicScale j := by
  let aScale := periodicDyadicScale j
  let baseScale := periodicDyadicScale K
  have haScale : 0 < aScale := periodicDyadicScale_pos j
  have hBaseScale : 0 < baseScale := periodicDyadicScale_pos K
  have hBaseOne : 1 ≤ baseScale := by
    simpa only [baseScale, periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hK
  have hratio : 1 ≤ aScale / baseScale := (one_le_div hBaseScale).mpr (periodicDyadicScale_mono hj)
  have hweight : (aScale / baseScale) ^ θ ≤ aScale :=
    (Real.rpow_le_self_of_one_le hratio hθ).trans (div_le_self haScale.le hBaseOne)
  have hE : 0 ≤ periodicH3BandEnergy u j t :=
    mul_nonneg (pow_nonneg haScale.le _) (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg _ k)
  apply (le_div_iff₀ haScale).mpr
  calc
    periodicTiltedH3BandEnergy u θ K j t * aScale ≤ aScale * periodicH3BandEnergy u j t * aScale :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hweight hE) haScale.le
    _ = aScale ^ (8 : ℕ) * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, t)) k) := by
      unfold periodicH3BandEnergy
      change aScale * (aScale ^ (6 : ℕ) * _) * aScale = _
      ring
    _ ≤ B := hB

private theorem SolvesOn.continuousOn_periodicTiltedH3BandEnergy {T ν b θ : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hb : b < T) (K j : ℤ) : ContinuousOn (periodicTiltedH3BandEnergy u θ K j) (Icc 0 b) := by
  apply continuousOn_const.mul
  apply continuousOn_const.mul
  apply continuousOn_finset_sum _
  intro k _
  apply continuousOn_finset_sum _
  intro i _
  exact (((continuous_apply i).comp_continuousOn (hu.continuousOn_velocityFourierCoeff hb k)).norm).pow 2

private theorem exists_first_tilted_level {r s b : ℝ} (hrs : r ≤ s) (K N : ℤ) (E : ℤ → ℝ → ℝ)
    (hcont : ∀ j, ContinuousOn (E j) (Icc r s)) (hReset : ∀ j ≥ K, E j r < b)
    (hHigh : ∀ j ≥ K, N < j → ∀ t ∈ Icc r s, E j t < b)
    (hTerminal : ∃ j ≥ K, b ≤ E j s) :
    ∃ t ∈ Ioc r s, ∃ j ≥ K, E j t = b ∧ (∀ k ≥ K, E k t ≤ b) ∧
      ∀ q ∈ Ico r t, ∀ k ≥ K, E k q < b := by
  let J := Finset.Icc K N
  let H (j : ℤ) := Icc r s ∩ E j ⁻¹' ({b} : Set ℝ)
  let hit := ⋃ j ∈ J, H j
  have hcompact : IsCompact hit := J.isCompact_biUnion fun j _ =>
    isCompact_Icc.of_isClosed_subset ((hcont j).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
      inter_subset_left
  have hhit : hit.Nonempty := by
    obtain ⟨j, hj, hEnd⟩ := hTerminal
    have hjN : j ≤ N := le_of_not_gt fun hn => (hHigh j hj hn s ⟨hrs, le_rfl⟩).not_ge hEnd
    obtain ⟨t, ht, heq, _⟩ := exists_first_crossing hrs (hcont j) (hReset j hj) hEnd
    exact ⟨t, mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj, hjN⟩, ⟨⟨ht.1.le, ht.2⟩, heq⟩⟩⟩
  obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn hhit continuous_id.continuousOn
  obtain ⟨j, hj, htJ, hjHit⟩ := mem_iUnion₂.mp ht
  have hjK : K ≤ j := (Finset.mem_Icc.mp hj).1
  have hrt : r < t := lt_of_le_of_ne htJ.1 (fun he => (hReset j hjK).ne (he ▸ hjHit))
  have hEarlier (q : ℝ) (hq : q ∈ Icc r s) (k : ℤ) (hk : K ≤ k) (hCross : b ≤ E k q) :
      ∃ q' ∈ Icc t q, E k q' = b := by
    have hkN : k ≤ N := le_of_not_gt fun hn => (hHigh k hk hn q hq).not_ge hCross
    obtain ⟨q', hq', heq, _⟩ := exists_first_crossing hq.1
      ((hcont k).mono (Icc_subset_Icc_right hq.2)) (hReset k hk) hCross
    have hmem : q' ∈ hit := mem_iUnion₂.mpr
      ⟨k, Finset.mem_Icc.mpr ⟨hk, hkN⟩, ⟨⟨hq'.1.le, hq'.2.trans hq.2⟩, heq⟩⟩
    exact ⟨q', ⟨hmin hmem, hq'.2⟩, heq⟩
  refine ⟨t, ⟨hrt, htJ.2⟩, j, hjK, hjHit, ?_, ?_⟩
  · intro k hk
    by_contra! hhigh
    obtain ⟨q, hq, heq⟩ := hEarlier t htJ k hk hhigh.le
    rw [le_antisymm hq.2 hq.1] at heq
    exact hhigh.ne heq.symm
  · intro q hq k hk
    by_contra! hhigh
    obtain ⟨q', hq', _⟩ := hEarlier q ⟨hq.1, hq.2.le.trans htJ.2⟩ k hk hhigh
    exact (hq'.1.trans hq'.2).not_gt hq.2

/-- A finite terminal time yields a first crossing of the tilted order-three
    shell barrier above every sufficiently large starting shell. -/
theorem FiniteTerminalTime.exists_periodicTiltedH3_firstCrossing
    {T ν r θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hb : 0 < b) :
    ∃ K₀ : ℕ, ∀ K : ℤ, (K₀ : ℤ) ≤ K →
      let E := periodicTiltedH3BandEnergy u θ K
      ∃ t ∈ Ioo r T, ∃ j ≥ K, E j t = b ∧ (∀ k ≥ K, E k t ≤ b) ∧
        ∀ q ∈ Ico r t, ∀ k ≥ K, E k q < b := by
  obtain ⟨B, hB, hreset⟩ := hu.exists_dyadic_energy_orderEight_bound hr.2
  obtain ⟨K₀, hK₀⟩ := pow_unbounded_of_one_lt (B / b) (by norm_num : (1 : ℝ) < 2)
  have hscaleK₀ : B / b < periodicDyadicScale (K₀ : ℤ) := by
    simpa only [periodicDyadicScale, zpow_natCast] using hK₀
  refine ⟨K₀, ?_⟩
  intro K hK E
  have hKpos : 0 ≤ K := (Int.natCast_nonneg K₀).trans hK
  let δ := annularFourierFrontier ν
  have hδ : 0 < δ := annularFourierFrontier_pos hν
  obtain ⟨s, hs, j, hLarge, hTerminal⟩ := hT.exists_annular_fourierFrontier_after_reset hu hν hr
    (max (periodicDyadicScale K) (b / δ ^ 2))
  have hLK : periodicDyadicScale K ≤ periodicDyadicScale j :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hLarge)
  have hjK : K ≤ j := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hLK
  have hScaleOne : 1 ≤ periodicDyadicScale j := (le_max_left _ _).trans hLarge
  have hScalePos : 0 < periodicDyadicScale j := periodicDyadicScale_pos j
  have hbTerm : b ≤ periodicH3BandEnergy u j s := by
    let aScale := periodicDyadicScale j
    have hLower : b / δ ^ 2 ≤ aScale := (le_max_right _ _).trans ((le_max_right _ _).trans hLarge)
    have hScalePow : aScale ≤ aScale ^ (5 : ℕ) := by
      simpa only [pow_succ, one_mul] using
        (mul_le_mul_of_nonneg_right (one_le_pow₀ (n := 4) hScaleOne) hScalePos.le)
    calc
      b ≤ aScale * δ ^ 2 := (div_le_iff₀ (sq_pos_of_pos hδ)).mp hLower
      _ ≤ aScale ^ (5 : ℕ) * δ ^ 2 := mul_le_mul_of_nonneg_right hScalePow (sq_nonneg _)
      _ ≤ aScale ^ (5 : ℕ) * (aScale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, s)) k) :=
        mul_le_mul_of_nonneg_left hTerminal (by positivity)
      _ = periodicH3BandEnergy u j s := by unfold periodicH3BandEnergy; change _ = aScale ^ (6 : ℕ) * _; ring
  have hTilt : 1 ≤ (periodicDyadicScale j / periodicDyadicScale K) ^ θ :=
    Real.one_le_rpow ((one_le_div (periodicDyadicScale_pos K)).mpr hLK) hθ₀
  have hEnd : b ≤ E j s := hbTerm.trans (le_mul_of_one_le_left (hb.le.trans hbTerm) hTilt)
  obtain ⟨M, hM, hhi⟩ := hu.exists_dyadic_energy_orderEight_bound hs.2
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (M / b) (by norm_num : (1 : ℝ) < 2)
  have hscaleN : M / b < periodicDyadicScale (N : ℤ) := by
    simpa only [periodicDyadicScale, zpow_natCast] using hN
  have hBefore (k : ℤ) (hk : K ≤ k) : E k r < b := by
    refine (periodicTiltedH3BandEnergy_le_of_orderEight hθ₁ hKpos hk (hreset r ⟨hr.1, le_rfl⟩ k)).trans_lt ?_
    apply (div_lt_iff₀ (periodicDyadicScale_pos k)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (hscaleK₀.trans_le (periodicDyadicScale_mono (hK.trans hk)))
  have hHigh (k : ℤ) (hk : K ≤ k) (hnk : (N : ℤ) < k) (t : ℝ) (ht : t ∈ Icc r s) : E k t < b := by
    refine (periodicTiltedH3BandEnergy_le_of_orderEight hθ₁ hKpos hk
      (hhi t ⟨hr.1.trans ht.1, ht.2⟩ k)).trans_lt ?_
    apply (div_lt_iff₀ (periodicDyadicScale_pos k)).mpr
    rw [mul_comm]
    exact (div_lt_iff₀ hb).mp (hscaleN.trans_le (periodicDyadicScale_mono hnk.le))
  obtain ⟨t, ht, k, hk, hHit, hCap, hPrior⟩ := exists_first_tilted_level hs.1.le K (N : ℤ) E
    (fun i => (hu.continuousOn_periodicTiltedH3BandEnergy hs.2 K i).mono (Icc_subset_Icc_left hr.1))
    hBefore hHigh ⟨j, hjK, hEnd⟩
  exact ⟨t, ⟨ht.1, ht.2.trans_lt hs.2⟩, k, hk, hHit, hCap, hPrior⟩

/-- At every sufficiently large starting shell the actual tilted first
    crossing also starts below the barrier on the immediately lower
    shell, using the same reset time and tilted weight. -/
theorem FiniteTerminalTime.exists_periodicTiltedH3_firstCrossing_with_neighborReset
    {T ν r θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hr : r ∈ Ico 0 T) (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hb : 0 < b) :
    ∃ K₀ : ℕ, ∀ K : ℤ, (K₀ : ℤ) ≤ K →
      let E := periodicTiltedH3BandEnergy u θ K
      E (K - 1) r < b ∧
        ∃ t ∈ Ioo r T, ∃ j ≥ K, E j t = b ∧ (∀ k ≥ K, E k t ≤ b) ∧
          ∀ q ∈ Ico r t, ∀ k ≥ K, E k q < b := by
  obtain ⟨K₀, hEntry⟩ := hT.exists_periodicTiltedH3_firstCrossing hu hν hr hθ₀ hθ₁ hb
  obtain ⟨B, hB, hReset⟩ := hu.exists_dyadic_energy_orderEight_bound hr.2
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (B / b) (by norm_num : (1 : ℝ) < 2)
  have hscaleN : B / b < periodicDyadicScale (N : ℤ) := by
    simpa only [periodicDyadicScale, zpow_natCast] using hN
  refine ⟨max K₀ (N + 1), ?_⟩
  intro K hK E
  have hK₀ : (K₀ : ℤ) ≤ K :=
    (show (K₀ : ℤ) ≤ (↑(max K₀ (N + 1)) : ℤ) by exact_mod_cast le_max_left K₀ (N + 1)).trans hK
  have hKN : (↑(N + 1) : ℤ) ≤ K :=
    (show (↑(N + 1) : ℤ) ≤ (↑(max K₀ (N + 1)) : ℤ) by exact_mod_cast le_max_right K₀ (N + 1)).trans hK
  refine ⟨?_, hEntry K hK₀⟩
  let k := K - 1
  let a := periodicDyadicScale k
  let e := ∑ n ∈ periodicDyadicBandModes k, velocityModeEnergy (fun x => u (x, r)) n
  have hkN : (N : ℤ) ≤ k := by dsimp only [k]; omega
  have ha : 0 < a := periodicDyadicScale_pos k
  have ha₁ : 1 ≤ a := by
    simpa only [periodicDyadicScale, zpow_zero] using
      periodicDyadicScale_mono ((Int.natCast_nonneg N).trans hkN)
  have he : 0 ≤ e := Finset.sum_nonneg fun n _ => velocityModeEnergy_nonneg _ n
  have hTilt : (a / periodicDyadicScale K) ^ θ ≤ 1 :=
    Real.rpow_le_one (div_nonneg ha.le (periodicDyadicScale_pos K).le)
      ((div_le_one (periodicDyadicScale_pos K)).mpr (periodicDyadicScale_mono (by dsimp only [k]; omega))) hθ₀
  have hOrder : a ^ (6 : ℕ) * e ≤ B / a := by
    apply (le_div_iff₀ ha).mpr
    calc
      _ = a ^ (7 : ℕ) * e := by ring
      _ ≤ a ^ (8 : ℕ) * e := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha₁ (by norm_num)) he
      _ ≤ B := hReset r ⟨hr.1, le_rfl⟩ k
  change (a / periodicDyadicScale K) ^ θ * (a ^ (6 : ℕ) * e) < b
  calc
    _ ≤ a ^ (6 : ℕ) * e := mul_le_of_le_one_left (mul_nonneg (pow_nonneg ha.le _) he) hTilt
    _ ≤ B / a := hOrder
    _ < b := (div_lt_iff₀ ha).mpr (by
      rw [mul_comm]
      exact (div_lt_iff₀ hb).mp (hscaleN.trans_le (periodicDyadicScale_mono hkN)))

/-- At an active shell the tilted cap becomes the relative bound on all
    eligible shells around that shell, with the cutoff weight canceled. -/
theorem periodicH3BandEnergy_relative_tilt_of_hit {u : Velocity} {θ b t : ℝ} {K j : ℤ}
    (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hCap : ∀ k ≥ K, periodicTiltedH3BandEnergy u θ K k t ≤ b) (k : ℤ) (hk : K ≤ k) :
    (periodicDyadicScale k / periodicDyadicScale j) ^ θ * periodicH3BandEnergy u k t ≤
      periodicH3BandEnergy u j t := by
  let a := periodicDyadicScale j
  let c := periodicDyadicScale K
  let d := periodicDyadicScale k
  have ha : 0 < a := periodicDyadicScale_pos j
  have hc : 0 < c := periodicDyadicScale_pos K
  have hd : 0 < d := periodicDyadicScale_pos k
  have hMul : (a / c) ^ θ * (d / a) ^ θ = (d / c) ^ θ := by
    rw [← Real.mul_rpow (div_nonneg ha.le hc.le) (div_nonneg hd.le ha.le)]
    congr 1
    field_simp
  have hPos : 0 < (a / c) ^ θ := Real.rpow_pos_of_pos (div_pos ha hc) _
  apply le_of_mul_le_mul_left _ hPos
  calc
    (a / c) ^ θ * ((d / a) ^ θ * periodicH3BandEnergy u k t) =
        periodicTiltedH3BandEnergy u θ K k t := by
      rw [← mul_assoc, hMul]
      rfl
    _ ≤ b := hCap k hk
    _ = (a / c) ^ θ * periodicH3BandEnergy u j t := hHit.symm

/-- The selected shell has nonnegative derivative at its first hit. The
    derivative is the exact finite Fourier mode work, read from the left
    along the strict earlier envelope. -/
theorem SolvesOn.periodicH3BandEnergy_hasDerivAt_nonneg_of_tiltedCrossing
    {T ν r t θ b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (ht : t ∈ Ioo 0 T) (hrt : r < t)
    (K j : ℤ) (hHit : periodicTiltedH3BandEnergy u θ K j t = b)
    (hBefore : ∀ q ∈ Ico r t, periodicTiltedH3BandEnergy u θ K j q < b) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let d := periodicDyadicScale j ^ (6 : ℕ) * ∑ k ∈ periodicDyadicBandModes j,
      ∑ i : Fin 3, 2 * (conj (c k i) * fourierRhs ν c k i).re
    HasDerivAt (periodicH3BandEnergy u j) d t ∧ 0 ≤ d := by
  intro c d
  have hd : HasDerivAt (periodicH3BandEnergy u j) d t :=
    (hu.hasDerivAt_sum_velocityModeEnergy hν ht (periodicDyadicBandModes j)).const_mul _
  refine ⟨hd, ?_⟩
  have hWeight : 0 < (periodicDyadicScale j / periodicDyadicScale K) ^ θ :=
    Real.rpow_pos_of_pos (div_pos (periodicDyadicScale_pos j) (periodicDyadicScale_pos K)) _
  have hlt (q : ℝ) (hq : q ∈ Ico r t) : periodicH3BandEnergy u j q < periodicH3BandEnergy u j t :=
    lt_of_mul_lt_mul_left ((hBefore q hq).trans_eq hHit.symm) hWeight.le
  have hlimit : Tendsto (slope (periodicH3BandEnergy u j) t) (𝓝[<] t) (𝓝 d) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono t fun q hq => by
      exact (show q < t from hq).ne)
  apply ge_of_tendsto hlimit
  have hNear : ∀ᶠ q in 𝓝 t, r < q := Ioi_mem_nhds hrt
  filter_upwards [hNear.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin (a := t) (s := Iio t)] with q hlo hhi
  rw [slope_def_field, div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hlt q ⟨hlo.le, hhi⟩).le)
    (inv_nonpos.mpr (sub_nonpos.mpr hhi.le))

#print axioms FiniteTerminalTime.exists_periodicTiltedH3_firstCrossing
#print axioms periodicH3BandEnergy_relative_tilt_of_hit
#print axioms FiniteTerminalTime.exists_periodicTiltedH3_firstCrossing_with_neighborReset
#print axioms SolvesOn.periodicH3BandEnergy_hasDerivAt_nonneg_of_tiltedCrossing

end NavierStokes
