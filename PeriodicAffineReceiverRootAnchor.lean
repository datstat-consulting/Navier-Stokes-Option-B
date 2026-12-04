import PeriodicAffineSampledUnweightedReceiver
import PeriodicAffineReceiverCellVolume
import PeriodicDiscreteConvectionShellSets

open MeasureTheory Set

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Far labels on a single root chart have a center outside the same
    physical neighborhood, measured in units of the root wavelength. -/
noncomputable def periodicReceiverRootFarLabels (scale radius L : ℝ) (center : Space) (A : Finset GridPhase) :
    Finset GridPhase := by
  classical
  exact A.filter fun z => radius + L ≤ scale * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖

private theorem norm_torusPoint_sub_le (x y : Space) : ‖torusPoint x - torusPoint y‖ ≤ ‖x - y‖ := by
  have h : torusPoint (x - y) = torusPoint x - torusPoint y :=
    funext fun j => AddCircle.coe_sub 1 (x j) (y j)
  rw [← h]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x - y))).2 fun j =>
    (QuotientAddGroup.norm_mk_le_norm (m := (x - y) j)).trans (norm_le_pi_norm (x - y) j)

/-- Root-chart separation implies separation from every point of the actual
    test support at all analysis scales above the physical lower cutoff. -/
theorem lower_mul_le_shellDistance_of_mem_periodicReceiverRootFarLabels
    {scale c ρ R L : ℝ} (hscale : 0 < scale) (hc : 0 ≤ c) (hR : c * scale ≤ R)
    (center : Space) (e : Space ≃L[ℝ] Space) (A : Finset GridPhase) {z : GridPhase}
    (hz : z ∈ periodicReceiverRootFarLabels scale ρ L center A) {y : Space} (hy : ‖e y‖ ≤ ρ) :
    c * L ≤ R * ‖periodicPacketGridPoint z.2.1 - torusPoint (affinePosition scale center e y)‖ := by
  have hz' : ρ + L ≤ scale * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ := (Finset.mem_filter.mp hz).2
  let a := periodicPacketGridPoint z.2.1
  let b := torusPoint (affinePosition scale center e y)
  let x := torusPoint center
  have hpos : scale * ‖b - x‖ ≤ ρ := by
    change scale * ‖torusPoint (affinePosition scale center e y) - torusPoint center‖ ≤ ρ
    calc
      _ ≤ scale * ‖affinePosition scale center e y - center‖ :=
        mul_le_mul_of_nonneg_left (norm_torusPoint_sub_le _ _) hscale.le
      _ = ‖e y‖ := by
        rw [affinePosition, add_sub_cancel_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hscale.le), ← mul_assoc, mul_inv_cancel₀ hscale.ne', one_mul]
      _ ≤ _ := hy
  have htri : ‖a - x‖ ≤ ‖a - b‖ + ‖b - x‖ := by
    rw [show a - x = (a - b) + (b - x) by abel]
    exact norm_add_le _ _
  have hdist : L ≤ scale * ‖a - b‖ := by
    have ht := mul_le_mul_of_nonneg_left htri hscale.le
    change ρ + L ≤ scale * ‖a - x‖ at hz'
    rw [mul_add] at ht
    linarith only [hz', ht, hpos]
  exact (mul_le_mul_of_nonneg_left hdist hc).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hR (norm_nonneg _))

/-- The sum of any finite list of nonnegative dyadic scales is controlled
    by a uniform upper bound for the scales, independently of the list size. -/
theorem sum_periodicDyadicScale_le_two_mul_of_le (K : Finset ℤ) {U : ℝ} (hU : 0 ≤ U)
    (hK : ∀ k ∈ K, 0 ≤ k) (hcap : ∀ k ∈ K, periodicDyadicScale k ≤ U) :
    (∑ k ∈ K, periodicDyadicScale k) ≤ 2 * U := by
  classical
  let K₀ := K.image Int.toNat
  have hInj : Set.InjOn Int.toNat (K : Set ℤ) := by
    intro k hk l hl h
    exact (Int.toNat_of_nonneg (hK k hk)).symm.trans ((congrArg (fun n : ℕ => (n : ℤ)) h).trans
      (Int.toNat_of_nonneg (hK l hl)))
  have hcap₀ (n : ℕ) (hn : n ∈ K₀) : (2 : ℝ) ^ n ≤ U := by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
    rw [← zpow_natCast, Int.toNat_of_nonneg (hK k hk)]
    exact hcap k hk
  have hsum₀ : (∑ n ∈ K₀, (2 : ℝ) ^ n) ≤ 2 * U := by
    by_cases hne : K₀.Nonempty
    · let n := K₀.max' hne
      have hn := hcap₀ n (Finset.max'_mem K₀ hne)
      calc
        _ ≤ ∑ j ∈ Finset.range (n + 1), (2 : ℝ) ^ j :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => Finset.mem_range.mpr
            (Nat.lt_succ_of_le (Finset.le_max' K₀ j hj))) (fun _ _ _ => by positivity)
        _ = (2 : ℝ) ^ (n + 1) - 1 := by rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        _ ≤ _ := by rw [pow_succ]; linarith only [hn]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
      positivity
  calc
    _ = ∑ k ∈ K, (2 : ℝ) ^ k.toNat := Finset.sum_congr rfl fun k hk => by
      calc
        periodicDyadicScale k = (2 : ℝ) ^ (k.toNat : ℤ) :=
          congrArg (fun j : ℤ => (2 : ℝ) ^ j) (Int.toNat_of_nonneg (hK k hk)).symm
        _ = _ := zpow_natCast _ _
    _ = ∑ n ∈ K₀, (2 : ℝ) ^ n := (Finset.sum_image hInj).symm
    _ ≤ _ := hsum₀

/-- The cube sum has the corresponding uniform upper-scale bound. -/
theorem sum_periodicDyadicScale_cube_le (K : Finset ℤ) {U : ℝ} (hU : 0 ≤ U)
    (hK : ∀ k ∈ K, 0 ≤ k) (hcap : ∀ k ∈ K, periodicDyadicScale k ≤ U) :
    (∑ k ∈ K, periodicDyadicScale k ^ 3) ≤ 2 * U ^ 3 := by
  have hsum := sum_periodicDyadicScale_le_two_mul_of_le K hU hK hcap
  calc
    _ ≤ ∑ k ∈ K, U ^ 2 * periodicDyadicScale k := Finset.sum_le_sum fun k hk => by
      have h := pow_le_pow_left₀ (periodicDyadicScale_pos k).le (hcap k hk) 2
      simpa only [pow_succ _ 2] using mul_le_mul_of_nonneg_right h (periodicDyadicScale_pos k).le
    _ ≤ U ^ 2 * (2 * U) := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := by ring

set_option maxHeartbeats 1700000 in
/-- A finite list of actual high-output receiver labels on proportional
    shells has a far coefficient mass bound at one fixed root anchor.
    The second estimate bounds every near list by the global receiver energy. -/
theorem exists_periodicAffineReceiver_rootFarMass_and_energy_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale c D ρ L : ℝ}, 0 < scale → 0 < c → 0 ≤ D → 0 < L →
      ∀ (center corner : Space) (e : Space ≃L[ℝ] Space), LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
      ∀ {Ψ : Space → Space}, Continuous Ψ →
        tsupport Ψ ⊆ affinePosition scale center e ⁻¹' {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
        (∀ y ∈ tsupport Ψ, ‖e y‖ ≤ ρ) →
        ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase),
          (∀ z ∈ A, 0 ≤ z.1 ∧ c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧
            periodicDyadicBandModes z.1 ⊆ E) →
          let far := periodicReceiverRootFarLabels scale ρ L center A
          let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (affineHighOutputReceiver scale e center Ψ) i
          (∑ i : Fin 3, ∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
            (C * D ^ 3 / (c * L) ^ (2 * m)) * scale⁻¹ ^ 3 * (∫ y, ∑ j : Fin 3, |e (Ψ y) j|) ^ 2 ∧
          (∑ i : Fin 3, ∑ z ∈ A, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
            scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2 := by
  classical
  obtain ⟨C, hC, hFar⟩ := sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_unweightedReceiver_far_le m
  refine ⟨6 * C, by positivity, ?_⟩
  intro scale c D ρ L hscale hc hD hL center corner e hdet Ψ hΨ hcore hsupp E hE₀ A hA far f
  let K := far.image Sigma.fst
  let Q := ∫ y, ∑ j : Fin 3, |e (Ψ y) j|
  let B := (C / (c * L) ^ (2 * m)) * scale⁻¹ ^ 6 * Q ^ 2
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hsub : far ⊆ A := Finset.filter_subset _ _
  have hwin (k : ℤ) (hk : k ∈ K) :
      0 ≤ k ∧ c * scale ≤ periodicDyadicScale k ∧ periodicDyadicScale k ≤ D * scale ∧ periodicDyadicBandModes k ⊆ E := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact hA z (hsub hz)
  have hrow (i : Fin 3) (k : ℤ) (hk : k ∈ K) :
      (∑ w ∈ periodicDiscreteConvectionShellLabels far k,
        ‖periodicDyadicDiscreteGaussianIsometry (f i) ⟨k, w⟩‖ ^ 2) ≤ B * periodicDyadicScale k ^ 3 := by
    obtain ⟨hk₀, hklo, _, hkE⟩ := hwin k hk
    let P := periodicDiscreteConvectionShellLabels far k
    let R := periodicDyadicScale k
    have hsep (w : PeriodicConvectionGridPacket k) (hw : w ∈ P) (y : Space) (hy : y ∈ tsupport Ψ) :
        c * L ≤ R * ‖periodicPacketGridPoint w.1 - torusPoint (affinePosition scale center e y)‖ :=
      lower_mul_le_shellDistance_of_mem_periodicReceiverRootFarLabels hscale hc.le hklo center e A
        (mem_periodicDiscreteConvectionShellLabels far k w |>.mp hw) (hsupp y hy)
    have h := hFar hscale e hdet center corner hΨ hcore hk₀ E hE₀ hkE (mul_pos hc hL) P hsep i
    dsimp only at h
    have hScale : (R * Real.sqrt R) ^ 2 = R ^ 3 := by
      rw [mul_pow, Real.sq_sqrt (periodicDyadicScale_pos k).le, ← pow_succ]
    rw [integral_affineReceiver_cell_lone_eq_invCube hscale e hdet center corner hΨ hcore, hScale] at h
    exact h.trans_eq (by dsimp only [B, Q, R]; ring)
  have hcubes : (∑ k ∈ K, periodicDyadicScale k ^ 3) ≤ 2 * (D * scale) ^ 3 :=
    sum_periodicDyadicScale_cube_le K (mul_nonneg hD hscale.le) (fun k hk => (hwin k hk).1)
      (fun k hk => (hwin k hk).2.2.1)
  have hpart (i : Fin 3) : (∑ z ∈ far, ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2) ≤
      B * (2 * (D * scale) ^ 3) := by
    rw [sum_periodicDiscreteConvection_by_shell]
    calc
      _ ≤ ∑ k ∈ K, B * periodicDyadicScale k ^ 3 := Finset.sum_le_sum (hrow i)
      _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left hcubes hB
  refine ⟨?_, sum_sq_norm_periodicDyadicDiscreteGaussianIsometry_affineOutputSignal_le
    E hE₀ hscale e hdet center corner hΨ hcore A⟩
  calc
    _ ≤ ∑ _i : Fin 3, B * (2 * (D * scale) ^ 3) := Finset.sum_le_sum fun i _ => hpart i
    _ = (6 * C * D ^ 3 / (c * L) ^ (2 * m)) * (scale⁻¹ ^ 3 * scale ^ 3) * scale⁻¹ ^ 3 * Q ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, B]
      ring
    _ = _ := by
      have hcancel : scale⁻¹ ^ 3 * scale ^ 3 = 1 := by rw [← mul_pow, inv_mul_cancel₀ hscale.ne', one_pow]
      rw [hcancel, mul_one]

end NavierStokes
