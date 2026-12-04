import PeriodicAffineTwoLowTimePairing

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4500000 in
/-- The two-low physical pairing at the canonical heat cutoff, with the
    duration and energy of the normalized test explicit. This bound can
    be compared with a threshold after applying the test's normalization. -/
theorem SolvesOn.norm_heatFloor_affineTwoLowPairing_le
    {T ν duration E R L budget origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (horigin : 0 ≤ origin)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (scale : ℝˣ) (hscale : 4096 ≤ (scale : ℝ)) (hlarge : 2 * R < (scale : ℝ))
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hc : ContinuousOn center (Icc 0 duration)) (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration))
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (energy : MovingAffineIntegratedEnergy duration E R budget Ψ)
    {t : ℝ} (ht : t ∈ Icc 0 duration) (hT : physicalTime scale origin t < T) :
    let a : ℝ := scale
    let M := 4 * RecurrentBlockBandExit.heatInputFloor a
    let slow := S ∩ annularCutoffModes M
    let g (q : ℝ) := ((a : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M slow center e Ψ q
    ‖∫ q in Ioc origin (physicalTime scale origin t), ⟪g q, normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ≤
      (cellEnergy 0 u₀ / 4096) * Real.sqrt duration * Real.sqrt (budget / (32 * Real.sqrt a)) := by
  classical
  intro a M slow g
  let finish := physicalTime scale origin t
  have ha₁ : 1 ≤ a := (by norm_num : (1 : ℝ) ≤ 4096).trans hscale
  have ha : 0 < a := zero_lt_one.trans_le ha₁
  have hsqrt := Real.sq_sqrt ha.le
  have hsqrtPos := Real.sqrt_pos.mpr ha
  have hMformula : M = Real.sqrt a / 64 := by dsimp only [M, RecurrentBlockBandExit.heatInputFloor]; ring
  have hM : 1 ≤ M := by
    rw [hMformula]
    nlinarith [Real.sqrt_nonneg a, show (4096 : ℝ) ≤ a from hscale]
  have hMscale : M ≤ a := by
    have hs : Real.sqrt a ≤ a := (Real.sqrt_le_left ha.le).mpr (by nlinarith)
    rw [hMformula]
    linarith
  have hM2 : M ^ 2 = a / 4096 := by rw [hMformula]; nlinarith
  have hratio : (M / a) * (2 * budget) = budget / (32 * Real.sqrt a) := by
    rw [hMformula]
    field_simp [ha.ne', hsqrtPos.ne']
    nlinarith only [congrArg (fun x : ℝ => x * budget) hsqrt]
  have hnorm₀ : normalizedTime a origin origin = 0 := by simp [normalizedTime]
  have hnormt : normalizedTime a origin finish = t := by
    dsimp only [finish, a, normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    ring
  have hstart : origin ≤ finish := by
    dsimp only [finish, physicalTime]
    exact le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) ht.1)
  have hmap : MapsTo (normalizedTime a origin) (Icc origin finish) (Icc 0 duration) := by
    intro q hq
    exact ⟨hnorm₀.symm.trans_le (normalizedTime_monotone a origin hq.1),
      ((normalizedTime_monotone a origin hq.2).trans_eq hnormt).trans ht.2⟩
  obtain ⟨K, hK, _, hsupp, hΨ, hDΨ⟩ := geom.support
  have hg : MemLp g 2 (ownershipTimeMeasure origin finish) :=
    (affineMovingResidualPhysicalTest_memLp (M := M) scale slow center e hc he hmap Ψ K hK hsupp hΨ hDΨ).const_smul
      ((a : ℂ) ^ 2)
  have hslow : (0 : WaveVector) ∉ slow := fun h => hS (Finset.mem_inter.mp h).1
  have hslowUpper (n : WaveVector) (hn : n ∈ slow) : frequencyMagnitude n ≤ M :=
    (mem_annularCutoffModes.mp (Finset.mem_inter.mp hn).2).2
  have hgnorm : ‖hg.toLp g‖ ≤ Real.sqrt (budget / (32 * Real.sqrt a)) := by
    apply Real.le_sqrt_of_sq_le
    exact (norm_sq_affineMovingTwoLowPhysicalTest_le_budget_ratio scale ha₁ hM hMscale hE hR hlarge hduration
      slow hslow hslowUpper center e Ψ hframe hdet geom energy ht hg).trans_eq hratio
  let J := affineResidualInputPairs M slow
  have hJ : ∀ z ∈ J, z.1.1 ∈ annularCutoffModes M ∧ z.2.1 ∈ annularCutoffModes M := by
    intro z hz
    obtain ⟨hleft, hright⟩ := Finset.mem_product.mp hz
    exact ⟨(Finset.mem_product.mp hleft).1, (Finset.mem_inter.mp (Finset.mem_product.mp hright).1).2⟩
  have hG : ∀ q ∈ Ioc origin finish, ∀ z ∉ J, physicalPeriodicSourceBasis.repr (g q) z = 0 := by
    intro q _ z hz
    have hz' : physicalPeriodicSourceBasis.repr (affineMovingResidualPhysicalTest scale origin M slow center e Ψ q) z = 0 :=
      finitePeriodicSourceTest_one_repr_eq_zero_of_notMem J _ z hz
    dsimp only [g]
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply, hz', smul_zero]
  have hlength : Real.sqrt (finish - origin) ≤ Real.sqrt duration / a := by
    have hlen : finish - origin ≤ duration / a ^ 2 := by
      have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a⁻¹)
      dsimp only [finish, physicalTime]
      simpa only [add_sub_cancel_right, inv_pow, div_eq_mul_inv, mul_comm] using h
    have h := Real.sqrt_le_sqrt hlen
    rwa [Real.sqrt_div hduration, Real.sqrt_sq ha.le] at h
  have hcoef : 0 ≤ M ^ 2 * cellEnergy 0 u₀ := mul_nonneg (sq_nonneg _) (cellEnergy_nonneg 0 u₀)
  calc
    _ ≤ ‖hg.toLp g‖ * (M ^ 2 * cellEnergy 0 u₀) * Real.sqrt (finish - origin) :=
      hu.norm_integral_inner_twoLowSource_le hν horigin hstart hT (zero_le_one.trans hM) J g hJ hG hg
    _ ≤ Real.sqrt (budget / (32 * Real.sqrt a)) * (M ^ 2 * cellEnergy 0 u₀) * (Real.sqrt duration / a) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hgnorm hcoef) hlength (Real.sqrt_nonneg _)
        (mul_nonneg (Real.sqrt_nonneg _) hcoef)
    _ = _ := by rw [hM2]; field_simp [ha.ne']

/-- If the energy in each normalized window is bounded in proportion
    to its duration, the sum of the two-low allowances is controlled by
    the total normalized duration. -/
theorem sum_heatFloor_twoLow_allowances_le
    {ι : Type*} (windows : Finset ι) {root kinetic cap : ℝ} (hroot : 0 < root) (hkinetic : 0 ≤ kinetic)
    (duration energy : ι → ℝ)
    (hduration : ∀ j ∈ windows, 0 ≤ duration j)
    (henergy : ∀ j ∈ windows, energy j ≤ cap * duration j) :
    (∑ j ∈ windows, (kinetic / 4096) * Real.sqrt (duration j) * Real.sqrt (energy j / (32 * Real.sqrt root))) ≤
      ((kinetic / 4096) * Real.sqrt (cap / (32 * Real.sqrt root))) * ∑ j ∈ windows, duration j := by
  have hden : 0 ≤ 32 * Real.sqrt root := (mul_pos (by norm_num) (Real.sqrt_pos.mpr hroot)).le
  have hfactor (j : ι) : 0 ≤ (kinetic / 4096) * Real.sqrt (duration j) :=
    mul_nonneg (div_nonneg hkinetic (by norm_num)) (Real.sqrt_nonneg _)
  calc
    _ ≤ ∑ j ∈ windows, (kinetic / 4096) * Real.sqrt (duration j) *
        Real.sqrt ((cap * duration j) / (32 * Real.sqrt root)) :=
      Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (henergy j hj) hden)) (hfactor j)
    _ = _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      have heq : (cap * duration j) / (32 * Real.sqrt root) = duration j * (cap / (32 * Real.sqrt root)) := by ring
      rw [heq, Real.sqrt_mul (hduration j hj)]
      calc
        _ = ((kinetic / 4096) * Real.sqrt (cap / (32 * Real.sqrt root))) * (Real.sqrt (duration j)) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (hduration j hj)]

end NavierStokes
