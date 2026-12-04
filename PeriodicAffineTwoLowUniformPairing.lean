import PeriodicAffineTwoLowTimePairing

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 9000000 in
/-- The pairing of a moving two-low affine test with the physical source
    is uniformly small on the entire normalized interval at large roots. -/
theorem SolvesOn.exists_uniform_affineTwoLow_physicalPairing_small
    {T ν duration E R L budget δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hduration : 0 ≤ duration) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hbudget : 0 ≤ budget) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let M := 4 * RecurrentBlockBandExit.heatInputFloor (scale : ℝ)
      ∀ (S : Finset WaveVector), (0 : WaveVector) ∉ S →
        (∀ k ∈ S, frequencyMagnitude k ≤ M) →
      ∀ (origin : ℝ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space),
        0 ≤ origin →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t ∈ Icc 0 duration, physicalTime scale origin t < T →
      ∀ hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e Ψ q)
        2 (ownershipTimeMeasure origin (physicalTime scale origin t)),
        ‖∫ q in Ioc origin (physicalTime scale origin t),
          ⟪(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q,
            normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ < δ := by
  classical
  let C := cellEnergy 0 u₀ * Real.sqrt duration / 4096
  let ε := δ / (C + 1)
  have hC : 0 ≤ C := by
    dsimp only [C]
    exact div_nonneg (mul_nonneg (cellEnergy_nonneg 0 u₀) (Real.sqrt_nonneg _)) (by norm_num)
  have hε : 0 < ε := div_pos hδ (by linarith)
  have hεC : ε * C < δ := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ (show 0 < C + 1 by linarith)).mpr
    nlinarith
  obtain ⟨Λ, hΛ, hsmall⟩ := exists_uniform_affineTwoLow_test_small (L := L) hduration hE hR hbudget hε
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale M S hS hSupper origin center e Ψ horigin hframe hdet geom energy t ht hT hg
  let a : ℝ := scale
  let finish := physicalTime scale origin t
  let g (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hscale)
  have hM : 0 ≤ M := by dsimp [M, RecurrentBlockBandExit.heatInputFloor]; positivity
  have hM2 : M ^ 2 = a / 4096 := by
    have hsqrt := Real.sq_sqrt ha.le
    dsimp only [M, RecurrentBlockBandExit.heatInputFloor]
    nlinarith [hsqrt]
  have hstart : origin ≤ finish := by
    dsimp only [finish, physicalTime]
    simpa only [add_comm] using le_add_of_nonneg_right (mul_nonneg (sq_nonneg (a⁻¹)) ht.1)
  have hlen : finish - origin ≤ duration / a ^ 2 := by
    have h := mul_le_mul_of_nonneg_left ht.2 (sq_nonneg a⁻¹)
    dsimp only [finish, physicalTime]
    simpa only [add_sub_cancel_right, inv_pow, div_eq_mul_inv, mul_comm] using h
  have hsqrt : Real.sqrt (finish - origin) ≤ Real.sqrt duration / a := by
    have h := Real.sqrt_le_sqrt hlen
    rw [Real.sqrt_div hduration, Real.sqrt_sq ha.le] at h
    exact h
  let J := affineResidualInputPairs M S
  have hJ : ∀ z ∈ J, z.1.1 ∈ annularCutoffModes M ∧ z.2.1 ∈ annularCutoffModes M := by
    intro z hz
    have hz' := Finset.mem_product.mp hz
    have hleft := Finset.mem_product.mp hz'.1
    have hright := Finset.mem_product.mp hz'.2
    exact ⟨hleft.1, mem_annularCutoffModes.mpr ⟨fun he => hS (he ▸ hright.1), hSupper _ hright.1⟩⟩
  have hG : ∀ q ∈ Ioc origin finish, ∀ z ∉ J, physicalPeriodicSourceBasis.repr (g q) z = 0 := by
    intro q _ z hz
    change physicalPeriodicSourceBasis.repr (((scale : ℝ) : ℂ) ^ 2 •
      affineMovingResidualPhysicalTest scale origin M S center e Ψ q) z = 0
    rw [map_smul, lp.coeFn_smul, Pi.smul_apply]
    have hz' : physicalPeriodicSourceBasis.repr (affineMovingResidualPhysicalTest scale origin M S center e Ψ q) z = 0 :=
      finitePeriodicSourceTest_one_repr_eq_zero_of_notMem J _ z hz
    rw [hz', smul_zero]
  have hpair := hu.norm_integral_inner_twoLowSource_le hν horigin hstart hT hM J g hJ hG hg
  have hgnorm : ‖hg.toLp g‖ ≤ ε := hsmall scale hscale S hS hSupper origin center e Ψ hframe hdet geom energy t ht hg
  have hE0 : 0 ≤ cellEnergy 0 u₀ := cellEnergy_nonneg 0 u₀
  have hcoef : 0 ≤ M ^ 2 * cellEnergy 0 u₀ := mul_nonneg (sq_nonneg _) hE0
  have hroot : 0 ≤ Real.sqrt (finish - origin) := Real.sqrt_nonneg _
  have hratio : (M ^ 2 * cellEnergy 0 u₀) * (Real.sqrt duration / a) = C := by
    rw [hM2]
    dsimp only [C]
    field_simp [ha.ne']
    <;> ring
  calc
    _ ≤ ‖hg.toLp g‖ * (M ^ 2 * cellEnergy 0 u₀) * Real.sqrt (finish - origin) := hpair
    _ ≤ ε * (M ^ 2 * cellEnergy 0 u₀) * (Real.sqrt duration / a) :=
      mul_le_mul (mul_le_mul_of_nonneg_right hgnorm hcoef) hsqrt hroot (mul_nonneg hε.le hcoef)
    _ = ε * ((M ^ 2 * cellEnergy 0 u₀) * (Real.sqrt duration / a)) := by ring
    _ = ε * C := by rw [hratio]
    _ < δ := hεC

end NavierStokes
