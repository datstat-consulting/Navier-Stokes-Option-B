import AffineCompactSupportL1L2
import PeriodicAffineReceiverRootAnchor
import PeriodicAffineComplexMovingWeak

open MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem sq_integral_affineReceiver_lone_le_volume_energy
    (e : Space ≃L[ℝ] Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    {K : Set Space} (hK : IsCompact K) (hSupp : tsupport Ψ ⊆ K) :
    (∫ y, ∑ i : Fin 3, |e (Ψ y) i|) ^ 2 ≤ 3 * (volume K).toReal * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2 := by
  let F (y : Space) := ∑ i : Fin 3, |e (Ψ y) i|
  let H (i : Fin 3) (y : Space) := |e (Ψ y) i| ^ 2
  have hF : Continuous F := continuous_finset_sum _ fun i _ =>
    ((continuous_apply i).comp (e.continuous.comp hΨ)).abs
  have hF₀ (y : Space) : 0 ≤ F y := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hFsup : tsupport F ⊆ K := by
    apply (show tsupport F ⊆ tsupport Ψ from ?_).trans hSupp
    apply closure_mono
    intro x hx hz
    exact hx (by simp [F, hz])
  have hH (i : Fin 3) : Integrable (H i) := by
    have hc : Continuous (H i) := (((continuous_apply i).comp (e.continuous.comp hΨ)).abs).pow 2
    refine hc.integrable_of_hasCompactSupport (hK.of_isClosed_subset (isClosed_tsupport _) ?_)
    refine (show tsupport (H i) ⊆ tsupport Ψ from ?_).trans hSupp
    apply closure_mono
    intro x hx hz
    exact hx (by simp [H, hz])
  have hFI : Integrable (fun y => F y ^ 2) := by
    apply (hF.pow 2).integrable_of_hasCompactSupport
    refine hK.of_isClosed_subset (isClosed_tsupport _) ((show tsupport (fun y => F y ^ 2) ⊆ tsupport F from ?_).trans hFsup)
    apply closure_mono
    intro y hy hz
    exact hy (by simp [hz])
  have hpoint (y : Space) : F y ^ 2 ≤ 3 * ∑ i : Fin 3, H i y := by
    simpa [F, H, mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i => |e (Ψ y) i|) (fun _ => (1 : ℝ))
  have hInt : (∫ y, F y ^ 2) ≤ 3 * ∑ i : Fin 3, ∫ y, H i y := by
    calc
      _ ≤ ∫ y, 3 * ∑ i : Fin 3, H i y :=
        integral_mono hFI ((integrable_finset_sum _ (fun i _ => hH i)).const_mul _) hpoint
      _ = _ := by rw [integral_const_mul, integral_finset_sum _ (fun i _ => hH i)]
  have hCS := sq_integral_norm_le_support_volume_mul_integral_sq hF hK hK.isClosed.measurableSet hFsup
  simp only [Real.norm_eq_abs, abs_of_nonneg (hF₀ _)] at hCS
  exact hCS.trans ((mul_le_mul_of_nonneg_left hInt ENNReal.toReal_nonneg).trans_eq (by ring))

set_option maxHeartbeats 1900000 in
/-- For the actual compact cutoff of the owned adjoint representative, the
    far receiver norm is an inverse power of the root radius times the same
    physical energy that bounds all near labels. Constants are uniform on the
    strip and over the retained proportional shell window. -/
theorem exists_periodicAffineCutoffAdjoint_rootOutput_ratio_le (m : ℕ)
    (χ : V → ℝ) (hχ : Continuous χ) (hcχ : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ {scale c D M r L : ℝ}, 0 < scale → 0 < c → 0 ≤ D → 0 ≤ M → 0 < L →
      ∀ (center corner : Space) (e : Space ≃L[ℝ] Space),
        ‖e.toContinuousLinearMap‖ ≤ M → LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
        (∀ y ∈ tsupport (fun x : Space => χ (chart.symm x)), ‖y‖ ≤ r) →
        tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
          {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)} →
        ∀ {I : Set ℝ} (Φ : V × ℝ → C³), ContinuousOn Φ (univ ×ˢ I) → ∀ t ∈ I,
          ∀ (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (A : Finset GridPhase),
            (∀ z ∈ A, 0 ≤ z.1 ∧ c * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ D * scale ∧
              periodicDyadicBandModes z.1 ⊆ E) →
            let Ψ (y : Space) := χ (chart.symm y) • complexPacketRealVelocity (Φ (chart.symm y, t))
            let far := periodicReceiverRootFarLabels scale (M * r) L center A
            let energy := scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2
            let f (i : Fin 3) := periodicSolenoidalSectionSignal E hE₀ (affineHighOutputReceiver scale e center Ψ) i
            let mass (J : Finset GridPhase) := ∑ i : Fin 3, ∑ z ∈ J,
              ‖periodicDyadicDiscreteGaussianIsometry (f i) z‖ ^ 2
            Real.sqrt (mass far) ≤ (Real.sqrt (C * D ^ 3) / (c * L) ^ m) * Real.sqrt energy ∧
            Real.sqrt (mass A) ≤ Real.sqrt energy := by
  obtain ⟨C, hC, hRoot⟩ := exists_periodicAffineReceiver_rootFarMass_and_energy_le m
  let χS (x : Space) := χ (chart.symm x)
  let K := tsupport χS
  let W := (volume K).toReal
  have hK : IsCompact K := hcχ.comp_homeomorph chart.symm.toHomeomorph
  have hW : 0 ≤ W := ENNReal.toReal_nonneg
  refine ⟨C * (3 * W), by positivity, ?_⟩
  intro scale c D M r L hscale hc hD hM hL center corner e he hdet hRad hcore I Φ hΦ t ht E hE₀ A hA Ψ far energy f mass
  have hΦt : Continuous (fun y : V => Φ (y, t)) := by
    apply continuousOn_univ.mp
    exact hΦ.comp (continuous_id.prodMk continuous_const).continuousOn (fun y _ => ⟨mem_univ y, ht⟩)
  have hΨ : Continuous Ψ := (hχ.comp chart.symm.continuous).smul
    (complexPacketRealVelocity.continuous.comp (hΦt.comp chart.symm.continuous))
  have hSupp : tsupport Ψ ⊆ K := by
    apply closure_minimal _ (isClosed_tsupport χS)
    intro y hy
    by_contra h
    apply hy
    change χS y • complexPacketRealVelocity (Φ (chart.symm y, t)) = 0
    rw [image_eq_zero_of_notMem_tsupport h, zero_smul]
  have hGeo (y : Space) (hy : y ∈ tsupport Ψ) : ‖e y‖ ≤ M * r := by
    exact (e.toContinuousLinearMap.le_opNorm y).trans
      (mul_le_mul he (hRad y (hSupp hy)) (norm_nonneg _) hM)
  obtain ⟨hfar, htotal⟩ := hRoot hscale hc hD hL center corner e hdet hΨ (hSupp.trans hcore) hGeo E hE₀ A hA
  have hq := sq_integral_affineReceiver_lone_le_volume_energy e hΨ hK hSupp
  have hNorm : mass far ≤ (C * (3 * W) * D ^ 3 / (c * L) ^ (2 * m)) * energy := by
    refine hfar.trans ?_
    calc
      _ ≤ (C * D ^ 3 / (c * L) ^ (2 * m)) * scale⁻¹ ^ 3 *
          (3 * W * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2) := mul_le_mul_of_nonneg_left hq (by positivity)
      _ = _ := by dsimp only [energy]; ring
  refine ⟨(Real.sqrt_le_sqrt hNorm).trans_eq ?_, Real.sqrt_le_sqrt htotal⟩
  rw [Real.sqrt_mul (by positivity : 0 ≤ C * (3 * W) * D ^ 3 / (c * L) ^ (2 * m)),
    Real.sqrt_div (by positivity : 0 ≤ C * (3 * W) * D ^ 3),
    Nat.mul_comm 2 m, pow_mul, Real.sqrt_sq (pow_nonneg (mul_nonneg hc.le hL.le) _)]

end NavierStokes
