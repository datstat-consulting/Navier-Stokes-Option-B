import AffineAncientEnergy
import AffineMetricEnergy
import EnergyBudget
import GradientPlancherel

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem cellEnergy_eq_at_zero_of_periodic {v : Space → Space}
    (hv : Continuous v) (hp : PeriodicField v) (base : Space) :
    cellEnergy base v = cellEnergy 0 v := by
  have hsplit (a : Space) : cellEnergy a v = ∑ i : Fin 3, cellIntegral a (fun x => (v x i) ^ 2) :=
    cellIntegral_sum a _ fun i => ((continuous_apply i).comp hv).pow 2
  rw [hsplit base, hsplit 0]
  apply Finset.sum_congr rfl
  intro i _
  let f (x : Space) : ℂ := v x i
  have hf : Continuous f := Complex.ofRealCLM.continuous.comp ((continuous_apply i).comp hv)
  have hfper (x : Space) (j : Fin 3) : f (x + basis j) = f x :=
    congrArg (fun w : Space => (w i : ℂ)) (hp x j)
  simpa only [f, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (periodicFourierCoeff_hasSum_sq hf hfper base).unique (periodicFourierCoeff_hasSum_sq hf hfper 0)

private theorem affineOneFormEnergy_cutoff_sq (F : Space ≃L[ℝ] Space) (r : ℝ) (v : Space) :
    affineOneFormEnergy F (r • v) = r ^ 2 * affineOneFormEnergy F v := by
  simp only [affineOneFormEnergy, map_smul, squaredSpeed, Pi.smul_apply, smul_eq_mul, mul_pow]
  rw [← Finset.mul_sum]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 9000000 in
/-- A compact physical cutoff contained in one transformed periodic
    cell has normalized L² norm at most a fixed constant times the
    square root of the normalization scale. -/
theorem SolvesOn.exists_periodicAffine_cutoff_cell_sqrt_bound
    {T ν E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (χ : V → ℝ) (hχ₁ : ∀ x, |χ x| ≤ 1) :
    ∃ A ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) → ∀ (origin τ : ℝ)
      (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (base : Space),
      physicalTime scale origin τ ∈ Ico 0 T →
      ‖(F τ).toContinuousLinearMap‖ ≤ E → ‖(F τ).symm.toContinuousLinearMap‖ ≤ E →
      LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1 →
      tsupport (fun x : Space => χ (chart.symm x)) ⊆
        affinePosition scale (center τ) (F τ) ⁻¹' periodicCell base →
      ∀ (v : Packet), (∀ᵐ x ∂(volume : Measure V), v x = complexAffineVelocity
        (χ x • affineOneForm (physicalTime scale origin) center
          (parabolicFrame (fun _ => scale) F) u (chart x, τ))) →
      ‖v‖ ≤ A * Real.sqrt (scale : ℝ) := by
  obtain ⟨c, C, hc₀, _hC₀, hmetric⟩ := exists_affineOneFormEnergy_bounds E
  let A := Real.sqrt (cellEnergy 0 u₀ / (2 * c))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A, hA, ?_⟩
  intro scale hscale origin τ center F base hτ hF hFinv hdet hsupport v hv
  let χ₀ : Space → ℝ := χ ∘ chart.symm
  let W : Velocity := affineOneForm (physicalTime scale origin) center
    (parabolicFrame (fun _ => scale) F) u
  let w (x : Space) := χ₀ x • W (x, τ)
  let D := affinePosition scale (center τ) (F τ) ⁻¹' periodicCell base
  have hv' : ∀ᵐ x ∂(volume : Measure V), v x = complexAffineVelocity (w (chart x)) := by
    simpa only [w, χ₀, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, W] using hv
  obtain ⟨hint, hcoercive, _⟩ := integrable_and_bounds_affineOneFormEnergy_of_snapshot
    (e := F τ) (C := C) hc₀.le (fun y => hmetric (F τ) y hF hFinv) hv'
  have hχ₀zero (x : Space) (hx : x ∉ D) : χ₀ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx (hsupport h))
  have hcut : (∫ x : Space, affineOneFormEnergy (F τ) (w x)) =
      ∫ x in D, affineOneFormEnergy (F τ) (w x) := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [w, hχ₀zero x hx, affineOneFormEnergy, squaredSpeed]
  let inv (x : Space) := (scale : ℝ) • (F τ).symm (x - center τ)
  have hD : IsCompact D := by
    have heq : D = inv '' periodicCell base := by
      ext y
      constructor
      · intro hy
        exact ⟨affinePosition scale (center τ) (F τ) y, hy,
          by simp [inv, affinePosition, smul_smul, hscale.ne']⟩
      · rintro ⟨x, hx, rfl⟩
        change affinePosition scale (center τ) (F τ) (inv x) ∈ periodicCell base
        rw [show affinePosition scale (center τ) (F τ) (inv x) = x by
          simp [inv, affinePosition, smul_smul, hscale.ne']]
        exact hx
    rw [heq]
    exact isCompact_Icc.image (continuous_const.smul ((F τ).symm.continuous.comp
      (continuous_id.sub continuous_const)))
  have hW : Continuous (fun x : Space => W (x, τ)) := by
    have hslice := (smooth_space_slice hu.velocitySmooth hτ).continuous
    have hposition : Continuous (fun x : Space => (scale : ℝ)⁻¹ • F τ x + center τ) :=
      (continuous_const.smul (F τ).continuous).add continuous_const
    have hfield := ((spatialTranspose (F τ).toContinuousLinearMap).continuous.comp
      (hslice.comp hposition)).const_smul ((scale : ℝ)⁻¹)
    simpa only [W, parabolicOneForm_eq] using hfield
  have henergy : Continuous (fun x : Space => affineOneFormEnergy (F τ) (W (x, τ))) := by
    unfold affineOneFormEnergy
    exact (smooth_squaredSpeed.continuous.comp ((spatialTranspose (F τ).symm.toContinuousLinearMap).continuous.comp hW)).const_mul _
  have hcomp (x : Space) : affineOneFormEnergy (F τ) (w x) ≤ affineOneFormEnergy (F τ) (W (x, τ)) := by
    change affineOneFormEnergy (F τ) (χ₀ x • W (x, τ)) ≤ _
    rw [affineOneFormEnergy_cutoff_sq]
    have hχsq : χ₀ x ^ 2 ≤ 1 := by
      simpa only [sq_abs, one_pow, χ₀, Function.comp_apply] using
        pow_le_pow_left₀ (abs_nonneg _) (hχ₁ (chart.symm x)) 2
    have hEnonneg : 0 ≤ affineOneFormEnergy (F τ) (W (x, τ)) := by
      unfold affineOneFormEnergy
      exact mul_nonneg (by norm_num) (squaredSpeed_nonneg _)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hχsq hEnonneg
  have hE0 : cellEnergy base u₀ = cellEnergy 0 u₀ := by
    have h0 : (0 : ℝ) ∈ Ico 0 T := ⟨le_rfl, hτ.1.trans_lt hτ.2⟩
    have hInit : u₀ = fun x => u (x, 0) := funext fun x => (hu.initial x).symm
    rw [hInit]
    exact cellEnergy_eq_at_zero_of_periodic (smooth_space_slice hu.velocitySmooth h0).continuous
      (fun x j => hu.velocityPeriodic (x, 0) ((mem_before (x, 0) T).mpr h0) j) base
  have hcell : c * ‖v‖ ^ 2 ≤ (scale : ℝ) / 2 * cellEnergy 0 u₀ := by
    calc
      _ ≤ ∫ x : Space, affineOneFormEnergy (F τ) (w x) := hcoercive
      _ = _ := hcut
      _ ≤ ∫ x in D, affineOneFormEnergy (F τ) (W (x, τ)) :=
        integral_mono_ae hint.integrableOn (henergy.continuousOn.integrableOn_compact hD) (ae_restrict_of_ae (Eventually.of_forall hcomp))
      _ = (scale : ℝ) / 2 * cellEnergy base (fun x => u (x, physicalTime scale origin τ)) :=
        parabolicMetricCellEnergy_eq hu.velocitySmooth scale hscale center F hdet hτ base
      _ ≤ (scale : ℝ) / 2 * cellEnergy base u₀ :=
        mul_le_mul_of_nonneg_left (cellEnergy_le_initial hu hν hτ base) (by positivity)
      _ = _ := by rw [hE0]
  apply (sq_le_sq₀ (norm_nonneg v) (mul_nonneg hA (Real.sqrt_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hscale.le, show A ^ 2 = cellEnergy 0 u₀ / (2 * c) from
    Real.sq_sqrt (div_nonneg (cellEnergy_nonneg _ _) (by positivity))]
  apply (le_of_mul_le_mul_left ?_ hc₀)
  convert hcell using 1
  field_simp [hc₀.ne']

end NavierStokes
