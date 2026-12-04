import PeriodicLowFrequencyTransport

/-!
# Periodic low frequencies in the Euclidean affine chart

The periodic energy controls the low-frequency Hessian. Passing to the
parabolic chart contributes one inverse scale from velocity and two
from spatial differentiation. The affine jet subtraction gives the
contravariant drift in the transformed equation.
-/

open Filter Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The low velocity in Euclidean chart coordinates before subtracting its
    value and spatial derivative at the chart origin. -/
noncomputable def euclideanParabolicLowVelocity (a : ℝ) (e : Space ≃L[ℝ] Space)
    (U : Space → Space) (x : Space) (y : V) : V :=
  a⁻¹ • chart.symm (e.symm (U (x + a⁻¹ • e (chart y))))

theorem smooth_euclideanParabolicLowVelocity (a : ℝ) (e : Space ≃L[ℝ] Space)
    {U : Space → Space} (hU : ContDiff ℝ ∞ U) (x : Space) :
    ContDiff ℝ ∞ (euclideanParabolicLowVelocity a e U x) := by
  exact (chart.symm.contDiff.comp (e.symm.contDiff.comp
    (hU.comp (contDiff_const.add ((e.contDiff.comp chart.contDiff).const_smul a⁻¹))))).const_smul a⁻¹

/-- The spatial and velocity maps, chart center, and coefficients of a
    finite periodic Fourier band. -/
abbrev PeriodicLowParameters (S : Finset WaveVector) :=
  (V →L[ℝ] Space) × (Space →L[ℝ] V) × Space × (S → ComplexVelocity)

noncomputable def periodicLowParameters (S : Finset WaveVector) (a : ℝ) (e : Space ≃L[ℝ] Space)
    (x : Space) (c : WaveVector → ComplexVelocity) : PeriodicLowParameters S :=
  (a⁻¹ • (e.toContinuousLinearMap.comp chart.toContinuousLinearMap),
    a⁻¹ • (chart.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap), x, fun k => c k.1)

noncomputable def periodicLowVelocityFromParameters (S : Finset WaveVector)
    (p : PeriodicLowParameters S × V) : V :=
  p.1.2.1 (fun j => (∑ k : S, p.1.2.2.2 k j * modeCharacter k.1 (p.1.2.2.1 + p.1.1 p.2)).re)

theorem smooth_periodicLowVelocityFromParameters (S : Finset WaveVector) :
    ContDiff ℝ ∞ (periodicLowVelocityFromParameters S) := by
  let Y := PeriodicLowParameters S × V
  have hA : ContDiff ℝ ∞ (fun p : Y => p.1.1) := contDiff_fst.comp contDiff_fst
  have hB : ContDiff ℝ ∞ (fun p : Y => p.1.2.1) := contDiff_fst.comp (contDiff_snd.comp contDiff_fst)
  have hCenter : ContDiff ℝ ∞ (fun p : Y => p.1.2.2.1) :=
    contDiff_fst.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hcoeff : ContDiff ℝ ∞ (fun p : Y => p.1.2.2.2) :=
    contDiff_snd.comp (contDiff_snd.comp (contDiff_snd.comp contDiff_fst))
  have hx : ContDiff ℝ ∞ (fun p : Y => p.1.2.2.1 + p.1.1 p.2) :=
    hCenter.add (hA.clm_apply contDiff_snd)
  apply hB.clm_apply
  apply contDiff_pi.mpr
  intro j
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro k _
  exact ((contDiff_apply ℝ ℂ j).comp ((contDiff_apply ℝ ComplexVelocity k).comp hcoeff)).mul
    ((smooth_modeCharacter k.1).comp hx)

/-- Evaluation of the finite parameters agrees with the actual normalized
    periodic low-frequency slice. -/
theorem periodicLowVelocityFromParameters_eq (a M : ℝ) (e : Space ≃L[ℝ] Space)
    (x : Space) (w : Space → Space) (y : V) :
    periodicLowVelocityFromParameters (annularCutoffModes M)
      (periodicLowParameters (annularCutoffModes M) a e x (velocityFourierCoeff w), y) =
        euclideanParabolicLowVelocity a e (periodicLowFrequencyVelocity M w) x y := by
  let S := annularCutoffModes M
  have huniv : (Finset.univ : Finset S) = S.attach := by ext k; simp
  simp only [periodicLowVelocityFromParameters, periodicLowParameters, euclideanParabolicLowVelocity,
    ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe]
  congr 3
  funext j
  change (∑ k : S, velocityFourierCoeff w k.1 j * modeCharacter k.1 (x + a⁻¹ • e (chart y))).re =
    (∑ k ∈ S, velocityFourierCoeff w k j * modeCharacter k (x + a⁻¹ • e (chart y))).re
  rw [huniv]
  exact congrArg Complex.re (Finset.sum_attach S
    (fun k => velocityFourierCoeff w k j * modeCharacter k (x + a⁻¹ • e (chart y))))

theorem continuous_periodicLowParameters {X : Type*} [TopologicalSpace X]
    (S : Finset WaveVector) (a : ℝ) {e : X → Space ≃L[ℝ] Space}
    (he : Continuous (fun t => (e t).toContinuousLinearMap))
    (hei : Continuous (fun t => (e t).symm.toContinuousLinearMap))
    {x : X → Space} (hx : Continuous x) {c : X → WaveVector → ComplexVelocity}
    (hc : ∀ k ∈ S, Continuous (fun t => c t k)) :
    Continuous (fun t => periodicLowParameters S a (e t) (x t) (c t)) := by
  let A := (ContinuousLinearMap.compL ℝ V Space Space).flip chart.toContinuousLinearMap
  let B := ContinuousLinearMap.compL ℝ Space Space V chart.symm.toContinuousLinearMap
  have hA : Continuous (fun t => a⁻¹ • A ((e t).toContinuousLinearMap)) :=
    (A.continuous.comp he).const_smul a⁻¹
  have hB : Continuous (fun t => a⁻¹ • B ((e t).symm.toContinuousLinearMap)) :=
    (B.continuous.comp hei).const_smul a⁻¹
  exact hA.prodMk (hB.prodMk (hx.prodMk (continuous_pi fun k : S => hc k.1 k.2)))

/-- Removing the affine jet of the Euclidean low velocity gives the chart
    drift already present in the parabolic momentum equation. -/
theorem euclideanParabolicLowVelocity_remainder_eq (a : ℝ) (e : Space ≃L[ℝ] Space)
    {U : Space → Space} (hU : Differentiable ℝ U) (x : Space) (y : V) :
    let b := euclideanParabolicLowVelocity a e U x
    b y - b 0 - fderiv ℝ b 0 y = chart.symm (parabolicAffineRemainderDrift a e U x (chart y)) := by
  intro b
  let A := a⁻¹ • (e.toContinuousLinearMap.comp chart.toContinuousLinearMap)
  let B := a⁻¹ • (chart.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hx : x + A (0 : V) = x := by rw [map_zero, add_zero]
  have hD : HasFDerivAt b (B.comp ((fderiv ℝ U x).comp A)) 0 := by
    have hh : HasFDerivAt U (fderiv ℝ U x) (x + A 0) := by
      rw [hx]
      exact (hU x).hasFDerivAt
    change HasFDerivAt (B ∘ (U ∘ fun z : V => x + A z)) _ 0
    exact B.hasFDerivAt.comp 0 (hh.comp 0 (A.hasFDerivAt.const_add x))
  rw [hD.fderiv]
  change B (U (x + A y)) - B (U (x + A 0)) - B (fderiv ℝ U x (A y)) = _
  rw [hx, ← B.map_sub, ← B.map_sub]
  unfold parabolicAffineRemainderDrift spatialAffineRemainder
  rw [chart.symm.map_smul]
  rfl

private theorem norm_fderiv_fderiv_affineChart_le
    {U : Space → Space} (hU : ContDiff ℝ ∞ U) {D : ℝ}
    (hD : ∀ x, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ D)
    (A : V →L[ℝ] Space) (B : Space →L[ℝ] V) (x : Space) (y : V) :
    ‖fderiv ℝ (fderiv ℝ (fun z => B (U (x + A z)))) y‖ ≤ ‖B‖ * ‖A‖ ^ 2 * D := by
  let Ux (z : Space) := U (x + z)
  let f := Ux ∘ A
  have hUx : ContDiff ℝ ∞ Ux := hU.comp (contDiff_const.add contDiff_id)
  have hf : ContDiff ℝ ∞ f := hUx.comp A.contDiff
  have hA : ‖iteratedFDeriv ℝ 2 f y‖ ≤ ‖iteratedFDeriv ℝ 2 U (x + A y)‖ * ‖A‖ ^ 2 := by
    rw [show f = Ux ∘ A from rfl,
      A.iteratedFDeriv_comp_right hUx y (WithTop.coe_le_coe.mpr le_top)]
    change ‖(iteratedFDeriv ℝ 2 (fun z => U (x + z)) (A y)).compContinuousLinearMap (fun _ => A)‖ ≤ _
    rw [iteratedFDeriv_comp_add_left]
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (iteratedFDeriv ℝ 2 U (x + A y)).norm_compContinuousLinearMap_le (fun _ : Fin 2 => A)
  have h₂ : ‖iteratedFDeriv ℝ 2 U (x + A y)‖ ≤ D := by
    rw [← norm_iteratedFDeriv_fderiv (f := U) (n := 1), norm_iteratedFDeriv_one]
    exact hD _
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
  calc
    ‖iteratedFDeriv ℝ 2 (B ∘ f) y‖ ≤ ‖B‖ * ‖iteratedFDeriv ℝ 2 f y‖ :=
      B.norm_iteratedFDeriv_comp_left hf.contDiffAt (WithTop.coe_le_coe.mpr le_top)
    _ ≤ ‖B‖ * (D * ‖A‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hA.trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

theorem norm_fderiv_fderiv_euclideanParabolicLowVelocity_le (a : ℝ) (ha : 0 < a)
    (e : Space ≃L[ℝ] Space) {U : Space → Space} (hU : ContDiff ℝ ∞ U)
    {D : ℝ} (hD : 0 ≤ D) (hessian : ∀ x, ‖fderiv ℝ (fderiv ℝ U) x‖ ≤ D)
    (x : Space) (y : V) :
    ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity a e U x)) y‖ ≤
      (‖chart.symm.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖ ^ 2) *
        (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ ^ 2) * ((a⁻¹) ^ 3 * D) := by
  let A := a⁻¹ • (e.toContinuousLinearMap.comp chart.toContinuousLinearMap)
  let B := a⁻¹ • (chart.symm.toContinuousLinearMap.comp e.symm.toContinuousLinearMap)
  have hA : ‖A‖ ≤ a⁻¹ * (‖e.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖) := by
    dsimp only [A]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (inv_nonneg.mpr ha.le)
  have hB : ‖B‖ ≤ a⁻¹ * (‖chart.symm.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖) := by
    dsimp only [B]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (inv_nonneg.mpr ha.le)
  calc
    _ ≤ ‖B‖ * ‖A‖ ^ 2 * D := norm_fderiv_fderiv_affineChart_le hU hessian A B x y
    _ ≤ (a⁻¹ * (‖chart.symm.toContinuousLinearMap‖ * ‖e.symm.toContinuousLinearMap‖)) *
        (a⁻¹ * (‖e.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖)) ^ 2 * D := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg _) hA 2) (sq_nonneg _)
          ((norm_nonneg _).trans hB)) hD
    _ = _ := by ring

/-- A common bound on the affine matrices gives a Hessian constant shared
    by the periodic low fields at all regular times and centers. -/
theorem SolvesOn.exists_euclideanParabolicLowVelocity_hessian_bound {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) {L I : ℝ} (hI : 0 ≤ I) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ a > 0, ∀ M ≥ 1, ∀ (e : Space ≃L[ℝ] Space),
      ‖e.toContinuousLinearMap‖ ≤ L → ‖e.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (x : Space) (y : V),
        let U := periodicLowFrequencyVelocity M (fun z => u (z, t))
        ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity a e U x)) y‖ ≤
          C * ((a⁻¹) ^ 3 * M ^ (7 / 2 : ℝ)) := by
  obtain ⟨C₀, hC₀, hess⟩ := hu.exists_periodicLowFrequencyVelocity_hessian_bound hν
  let J := ‖chart.symm.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖ ^ 2
  have hJ : 0 ≤ J := mul_nonneg (norm_nonneg _) (sq_nonneg _)
  refine ⟨J * (I * L ^ 2) * C₀, by positivity, ?_⟩
  intro t ht a ha M hM e he heInv x y U
  have hC : 0 ≤ C₀ * M ^ (7 / 2 : ℝ) :=
    mul_nonneg hC₀ (Real.rpow_nonneg (zero_le_one.trans hM) _)
  calc
    _ ≤ J * (‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap‖ ^ 2) *
        ((a⁻¹) ^ 3 * (C₀ * M ^ (7 / 2 : ℝ))) :=
      norm_fderiv_fderiv_euclideanParabolicLowVelocity_le a ha e
        (smooth_periodicLowFrequencyVelocity M _) hC (hess t ht M hM) x y
    _ ≤ J * (I * L ^ 2) * ((a⁻¹) ^ 3 * (C₀ * M ^ (7 / 2 : ℝ))) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul heInv (pow_le_pow_left₀ (norm_nonneg _) he 2) (sq_nonneg _) hI) hJ)
        (mul_nonneg (pow_nonneg (inv_nonneg.mpr ha.le) _) hC)
    _ = _ := by ring

/-- At the physical cutoff (M=a^\theta), the periodic low Hessian in the
    rescaled coordinates is (O(a^{-1/5})) uniformly for (0\le\theta\le4/5). -/
theorem SolvesOn.exists_euclideanParabolicLowVelocity_hessian_decay {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) {L I : ℝ} (hI : 0 ≤ I) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Ico 0 T, ∀ a ≥ 1, ∀ θ ∈ Icc (0 : ℝ) (4 / 5),
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ L → ‖e.symm.toContinuousLinearMap‖ ≤ I →
      ∀ (x : Space) (y : V),
        let U := periodicLowFrequencyVelocity (a ^ θ) (fun z => u (z, t))
        ‖fderiv ℝ (fderiv ℝ (euclideanParabolicLowVelocity a e U x)) y‖ ≤ C * a ^ (-(1 / 5 : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := hu.exists_euclideanParabolicLowVelocity_hessian_bound (L := L) hν hI
  refine ⟨C, hC, ?_⟩
  intro t ht a ha θ hθ e he heInv x y U
  have ha₀ : 0 < a := zero_lt_one.trans_le ha
  have hM : 1 ≤ a ^ θ := Real.one_le_rpow ha hθ.1
  have hpow : (a⁻¹) ^ (3 : ℕ) * (a ^ θ) ^ (7 / 2 : ℝ) = a ^ (θ * (7 / 2) - 3) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg ha₀.le, ← Real.rpow_mul ha₀.le,
      ← Real.rpow_add ha₀]
    congr 1
    push_cast
    ring
  refine (hbound t ht a ha₀ (a ^ θ) hM e he heInv x y).trans ?_
  rw [hpow]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ha (by linarith [hθ.2])) hC

end NavierStokes
