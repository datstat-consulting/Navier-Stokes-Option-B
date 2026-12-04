import AntiWick
import BranchLedger
import LacunaryCompactness

/-!
# Energy of finite root-chart packet masks

A square partition in frequency controls overlapping outer projections in
the finite multiscale anti-Wick sum. The estimate applies to the unweighted
spectrum and to the gradient weight on the support of each projection.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- Apply a real Fourier symbol to a root-chart signal. -/
noncomputable def rootFourierBand (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) :
    Signal →L[ℂ] Signal :=
  (Lp.fourierTransformₗᵢ V ℂ).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((realL2Multiplier p hp hb).comp (Lp.fourierTransformₗᵢ V ℂ).toContinuousLinearEquiv.toContinuousLinearMap)

theorem ae_fourier_rootFourierBand {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (u : Signal) : ((𝓕 (rootFourierBand p hp hb u) : Signal) : V → ℂ) =ᵐ[volume] fun ξ => (p ξ : ℂ) * (𝓕 u) ξ := by
  have h : (𝓕 (rootFourierBand p hp hb u) : Signal) = realL2Multiplier p hp hb (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V ℂ).apply_symm_apply _
  rw [h]
  exact coeFn_realL2Multiplier hp hb (𝓕 u)

private theorem ae_coeFn_sum_signal {ι : Type*} (S : Finset ι) (f : ι → Signal) :
    ((∑ j ∈ S, f j : Signal) : V → ℂ) =ᵐ[volume] fun ξ => ∑ j ∈ S, f j ξ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := (volume : Measure V)) (p := 2) (E := ℂ))
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [ih, Lp.coeFn_add (f j) (∑ i ∈ S, f i)] with ξ hξ hsum
    simpa only [Finset.sum_insert hj, Pi.add_apply, hξ] using hsum

private theorem norm_sq_weighted_symbol_sum_le {ι : Type*} (S : Finset ι) (p : ι → ℝ) (y : ι → ℂ)
    {b : ℝ} (hb : 0 ≤ b) (d : ι → ℝ) (hd : ∀ j ∈ S, 0 ≤ d j)
    (hp : ∑ j ∈ S, p j ^ 2 ≤ 1) (hs : ∀ j ∈ S, p j ≠ 0 → b ≤ d j) :
    ‖(b : ℂ) * ∑ j ∈ S, (p j : ℂ) * y j‖ ^ 2 ≤ ∑ j ∈ S, d j ^ 2 * ‖y j‖ ^ 2 := by
  classical
  let c (j : ι) := if p j = 0 then 0 else b * ‖y j‖
  have hc (j : ι) (hj : j ∈ S) : c j ≤ d j * ‖y j‖ := by
    by_cases h : p j = 0
    · exact (if_pos h).trans_le (mul_nonneg (hd j hj) (norm_nonneg _))
    · exact (if_neg h).trans_le (mul_le_mul_of_nonneg_right (hs j hj h) (norm_nonneg _))
  have hc₀ (j : ι) : 0 ≤ c j := by simpa only [c, apply_ite] using
    (show 0 ≤ if p j = 0 then 0 else b * ‖y j‖ from ite_nonneg le_rfl (mul_nonneg hb (norm_nonneg _)))
  have hterm (j : ι) : ‖(b : ℂ) * ((p j : ℂ) * y j)‖ = |p j| * c j := by
    by_cases h : p j = 0
    · simp only [h, Complex.ofReal_zero, zero_mul, mul_zero, norm_zero, abs_zero]
    · rw [show c j = _ from if_neg h, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hb, Real.norm_eq_abs]
      ring
  rw [Finset.mul_sum]
  calc
    _ ≤ (∑ j ∈ S, |p j| * c j) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j _ => hterm j)) 2
    _ ≤ (∑ j ∈ S, p j ^ 2) * (∑ j ∈ S, c j ^ 2) := by
      simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq S (fun j => |p j|) c
    _ ≤ ∑ j ∈ S, c j ^ 2 := mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hp
    _ ≤ _ := Finset.sum_le_sum fun j hj => (pow_le_pow_left₀ (hc₀ j) (hc j hj) 2).trans_eq (mul_pow _ _ _)

set_option maxHeartbeats 780000 in
private theorem weighted_fourier_rootBand_sum {ι : Type*} (S : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1) (f : ι → Signal)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (b : V → ℝ) (hmeas : Measurable b) (hb₀ : ∀ ξ, 0 ≤ b ξ) (d : ι → ℝ)
    (hd : ∀ j ∈ S, 0 ≤ d j) (hs : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → b ξ ≤ d j) :
    let z (ξ : V) := (b ξ : ℂ) * (𝓕 (∑ j ∈ S, rootFourierBand (p j) (hp j) (hb j) (f j))) ξ
    MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤ ∑ j ∈ S, d j ^ 2 * ‖f j‖ ^ 2 := by
  let W := ∑ j ∈ S, rootFourierBand (p j) (hp j) (hb j) (f j)
  let y (j : ι) : Signal := 𝓕 (f j)
  let z (ξ : V) := (b ξ : ℂ) * (𝓕 W) ξ
  change MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤ _
  have hy : ((𝓕 W : Signal) : V → ℂ) =ᵐ[volume] fun ξ => ∑ j ∈ S, (p j ξ : ℂ) * y j ξ := by
    let u (j : ι) : Signal := 𝓕 (rootFourierBand (p j) (hp j) (hb j) (f j))
    have hW : (𝓕 W : Signal) = ∑ j ∈ S, u j := map_sum (Lp.fourierTransformₗᵢ V ℂ) _ _
    rw [hW]
    refine Filter.EventuallyEq.trans (ae_coeFn_sum_signal S u) ?_
    have h := (ae_ball_iff S.finite_toSet.countable).mpr fun j _ => ae_fourier_rootFourierBand (hp j) (hb j) (f j)
    filter_upwards [h] with ξ hξ
    exact Finset.sum_congr rfl hξ
  have hpt : ∀ᵐ ξ ∂volume, ‖z ξ‖ ^ 2 ≤ ∑ j ∈ S, d j ^ 2 * ‖y j ξ‖ ^ 2 := by
    filter_upwards [hy] with ξ hξ
    change ‖(b ξ : ℂ) * (𝓕 W) ξ‖ ^ 2 ≤ _
    rw [hξ]
    exact norm_sq_weighted_symbol_sum_le S (fun j => p j ξ) (fun j => y j ξ) (hb₀ ξ) d hd
      (hpartition ξ) (fun j hj => hs j hj ξ)
  have hz : AEStronglyMeasurable z volume :=
    hmeas.complex_ofReal.aestronglyMeasurable.mul (Lp.aestronglyMeasurable (𝓕 W))
  have hi (j : ι) : Integrable (fun ξ => d j ^ 2 * ‖y j ξ‖ ^ 2) volume :=
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (y j))).mp (Lp.memLp (y j))).const_mul _
  have hsum := integrable_finset_sum S (fun j _ => hi j)
  have hzi : Integrable (fun ξ => ‖z ξ‖ ^ 2) volume := hsum.mono' (hz.norm.pow 2)
    (hpt.mono fun ξ hξ => by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hξ)
  refine ⟨(memLp_two_iff_integrable_sq_norm hz).mpr hzi, ?_⟩
  refine (integral_mono_ae hzi hsum hpt).trans_eq ?_
  rw [integral_finset_sum S (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_const_mul, integral_sq_norm_lp_eq]
  change d j ^ 2 * ‖(Lp.fourierTransformₗᵢ V ℂ) (f j)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map]

/-- The squared norm of the outer-band synthesis is bounded by the sum
    of the squared input norms under the square partition. -/
theorem norm_sq_sum_rootFourierBand_le {ι : Type*} (S : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1) (f : ι → Signal)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1) :
    ‖∑ j ∈ S, rootFourierBand (p j) (hp j) (hb j) (f j)‖ ^ 2 ≤ ∑ j ∈ S, ‖f j‖ ^ 2 := by
  have h := (weighted_fourier_rootBand_sum S p hp hb f hpartition (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)).2
  simpa only [Complex.ofReal_one, one_mul, one_pow, integral_sq_norm_lp_eq, Lp.norm_fourier_eq] using h

/-- Finite multiscale anti-Wick synthesis in the root chart. The outer
    frequency projection restricts each output to its own shell. -/
noncomputable def finiteRootChannel {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : Signal) : Signal :=
  ∑ j ∈ S, rootFourierBand (p j) (hp j) (hb j)
    (shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (rootFourierBand (p j) (hp j) (hb j) u))

/-- The squared Fourier weight of the saturated field is bounded by
    the corresponding weighted mask masses. Only the sum of the squared
    frequency symbols enters the estimate on overlapping shells. -/
theorem weighted_fourier_finiteRootChannel_le {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z)
    (u : Signal) (b : V → ℝ) (hmeas : Measurable b) (hb₀ : ∀ ξ, 0 ≤ b ξ) (d : ι → ℝ)
    (hd : ∀ j ∈ S, 0 ≤ d j) (hs : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → b ξ ≤ d j) :
    let W := finiteRootChannel S p hp hb ψ hψ a ha hab u
    let z (ξ : V) := (b ξ : ℂ) * (𝓕 W) ξ
    MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤
      ∑ j ∈ S, d j ^ 2 * (∫ η, a j η * ‖shortTimeFourierIsometry (ψ j) (hψ j)
        (rootFourierBand (p j) (hp j) (hb j) u) η‖ ^ 2 ∂phaseVolume) := by
  let f (j : ι) := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (rootFourierBand (p j) (hp j) (hb j) u)
  obtain ⟨hz, hbound⟩ := weighted_fourier_rootBand_sum S p hp hb f hpartition b hmeas hb₀ d hd hs
  refine ⟨hz, hbound.trans (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))⟩
  let T := shortTimeFourierIsometry (ψ j) (hψ j)
  let u₀ := rootFourierBand (p j) (hp j) (hb j) u
  exact (norm_sq_antiWick_le_quadratic T (ha j) (hab j) (ha₀ j) u₀).trans_eq (antiWick_quadratic T (ha j) (hab j) u₀)

private theorem maskMass_le_tubeMass {X ι : Type*} [MeasurableSpace X] {μ : Measure X}
    (f : Lp ℂ 2 μ) {a : X → ℝ} (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1)
    (J : Finset ι) (T : ι → Set X) (hT : ∀ i ∈ J, MeasurableSet (T i))
    (hcover : ∀ᵐ z ∂μ, a z ≤ ∑ i ∈ J, (T i).indicator (fun _ => (1 : ℝ)) z) :
    (∫ z, a z * ‖f z‖ ^ 2 ∂μ) ≤ ∑ i ∈ J, ∫ z in T i, ‖f z‖ ^ 2 ∂μ := by
  let e (z : X) := ‖f z‖ ^ 2
  have he : Integrable e μ := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hmul : Integrable (fun z => a z * e z) μ := he.mono (ha.aestronglyMeasurable.mul he.aestronglyMeasurable)
    (Eventually.of_forall fun z => by
      rw [norm_mul, Real.norm_eq_abs (a z)]
      exact mul_le_of_le_one_left (norm_nonneg _) (hab z))
  have hsum : Integrable (fun z => ∑ i ∈ J, (T i).indicator e z) μ :=
    integrable_finset_sum J fun i hi => he.indicator (hT i hi)
  have hpt : ∀ᵐ z ∂μ, a z * e z ≤ ∑ i ∈ J, (T i).indicator e z := by
    filter_upwards [hcover] with z hz
    calc
      _ ≤ (∑ i ∈ J, (T i).indicator (fun _ => (1 : ℝ)) z) * e z := mul_le_mul_of_nonneg_right hz (sq_nonneg _)
      _ = _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hzi : z ∈ T i <;> simp [hzi]
  refine (integral_mono_ae hmul hsum hpt).trans_eq ?_
  rw [integral_finset_sum J (fun i hi => he.indicator (hT i hi))]
  exact Finset.sum_congr rfl fun i hi => integral_indicator (hT i hi)

set_option maxHeartbeats 720000 in
/-- Sum the mask mass over the finite covering tubes in their respective
    shells. Overlap among the tubes only increases the upper bound. -/
theorem weighted_maskMass_le_tubeMass {X ι κ : Type*} [MeasurableSpace X] [DecidableEq ι]
    {μ : Measure X} (S : Finset ι) (J : Finset κ) (shell : κ → ι) (T : κ → Set X)
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hS : ∀ i ∈ J, shell i ∈ S)
    (a : ι → X → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (f : ι → Lp ℂ 2 μ) (d : ι → ℝ)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂μ,
      a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z) :
    (∑ j ∈ S, d j ^ 2 * (∫ z, a j z * ‖f j z‖ ^ 2 ∂μ)) ≤
      ∑ i ∈ J, d (shell i) ^ 2 * (∫ z in T i, ‖f (shell i) z‖ ^ 2 ∂μ) := by
  calc
    _ ≤ ∑ j ∈ S, d j ^ 2 * (∑ i ∈ J.filter (fun i => shell i = j), ∫ z in T i, ‖f j z‖ ^ 2 ∂μ) := by
      refine Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      exact maskMass_le_tubeMass (f j) (ha j) (hab j) _ T (fun i hi => hT i (Finset.mem_filter.mp hi).1) (hcover j hj)
    _ = ∑ j ∈ S, ∑ i ∈ J, if shell i = j then d j ^ 2 * (∫ z in T i, ‖f j z‖ ^ 2 ∂μ) else 0 := by
      simp only [Finset.mul_sum, Finset.sum_filter, mul_ite, mul_zero]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.sum_eq_single (shell i)]
      · simp
      · intro j _ hne
        exact if_neg hne.symm
      · intro hni
        exact (hni (hS i hi)).elim

set_option maxHeartbeats 840000 in
/-- Root-chart weighted Fourier energy bounded by the phase-space mass of
    the primary tubes and their finite saturation collars. -/
theorem weighted_fourier_finiteRootChannel_le_tubes {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (J : Finset κ) (shell : κ → ι) (T : κ → Set (V × V))
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hS : ∀ i ∈ J, shell i ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂phaseVolume,
      a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z)
    (u : Signal) (b : V → ℝ) (hmeas : Measurable b) (hb₀ : ∀ ξ, 0 ≤ b ξ) (d : ι → ℝ)
    (hd : ∀ j ∈ S, 0 ≤ d j) (hs : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → b ξ ≤ d j) :
    let W := finiteRootChannel S p hp hb ψ hψ a ha hab u
    let z (ξ : V) := (b ξ : ℂ) * (𝓕 W) ξ
    MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤
      ∑ i ∈ J, d (shell i) ^ 2 * (∫ η in T i, ‖shortTimeFourierIsometry (ψ (shell i)) (hψ (shell i))
        (rootFourierBand (p (shell i)) (hp (shell i)) (hb (shell i)) u) η‖ ^ 2 ∂phaseVolume) := by
  obtain ⟨hz, hbound⟩ := weighted_fourier_finiteRootChannel_le S p hp hb hpartition ψ hψ a ha hab ha₀
    u b hmeas hb₀ d hd hs
  let f (j : ι) := shortTimeFourierIsometry (ψ j) (hψ j) (rootFourierBand (p j) (hp j) (hb j) u)
  exact ⟨hz, hbound.trans (weighted_maskMass_le_tubeMass S J shell T hT hS a ha hab f d hcover)⟩

set_option maxHeartbeats 520000 in
/-- Integrating the weighted tube bound on a time strip gives the
    root Carleson estimate. A fixed number of collars per active vertex
    contributes only that multiplicity. -/
theorem integrable_and_integral_rootChannel_energy_le_carleson {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {scale : ℕ → ℝ} {n C M : ℕ} {R D : ℝ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hsummable : Summable fun j => (scale j)⁻¹) (hn : FutureMinimum scale n)
    (hM : ∀ m, shellOccupation scale R n m ≤ M) (hD : 0 ≤ D)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) {energy : X → ℝ} (hmeas : AEStronglyMeasurable energy μ)
    (tube : ℕ → Fin C → X → ℝ)
    (htube : ∀ j ∈ J, ∀ i, Integrable (tube j i) μ)
    (hbudget : ∀ j ∈ J, ∀ i, (∫ t, tube j i t ∂μ) ≤ D * (scale n / scale j))
    (henergy : ∀ᵐ t ∂μ, 0 ≤ energy t ∧ energy t ≤ ∑ j ∈ J, ∑ i, tube j i t) :
    Integrable energy μ ∧ (∫ t, energy t ∂μ) ≤ (C : ℝ) * D * ((M : ℝ) / (1 - R⁻¹)) := by
  have hinner (j : ℕ) (hj : j ∈ J) : Integrable (fun t => ∑ i, tube j i t) μ :=
    integrable_finset_sum Finset.univ fun i _ => htube j hj i
  have hsum : Integrable (fun t => ∑ j ∈ J, ∑ i, tube j i t) μ := integrable_finset_sum J hinner
  have he : Integrable energy μ := hsum.mono' hmeas
    (henergy.mono fun t ht => (Real.norm_of_nonneg ht.1).trans_le ht.2)
  have htail : Summable fun j : {j : ℕ // n ≤ j} => (scale j)⁻¹ :=
    hsummable.comp_injective Subtype.val_injective
  have hpref : (∑ j ∈ J, scale n / scale j) ≤ (M : ℝ) / (1 - R⁻¹) := by
    have hfin := htail.sum_le_tsum (J.subtype (fun j => n ≤ j)) (fun j _ => inv_nonneg.mpr (hpos j).le)
    rw [Finset.sum_subtype_of_mem (fun j => (scale j)⁻¹) hJ] at hfin
    calc
      _ = scale n * ∑ j ∈ J, (scale j)⁻¹ := by simp only [div_eq_mul_inv, Finset.mul_sum]
      _ ≤ scale n * ∑' j : {j : ℕ // n ≤ j}, (scale j)⁻¹ := mul_le_mul_of_nonneg_left hfin (hpos n).le
      _ ≤ _ := root_tail_le_of_shellOccupation hscale hR hpos hsummable hn hM
  refine ⟨he, (integral_mono_ae he hsum (henergy.mono fun _ ht => ht.2)).trans ?_⟩
  rw [integral_finset_sum J hinner]
  calc
    _ ≤ ∑ j ∈ J, ∑ _ : Fin C, D * (scale n / scale j) := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [integral_finset_sum Finset.univ (fun i _ => htube j hj i)]
      exact Finset.sum_le_sum fun i _ => hbudget j hj i
    _ = (C : ℝ) * D * (∑ j ∈ J, scale n / scale j) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hpref (mul_nonneg (Nat.cast_nonneg C) hD)

end NavierStokes
