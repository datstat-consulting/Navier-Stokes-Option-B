import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import AntiWick

/-!
# The static soft-union mask

The mask used on a finite periodic hull is the exponential of the sum of
its nonnegative shoulders. The core deficit and the derivative bound hold
uniformly over the number of shoulders.
-/

open MeasureTheory
open scoped ContDiff

namespace NavierStokes

noncomputable def softUnionMask {ι X : Type*} (S : Finset ι) (b : ι → X → ℝ) (x : X) : ℝ :=
  1 - Real.exp (-(∑ h ∈ S, b h x))

theorem softUnionMask_bounds {ι X : Type*} (S : Finset ι) (b : ι → X → ℝ)
    (x : X) (hpos : ∀ h ∈ S, 0 ≤ b h x) : 0 ≤ softUnionMask S b x ∧ softUnionMask S b x ≤ 1 := by
  have hs : 0 ≤ ∑ h ∈ S, b h x := Finset.sum_nonneg hpos
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)), sub_le_self _ (Real.exp_nonneg _)⟩

theorem softUnionMask_le_sum {ι X : Type*} (S : Finset ι) (b : ι → X → ℝ) (x : X) :
    softUnionMask S b x ≤ ∑ h ∈ S, b h x := by
  have h := Real.add_one_le_exp (-(∑ h ∈ S, b h x))
  unfold softUnionMask
  linarith

theorem measurable_softUnionMask {ι X : Type*} [MeasurableSpace X] (S : Finset ι) (b : ι → X → ℝ)
    (hb : ∀ j ∈ S, Measurable (b j)) : Measurable (softUnionMask S b) := by
  have hsum : Measurable (fun x => ∑ j ∈ S, b j x) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact measurable_const
    | insert j S hj ih =>
      simpa only [Finset.sum_insert hj] using
        (hb j (Finset.mem_insert_self j S)).add (ih (fun k hk => hb k (Finset.mem_insert_of_mem hk)))
  exact measurable_const.sub (Real.continuous_exp.measurable.comp hsum.neg)

private theorem one_sub_exp_neg_mul_le {C t : ℝ} (hC : 1 ≤ C) :
    1 - Real.exp (-(C * t)) ≤ C * (1 - Real.exp (-t)) := by
  have hpos : 0 < C := zero_lt_one.trans_le hC
  have h₁ : 0 ≤ 1 - C⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hC)
  have h₂ : 0 ≤ C⁻¹ := inv_nonneg.mpr hpos.le
  have hsum : 1 - C⁻¹ + C⁻¹ = 1 := sub_add_cancel _ _
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(C * t))) h₁ h₂ hsum
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  rw [show C⁻¹ * -(C * t) = -t by field_simp] at h
  have hscaled := mul_le_mul_of_nonneg_left h hpos.le
  rw [mul_add, mul_sub, mul_one, mul_inv_cancel₀ hpos.ne', ← mul_assoc,
    mul_inv_cancel₀ hpos.ne', one_mul] at hscaled
  linarith

/-- A common comparison constant for the shoulders transfers to their soft
    union with the same constant. -/
theorem softUnionMask_le_mul_of_shoulder_le_mul {ι X : Type*} (S : Finset ι) (b : ι → X → ℝ)
    (x y : X) {C : ℝ} (hC : 1 ≤ C) (hb : ∀ i ∈ S, b i x ≤ C * b i y) :
    softUnionMask S b x ≤ C * softUnionMask S b y := by
  have hsum : (∑ i ∈ S, b i x) ≤ C * ∑ i ∈ S, b i y := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hb
  exact (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg hsum)) 1).trans (one_sub_exp_neg_mul_le hC)

/-- Uniform comparison of the square-root masks from a uniform variation
    bound on the collar profiles. -/
theorem sqrt_softUnionMask_le_of_profile_variation {ι X : Type*} (S : Finset ι) (ρ : ι → X → ℝ)
    (x y : X) {A L B : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hB : 0 ≤ B)
    (hρ : ∀ i ∈ S, ρ i y - ρ i x ≤ B * L) :
    let b (i : ι) (z : X) := A * Real.exp (-(ρ i z / L))
    Real.sqrt (softUnionMask S b x) ≤ Real.sqrt (Real.exp B) * Real.sqrt (softUnionMask S b y) := by
  intro b
  have hb (i : ι) (hi : i ∈ S) : b i x ≤ Real.exp B * b i y := by
    have hdiff := (div_le_iff₀ hL).mpr (hρ i hi)
    rw [sub_div] at hdiff
    have he := Real.exp_le_exp.mpr (show -(ρ i x / L) ≤ B + -(ρ i y / L) by linarith)
    rw [Real.exp_add] at he
    simpa only [b, mul_left_comm] using mul_le_mul_of_nonneg_left he hA
  have h := Real.sqrt_le_sqrt (softUnionMask_le_mul_of_shoulder_le_mul S b x y
    (Real.one_le_exp_iff.mpr hB) hb)
  rwa [Real.sqrt_mul (Real.exp_nonneg B)] at h

/-- One retained shoulder controls the deficit throughout its core. -/
theorem one_sub_softUnionMask_le_core {ι X : Type*} (S : Finset ι) (ρ : ι → X → ℝ) (x : X)
    {A L C : ℝ} (hA : 0 ≤ A) (hL : 0 < L) {h : ι} (hh : h ∈ S) (hρ : ρ h x ≤ C * L) :
    1 - softUnionMask S (fun j y => A * Real.exp (-(ρ j y / L))) x ≤
      Real.exp (-(A * Real.exp (-C))) := by
  have hsmall : ρ h x / L ≤ C := (div_le_iff₀ hL).mpr hρ
  have hb : A * Real.exp (-C) ≤ A * Real.exp (-(ρ h x / L)) :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hsmall)) hA
  have hs := Finset.single_le_sum (f := fun j => A * Real.exp (-(ρ j x / L)))
    (fun j _ => mul_nonneg hA (Real.exp_nonneg _)) hh
  simp only [softUnionMask, sub_sub_cancel]
  exact Real.exp_le_exp.mpr (neg_le_neg (hb.trans hs))

/-- The logarithmic buffer in the collar compensates for the number of
    shoulders when estimating the mask in the exterior. -/
theorem softUnionMask_le_exterior {ι X : Type*} (S : Finset ι) (ρ : ι → X → ℝ) (x : X)
    {A L c : ℝ} {N : ℕ} (hA : 0 ≤ A) (hcard : S.card ≤ N)
    (hρ : ∀ j ∈ S, c * A + Real.log (2 + A * (N : ℝ)) ≤ ρ j x / L) :
    softUnionMask S (fun j y => A * Real.exp (-(ρ j y / L))) x ≤ Real.exp (-c * A) := by
  let b : ℝ := 2 + A * (N : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hterm (j : ι) (hj : j ∈ S) :
      A * Real.exp (-(ρ j x / L)) ≤ A * (Real.exp (-c * A) / b) := by
    apply mul_le_mul_of_nonneg_left _ hA
    have h := Real.exp_le_exp.mpr (neg_le_neg (hρ j hj))
    change Real.exp (-(ρ j x / L)) ≤ Real.exp (-(c * A + Real.log b)) at h
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log b), Real.exp_log hb] at h
    simpa only [neg_mul, div_eq_mul_inv] using h
  calc
    _ ≤ ∑ j ∈ S, A * Real.exp (-(ρ j x / L)) := softUnionMask_le_sum S _ x
    _ ≤ ∑ _ ∈ S, A * (Real.exp (-c * A) / b) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * (A * (Real.exp (-c * A) / b)) := by simp [nsmul_eq_mul]
    _ ≤ (N : ℝ) * (A * (Real.exp (-c * A) / b)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ = ((N : ℝ) * A / b) * Real.exp (-c * A) := by ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_nonneg _) ((div_le_one hb).mpr (by dsimp [b]; nlinarith))

/-- The logarithmic derivative bound for a finite soft union follows from
    the corresponding bound for each shoulder. It introduces no cardinality
    factor and applies to any differentiable coordinate path. -/
theorem hasDerivAt_softUnionMask_with_bound {ι : Type*} (S : Finset ι) (b : ι → ℝ → ℝ)
    {d : ι → ℝ} {x K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ j ∈ S, HasDerivAt (b j) (d j) x)
    (hbound : ∀ j ∈ S, |d j| ≤ K * b j x) :
    ∃ v, HasDerivAt (softUnionMask S b) v x ∧ |v| ≤ K * softUnionMask S b x := by
  have hs : HasDerivAt (fun y => ∑ j ∈ S, b j y) (∑ j ∈ S, d j) x := by
    classical
    clear hbound
    induction S using Finset.induction_on with
    | empty => simpa using hasDerivAt_const x (0 : ℝ)
    | insert j S hj ih =>
      simpa only [Finset.sum_insert hj] using
        (hd j (Finset.mem_insert_self j S)).add (ih (fun k hk => hd k (Finset.mem_insert_of_mem hk)))
  let B := ∑ j ∈ S, b j x
  let D := ∑ j ∈ S, d j
  have hv : HasDerivAt (softUnionMask S b) (Real.exp (-B) * D) x := by
    unfold softUnionMask
    convert (hs.neg.exp).const_sub 1 using 1
    change Real.exp (-B) * D = -(Real.exp (-B) * -D)
    ring
  refine ⟨_, hv, ?_⟩
  have hD : |D| ≤ K * B := calc
    _ ≤ ∑ j ∈ S, |d j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ S, K * b j x := Finset.sum_le_sum hbound
    _ = _ := (Finset.mul_sum ..).symm
  have hB : Real.exp (-B) * B ≤ 1 - Real.exp (-B) := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp B) (Real.exp_nonneg (-B))
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at h
    linarith
  calc
    _ = Real.exp (-B) * |D| := by rw [abs_mul, abs_of_nonneg (Real.exp_nonneg _)]
    _ ≤ Real.exp (-B) * (K * B) := mul_le_mul_of_nonneg_left hD (Real.exp_nonneg _)
    _ = K * (Real.exp (-B) * B) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hB hK

theorem contDiff_softUnionMask {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Finset ι) (b : ι → X → ℝ) (hb : ∀ i ∈ S, ContDiff ℝ ∞ (b i)) :
    ContDiff ℝ ∞ (softUnionMask S b) := by
  have hsum : ContDiff ℝ ∞ (fun x => ∑ i ∈ S, b i x) := ContDiff.sum hb
  exact contDiff_const.sub (Real.contDiff_exp.comp hsum.neg)

/-- The spatial derivative of the exponential soft union is bounded by the
    same relative derivative constant as each shoulder. -/
theorem abs_fderiv_softUnionMask_exp_le {ι X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Finset ι) (ρ : ι → X → ℝ) (x v : X) {A L B : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hB : 0 ≤ B)
    (hρ : ∀ i ∈ S, ContDiff ℝ ∞ (ρ i)) (hρv : ∀ i ∈ S, |fderiv ℝ (ρ i) x v| ≤ B) :
    let b (i : ι) (y : X) := A * Real.exp (-(ρ i y / L))
    |fderiv ℝ (softUnionMask S b) x v| ≤ (B / L) * softUnionMask S b x := by
  intro b
  let curve (t : ℝ) := x + t • v
  have hx : curve 0 = x := by simp [curve]
  have hcurve : HasDerivAt curve v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x)
  let d (i : ι) := fderiv ℝ (ρ i) x v
  let e (i : ι) := -(d i / L) * b i x
  have hderiv (i : ι) (hi : i ∈ S) : HasDerivAt (b i ∘ curve) (e i) 0 := by
    have hρx := ((hρ i hi).differentiable (by simp) (curve 0)).hasFDerivAt.comp_hasDerivAt 0 hcurve
    have hd : HasDerivAt (ρ i ∘ curve) (d i) 0 := by simpa only [hx, d] using hρx
    convert (((hd.div_const L).neg.exp).const_mul A) using 1
    change -(d i / L) * (A * Real.exp (-(ρ i x / L))) =
      A * (Real.exp (-(ρ i (curve 0) / L)) * -(d i / L))
    rw [hx]
    ring
  have hb₀ (i : ι) : 0 ≤ b i x := mul_nonneg hA (Real.exp_nonneg _)
  have hbound (i : ι) (hi : i ∈ S) : |e i| ≤ (B / L) * (b i ∘ curve) 0 := by
    change |-(d i / L) * b i x| ≤ (B / L) * b i (curve 0)
    rw [hx, abs_mul, abs_neg, abs_div, abs_of_pos hL, abs_of_nonneg (hb₀ i)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hρv i hi) hL.le) (hb₀ i)
  obtain ⟨dS, hdS, hS⟩ := hasDerivAt_softUnionMask_with_bound S (fun i => b i ∘ curve)
    (div_nonneg hB hL.le) hderiv hbound
  have hb (i : ι) (hi : i ∈ S) : ContDiff ℝ ∞ (b i) :=
    contDiff_const.mul (Real.contDiff_exp.comp (((hρ i hi).div_const L).neg))
  have hcd := contDiff_softUnionMask S b hb
  have hfr := ((hcd.differentiable (by simp) (curve 0)).hasFDerivAt.comp_hasDerivAt 0 hcurve)
  have hder : HasDerivAt (softUnionMask S (fun i => b i ∘ curve)) (fderiv ℝ (softUnionMask S b) x v) 0 := by
    simpa only [hx] using hfr
  rw [hder.unique hdS]
  change |dS| ≤ (B / L) * softUnionMask S b x
  have h : |dS| ≤ (B / L) * softUnionMask S b (curve 0) := hS
  rwa [hx] at h

noncomputable def softUnionAntiWick {ι X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (S : Finset ι) (b : ι → X → ℝ)
    (hb : ∀ j ∈ S, Measurable (b j)) (hpos : ∀ j ∈ S, ∀ x, 0 ≤ b j x) : H →L[ℂ] H :=
  antiWick V (softUnionMask S b) (measurable_softUnionMask S b hb) fun x => by
    have h := softUnionMask_bounds S b x (fun j hj => hpos j hj x)
    rw [abs_of_nonneg h.1]
    exact h.2

/-- The soft-union core estimate and a frame leakage bound give an operator
    retention estimate with the same exponential buffer for any finite hull. -/
theorem norm_softUnionAntiWick_compl_comp_le {ι X H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (S : Finset ι) (ρ : ι → X → ℝ)
    {A L C σ : ℝ} (hA : 0 ≤ A) (hL : 0 < L) (hρm : ∀ j ∈ S, Measurable (ρ j))
    (T : H →L[ℂ] H) (hT : ‖T‖ ≤ 1) {core : Set X} (hcore : MeasurableSet core)
    (hρ : ∀ x ∈ core, ∃ j ∈ S, ρ j x ≤ C * L)
    (hleak : ∀ f : H, (∫ x in coreᶜ, ‖V (T f) x‖ ^ 2 ∂μ) ≤ σ ^ 2 * ‖f‖ ^ 2) :
    let b (j : ι) (x : X) := A * Real.exp (-(ρ j x / L))
    let hb : ∀ j ∈ S, Measurable (b j) := fun j hj =>
      measurable_const.mul (Real.continuous_exp.measurable.comp (((hρm j hj).div_const L).neg))
    let hpos : ∀ j ∈ S, ∀ x, 0 ≤ b j x := fun _ _ _ => mul_nonneg hA (Real.exp_nonneg _)
    ‖((1 : H →L[ℂ] H) - softUnionAntiWick V S b hb hpos).comp T‖ ≤
      Real.sqrt (Real.exp (-(A * Real.exp (-C))) ^ 2 + σ ^ 2) := by
  intro b hb hpos
  apply norm_antiWick_compl_comp_le_of_core_tail V (measurable_softUnionMask S b hb) _
    (fun x => (softUnionMask_bounds S b x (fun j hj => hpos j hj x)).1) T hT hcore _ hleak
  intro x hx
  obtain ⟨j, hj, hjx⟩ := hρ x hx
  exact one_sub_softUnionMask_le_core S ρ x hA hL hj hjx

end NavierStokes
