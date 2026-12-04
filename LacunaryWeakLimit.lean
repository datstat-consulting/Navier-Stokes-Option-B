import LacunaryCompactness
import OptionB

/-!
# Passage of the convection pairing to the strong local limit

On a compact root cylinder, the components of the metric and derivatives
of a fixed smooth test form bounded coefficients of the quadratic term.
Strong local `L²` convergence controls this pairing even when those
coefficients vary with the affine chart.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

section WeightedProduct

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

noncomputable def weightedL2ProductIntegral (a : X → ℝ) (f g : Lp ℝ 2 μ) : ℝ :=
  ∫ t, a t * (f t * g t) ∂μ

private theorem memLp_abs_real (f : Lp ℝ 2 μ) : MemLp (fun t => |f t|) 2 μ := by
  simpa only [Real.norm_eq_abs] using (Lp.memLp f).norm

private theorem integrable_weightedL2Product (a : X → ℝ) (f g : Lp ℝ 2 μ) {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ t ∂μ, |a t| ≤ C) :
    Integrable (fun t => a t * (f t * g t)) μ := by
  have hprod := (memLp_abs_real f).integrable_mul (memLp_abs_real g)
  refine (hprod.const_mul C).mono' (ha.mul ((Lp.aestronglyMeasurable f).mul (Lp.aestronglyMeasurable g))) ?_
  filter_upwards [hC] with t ht
  simpa only [Real.norm_eq_abs, abs_mul, Pi.mul_apply] using
    mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg (f t)) (abs_nonneg (g t)))

private noncomputable def weightedL2ProductAddHom (a : X → ℝ) {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ t ∂μ, |a t| ≤ C) :
    Lp ℝ 2 μ →+ (Lp ℝ 2 μ →+ ℝ) where
  toFun f :=
    { toFun := weightedL2ProductIntegral a f
      map_zero' := by
        unfold weightedL2ProductIntegral
        trans ∫ _ : X, (0 : ℝ) ∂μ
        · apply integral_congr_ae
          filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with t ht
          change (0 : Lp ℝ 2 μ) t = 0 at ht
          simp only [ht, mul_zero]
        · simp only [integral_zero]
      map_add' := by
        intro g h
        unfold weightedL2ProductIntegral
        rw [← integral_add (integrable_weightedL2Product a f g ha hC)
          (integrable_weightedL2Product a f h ha hC)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add g h] with t ht
        change (g + h) t = g t + h t at ht
        rw [ht, mul_add, mul_add] }
  map_zero' := by
    ext g
    change weightedL2ProductIntegral a 0 g = 0
    unfold weightedL2ProductIntegral
    trans ∫ _ : X, (0 : ℝ) ∂μ
    · apply integral_congr_ae
      filter_upwards [Lp.coeFn_zero (E := ℝ) (p := 2) (μ := μ)] with t ht
      change (0 : Lp ℝ 2 μ) t = 0 at ht
      simp only [ht, zero_mul, mul_zero]
    · simp only [integral_zero]
  map_add' := by
    intro f g
    ext h
    change weightedL2ProductIntegral a (f + g) h =
      weightedL2ProductIntegral a f h + weightedL2ProductIntegral a g h
    unfold weightedL2ProductIntegral
    rw [← integral_add (integrable_weightedL2Product a f h ha hC)
      (integrable_weightedL2Product a g h ha hC)]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add f g] with t ht
    change (f + g) t = f t + g t at ht
    rw [ht, add_mul, mul_add]

/-- A bounded coefficient pairs two `L²` fields by the product of their
    strong norms. -/
theorem abs_weightedL2ProductIntegral_le (a : X → ℝ) (f g : Lp ℝ 2 μ) {C : ℝ} (hC₀ : 0 ≤ C)
    (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ t ∂μ, |a t| ≤ C) :
    |weightedL2ProductIntegral a f g| ≤ C * ‖f‖ * ‖g‖ := by
  have hi := integrable_weightedL2Product a f g ha hC
  have hprod := (memLp_abs_real f).integrable_mul (memLp_abs_real g)
  have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all μ fun t => abs_nonneg (f t)) (ae_of_all μ fun t => abs_nonneg (g t))
    (by simpa using memLp_abs_real f) (by simpa using memLp_abs_real g)
  simp only [Real.rpow_two, ← Real.sqrt_eq_rpow, ← Real.norm_eq_abs, integral_sq_norm_lp_eq,
    Real.sqrt_sq (norm_nonneg f), Real.sqrt_sq (norm_nonneg g)] at hcs
  calc
    _ ≤ ∫ t, |a t * (f t * g t)| ∂μ := by
      simpa only [weightedL2ProductIntegral, Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := μ) (fun t => a t * (f t * g t)))
    _ ≤ ∫ t, C * (|f t| * |g t|) ∂μ := by
      refine integral_mono_ae hi.norm (hprod.const_mul C) ?_
      filter_upwards [hC] with t ht
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_right ht (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = C * ∫ t, |f t| * |g t| ∂μ := integral_const_mul _ _
    _ ≤ C * (‖f‖ * ‖g‖) := mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using hcs) hC₀
    _ = _ := (mul_assoc _ _ _).symm

set_option maxHeartbeats 650000 in
/-- The weak quadratic pairing is stable under strong `L²` changes of
    each input and uniform changes of its coefficient. -/
theorem abs_weightedL2ProductIntegral_sub_le (a b : X → ℝ) (f f' g g' : Lp ℝ 2 μ)
    {C D : ℝ} (hC₀ : 0 ≤ C) (hD₀ : 0 ≤ D) (ha : AEStronglyMeasurable a μ) (hb : AEStronglyMeasurable b μ)
    (hC : ∀ᵐ t ∂μ, |a t| ≤ C) (hD : ∀ᵐ t ∂μ, |a t - b t| ≤ D) :
    |weightedL2ProductIntegral a f g - weightedL2ProductIntegral b f' g'| ≤
      C * ‖f - f'‖ * ‖g‖ + C * ‖f'‖ * ‖g - g'‖ + D * ‖f'‖ * ‖g'‖ := by
  have hboundB : ∀ᵐ t ∂μ, |b t| ≤ C + D := by
    filter_upwards [hC, hD] with t ht htd
    rw [show b t = a t + -(a t - b t) by ring]
    exact (abs_add_le _ _).trans (add_le_add ht (by simpa only [abs_neg] using htd))
  let d₁ (t : X) := a t * ((f - f') t * g t)
  let d₂ (t : X) := a t * (f' t * (g - g') t)
  let d₃ (t : X) := (a t - b t) * (f' t * g' t)
  have hi₁ : Integrable d₁ μ := integrable_weightedL2Product a (f - f') g ha hC
  have hi₂ : Integrable d₂ μ := integrable_weightedL2Product a f' (g - g') ha hC
  have hi₃ : Integrable d₃ μ := integrable_weightedL2Product (a - b) f' g' (ha.sub hb) hD
  have heq : weightedL2ProductIntegral a f g - weightedL2ProductIntegral b f' g' =
      (∫ t, d₁ t ∂μ) + (∫ t, d₂ t ∂μ) + (∫ t, d₃ t ∂μ) := calc
    _ = ∫ t, a t * (f t * g t) - b t * (f' t * g' t) ∂μ :=
      (integral_sub (integrable_weightedL2Product a f g ha hC) (integrable_weightedL2Product b f' g' hb hboundB)).symm
    _ = ∫ t, (d₁ t + d₂ t) + d₃ t ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_sub f f', Lp.coeFn_sub g g'] with t ht ht'
      change (f - f') t = f t - f' t at ht
      change (g - g') t = g t - g' t at ht'
      dsimp only [d₁, d₂, d₃]
      rw [ht, ht']
      ring
    _ = _ := (integral_add (hi₁.add hi₂) hi₃).trans (congrArg (fun x => x + ∫ t, d₃ t ∂μ) (integral_add hi₁ hi₂))
  rw [heq]
  calc
    _ ≤ (|∫ t, d₁ t ∂μ| + |∫ t, d₂ t ∂μ|) + |∫ t, d₃ t ∂μ| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := add_le_add (add_le_add
      (abs_weightedL2ProductIntegral_le a (f - f') g hC₀ ha hC)
      (abs_weightedL2ProductIntegral_le a f' (g - g') hC₀ ha hC))
      (abs_weightedL2ProductIntegral_le (a - b) f' g' hD₀ (ha.sub hb) hD)

/-- Strong local `L²` convergence passes a weighted product to the limit.
    The weights may vary with the affine chart. -/
theorem tendsto_weightedL2ProductIntegral (a : ℕ → X → ℝ) (b : X → ℝ)
    (f g : ℕ → Lp ℝ 2 μ) (F G : Lp ℝ 2 μ) (hf : Tendsto f atTop (𝓝 F)) (hg : Tendsto g atTop (𝓝 G))
    (ha : ∀ n, AEStronglyMeasurable (a n) μ) (hb : AEStronglyMeasurable b μ)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ n, ∀ᵐ t ∂μ, |a n t| ≤ C)
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n) (hD : ∀ n, ∀ᵐ t ∂μ, |a n t - b t| ≤ D n)
    (hDlim : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => weightedL2ProductIntegral (a n) (f n) (g n)) atTop (𝓝 (weightedL2ProductIntegral b F G)) := by
  have hf₀ : Tendsto (fun n => ‖f n - F‖) atTop (𝓝 0) := by
    simpa using (hf.sub (tendsto_const_nhds (x := F))).norm
  have hg₀ : Tendsto (fun n => ‖g n - G‖) atTop (𝓝 0) := by
    simpa using (hg.sub (tendsto_const_nhds (x := G))).norm
  have hsum : Tendsto (fun n => C * ‖f n - F‖ * ‖g n‖ + C * ‖F‖ * ‖g n - G‖ + D n * ‖F‖ * ‖G‖)
      atTop (𝓝 0) := by
    simpa only [mul_zero, zero_mul, zero_add] using
      (((hf₀.const_mul C).mul hg.norm).add (hg₀.const_mul (C * ‖F‖))).add ((hDlim.mul_const ‖F‖).mul_const ‖G‖)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun n => by simpa only [Real.norm_eq_abs] using
      abs_weightedL2ProductIntegral_sub_le (a n) b (f n) F (g n) G hC₀ (hD₀ n) (ha n) hb (hC n) (hD n)) hsum

end WeightedProduct

section ConvectionPairing

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private noncomputable def velocityComponentLp (i : Fin 3) : Lp Space 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).compLpL 2 μ

/-- The quadratic convection term tested against a matrix of bounded
    coefficients. The matrix can include the inverse affine metric and
    spatial derivatives of the test field. -/
noncomputable def localConvectionPairing (b : X → Fin 3 → Fin 3 → ℝ) (u : Lp Space 2 μ) : ℝ :=
  ∫ t, ∑ i : Fin 3, ∑ j : Fin 3, b t i j * (u t i * u t j) ∂μ

private theorem localConvectionPairing_eq_sum (b : X → Fin 3 → Fin 3 → ℝ) (u : Lp Space 2 μ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    (hbound : ∀ i j, ∃ C : ℝ, ∀ᵐ t ∂μ, |b t i j| ≤ C) :
    localConvectionPairing b u = ∑ i : Fin 3, ∑ j : Fin 3,
      weightedL2ProductIntegral (fun t => b t i j) (velocityComponentLp i u) (velocityComponentLp j u) := by
  have hcomp (i : Fin 3) : ∀ᵐ t ∂μ, velocityComponentLp i u t = u t i :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).coeFn_compLpL u
  have hprod (i j : Fin 3) :
      (fun t => b t i j * (velocityComponentLp i u t * velocityComponentLp j u t)) =ᶠ[ae μ]
        fun t => b t i j * (u t i * u t j) := by
    filter_upwards [hcomp i, hcomp j] with t h₁ h₂
    rw [h₁, h₂]
  have hint (i j : Fin 3) : Integrable (fun t => b t i j * (u t i * u t j)) μ := by
    obtain ⟨C, hC⟩ := hbound i j
    exact (integrable_weightedL2Product (fun t => b t i j) (velocityComponentLp i u) (velocityComponentLp j u)
      (hb i j) hC).congr (hprod i j)
  unfold localConvectionPairing
  rw [integral_finset_sum _ (fun i _ => integrable_finset_sum _ (fun j _ => hint i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finset_sum _ (fun j _ => hint i j)]
  exact Finset.sum_congr rfl fun j _ => integral_congr_ae (hprod i j).symm

private noncomputable def localConvectionComponentAddHom (a : X → ℝ) {C : ℝ}
    (ha : AEStronglyMeasurable a μ) (hC : ∀ᵐ t ∂μ, |a t| ≤ C) (i j : Fin 3) :
    Lp Space 2 μ →+ (Lp Space 2 μ →+ ℝ) where
  toFun u := (weightedL2ProductAddHom a ha hC (velocityComponentLp i u)).comp
    (velocityComponentLp j).toAddMonoidHom
  map_zero' := by
    ext w
    change weightedL2ProductAddHom a ha hC (velocityComponentLp i 0) (velocityComponentLp j w) = 0
    rw [map_zero, map_zero] <;> rfl
  map_add' := by
    intro u v
    ext w
    change weightedL2ProductAddHom a ha hC (velocityComponentLp i (u + v)) (velocityComponentLp j w) =
      weightedL2ProductAddHom a ha hC (velocityComponentLp i u) (velocityComponentLp j w) +
        weightedL2ProductAddHom a ha hC (velocityComponentLp i v) (velocityComponentLp j w)
    rw [map_add, map_add] <;> rfl

/-- The tested convection term is additive in each velocity slot on a
    cylinder where the coefficients of the test are bounded. -/
noncomputable def localConvectionAddHom (b : X → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    {C : ℝ} (hbound : ∀ i j, ∀ᵐ t ∂μ, |b t i j| ≤ C) : Lp Space 2 μ →+ (Lp Space 2 μ →+ ℝ) :=
  ∑ i : Fin 3, ∑ j : Fin 3, localConvectionComponentAddHom (fun t => b t i j) (hb i j) (hbound i j) i j

theorem localConvectionAddHom_diagonal (b : X → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    {C : ℝ} (hbound : ∀ i j, ∀ᵐ t ∂μ, |b t i j| ≤ C) (u : Lp Space 2 μ) :
    localConvectionAddHom b hb hbound u u = localConvectionPairing b u := by
  let eval : (Lp Space 2 μ →+ (Lp Space 2 μ →+ ℝ)) →+ ℝ :=
    { toFun := fun B => B u u
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  change eval (localConvectionAddHom b hb hbound) = localConvectionPairing b u
  rw [localConvectionPairing_eq_sum b u hb (fun i j => ⟨C, hbound i j⟩), localConvectionAddHom, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_sum] <;> rfl

/-- Each mixed convection pairing is controlled by the product of the
    two cylinder norms. -/
theorem abs_localConvectionAddHom_le (b : X → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ i j, AEStronglyMeasurable (fun t => b t i j) μ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ i j, ∀ᵐ t ∂μ, |b t i j| ≤ C)
    (u v : Lp Space 2 μ) :
    |localConvectionAddHom b hb hbound u v| ≤ (9 * C) * ‖u‖ * ‖v‖ := by
  have hcomponent (i : Fin 3) (w : Lp Space 2 μ) : ‖velocityComponentLp i w‖ ≤ ‖w‖ := by
    let P : Space →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hP : ‖P‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mp le_rfl i
    exact ((velocityComponentLp i).le_of_opNorm_le (P.norm_compLpL_le.trans hP) w).trans_eq (one_mul _)
  let eval : (Lp Space 2 μ →+ (Lp Space 2 μ →+ ℝ)) →+ ℝ :=
    { toFun := fun B => B u v
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  let f (i j : Fin 3) := weightedL2ProductIntegral (fun t => b t i j)
    (velocityComponentLp i u) (velocityComponentLp j v)
  have heq : eval (localConvectionAddHom b hb hbound) = ∑ i, ∑ j, f i j := by
    rw [localConvectionAddHom, map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_sum] <;> rfl
  change |eval (localConvectionAddHom b hb hbound)| ≤ _
  rw [heq]
  have hterm (i j : Fin 3) : |f i j| ≤ C * ‖u‖ * ‖v‖ := by
    refine (abs_weightedL2ProductIntegral_le _ _ _ hC (hb i j) (hbound i j)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hcomponent i u) hC) (hcomponent j v)
      (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))
  calc
    _ ≤ ∑ i : Fin 3, |∑ j : Fin 3, f i j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, C * ‖u‖ * ‖v‖ :=
      Finset.sum_le_sum fun i _ =>
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hterm i j)
    _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]; ring

set_option maxHeartbeats 650000 in
/-- Strong local convergence of velocity passes the quadratic convection
    term to the limit when the affine test coefficients converge uniformly
    on the cylinder. -/
theorem tendsto_localConvectionPairing (b : ℕ → X → Fin 3 → Fin 3 → ℝ) (bLimit : X → Fin 3 → Fin 3 → ℝ)
    (u : ℕ → Lp Space 2 μ) (U : Lp Space 2 μ) (hu : Tendsto u atTop (𝓝 U))
    (hb : ∀ n i j, AEStronglyMeasurable (fun t => b n t i j) μ)
    (hbLimit : ∀ i j, AEStronglyMeasurable (fun t => bLimit t i j) μ)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ n i j, ∀ᵐ t ∂μ, |b n t i j| ≤ C)
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n) (hD : ∀ n i j, ∀ᵐ t ∂μ, |b n t i j - bLimit t i j| ≤ D n)
    (hDlim : Tendsto D atTop (𝓝 0)) :
    Tendsto (fun n => localConvectionPairing (b n) (u n)) atTop (𝓝 (localConvectionPairing bLimit U)) := by
  have hval (n : ℕ) := localConvectionPairing_eq_sum (b n) (u n) (hb n) (fun i j => ⟨C, hC n i j⟩)
  have hlimit := localConvectionPairing_eq_sum bLimit U hbLimit fun i j => by
    refine ⟨C + D 0, ?_⟩
    filter_upwards [hC 0 i j, hD 0 i j] with t ht htd
    rw [show bLimit t i j = b 0 t i j + -(b 0 t i j - bLimit t i j) by ring]
    exact (abs_add_le _ _).trans (add_le_add ht (by simpa only [abs_neg] using htd))
  simp only [hval, hlimit]
  apply tendsto_finset_sum
  intro i _
  apply tendsto_finset_sum
  intro j _
  exact tendsto_weightedL2ProductIntegral (fun n t => b n t i j) (fun t => bLimit t i j)
    (fun n => velocityComponentLp i (u n)) (fun n => velocityComponentLp j (u n))
    (velocityComponentLp i U) (velocityComponentLp j U)
    (((velocityComponentLp i).continuous.tendsto U).comp hu) (((velocityComponentLp j).continuous.tendsto U).comp hu)
    (fun n => hb n i j) (hbLimit i j) hC₀ (fun n => hC n i j) D hD₀ (fun n => hD n i j) hDlim

/-- A weak momentum pairing passes to the limit once its linear test,
    quadratic coefficients, and scalar residual have their prescribed
    limits. -/
theorem local_weak_momentum_pairing_eq_zero_of_strongL2
    (b : ℕ → X → Fin 3 → Fin 3 → ℝ) (bLimit : X → Fin 3 → Fin 3 → ℝ)
    (u : ℕ → Lp Space 2 μ) (U : Lp Space 2 μ) (hu : Tendsto u atTop (𝓝 U))
    (linear : ℕ → Lp Space 2 μ →L[ℝ] ℝ) (linearLimit : Lp Space 2 μ →L[ℝ] ℝ)
    (hlinear : Tendsto linear atTop (𝓝 linearLimit))
    (hb : ∀ n i j, AEStronglyMeasurable (fun t => b n t i j) μ)
    (hbLimit : ∀ i j, AEStronglyMeasurable (fun t => bLimit t i j) μ)
    {C : ℝ} (hC₀ : 0 ≤ C) (hC : ∀ n i j, ∀ᵐ t ∂μ, |b n t i j| ≤ C)
    (D : ℕ → ℝ) (hD₀ : ∀ n, 0 ≤ D n) (hD : ∀ n i j, ∀ᵐ t ∂μ, |b n t i j - bLimit t i j| ≤ D n)
    (hDlim : Tendsto D atTop (𝓝 0))
    (residual : ℕ → ℝ) (hr : Tendsto residual atTop (𝓝 0))
    (heq : ∀ᶠ n in atTop, linear n (u n) + localConvectionPairing (b n) (u n) = residual n) :
    linearLimit U + localConvectionPairing bLimit U = 0 := by
  have hApply : Continuous (fun x : (Lp Space 2 μ →L[ℝ] ℝ) × Lp Space 2 μ => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have hlin : Tendsto (fun n => linear n (u n)) atTop (𝓝 (linearLimit U)) :=
    (hApply.tendsto (linearLimit, U)).comp (hlinear.prodMk_nhds hu)
  exact tendsto_nhds_unique_of_eventuallyEq
    (hlin.add (tendsto_localConvectionPairing b bLimit u U hu hb hbLimit hC₀ hC D hD₀ hD hDlim)) hr heq

end ConvectionPairing

/-- The diagonal subsequence passes every bounded quadratic test on every
    fixed root cylinder. The choice of subsequence uses the velocity
    fields alone, before any coefficients of a test are chosen. -/
theorem exists_diagonal_localConvection_limits {X : ℕ → Type*} [∀ k, MeasurableSpace (X k)]
    (μ : (k : ℕ) → Measure (X k)) (u : ℕ → (k : ℕ) → Lp Space 2 (μ k))
    (hlocal : ∀ k (s : ℕ → ℕ), StrictMono s → ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ W : Lp Space 2 (μ k),
      Tendsto (fun n => u (s (p n)) k) atTop (𝓝 W)) :
    ∃ (φ : ℕ → ℕ) (W : (k : ℕ) → Lp Space 2 (μ k)), StrictMono φ ∧
      (∀ k, Tendsto (fun n => u (φ n) k) atTop (𝓝 (W k))) ∧
      ∀ (k : ℕ) (b : ℕ → X k → Fin 3 → Fin 3 → ℝ) (bLimit : X k → Fin 3 → Fin 3 → ℝ),
        (∀ n i j, AEStronglyMeasurable (fun t => b n t i j) (μ k)) →
        (∀ i j, AEStronglyMeasurable (fun t => bLimit t i j) (μ k)) →
        ∀ {C : ℝ}, 0 ≤ C → (∀ n i j, ∀ᵐ t ∂(μ k), |b n t i j| ≤ C) →
        ∀ (D : ℕ → ℝ), (∀ n, 0 ≤ D n) → (∀ n i j, ∀ᵐ t ∂(μ k), |b n t i j - bLimit t i j| ≤ D n) →
        Tendsto D atTop (𝓝 0) →
        Tendsto (fun n => localConvectionPairing (b (φ n)) (u (φ n) k)) atTop (𝓝 (localConvectionPairing bLimit (W k))) := by
  obtain ⟨φ, hφ, W, hW⟩ := exists_diagonal_subsequence_of_local_limits u hlocal
  refine ⟨φ, W, hφ, hW, ?_⟩
  intro k b bLimit hb hbLimit C hC₀ hC D hD₀ hD hDlim
  exact tendsto_localConvectionPairing (fun n => b (φ n)) bLimit (fun n => u (φ n) k) (W k) (hW k)
    (fun n => hb (φ n)) hbLimit hC₀ (fun n => hC (φ n)) (fun n => D (φ n)) (fun n => hD₀ (φ n))
    (fun n => hD (φ n)) (hDlim.comp hφ.tendsto_atTop)

end NavierStokes
