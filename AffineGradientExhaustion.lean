import AffineCutoffExhaustion
import AffineGradientLimit
import AffineAncientEnergy

/-!
# Removal of the spatial cutoff from the gradient identity

The expanding cutoff is eventually one near each spatial point, and its
derivative is uniformly bounded. The localized velocity and its derivative
then converge in the two spatial `L²` factors of the closed gradient graph.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
private abbrev radius (n : ℕ) : ℝ := (↑(n + 1) : ℝ)

/-- The cutoff of radius `n + 1` in Euclidean coordinates. -/
noncomputable def chartScaledCutoff (χ : Space → ℝ) (n : ℕ) : V → ℝ :=
  scaledCutoff (radius n) χ ∘ chart

private theorem one_le_radius (n : ℕ) : 1 ≤ radius n := by
  exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)

private theorem norm_basis_le_one (i : Fin 3) : ‖basis i‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro j
  by_cases h : j = i <;> simp [basis, Pi.single_apply, h]

private theorem chart_basisFun (i : Fin 3) :
    chart (EuclideanSpace.basisFun (Fin 3) ℝ i) = basis i := by
  rw [EuclideanSpace.basisFun_apply]
  rfl

private theorem norm_chartScaledCutoff_le_one {χ : Space → ℝ} (hχb : ∀ x, |χ x| ≤ 1)
    (n : ℕ) (x : V) : ‖chartScaledCutoff χ n x‖ ≤ 1 := by
  rw [Real.norm_eq_abs]
  exact hχb ((radius n)⁻¹ • chart x)

set_option maxHeartbeats 500000 in
theorem norm_lineDeriv_chartScaledCutoff_le {χ : Space → ℝ} {D : ℝ}
    (hχ : Differentiable ℝ χ) (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D)
    (n : ℕ) (x : V) (i : Fin 3) :
    ‖lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ≤ D := by
  let L : V →L[ℝ] Space := (radius n)⁻¹ • chart.toContinuousLinearMap
  have hf : HasFDerivAt (chartScaledCutoff χ n) ((fderiv ℝ χ (L x)).comp L) x :=
    (hχ (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [hf.differentiableAt.lineDeriv_eq_fderiv, hf.fderiv]
  change ‖fderiv ℝ χ (L x) ((radius n)⁻¹ • chart (EuclideanSpace.basisFun (Fin 3) ℝ i))‖ ≤ D
  have hR := one_le_radius n
  have h₀ : 0 ≤ radius n := zero_le_one.trans hR
  rw [chart_basisFun, map_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h₀)]
  calc
    _ ≤ 1 * ‖fderiv ℝ χ (L x) (basis i)‖ :=
      mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hR) (norm_nonneg _)
    _ ≤ D := by
      rw [one_mul]
      exact ((fderiv ℝ χ (L x)).le_opNorm _).trans
        ((mul_le_of_le_one_right (norm_nonneg _) (norm_basis_le_one i)).trans (hD (L x)))

set_option maxHeartbeats 500000 in
theorem eventually_chartScaledCutoff_eq_one_and_lineDeriv_eq_zero {χ : Space → ℝ}
    (hχone : ∀ y, ‖y‖ ≤ 1 → χ y = 1) (x : V) (i : Fin 3) :
    ∀ᶠ n in atTop, chartScaledCutoff χ n x = 1 ∧
      lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i) = 0 := by
  have hR : Tendsto radius atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  filter_upwards [(tendsto_atTop.mp hR) (‖chart x‖ + 1)] with n hn
  have hlt : ‖chart x‖ < radius n := (lt_add_one _).trans_le hn
  have hnear : ∀ᶠ y in 𝓝 x, ‖chart y‖ < radius n :=
    (isOpen_lt chart.continuous.norm continuous_const).mem_nhds hlt
  have hR₀ : 0 < radius n := zero_lt_one.trans_le (one_le_radius n)
  have hconst : chartScaledCutoff χ n =ᶠ[𝓝 x] fun _ => 1 :=
    hnear.mono fun y hy => scaledCutoff_eq_one_of_norm_le hχone hR₀ hy.le
  have hF : HasFDerivAt (chartScaledCutoff χ n) (0 : V →L[ℝ] ℝ) x :=
    (hasFDerivAt_const (x := x) (c := (1 : ℝ))).congr_of_eventuallyEq hconst
  refine ⟨hconst.eq_of_nhds, ?_⟩
  rw [hF.differentiableAt.lineDeriv_eq_fderiv, hF.fderiv, ContinuousLinearMap.zero_apply]

set_option maxHeartbeats 800000 in
private theorem tendsto_L2_of_expanding_cutoff {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X}
    {u w : Lp E 2 μ} {v : ℕ → Lp E 2 μ} {a b : ℕ → X → ℝ} {D : ℝ}
    (ha : ∀ n x, ‖a n x‖ ≤ 1) (hb : ∀ n x, ‖b n x‖ ≤ D)
    (hplateau : ∀ x, ∀ᶠ n in atTop, a n x = 1 ∧ b n x = 0)
    (hv : ∀ n, ∀ᵐ x ∂μ, v n x = a n x • u x + b n x • w x) :
    Tendsto v atTop (𝓝 u) := by
  have hdiff (n : ℕ) : ∀ᵐ x ∂μ, (v n - u) x = (a n x - 1) • u x + b n x • w x := by
    filter_upwards [Lp.coeFn_sub (v n) u, hv n] with x hsub hx
    change (v n - u) x = v n x - u x at hsub
    rw [hsub, hx, sub_smul, one_smul]
    abel
  let M (x : X) := 2 * (4 * ‖u x‖ ^ 2 + D ^ 2 * ‖w x‖ ^ 2)
  have hM : Integrable M μ := by
    have hiu := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
    have hiw := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    exact (((hiu.const_mul 4).add (hiw.const_mul (D ^ 2))).const_mul 2)
  have hlim : Tendsto (fun n => ∫ x, ‖(v n - u) x‖ ^ 2 ∂μ) atTop (𝓝 (∫ _ : X, (0 : ℝ) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence M
    · intro n
      exact ((Lp.aestronglyMeasurable (v n - u)).norm.pow 2)
    · exact hM
    · intro n
      filter_upwards [hdiff n] with x hx
      have hbound : ‖(v n - u) x‖ ≤ 2 * ‖u x‖ + D * ‖w x‖ := by
        rw [hx]
        calc
          _ ≤ ‖(a n x - 1) • u x‖ + ‖b n x • w x‖ := norm_add_le _ _
          _ = ‖a n x - 1‖ * ‖u x‖ + ‖b n x‖ * ‖w x‖ := by rw [norm_smul, norm_smul]
          _ ≤ _ := by
            have ha' : ‖a n x - 1‖ ≤ 2 := by
              calc
                _ ≤ ‖a n x‖ + ‖(1 : ℝ)‖ := norm_sub_le _ _
                _ ≤ (1 : ℝ) + 1 := add_le_add (ha n x) (by simp)
                _ = 2 := by norm_num
            exact add_le_add (mul_le_mul_of_nonneg_right ha' (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _))
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      refine (pow_le_pow_left₀ (norm_nonneg _) hbound 2).trans ?_
      dsimp only [M]
      nlinarith [sq_nonneg (2 * ‖u x‖ - D * ‖w x‖)]
    · filter_upwards [ae_all_iff.mpr hdiff] with x hx
      refine tendsto_const_nhds.congr' ((hplateau x).mono fun n hn => ?_)
      change (0 : ℝ) = ‖(v n - u) x‖ ^ 2
      rw [hx n, hn.1, hn.2]
      simp
  have hsq : Tendsto (fun n => ‖v n - u‖ ^ 2) atTop (𝓝 0) := by
    simpa only [integral_sq_norm_lp_eq, integral_zero] using hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hroot := (Real.continuous_sqrt.tendsto 0).comp hsq
  have he : (Real.sqrt ∘ fun n => ‖v n - u‖ ^ 2) = fun n => ‖v n - u‖ :=
    funext fun n => Real.sqrt_sq (norm_nonneg _)
  rw [he, Real.sqrt_zero] at hroot
  exact hroot

set_option maxHeartbeats 800000 in
/-- Coherent derivative identities on growing spatial cutoffs determine the
    uncut distributional gradient. Both cutoff factors are removed in
    spatial `L²` at almost every time. -/
theorem ae_spatialGradient_eq_of_scaledCutoff_identities
    {X F : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) {D : ℝ}
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {u : X → L² F} {G : X → Fin 3 → L² F}
    {velocity : ℕ → X → L² F} {gradient : ℕ → X → Fin 3 → L² F}
    (hvelocity : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂volume,
      velocity n t x = chartScaledCutoff χ n x • u t x)
    (hgradient : ∀ n, ∀ᵐ t ∂μ, ∀ i, ∀ᵐ x ∂volume,
      gradient n t i x = chartScaledCutoff χ n x • G t i x +
        lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • u t x)
    (hderiv : ∀ n, ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (velocity n t)) = Lp.toTemperedDistribution (gradient n t i)) :
    ∀ᵐ t ∂μ, ∀ i, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (Lp.toTemperedDistribution (u t)) = Lp.toTemperedDistribution (G t i) := by
  filter_upwards [ae_all_iff.mpr hvelocity, ae_all_iff.mpr hgradient, ae_all_iff.mpr hderiv]
    with t htU htG htD i
  let δ (n : ℕ) (x : V) := lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hgrad : Tendsto (fun n => gradient n t i) atTop (𝓝 (G t i)) :=
    tendsto_L2_of_expanding_cutoff (w := u t) (a := chartScaledCutoff χ) (b := δ)
      (norm_chartScaledCutoff_le_one hχb) (fun n x => norm_lineDeriv_chartScaledCutoff_le hχ hD n x i)
      (fun x => eventually_chartScaledCutoff_eq_one_and_lineDeriv_eq_zero hχone x i)
      (fun n => htG n i)
  have hvel : Tendsto (fun n => velocity n t) atTop (𝓝 (u t)) := by
    refine tendsto_L2_of_expanding_cutoff (w := u t) (a := chartScaledCutoff χ) (b := fun _ _ => 0)
      (D := 0) (norm_chartScaledCutoff_le_one hχb) (by simp)
      (fun x => (eventually_chartScaledCutoff_eq_one_and_lineDeriv_eq_zero hχone x i).mono
        fun _ hn => ⟨hn.1, rfl⟩) ?_
    simpa only [zero_smul, add_zero] using htU
  exact lineDeriv_eq_of_tendsto_L2 _ hvel hgrad (fun n => htD n i)

/-- The strips `(-n, 0]` exhaust the ancient time half-line. -/
theorem ae_ancient_of_ae_finite_strips {p : ℝ → Prop}
    (h : ∀ n : ℕ, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (-(n : ℝ)) 0), p t) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), p t := by
  have hcover : (⋃ n : ℕ, Ioc (-(n : ℝ)) 0) = Iic 0 := by
    ext t
    constructor
    · intro ht
      obtain ⟨n, hn⟩ := mem_iUnion.mp ht
      exact hn.2
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt (-t)
      exact mem_iUnion.mpr ⟨n, ⟨by linarith, ht⟩⟩
  rw [← hcover, ae_restrict_iUnion_iff]
  exact h

set_option maxHeartbeats 550000 in
/-- A measurable gradient tensor with finite metric dissipation on every
    finite ancient strip has spatial `L²` row representatives almost
    everywhere on the ancient time half-line. -/
theorem exists_ancient_affineGradientRows_of_metric_dissipation
    {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor} {M : ℝ}
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M) (hg : Measurable g)
    (hd : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      Integrable
        (fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
        ((volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t)))) :
    ∃ G : ℝ → Fin 3 → AffinePacketVectorL2,
      ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i, ∀ᵐ x ∂volume,
        G t i x = affineGradientRow i (g (chart x, t)) := by
  classical
  let row (t : ℝ) (i : Fin 3) (x : V) := affineGradientRow i (g (chart x, t))
  have hLp : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i, MemLp (row t i) 2 volume := by
    apply ae_ancient_of_ae_finite_strips
    intro k
    have hk : -(k : ℝ) ≤ 0 := neg_nonpos.mpr (Nat.cast_nonneg k)
    have hbound : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0),
        ‖(F t).toContinuousLinearMap‖ ≤ M :=
      (ae_restrict_mem measurableSet_Ioc).mono fun t ht => hframe t ht.2
    exact ae_memLp_affineGradientRows_of_metric_dissipation hbound hg (hd _ 0 hk le_rfl)
  let G (t : ℝ) (i : Fin 3) : AffinePacketVectorL2 :=
    if h : MemLp (row t i) 2 volume then h.toLp (row t i) else 0
  refine ⟨G, ?_⟩
  filter_upwards [hLp] with t ht i
  have hG : G t i = (ht i).toLp (row t i) := dif_pos (ht i)
  rw [hG]
  exact (ht i).coeFn_toLp

set_option maxHeartbeats 1000000 in
/-- The coherent cutoff limits force a precompact ancient affine orbit
    to vanish. Spatial exhaustion supplies the full energy inequality
    and the uncut distributional gradient used by rigidity. -/
theorem ancient_zero_of_affine_scaledCutoff_limits
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} {u : ℝ → AffinePacketVectorL2} {W : Velocity}
    {g : Spacetime → SpatialGradientTensor}
    {F : ℝ → Space ≃L[ℝ] Space} {ν M D : ℝ} {B : ℝ → ℝ → ℝ}
    {velocity : ℕ → ℝ → AffinePacketVectorL2} {gradient : ℕ → ℝ → Fin 3 → AffinePacketVectorL2}
    {endpoint : ∀ n : ℕ, ℝ → Lp V 2 ((volume : Measure Space).restrict (tsupport (scaledCutoff (radius n) χ)))}
    {localTensor : ∀ (s t : ℝ) (n : ℕ),
      Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (scaledCutoff (radius n) χ) s t)}
    (hν : 0 < ν) (hχ : ContDiff ℝ ∞ χ)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hu : Measurable u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hg : Measurable g)
    (hvelocity : ∀ n, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ᵐ x ∂volume,
      velocity n t x = chartScaledCutoff χ n x • u t x)
    (hgradient : ∀ n, ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i, ∀ᵐ x ∂volume,
      gradient n t i x = chartScaledCutoff χ n x • affineGradientRow i (g (chart x, t)) +
        lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • u t x)
    (hderiv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n, ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t), ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (velocity n r)) = Lp.toTemperedDistribution (gradient n r i))
    (hd : Measurable fun z : Spacetime =>
      ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2)
    (htrace : ∀ n t, t ≤ 0 → ∀ᵐ x ∂(volume : Measure Space).restrict (tsupport (scaledCutoff (radius n) χ)),
      chart (endpoint n t x) = scaledCutoff (radius n) χ x • W (x, t))
    (hlocalTensor : ∀ s t n, s ≤ t → t ≤ 0 →
      ∀ᵐ z ∂affineCutoffCylinderMeasure (scaledCutoff (radius n) χ) s t,
        localTensor s t n z = scaledCutoff (radius n) χ z.1 • g z)
    (hlocalEnergy : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n,
      let ψ := scaledCutoff (radius n) χ
      let dG (z : Spacetime) :=
        ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (localTensor s t n z)‖ ^ 2
      Integrable dG (affineCutoffCylinderMeasure ψ s t) ∧
        (∫ x in tsupport ψ, affineOneFormEnergy (F t) (chart (endpoint n t x))) +
          ν * (∫ z, dG z ∂affineCutoffCylinderMeasure ψ s t) ≤
        (∫ x in tsupport ψ, affineOneFormEnergy (F s) (chart (endpoint n s x))) +
          (2 * ((radius n)⁻¹ * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  obtain ⟨c, C, hc, _, hpoint⟩ := exists_affineOneFormEnergy_bounds M
  have henergy (r : ℝ) (hr : r ≤ 0) : Integrable (fun x => affineOneFormEnergy (F r) (W (x, r))) volume :=
    (integrable_and_bounds_affineOneFormEnergy_of_snapshot
      (e := F r) (w := fun x => W (x, r)) (u := u r) hc.le
      (fun v => hpoint (F r) v (hframe r hr).1 (hframe r hr).2) (hW r hr)).1
  let density (z : Spacetime) := ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2
  let energy (r : ℝ) := ∫ x, affineOneFormEnergy (F r) (W (x, r))
  have hbalance (s t : ℝ) (hst : s ≤ t) (ht : t ≤ 0) :
      let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t))
      Integrable density μ ∧ energy t + ν * (∫ z, density z ∂μ) ≤ energy s := by
    have hs := hst.trans ht
    exact integrable_and_affine_energy_balance_of_scaledCutoff_limits
      (a := s) (b := t) (F := F) (g := g) (B := B s t)
      (w₀ := fun n => endpoint n s) (w₁ := fun n => endpoint n t) (G := localTensor s t)
      hν hχ.continuous hχb hχone (henergy s hs) (henergy t ht) hd
      (fun n => htrace n s hs) (fun n => htrace n t ht)
      (fun n => hlocalTensor s t n hst ht) (hlocalEnergy s t hst ht)
  obtain ⟨G, hrow⟩ := exists_ancient_affineGradientRows_of_metric_dissipation
    (fun t ht => (hframe t ht).1) hg (fun s t hst ht => (hbalance s t hst ht).1)
  have hcutRows (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i, ∀ᵐ x ∂volume,
      gradient n t i x = chartScaledCutoff χ n x • G t i x +
        lineDeriv ℝ (chartScaledCutoff χ n) x (EuclideanSpace.basisFun (Fin 3) ℝ i) • u t x := by
    filter_upwards [hgradient n, hrow] with t hn hr i
    filter_upwards [hn i, hr i] with x hx hy
    rw [hx, hy]
  have hfullDerivative : ∀ᵐ t ∂(volume : Measure ℝ).restrict (Iic 0), ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (u t)) = Lp.toTemperedDistribution (G t i) := by
    refine ae_spatialGradient_eq_of_scaledCutoff_identities (hχ.differentiable (by simp))
      hD hχb hχone hvelocity hcutRows ?_
    intro n
    apply ae_ancient_of_ae_finite_strips
    intro k
    exact hderiv (-(k : ℝ)) 0 (neg_nonpos.mpr (Nat.cast_nonneg k)) le_rfl n
  exact ancient_zero_of_affine_metric_energy hν hframe hu hcompact hW hfullDerivative hrow hbalance

end NavierStokes
