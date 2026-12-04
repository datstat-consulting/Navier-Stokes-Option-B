import PeriodicAffineSmoothInputSourceSplit

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local instance : IsScalarTower ℝ ℂ PhysicalPeriodicSource := IsScalarTower.restrictScalars ℝ ℂ _

private theorem memLp_physicalSource_apply
    (A : PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource) (hA : ∀ g, ‖A g‖ ≤ ‖g‖)
    {r s : ℝ} {G : ℝ → PhysicalPeriodicSource} (hG : MemLp G 2 (ownershipTimeMeasure r s)) :
    MemLp (fun t => A (G t)) 2 (ownershipTimeMeasure r s) :=
  hG.norm.mono' (A.continuous.comp_aestronglyMeasurable hG.aestronglyMeasurable)
    (Eventually.of_forall fun t => hA (G t))

private theorem SolvesOn.integrable_physicalSource_pairing
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hs : s < T)
    {G : ℝ → PhysicalPeriodicSource} (hG : MemLp G 2 (ownershipTimeMeasure r s)) :
    IntegrableOn (fun t => (⟪G t, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) (Ioc r s) := by
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  have hF : MemLp F 2 (ownershipTimeMeasure r s) := hu.memLp_physicalPeriodicSource hr hs
  have h : Integrable (fun t => ⟪G t, F t⟫_ℂ) (ownershipTimeMeasure r s) := by
    refine (L2.integrable_inner (𝕜 := ℂ) (hG.toLp G) (hF.toLp F)).congr ?_
    filter_upwards [hG.coeFn_toLp, hF.coeFn_toLp] with t hg hf
    rw [hg, hf]
  exact h.re

set_option maxHeartbeats 3600000 in
/-- A contractive source multiplier with a uniform slice bound pays its
    exact work using dissipation on the same physical interval. -/
theorem SolvesOn.abs_integral_scaled_sourceMultiplier_le_dissipation
    {T ν r s origin C amp k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hC : 0 ≤ C) (hamp : 0 ≤ amp) (hk : 0 < k)
    (A : PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource) (hA : ∀ g, ‖A g‖ ≤ ‖g‖)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (g : ℝ → PhysicalPeriodicSource)
    (hcap : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s), ‖w t‖ ≤ amp)
    (hpoint : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖A (g t)‖ ^ 2 ≤ C * ‖w t‖ ^ 2) (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    MemLp G 2 (ownershipTimeMeasure r s) →
      ν * |∫ t in Ioc r s, (⟪A (G t), F t⟫_ℂ).re| ≤
        (k * (scale : ℝ) * amp * Real.sqrt C) * (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro F G hG
  have hpos : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  let cap := k * (scale : ℝ) * amp * Real.sqrt C
  have hFnorm : IntegrableOn (fun t => ‖F t‖) (Ioc r s) :=
    ((hu.memLp_physicalPeriodicSource hr hs).integrable (by norm_num)).norm
  have hWork := hu.integrable_physicalSource_pairing hr hs (memLp_physicalSource_apply A hA hG)
  have hBound (x : ℝ) (hx : x ∈ Ioc r s) : ‖A (G x)‖ ≤ cap := by
    let τ := normalizedTime scale origin x
    have hτ : τ ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s) :=
      ⟨normalizedTime_monotone scale origin hx.1.le, normalizedTime_monotone scale origin hx.2⟩
    have hRead : ‖A (G x)‖ = k * ((scale : ℝ) ^ 2 * ‖A (g τ)‖) := by
      change ‖A (k • ((((scale : ℝ) : ℂ) ^ 2) • g τ))‖ = _
      simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul, norm_smul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpos]
      change ‖(k : ℂ)‖ * _ = _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk]
    have hSq : ‖A (G x)‖ ^ 2 ≤ cap ^ 2 := by
      rw [hRead]
      calc
        _ = (k ^ 2 * (scale : ℝ) ^ 2) * ((scale : ℝ) ^ 2 * ‖A (g τ)‖ ^ 2) := by ring
        _ ≤ (k ^ 2 * (scale : ℝ) ^ 2) * (C * ‖w τ‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hpoint τ hτ) (by positivity)
        _ ≤ (k ^ 2 * (scale : ℝ) ^ 2) * (C * amp ^ 2) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hcap τ hτ) 2) hC) (by positivity)
        _ = _ := by simp only [cap, mul_pow, Real.sq_sqrt hC]; ring
    exact (sq_le_sq₀ (norm_nonneg _) (by dsimp only [cap]; positivity)).mp hSq
  have hAbs : |∫ t in Ioc r s, (⟪A (G t), F t⟫_ℂ).re| ≤ cap * ∫ t in Ioc r s, ‖F t‖ := by
    calc
      _ ≤ ∫ t in Ioc r s, |(⟪A (G t), F t⟫_ℂ).re| := abs_integral_le_integral_abs
      _ ≤ ∫ t in Ioc r s, cap * ‖F t‖ := by
        apply integral_mono_ae hWork.abs (hFnorm.const_mul cap)
        filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc r s) from measurableSet_Ioc)] with t ht
        exact ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _))
      _ = _ := integral_const_mul _ _
  have hD := hu.integral_norm_physicalPeriodicSource_eq_dissipation hν hr hrs hs cell
  change (∫ t in Ioc r s, ‖F t‖) = _ at hD
  rw [hD] at hAbs
  exact (mul_le_mul_of_nonneg_left hAbs hν.le).trans_eq (by
    dsimp only [cap]
    field_simp [hν.ne'] <;> ring)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- The signed work removed by the smooth input gate is paid by the
    small and large input bounds on the same full canonical source. -/
theorem SolvesOn.abs_integral_smoothInput_sourceError_le_dissipation
    {T ν r s origin M R C₁ C₂ amp k : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hM : 0 < M)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hamp : 0 ≤ amp) (hk : 0 < k)
    (a : WaveVector → ℝ) (ha : ∀ q, a q ∈ Icc (0 : ℝ) 1)
    (hcore : ∀ q, q ≠ 0 → 4 * M ≤ frequencyMagnitude q → frequencyMagnitude q ≤ R → a q = 1)
    {W : Type*} [NormedAddCommGroup W] (w : ℝ → W) (g : ℝ → PhysicalPeriodicSource)
    (hcap : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s), ‖w t‖ ≤ amp)
    (hLarge : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalLargeInputSet R) (g t)‖ ^ 2 ≤ C₁ * ‖w t‖ ^ 2)
    (hSmall : ∀ t ∈ Icc (normalizedTime scale origin r) (normalizedTime scale origin s),
      (scale : ℝ) ^ 2 * ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) (g t)‖ ^ 2 ≤ C₂ * ‖w t‖ ^ 2)
    (cell : Space) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let G (t : ℝ) := k • ((((scale : ℝ) : ℂ) ^ 2) • g (normalizedTime scale origin t))
    let GRet (t : ℝ) := physicalSourceRealMultiplier (retainedInputPairWeight a)
      (retainedInputPairWeight_mem_Icc ha) (G t)
    ∀ hG : MemLp G 2 (ownershipTimeMeasure r s),
      (∃ hRet : MemLp GRet 2 (ownershipTimeMeasure r s), ‖hRet.toLp GRet‖ ≤ ‖hG.toLp G‖) ∧
      ν * |(∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, (⟪GRet t, F t⟫_ℂ).re| ≤
        (k * (scale : ℝ) * amp * (Real.sqrt C₁ + Real.sqrt C₂)) *
          (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro F G GRet hG
  let ret := physicalSourceRealMultiplier (retainedInputPairWeight a) (retainedInputPairWeight_mem_Icc ha)
  let large := physicalSourceRealMultiplier (retainedInputLargeTailWeight a R)
    (fun z => (retainedInputTailWeights_mem_Icc ha R z).1)
  let small := physicalSourceRealMultiplier (retainedInputSmallTailWeight a R)
    (fun z => (retainedInputTailWeights_mem_Icc ha R z).2)
  have hsplit (f : PhysicalPeriodicSource) : f = ret f + large f + small f ∧ ‖ret f‖ ≤ ‖f‖ ∧
      ‖large f‖ ≤ ‖cutoffL2 (measurableSet_physicalLargeInputSet R) f‖ ∧
      ‖small f‖ ≤ ‖cutoffL2 (measurableSet_physicalSmallInputSet (4 * M)) f‖ :=
    physicalSource_smoothInputGate_eq_retained_add_tails hM ha hcore f
  have hRet := memLp_physicalSource_apply ret (fun f => (hsplit f).2.1) hG
  refine ⟨⟨hRet, ?_⟩, ?_⟩
  · rw [Lp.norm_toLp, Lp.norm_toLp]
    exact ENNReal.toReal_mono hG.eLpNorm_lt_top.ne
      (eLpNorm_mono_ae (Eventually.of_forall fun t => (hsplit (G t)).2.1))
  have hL (f : PhysicalPeriodicSource) : ‖large f‖ ≤ ‖f‖ :=
    (hsplit f).2.2.1.trans (norm_cutoffL2_le _ _)
  have hS (f : PhysicalPeriodicSource) : ‖small f‖ ≤ ‖f‖ :=
    (hsplit f).2.2.2.trans (norm_cutoffL2_le _ _)
  have hPayL := hu.abs_integral_scaled_sourceMultiplier_le_dissipation hν hr hrs hs scale hscale hC₁ hamp hk large hL
    w g hcap (fun t ht => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hsplit (g t)).2.2.1 2) (sq_nonneg _)).trans (hLarge t ht)) cell hG
  have hPayS := hu.abs_integral_scaled_sourceMultiplier_le_dissipation hν hr hrs hs scale hscale hC₂ hamp hk small hS
    w g hcap (fun t ht => (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (hsplit (g t)).2.2.2 2) (sq_nonneg _)).trans (hSmall t ht)) cell hG
  let rWork (t : ℝ) := (⟪ret (G t), F t⟫_ℂ).re
  let lWork (t : ℝ) := (⟪large (G t), F t⟫_ℂ).re
  let sWork (t : ℝ) := (⟪small (G t), F t⟫_ℂ).re
  have hrWork : IntegrableOn rWork (Ioc r s) := hu.integrable_physicalSource_pairing hr hs hRet
  have hlWork : IntegrableOn lWork (Ioc r s) := hu.integrable_physicalSource_pairing hr hs
    (memLp_physicalSource_apply large hL hG)
  have hsWork : IntegrableOn sWork (Ioc r s) := hu.integrable_physicalSource_pairing hr hs
    (memLp_physicalSource_apply small hS hG)
  have hEq (t : ℝ) : (⟪G t, F t⟫_ℂ).re = rWork t + lWork t + sWork t := by
    have h := congrArg (fun f : PhysicalPeriodicSource => (⟪f, F t⟫_ℂ).re) (hsplit (G t)).1
    simpa only [rWork, lWork, sWork, inner_add_left, Complex.add_re] using h
  have hWork : (∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, rWork t =
      (∫ t in Ioc r s, lWork t) + ∫ t in Ioc r s, sWork t := by
    simp_rw [hEq]
    have hFirstTwo : IntegrableOn (fun t => rWork t + lWork t) (Ioc r s) := hrWork.add hlWork
    rw [integral_add hFirstTwo hsWork, integral_add hrWork hlWork]
    ring
  change ν * |(∫ t in Ioc r s, (⟪G t, F t⟫_ℂ).re) - ∫ t in Ioc r s, rWork t| ≤ _
  rw [hWork]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) hν.le).trans ?_
  rw [mul_add]
  exact (add_le_add hPayL hPayS).trans_eq (by ring)

#print axioms SolvesOn.abs_integral_scaled_sourceMultiplier_le_dissipation
#print axioms SolvesOn.abs_integral_smoothInput_sourceError_le_dissipation

end NavierStokes
