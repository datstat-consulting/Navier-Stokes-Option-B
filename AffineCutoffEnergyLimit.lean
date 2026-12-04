import AffineCutoffEnergyBalance
import AffineResidualBridge
import AffineStripCutoffGradient

/-!
# Passage of the smooth cutoff energy balance to the cylinder limit

At a fixed cutoff, the weak limit retains the boundary budget. Spatial
exhaustion is applied after the fixed-cutoff limits.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

private theorem continuous_snapshot {W : Velocity} (hW : Continuous W) (t : ℝ) :
    Continuous (fun x => W (x, t)) := hW.comp (continuous_id.prodMk continuous_const)

set_option maxHeartbeats 1300000 in
/-- A signed energy inequality with represented physical gradients passes
    through the continuous endpoint slices and weak cutoff gradient limits. -/
theorem affineCutoffEnergy_le_of_signed_balances_weak_gradient_limit_of_rep
    {χ : Space → ℝ} {a b ν M B : ℝ} {F : ℕ → ℝ → Space ≃L[ℝ] Space}
    {limF : ℝ → Space ≃L[ℝ] Space} {W R : ℕ → Velocity}
    {w₀ w₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2 ((volume : Measure Space).restrict (tsupport χ))}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hab : a ≤ b) (hν : 0 < ν) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW₀ : ∀ n, Continuous (fun x : Space => W n (x, a)))
    (hW₁ : ∀ n, Continuous (fun x : Space => W n (x, b)))
    (grad : ℕ → Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b))
    (hgradRep : ∀ n, (fun z => grad n z) =ᵐ[affineCutoffCylinderMeasure χ a b]
      fun z => χ z.1 • spatialGradientTensor (spatialFDeriv (W n) z))
    (hInv : ∀ n, ContinuousOn (fun t => (F n t).symm.toContinuousLinearMap) (Icc a b))
    (hFM : ∀ n t, t ∈ Icc a b → ‖(F n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(F n t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFM : ∀ t ∈ Icc a b, ‖(limF t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFc : ContinuousOn (fun t => (limF t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ‖(F n t).toContinuousLinearMap - (limF t).toContinuousLinearMap‖ < ε)
    (htrace₀ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc (hW₀ n)) atTop (𝓝 w₀))
    (htrace₁ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc (hW₁ n)) atTop (𝓝 w₁))
    (hgrad : ∀ z, Tendsto (fun n => ⟪z, grad n⟫_ℝ) atTop (𝓝 ⟪z, G⟫_ℝ))
    (hres : Tendsto (fun n => ∫ t in a..b, ∫ x,
      χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0))
    (hSigned : ∀ᶠ n in atTop, affineCutoffEnergy χ (F n) (W n) b + ν *
      (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F n t) (W n) (x, t)) ≤
        affineCutoffEnergy χ (F n) (W n) a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) + B) :
    let μ := affineCutoffCylinderMeasure χ a b
    let d (z : Spacetime) := ‖affineGradientTensorOperator (limF z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
    Integrable d μ ∧
      (∫ x in tsupport χ, affineOneFormEnergy (limF b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ x))) +
          ν * (∫ z, d z ∂μ) ≤
        (∫ x in tsupport χ, affineOneFormEnergy (limF a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ x))) + B := by
  intro μ d
  let J := Icc a b
  let μt := (volume : Measure ℝ).restrict (Ioc a b)
  have hμ : Measure.QuasiMeasurePreserving Prod.snd μ μt := Measure.quasiMeasurePreserving_snd
  have ht' : ∀ᵐ r ∂μt, r ∈ J := (ae_restrict_mem measurableSet_Ioc).mono fun _ hr => Ioc_subset_Icc_self hr
  have ht : ∀ᵐ z ∂μ, z.2 ∈ J := hμ.tendsto_ae.eventually ht'
  have hMeas {f : ℝ → Space →L[ℝ] Space} (hf : ContinuousOn f J) :
      AEStronglyMeasurable (fun z : Spacetime => f z.2) μ :=
    ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc).comp_quasiMeasurePreserving hμ
  have htime (t : ℝ) (h : t ∈ J) :
      Tendsto (fun n => (F n t).toContinuousLinearMap) atTop (𝓝 (limF t).toContinuousLinearMap) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    exact (hframes ε hε).mono fun _ hn => by simpa only [dist_eq_norm] using hn t h
  have hinvLim (t : ℝ) (h : t ∈ J) :
      Tendsto (fun n => (F n t).symm.toContinuousLinearMap) atTop (𝓝 (limF t).symm.toContinuousLinearMap) := by
    have hInv_eq (e : Space ≃L[ℝ] Space) :
        Ring.inverse e.toContinuousLinearMap = e.symm.toContinuousLinearMap := Ring.inverse_unit e.toUnit
    have hi := (NormedRing.inverse_continuousAt (limF t).toUnit).tendsto.comp (htime t h)
    change Tendsto (fun n => Ring.inverse (F n t).toContinuousLinearMap) atTop
      (𝓝 (Ring.inverse (limF t).toContinuousLinearMap)) at hi
    simpa only [hInv_eq] using hi
  let initial (n : ℕ) := affineCutoffEnergy χ (F n) (W n) a
  let terminal (n : ℕ) := affineCutoffEnergy χ (F n) (W n) b
  let E₀ := ∫ x in tsupport χ, affineOneFormEnergy (limF a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ x))
  let E₁ := ∫ x in tsupport χ, affineOneFormEnergy (limF b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ x))
  let work (n : ℕ) := ∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))
  have ha : a ∈ J := ⟨le_rfl, hab⟩
  have hb : b ∈ J := ⟨hab, le_rfl⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0 a ha).1
  have h₀ : Tendsto (fun n => initial n + B) atTop (𝓝 (E₀ + B)) :=
    (tendsto_affineCutoffEnergy_of_snapshotLp hχ.continuous hχc hW₀ (hinvLim a ha) htrace₀).add_const B
  have h₁ : Tendsto terminal atTop (𝓝 E₁) :=
    tendsto_affineCutoffEnergy_of_snapshotLp hχ.continuous hχc hW₁ (hinvLim b hb) htrace₁
  have hbalance : ∀ᶠ n in atTop, terminal n + ν *
      (∫ z, ‖affineGradientTensorOperator (F n z.2).symm.toContinuousLinearMap (grad n z)‖ ^ 2 ∂μ) ≤
        (initial n + B) + work n := by
    filter_upwards [hSigned] with n hn
    rw [(affineCutoffDissipation_eq_integral_metricGradient_of_rep hab (hgradRep n) (hInv n)).2] at hn
    change terminal n + ν *
      (∫ z, ‖affineGradientTensorOperator (F n z.2).symm.toContinuousLinearMap (grad n z)‖ ^ 2 ∂μ) ≤
        initial n + work n + B at hn
    simpa only [add_right_comm] using hn
  change Integrable d μ ∧ E₁ + ν * (∫ z, d z ∂μ) ≤ E₀ + B
  exact affineCylinder_energy_balance_of_weak_gradient (μ := μ)
    (e := fun n z => F n z.2) (f := fun z => limF z.2) (v := grad) (w := G)
    (initial := fun n => initial n + B) (terminal := terminal) (error := work)
    hM hν (fun n => hMeas (hInv n)) (hMeas hlimFc) (fun n => ht.mono fun _ hz => (hFM n _ hz).1)
    (fun n => ht.mono fun _ hz => (hFM n _ hz).2) (ht.mono fun _ hz => hlimFM _ hz)
    (fun ε hε => (hframes ε hε).mono fun _ h => ht.mono fun _ hz => h _ hz)
    hgrad h₀ h₁ hres hbalance

set_option maxHeartbeats 650000 in
/-- An actual signed energy inequality on each smooth approximating strip
    passes through the strong endpoint traces and weak cutoff gradients. -/
theorem affineCutoffEnergy_le_of_signed_balances_weak_gradient_limit
    {χ : Space → ℝ} {a b ν M B : ℝ} {F : ℕ → ℝ → Space ≃L[ℝ] Space}
    {limF : ℝ → Space ≃L[ℝ] Space} {W R : ℕ → Velocity}
    {w₀ w₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2 ((volume : Measure Space).restrict (tsupport χ))}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hab : a ≤ b) (hν : 0 < ν) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ∀ n, ContDiff ℝ ∞ (W n))
    (hInv : ∀ n, ContinuousOn (fun t => (F n t).symm.toContinuousLinearMap) (Icc a b))
    (hFM : ∀ n t, t ∈ Icc a b → ‖(F n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(F n t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFM : ∀ t ∈ Icc a b, ‖(limF t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFc : ContinuousOn (fun t => (limF t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ‖(F n t).toContinuousLinearMap - (limF t).toContinuousLinearMap‖ < ε)
    (htrace₀ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous a)) atTop (𝓝 w₀))
    (htrace₁ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous b)) atTop (𝓝 w₁))
    (hgrad : ∀ z, Tendsto (fun n => ⟪z, affineCutoffGradientLp hχ.continuous hχc (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, G⟫_ℝ))
    (hres : Tendsto (fun n => ∫ t in a..b, ∫ x,
      χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0))
    (hSigned : ∀ᶠ n in atTop, affineCutoffEnergy χ (F n) (W n) b + ν *
      (∫ t in a..b, ∫ x, χ x ^ 2 * affineOneFormDissipation (F n t) (W n) (x, t)) ≤
        affineCutoffEnergy χ (F n) (W n) a +
        (∫ t in a..b, ∫ x, χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) + B) :
    let μ := affineCutoffCylinderMeasure χ a b
    let d (z : Spacetime) := ‖affineGradientTensorOperator (limF z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
    Integrable d μ ∧
      (∫ x in tsupport χ, affineOneFormEnergy (limF b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ x))) +
          ν * (∫ z, d z ∂μ) ≤
        (∫ x in tsupport χ, affineOneFormEnergy (limF a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ x))) + B :=
  affineCutoffEnergy_le_of_signed_balances_weak_gradient_limit_of_rep hab hν hχ hχc
    (fun n => continuous_snapshot (hW n).continuous a) (fun n => continuous_snapshot (hW n).continuous b)
    (fun n => affineCutoffGradientLp hχ.continuous hχc (hW n) a b)
    (fun n => ae_affineCutoffGradientLp_eq hχ.continuous hχc (hW n) a b)
    hInv hFM hlimFM hlimFc hframes htrace₀ htrace₁ hgrad hres hSigned

set_option maxHeartbeats 1100000 in
/-- Smooth affine equations give the signed cutoff balances required for
    the weak-gradient limit. -/
theorem affineCutoffEnergy_le_of_smooth_weak_gradient_limit
    {χ : Space → ℝ} {a b ν γ M B : ℝ} {F : ℕ → ℝ → Space ≃L[ℝ] Space}
    {F' : ℕ → ℝ → Space →L[ℝ] Space} {limF : ℝ → Space ≃L[ℝ] Space}
    {W v R : ℕ → Velocity} {p : ℕ → Pressure}
    {w₀ w₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2 ((volume : Measure Space).restrict (tsupport χ))}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hab : a ≤ b) (hν : 0 < ν) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hF : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (F' n t) (Icc a b) t)
    (hFM : ∀ n t, t ∈ Icc a b → ‖(F n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(F n t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFM : ∀ t ∈ Icc a b, ‖(limF t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFc : ContinuousOn (fun t => (limF t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ‖(F n t).toContinuousLinearMap - (limF t).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ∈ Icc a b → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ∈ Icc a b → ∀ x,
      spatialDivergence (fun y => affineSharp (F n t) (W n (y, t))) x = 0)
    (hEq : ∀ n t, t ∈ Icc a b → ∀ x, HasDerivWithinAt (fun r => W n (x, r))
      (spatialTranspose (F' n t) (spatialTranspose (F n t).symm.toContinuousLinearMap (W n (x, t))) +
        (ν • affineDiffusion (F n t) (W n) (x, t) - spatialFDeriv (W n) (x, t) (v n (x, t)) -
          γ • spatialPressureGradient (p n) (x, t) + R n (x, t))) (Icc a b) t)
    (htrace₀ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous a)) atTop (𝓝 w₀))
    (htrace₁ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous b)) atTop (𝓝 w₁))
    (hgrad : ∀ z, Tendsto (fun n => ⟪z, affineCutoffGradientLp hχ.continuous hχc (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, G⟫_ℝ))
    (hres : Tendsto (fun n => ∫ t in a..b, ∫ x,
      χ x ^ 2 * dotVelocity (affineSharp (F n t) (W n (x, t))) (R n (x, t))) atTop (𝓝 0))
    (hbd : ∀ᶠ n in atTop, (∫ t in a..b, ∫ x,
      affineCutoffBoundaryWork χ (F n) (W n) (v n) (p n) ν γ (x, t)) ≤ B) :
    let μ := affineCutoffCylinderMeasure χ a b
    let d (z : Spacetime) := ‖affineGradientTensorOperator (limF z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
    Integrable d μ ∧
      (∫ x in tsupport χ, affineOneFormEnergy (limF b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ x))) +
          ν * (∫ z, d z ∂μ) ≤
        (∫ x in tsupport χ, affineOneFormEnergy (limF a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ x))) + B := by
  refine affineCutoffEnergy_le_of_signed_balances_weak_gradient_limit hab hν hχ hχc hW
    (fun n t ht => (affineFrame_symm_hasDerivWithinAt (hF n t ht)).continuousWithinAt)
    hFM hlimFM hlimFc hframes htrace₀ htrace₁ hgrad hres ?_
  filter_upwards [hbd] with n hn
  have h := affineCutoffEnergy_balance hab hχ hχc (hW n) (hv n) (hp n) (hR n)
    (hF n) (hdiv n) (hsharp n) (hEq n)
  linarith [h, hn]

set_option maxHeartbeats 1000000 in
/-- At a fixed cutoff, the smooth affine equation gives the limiting metric
    energy inequality from local Sobolev control of the residual, strong
    endpoint traces, weak gradient convergence, and a boundary flux budget. -/
theorem affineCutoffEnergy_le_of_sobolev_residual_limit
    {χ : Space → ℝ} {a b ν γ M B : ℝ} {F : ℕ → ℝ → Space ≃L[ℝ] Space}
    {F' : ℕ → ℝ → Space →L[ℝ] Space} {limF : ℝ → Space ≃L[ℝ] Space}
    {W v R : ℕ → Velocity} {p : ℕ → Pressure}
    {w₀ w₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2 ((volume : Measure Space).restrict (tsupport χ))}
    {G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ a b)}
    (hab : a ≤ b) (hν : 0 < ν) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hW : ∀ n, ContDiff ℝ ∞ (W n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hF : ∀ n t, t ∈ Icc a b →
      HasDerivWithinAt (fun r => (F n r).toContinuousLinearMap) (F' n t) (Icc a b) t)
    (hFM : ∀ n t, t ∈ Icc a b → ‖(F n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(F n t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFM : ∀ t ∈ Icc a b, ‖(limF t).symm.toContinuousLinearMap‖ ≤ M)
    (hlimFc : ContinuousOn (fun t => (limF t).symm.toContinuousLinearMap) (Icc a b))
    (hframes : ∀ ε > 0, ∀ᶠ n in atTop, ∀ t ∈ Icc a b,
      ‖(F n t).toContinuousLinearMap - (limF t).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ∈ Icc a b → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ∈ Icc a b → ∀ x,
      spatialDivergence (fun y => affineSharp (F n t) (W n (y, t))) x = 0)
    (hEq : ∀ n t, t ∈ Icc a b → ∀ x, HasDerivWithinAt (fun r => W n (x, r))
      (spatialTranspose (F' n t) (spatialTranspose (F n t).symm.toContinuousLinearMap (W n (x, t))) +
        (ν • affineDiffusion (F n t) (W n) (x, t) - spatialFDeriv (W n) (x, t) (v n (x, t)) -
          γ • spatialPressureGradient (p n) (x, t) + R n (x, t))) (Icc a b) t)
    (htrace₀ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous a)) atTop (𝓝 w₀))
    (htrace₁ : Tendsto (fun n => affineCutoffSnapshotLp hχ.continuous hχc
      (continuous_snapshot (hW n).continuous b)) atTop (𝓝 w₁))
    (hgrad : ∀ z, Tendsto (fun n => ⟪z, affineCutoffGradientLp hχ.continuous hχc (hW n) a b⟫_ℝ)
      atTop (𝓝 ⟪z, G⟫_ℝ))
    (hSobolev : AffineCutoffSobolevControl χ a b W R)
    (hbd : ∀ᶠ n in atTop, (∫ t in a..b, ∫ x,
      affineCutoffBoundaryWork χ (F n) (W n) (v n) (p n) ν γ (x, t)) ≤ B) :
    let μ := affineCutoffCylinderMeasure χ a b
    let d (z : Spacetime) := ‖affineGradientTensorOperator (limF z.2).symm.toContinuousLinearMap (G z)‖ ^ 2
    Integrable d μ ∧
      (∫ x in tsupport χ, affineOneFormEnergy (limF b) (EuclideanSpace.equiv (Fin 3) ℝ (w₁ x))) +
          ν * (∫ z, d z ∂μ) ≤
        (∫ x in tsupport χ, affineOneFormEnergy (limF a) (EuclideanSpace.equiv (Fin 3) ℝ (w₀ x))) + B := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hFM 0 a ⟨le_rfl, hab⟩).2
  have hInv (n : ℕ) : ContinuousOn (fun t => (F n t).symm.toContinuousLinearMap) (Icc a b) :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF n t ht)).continuousWithinAt
  have hres := hSobolev.tendsto_residualWork_zero hχ hχc hab hM hInv (fun n t ht => (hFM n t ht).2)
  exact affineCutoffEnergy_le_of_smooth_weak_gradient_limit hab hν hχ hχc hW hv hp hR hF hFM
    hlimFM hlimFc hframes hdiv hsharp hEq htrace₀ htrace₁ hgrad hres hbd

end NavierStokes
