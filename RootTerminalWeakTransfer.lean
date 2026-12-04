import LacunaryWeakLimit
import RootMaskedMomentumLedger

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

section WeakTransfer

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
variable {μ : Measure X} {ν : Measure Y} [IsFiniteMeasure μ] [SFinite ν]

local notation "Cylinder" => Lp Space 2 (μ.prod ν)

private theorem tendsto_addedMask_cylinder_of_snapshot_bound
    {I : Set X} (hI : ∀ᵐ t ∂μ, t ∈ I)
    (δ : ℕ → Cylinder) (slice : ℕ → X → Lp Space 2 ν)
    (hmem : ∀ n, MemLp (slice n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, slice n t x = δ n (t, x))
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hqlim : Tendsto q atTop atTop)
    (hbound : ∀ n t, t ∈ I → ‖slice n t‖ ^ 2 ≤ C * (q n)⁻¹) : Tendsto δ atTop (𝓝 0) := by
  have hrate0 (n : ℕ) : 0 ≤ C * (q n)⁻¹ := mul_nonneg hC (inv_nonneg.mpr (hq n).le)
  have hrate : Tendsto (fun n => C * (q n)⁻¹) atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hqlim).const_mul C
  have hsqrt : Tendsto (fun n => Real.sqrt (C * (q n)⁻¹)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hrate
  have hunif : TendstoUniformlyOn slice (fun _ => 0) atTop I := by
    refine Metric.tendstoUniformlyOn_iff.mpr ?_
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hsqrt ε hε] with n hn t ht
    have hnorm : ‖slice n t‖ ≤ Real.sqrt (C * (q n)⁻¹) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (hrate0 n)]
      exact hbound n t ht
    have hsmall : Real.sqrt (C * (q n)⁻¹) < ε := by
      simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] using hn
    simpa only [dist_zero_left, dist_zero_right] using hnorm.trans_lt hsmall
  obtain ⟨z, z₀, hz, hz₀, hlim⟩ := exists_productL2_limit_of_uniform_snapshots hI
    hmem (memLp_const (0 : Lp Space 2 ν))
    (fun n => Lp.aestronglyMeasurable (δ n)) aestronglyMeasurable_const hrep
    (ae_of_all μ fun _ => Lp.coeFn_zero (E := Space) (p := 2) (μ := ν)) hunif
  have heq : z = δ := funext fun n => Lp.ext (hz n)
  have hz₀' : z₀ = 0 := Lp.ext (hz₀.trans (Lp.coeFn_zero (E := Space) (p := 2) (μ := μ.prod ν)).symm)
  simpa only [heq, hz₀'] using hlim

/-- The exact signed terminal update tends to zero against a fixed weak
    momentum test. The reciprocal-scale tube bound supplies the smallness
    of the velocity change on the spacetime cylinder. -/
theorem tendsto_maskedMomentumResidualIncrement_of_snapshot_bound
    {I : Set X} (hI : ∀ᵐ t ∂μ, t ∈ I)
    (v : ℕ → Cylinder) (Q Q' : ℕ → Cylinder →+ Cylinder)
    (slice : ℕ → X → Lp Space 2 ν) (hmem : ∀ n, MemLp (slice n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, slice n t x = (Q' n (v n) - Q n (v n)) (t, x))
    {C : ℝ} (hC : 0 ≤ C) {q : ℕ → ℝ} (hq : ∀ n, 0 < q n) (hqlim : Tendsto q atTop atTop)
    (hbound : ∀ n t, t ∈ I → ‖slice n t‖ ^ 2 ≤ C * (q n)⁻¹)
    (U : Cylinder) (hu : Tendsto (fun n => Q n (v n)) atTop (𝓝 U))
    (linear : ℕ → Cylinder →L[ℝ] ℝ) (linearLimit : Cylinder →L[ℝ] ℝ)
    (hlinear : Tendsto linear atTop (𝓝 linearLimit))
    (b : ℕ → X × Y → Fin 3 → Fin 3 → ℝ) (bLimit : X × Y → Fin 3 → Fin 3 → ℝ)
    (hb : ∀ n i j, AEStronglyMeasurable (fun t => b n t i j) (μ.prod ν))
    (hbLimit : ∀ i j, AEStronglyMeasurable (fun t => bLimit t i j) (μ.prod ν))
    {M : ℝ} (hM : 0 ≤ M) (hcap : ∀ n i j, ∀ᵐ t ∂(μ.prod ν), |b n t i j| ≤ M)
    (d : ℕ → ℝ) (hd : ∀ n, 0 ≤ d n)
    (hdiff : ∀ n i j, ∀ᵐ t ∂(μ.prod ν), |b n t i j - bLimit t i j| ≤ d n)
    (hdlim : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => maskedMomentumResidualIncrement (linear n).toAddMonoidHom
      (localConvectionAddHom (b n) (hb n) (hcap n))
      (Q n (v n)) (Q' n (v n) - Q n (v n))) atTop (𝓝 0) := by
  let B (n : ℕ) := localConvectionAddHom (b n) (hb n) (hcap n)
  change Tendsto (fun n => maskedMomentumResidualIncrement (linear n).toAddMonoidHom
    (B n) (Q n (v n)) (Q' n (v n) - Q n (v n))) atTop (𝓝 0)
  have hsmall := tendsto_addedMask_cylinder_of_snapshot_bound hI
    (fun n => Q' n (v n) - Q n (v n)) slice hmem hrep hC hq hqlim hbound
  have hu' : Tendsto (fun n => Q' n (v n)) atTop (𝓝 U) := by
    simpa only [Pi.add_apply, sub_add_cancel, zero_add] using hsmall.add hu
  have hApply : Continuous (fun x : (Cylinder →L[ℝ] ℝ) × Cylinder => x.1 x.2) :=
    continuous_fst.clm_apply continuous_snd
  have htested (w : ℕ → Cylinder) (hw : Tendsto w atTop (𝓝 U)) :
      Tendsto (fun n => linear n (w n) + localConvectionPairing (b n) (w n)) atTop
        (𝓝 (linearLimit U + localConvectionPairing bLimit U)) :=
    ((hApply.tendsto (linearLimit, U)).comp (hlinear.prodMk_nhds hw)).add
      (tendsto_localConvectionPairing b bLimit w U hw hb hbLimit hM hcap d hd hdiff hdlim)
  have hlim := (htested _ hu').sub (htested _ hu)
  rw [sub_self] at hlim
  refine hlim.congr fun n => ?_
  have heq := maskedMomentumResidual_update (linear n).toAddMonoidHom (Q n) (Q' n) (B n) (v n)
  change linear n (Q' n (v n)) + B n (Q' n (v n)) (Q' n (v n)) =
    linear n (Q n (v n)) + B n (Q n (v n)) (Q n (v n)) +
      maskedMomentumResidualIncrement (linear n).toAddMonoidHom (B n)
        (Q n (v n)) (Q' n (v n) - Q n (v n)) at heq
  have hbdiag (w : Cylinder) : B n w w = localConvectionPairing (b n) w :=
    localConvectionAddHom_diagonal (b n) (hb n) (hcap n) w
  simp only [hbdiag] at heq
  exact sub_eq_iff_eq_add.mpr (heq.trans (add_comm _ _))

end WeakTransfer

end NavierStokes
