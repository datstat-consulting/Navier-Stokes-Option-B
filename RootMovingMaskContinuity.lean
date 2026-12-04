import RootChannelVelocity

open Filter MeasureTheory
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

set_option maxHeartbeats 450000 in
/-- Pointwise continuous, uniformly bounded symbols act continuously on a
    continuous (L^2) path under anti-Wick analysis and synthesis. -/
theorem continuous_antiWick_apply_of_pointwise_continuous
    {T X H : Type*} [TopologicalSpace T] [FirstCountableTopology T] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (a : T → X → ℝ)
    (hm : ∀ t, Measurable (a t)) (hb : ∀ t x, |a t x| ≤ 1)
    (hc : ∀ x, Continuous (fun t => a t x)) {u : T → H} (hu : Continuous u) :
    Continuous (fun t => antiWick V (a t) (hm t) (hb t) (u t)) := by
  rw [continuous_iff_continuousAt]
  intro τ
  let Q (t : T) := antiWick V (a t) (hm t) (hb t)
  let g := V (u τ)
  let d (t : T) (x : X) := (a t x - a τ x) ^ 2 * ‖g x‖ ^ 2
  have hg : Integrable (fun x => ‖g x‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hmD (t : T) : AEStronglyMeasurable (d t) μ :=
    (((hm t).sub (hm τ)).pow_const 2).aestronglyMeasurable.mul hg.aestronglyMeasurable
  have hDle (t : T) (x : X) : ‖d t x‖ ≤ 4 * ‖g x‖ ^ 2 := by
    have hdiff : |a t x - a τ x| ≤ 2 := (abs_sub _ _).trans (by linarith [hb t x, hb τ x])
    rw [show ‖d t x‖ = (a t x - a τ x) ^ 2 * ‖g x‖ ^ 2 from
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    nlinarith only [pow_le_pow_left₀ (abs_nonneg (a t x - a τ x)) hdiff 2, sq_abs (a t x - a τ x)]
  have hlim (x : X) : Tendsto (fun t => d t x) (𝓝 τ) (𝓝 0) := by
    have h : Continuous (fun t => d t x) :=
      (((hc x).sub continuous_const).pow 2).mul continuous_const
    simpa only [d, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using h.tendsto τ
  have hInt : Tendsto (fun t => ∫ x, d t x ∂μ) (𝓝 τ) (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_filter_of_dominated_convergence (l := 𝓝 τ) (F := d) (f := fun _ => (0 : ℝ))
        (fun x => 4 * ‖g x‖ ^ 2) (Eventually.of_forall hmD)
        (Eventually.of_forall fun t => Eventually.of_forall (hDle t)) (hg.const_mul 4)
        (Eventually.of_forall hlim))
  have hSqrt : Tendsto (fun t => Real.sqrt (∫ x, d t x ∂μ)) (𝓝 τ) (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hInt
  have hU : Tendsto (fun t => ‖u t - u τ‖) (𝓝 τ) (𝓝 0) := by
    simpa only [sub_self, norm_zero] using (((hu.tendsto τ).sub (tendsto_const_nhds (x := u τ))).norm)
  have hBound : Tendsto (fun t => ‖u t - u τ‖ + Real.sqrt (∫ x, d t x ∂μ)) (𝓝 τ) (𝓝 0) := by
    simpa only [zero_add] using hU.add hSqrt
  change Tendsto (fun t => Q t (u t)) (𝓝 τ) (𝓝 (Q τ (u τ)))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hBound
  refine Eventually.of_forall fun t => ?_
  have hMoved : ‖Q t (u t) - Q t (u τ)‖ ≤ ‖u t - u τ‖ := by
    rw [← map_sub]
    exact norm_antiWick_apply_le V (hm t) (hb t) (u t - u τ)
  have hFixed : ‖Q t (u τ) - Q τ (u τ)‖ ≤ Real.sqrt (∫ x, d t x ∂μ) :=
    Real.le_sqrt_of_sq_le (norm_sq_antiWick_sub_apply_le V (hm τ) (hm t) (hb τ) (hb t) (u τ))
  have hTriangle := dist_triangle (Q t (u t)) (Q t (u τ)) (Q τ (u τ))
  simp only [dist_eq_norm] at hTriangle
  exact hTriangle.trans (add_le_add hMoved hFixed)

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 500000 in
/-- The actual finite shell mask varies continuously in the physical
    packet norm when the symbols are continuous at each phase point. -/
theorem continuous_finiteRootVelocity_of_pointwise_continuous
    {T ι : Type*} [TopologicalSpace T] [FirstCountableTopology T] (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : T → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (ha₁ : ∀ t j z, |a t j z| ≤ 1)
    (hCont : ∀ j ∈ I, ∀ z, Continuous (fun t => a t j z)) {u : T → Packet} (hu : Continuous u) :
    Continuous (fun t => finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u t)) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  let B (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  let F (t : T) (i : Fin 3) := finiteRootChannel I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (C (u t) i)
  have hCoord (i : Fin 3) : Continuous (fun t => C (u t) i) :=
    (continuous_apply i).comp (P.continuous.comp (C.continuous.comp hu))
  have hTerm (i : Fin 3) (j : ι) (hj : j ∈ I) :
      Continuous (fun t => B j
        (shortTimeAntiWick (ψ j) (hψ j) (a t j) (ha t j) (ha₁ t j) (B j (C (u t) i)))) :=
    (B j).continuous.comp (continuous_antiWick_apply_of_pointwise_continuous
      (shortTimeFourierIsometry (ψ j) (hψ j)) (fun t => a t j) (fun t => ha t j) (fun t => ha₁ t j)
      (hCont j hj) ((B j).continuous.comp (hCoord i)))
  have hF : Continuous F := continuous_pi fun i => continuous_finset_sum _ (hTerm i)
  exact C.symm.continuous.comp (P.symm.continuous.comp hF)

#print axioms continuous_antiWick_apply_of_pointwise_continuous
#print axioms continuous_finiteRootVelocity_of_pointwise_continuous

end NavierStokes
