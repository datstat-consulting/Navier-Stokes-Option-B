import RootChannelVelocity

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

/-- A square partition controls the total input mass of the finite shell analysis. -/
theorem sum_norm_sq_rootFourierBand_le {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1) (u : Signal) :
    (∑ j ∈ S, ‖rootFourierBand (p j) (hp j) (hb j) u‖ ^ 2) ≤ ‖u‖ ^ 2 := by
  let Wi (j : ι) : Signal := 𝓕 (rootFourierBand (p j) (hp j) (hb j) u)
  let F : Signal := 𝓕 u
  have hi (j : ι) : Integrable (fun ξ => ‖Wi j ξ‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (Wi j))).mp (Lp.memLp (Wi j))
  have hf : Integrable (fun ξ => ‖F ξ‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)
  have hpoint : ∀ᵐ ξ ∂vol, (∑ j ∈ S, ‖Wi j ξ‖ ^ 2) ≤ ‖F ξ‖ ^ 2 := by
    have h := (ae_ball_iff S.finite_toSet.countable).mpr fun j _ =>
      ae_fourier_rootFourierBand (hp j) (hb j) u
    filter_upwards [h] with ξ hξ
    calc
      _ = ∑ j ∈ S, p j ξ ^ 2 * ‖F ξ‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        change ‖Wi j ξ‖ ^ 2 = _
        rw [show Wi j ξ = (p j ξ : ℂ) * F ξ from hξ j hj, norm_mul, mul_pow,
          Complex.norm_real, Real.norm_eq_abs, sq_abs]
      _ ≤ ‖F ξ‖ ^ 2 := by
        rw [← Finset.sum_mul]
        exact mul_le_of_le_one_left (sq_nonneg _) (hpartition ξ)
  calc
    _ = ∑ j ∈ S, ∫ ξ, ‖Wi j ξ‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_sq_norm_lp_eq]
      exact congrArg (fun r : ℝ => r ^ 2) (Lp.norm_fourier_eq _).symm
    _ = ∫ ξ, (∑ j ∈ S, ‖Wi j ξ‖ ^ 2) := (integral_finset_sum S (fun j _ => hi j)).symm
    _ ≤ ∫ ξ, ‖F ξ‖ ^ 2 := integral_mono_ae (integrable_finset_sum S (fun j _ => hi j)) hf hpoint
    _ = _ := by
      rw [integral_sq_norm_lp_eq]
      exact congrArg (fun r : ℝ => r ^ 2) (Lp.norm_fourier_eq _)

private theorem norm_finiteRootChannel_le {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (u : Signal) :
    ‖finiteRootChannel S p hp hb ψ hψ a ha hab u‖ ≤ ‖u‖ := by
  let W := finiteRootChannel S p hp hb ψ hψ a ha hab u
  have h := (weighted_fourier_finiteRootChannel_le S p hp hb hpartition ψ hψ a ha hab ha₀
    u (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => 1) (fun _ _ => zero_le_one)
    (fun _ _ _ _ => le_rfl)).2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  refine (show ‖W‖ ^ 2 ≤ _ by
    simpa only [Complex.ofReal_one, one_mul, one_pow, integral_sq_norm_lp_eq, Lp.norm_fourier_eq] using h).trans ?_
  refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_norm_sq_rootFourierBand_le S p hp hb hpartition u)
  let T := shortTimeFourierIsometry (ψ j) (hψ j)
  let w := rootFourierBand (p j) (hp j) (hb j) u
  have hmono := antiWick_quadratic_mono T (ha j) (b := fun _ => 1) measurable_const (hab j)
    (fun _ => by norm_num) (fun z => (le_abs_self (a j z)).trans (hab j z)) w
  rw [antiWick_one] at hmono
  rw [← antiWick_quadratic T (ha j) (hab j) w]
  rw [ContinuousLinearMap.one_apply] at hmono
  have hself : (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    change (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2
    rw [← Complex.ofReal_pow]
    rfl
  exact hmono.trans_eq hself

/-- A finite saturated velocity mask is contractive when its frequency
    symbols satisfy the square-partition bound and its phase masks lie
    between zero and one. -/
theorem norm_finiteRootVelocity_le {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (u : Packet) :
    ‖finiteRootVelocity S p hp hb ψ hψ a ha hab u‖ ≤ ‖u‖ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let f (i : Fin 3) := finiteRootChannel S p hp hb ψ hψ a ha hab (C u i)
  change ‖C.symm (WithLp.toLp 2 f)‖ ≤ ‖u‖
  rw [C.symm.norm_map, ← C.norm_map u]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    (norm_finiteRootChannel_le S p hp hb hpartition ψ hψ a ha hab ha₀ (C u i)) 2

/-- The same square partition controls a signed mask on every shell. -/
theorem norm_finiteRootVelocity_signed_le {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : Packet) : ‖finiteRootVelocity S p hp hb ψ hψ a ha hab u‖ ≤ ‖u‖ := by
  have hScalar (w : Signal) : ‖finiteRootChannel S p hp hb ψ hψ a ha hab w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    let f (j : ι) := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j)
      (rootFourierBand (p j) (hp j) (hb j) w)
    change ‖∑ j ∈ S, rootFourierBand (p j) (hp j) (hb j) (f j)‖ ^ 2 ≤ ‖w‖ ^ 2
    refine (norm_sq_sum_rootFourierBand_le S p hp hb f hpartition).trans ?_
    refine (Finset.sum_le_sum fun j _ => ?_).trans (sum_norm_sq_rootFourierBand_le S p hp hb hpartition w)
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_antiWick_apply_le
      (shortTimeFourierIsometry (ψ j) (hψ j)) (ha j) (hab j) _) 2
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let f (i : Fin 3) := finiteRootChannel S p hp hb ψ hψ a ha hab (C u i)
  change ‖C.symm (WithLp.toLp 2 f)‖ ≤ ‖u‖
  rw [C.symm.norm_map, ← C.norm_map u]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => hScalar (C u i)

end NavierStokes
