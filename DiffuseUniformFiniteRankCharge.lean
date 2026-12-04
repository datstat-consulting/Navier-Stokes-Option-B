import CompactFinitePacketProjection
import DiffuseFiniteRankCharge

open MeasureTheory Set

namespace NavierStokes

/-- A compact snapshot family and a dense packet class determine one
    finite-rank map before any admissible interval or bilinear test is
    selected. That map preserves the charge of every such whole bundle. -/
theorem exists_uniform_finiteRank_wholeBundle_projection
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K D : Set H) (hK : IsCompact K) (hD : K ⊆ closure D)
    {S d C cap : ℝ} (hS : 0 < S) (hd : 0 < d) (hC : 0 < C) (hcap : 0 ≤ cap) :
    let ε := min 1 (d / (8 * C * S * (2 * cap + 1)))
    ∃ P : H →L[ℝ] H, ∃ centers : Finset H,
      (∀ z ∈ centers, z ∈ D) ∧
      (∀ x : H, P x ∈ Submodule.span ℝ (↑centers : Set H)) ∧
      (∀ x : H, ‖P x‖ ≤ ‖x‖) ∧
      (∀ x ∈ K, ‖x - P x‖ < ε) ∧
    ∀ (a b : ℝ), a ≤ b → b - a ≤ S →
    ∀ (B : ℝ → H →L[ℝ] H →L[ℝ] F) (y : ℝ → H),
      (∀ t ∈ Icc a b, ‖B t‖ ≤ C) → (∀ t ∈ Icc a b, y t ∈ K) →
      (∀ t ∈ Icc a b, ‖y t‖ ≤ cap) →
      IntervalIntegrable (fun t => B t (y t) (y t)) volume a b →
      IntervalIntegrable (fun t => B t (P (y t)) (P (y t))) volume a b →
      2 * d ≤ ‖∫ t in a..b, B t (y t) (y t)‖ →
      15 * d / 8 ≤ ‖∫ t in a..b, B t (P (y t)) (P (y t))‖ := by
  intro ε
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεone : ε ≤ 1 := min_le_left _ _
  have hεbudget : ε ≤ d / (8 * C * S * (2 * cap + 1)) := min_le_right _ _
  obtain ⟨centers, hcenters, happrox⟩ := exists_finite_packet_projection_of_compact K D hK hD hε
  let V := Submodule.span ℝ (↑centers : Set H)
  letI : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
  have happrox' : ∀ x ∈ K, ‖x - V.starProjection x‖ < ε := happrox
  refine ⟨V.starProjection, centers, hcenters, ?_, ?_, happrox', ?_⟩
  · intro x
    exact V.starProjection_apply_mem x
  · intro x
    exact V.norm_starProjection_apply_le x
  · intro a b hab hwidth B y hB hyK hyCap hfull hprojected hcharge
    apply finiteRank_preserves_wholeBundle_charge hab hS hwidth hd hC hcap hε.le hεone hεbudget
      B y (fun t => V.starProjection (y t)) hB hyCap
      (fun t ht => (happrox' (y t) (hyK t ht)).le) hfull hprojected hcharge

end NavierStokes
