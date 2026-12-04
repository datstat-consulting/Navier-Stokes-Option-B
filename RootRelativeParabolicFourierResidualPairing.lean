import RootPhysicalFourierResidualPairing
import RootRelativeParabolicTestPullback

/-!
# Relative force transport in the residual time pairing

The exact real root force integral becomes the same child residual pairing
against the transported test, with the inverse clock factor.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : InnerProductSpace ℝ Packet :=
  InnerProductSpace.complexToReal

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- Test the physical force in the root chart using the represented child
    coordinate of the same transported test on the child strip. -/
theorem intervalIntegral_relativeParabolicForcePairing_eq_rootResidualTimePairing
    (q : ℝ) (hq : 0 < q) (origin : ℝ) {a b s : ℝ} (hab : a ≤ b)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space)
    (hdet : ∀ t ∈ uIcc a b, LinearMap.det (E t).toLinearEquiv.toLinearMap = 1)
    (f φ : Velocity) (r u z : ℝ → Packet) :
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let ψ := relativeParabolicDualTest q origin E d φ
    let μ := (volume : Measure ℝ).restrict (Ioc (σ a) (σ b))
    ∀ (hz : MemLp z (4 / 3) μ) (test : Lp Packet 4 μ),
      (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r t) (z t)) →
      (∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (test t)) →
      (∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ψ (chart ξ, t) ≠ 0 →
        r t ξ = complexAffineVelocity (f (chart ξ, t))) →
      (∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, u t ξ = complexAffineVelocity (ψ (chart ξ, t))) →
      (∫ t in a..b, ∫ x : Space,
        dotVelocity (q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (f (q • E t x + d t, σ t)))
          (φ (x, t))) =
        (q ^ 2)⁻¹ * rootResidualTimePairing (H := Packet) hz test := by
  intro σ ψ μ hz test hr hu hrrep hurep
  have hσ : σ a ≤ σ b := mul_le_mul_of_nonneg_left (sub_le_sub_right hab origin) (sq_nonneg q)
  have hpair :
      (∫ t in σ a..σ b, ∫ y : Space, dotVelocity (f (y, t)) (ψ (y, t))) =
        rootResidualTimePairing (H := Packet) hz test :=
    intervalIntegral_dotVelocity_eq_rootResidualTimePairing (s := s) hσ f ψ r u z hz test
      hr hu hrrep hurep
  calc
    _ = (q ^ 2)⁻¹ * (∫ t in σ a..σ b, ∫ y : Space, dotVelocity (f (y, t)) (ψ (y, t))) :=
      integral_relativeParabolicForcePairing q hq origin a b E d hdet f φ
    _ = _ := congrArg (fun w : ℝ => (q ^ 2)⁻¹ * w) hpair

end NavierStokes
