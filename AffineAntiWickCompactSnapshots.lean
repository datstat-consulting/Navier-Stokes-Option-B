import RootChannelSpatial
import AntiWickExpandingDiffusion

/-! Compactness at a fixed anti-Wick stage, uniform over bounded inputs. -/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- A common compact phase support and a uniform input bound make the
    anti-Wick outputs precompact, even when the mask and input both vary. -/
theorem isCompact_closure_shortTimeAntiWick_of_phase_support {ι : Type*}
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ i, Measurable (a i))
    (hb : ∀ i z, |a i z| ≤ 1) (u : ι → Signal) (B : ℝ)
    (hu : ∀ i, ‖u i‖ ≤ B) (K : Set (V × V)) (hK : IsCompact K)
    (hsupp : ∀ i, ∀ᵐ z ∂phaseVolume, z ∉ K → a i z = 0) :
    IsCompact (closure (range fun i => shortTimeAntiWick ψ hψ (a i) (ha i) (hb i) (u i))) := by
  let W := shortTimeFourierIsometry ψ hψ
  apply (isCompact_closure_shortTimeFourierAdjoint_of_phase_support ψ hψ hK B).closure_of_subset
  rintro _ ⟨i, rfl⟩
  apply subset_closure
  refine ⟨realL2Multiplier (a i) (ha i) (hb i) (W (u i)), ⟨?_, ?_⟩, ?_⟩
  · exact (norm_realL2Multiplier_apply_le (ha i) (hb i) (W (u i))).trans (by simpa using hu i)
  · filter_upwards [hsupp i, coeFn_realL2Multiplier (ha i) (hb i) (W (u i))] with z hz hmult hzK
    rw [hmult, hz hzK, Complex.ofReal_zero, zero_mul]
  · rfl

/-- The position factor of the expanding mask vanishes beyond twice the
    stage radius. -/
theorem expandingAntiWickMask_eq_zero_of_position (m : ℕ) (z : V × V)
    (h : 2 * antiWickMaskRadius m < ‖z.1‖) : expandingAntiWickMask m z = 0 := by
  have hR : 0 < antiWickMaskRadius m := by dsimp [antiWickMaskRadius]; positivity
  have hz : Real.smoothTransition (2 - ‖z.1‖ / antiWickMaskRadius m) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      have hdiv := (le_div_iff₀ hR).mpr h.le
      linarith)
  unfold expandingAntiWickMask
  split_ifs
  · rfl
  · change Real.smoothTransition (2 - ‖z.1‖ / antiWickMaskRadius m) * _ * _ = 0
    rw [hz, zero_mul, zero_mul]

/-- The frequency factor of the expanding mask vanishes beyond twice the
    stage radius. -/
theorem expandingAntiWickMask_eq_zero_of_frequency (m : ℕ) (z : V × V)
    (h : 2 * antiWickMaskRadius m < ‖z.2‖) : expandingAntiWickMask m z = 0 := by
  have hR : 0 < antiWickMaskRadius m := by dsimp [antiWickMaskRadius]; positivity
  have hz : Real.smoothTransition (2 - ‖z.2‖ / antiWickMaskRadius m) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by
      have hdiv := (le_div_iff₀ hR).mpr h.le
      linarith)
  unfold expandingAntiWickMask
  split_ifs
  · rfl
  · change _ * Real.smoothTransition (2 - ‖z.2‖ / antiWickMaskRadius m) * _ = 0
    rw [hz, mul_zero, zero_mul]

/-- Uniform upper and inverse frame bounds place every transported mask
    inside the same compact phase-space product. -/
theorem affineExpandingAntiWickMask_eq_zero_outside (A : V ≃L[ℝ] V) (m : ℕ)
    {C : ℝ} (hC : 0 ≤ C) (hA : ‖A.toContinuousLinearMap‖ ≤ C)
    (hAi : ‖A.symm.toContinuousLinearMap‖ ≤ C) (z : V × V)
    (hz : z ∉ Metric.closedBall (0 : V) (C * (2 * antiWickMaskRadius m)) ×ˢ
      Metric.closedBall (0 : V) (C * (2 * antiWickMaskRadius m))) :
    affineExpandingAntiWickMask A m z = 0 := by
  by_contra hn
  have hx : ‖A z.1‖ ≤ 2 * antiWickMaskRadius m := by
    by_contra hx
    apply hn
    exact expandingAntiWickMask_eq_zero_of_position m _ (lt_of_not_ge hx)
  have hξ : ‖A.symm.toContinuousLinearMap.adjoint z.2‖ ≤ 2 * antiWickMaskRadius m := by
    by_contra hξ
    apply hn
    exact expandingAntiWickMask_eq_zero_of_frequency m _ (lt_of_not_ge hξ)
  have hcomp : A.toContinuousLinearMap.adjoint.comp A.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ V := by
    have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ V := by
      apply ContinuousLinearMap.ext
      exact A.symm_apply_apply
    rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]
  have hAadj : ‖A.toContinuousLinearMap.adjoint‖ ≤ C := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hA
  have hx' : ‖z.1‖ ≤ C * (2 * antiWickMaskRadius m) := by
    calc
      ‖z.1‖ = ‖A.symm (A z.1)‖ := by rw [A.symm_apply_apply]
      _ ≤ ‖A.symm.toContinuousLinearMap‖ * ‖A z.1‖ := A.symm.toContinuousLinearMap.le_opNorm _
      _ ≤ C * (2 * antiWickMaskRadius m) := mul_le_mul hAi hx (norm_nonneg _) hC
  have hξ' : ‖z.2‖ ≤ C * (2 * antiWickMaskRadius m) := by
    calc
      ‖z.2‖ = ‖A.toContinuousLinearMap.adjoint (A.symm.toContinuousLinearMap.adjoint z.2)‖ := by
        have h := congrArg (fun f : V →L[ℝ] V => f z.2) hcomp
        simpa using congrArg (fun x : V => ‖x‖) h.symm
      _ ≤ ‖A.toContinuousLinearMap.adjoint‖ * ‖A.symm.toContinuousLinearMap.adjoint z.2‖ :=
        A.toContinuousLinearMap.adjoint.le_opNorm _
      _ ≤ C * (2 * antiWickMaskRadius m) := mul_le_mul hAadj hξ (norm_nonneg _) hC
  apply hz
  exact ⟨by simpa [Metric.mem_closedBall, dist_zero_right] using hx',
    by simpa [Metric.mem_closedBall, dist_zero_right] using hξ'⟩

/-- At one mask stage, bounded inputs and uniformly bounded affine frames
    give a precompact family of scalar anti-Wick snapshots. -/
theorem isCompact_closure_affineExpandingAntiWick {ι : Type*}
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (A : ι → V ≃L[ℝ] V) (m : ℕ) (u : ι → Signal) {B C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ B)
    (hA : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C)
    (hAi : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ C) :
    IsCompact (closure (range fun i =>
      shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i))) := by
  let K := Metric.closedBall (0 : V) (C * (2 * antiWickMaskRadius m)) ×ˢ
    Metric.closedBall (0 : V) (C * (2 * antiWickMaskRadius m))
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  apply isCompact_closure_shortTimeAntiWick_of_phase_support ψ hψ
    (fun i => affineExpandingAntiWickMask (A i) m)
    (fun i => measurable_affineExpandingAntiWickMask (A i) m)
    (fun i => abs_affineExpandingAntiWickMask_le (A i) m) u B hu K hK
  intro i
  exact Eventually.of_forall (affineExpandingAntiWickMask_eq_zero_outside (A i) m hC (hA i) (hAi i))

end NavierStokes
