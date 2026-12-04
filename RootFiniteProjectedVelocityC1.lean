import RootFiniteProjectedVelocityDerivative
import RootMovingMaskContinuity
import AffineLerayTimeContinuity

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

attribute [local irreducible] finiteRootVelocity rootPacketRealProjection affinePhysicalLeray
  affineFrameInverseTranspose affinePhysicalLerayMetricDerivative affineFrameLerayMetricDerivative

set_option maxHeartbeats 850000 in
/-- The actual projected finite-mask derivative is continuous on a fixed
    strip when its signed phase derivatives are bounded there and
    continuous at each phase point. -/
theorem exists_continuous_derivative_realAffineProjected_finiteRootVelocity
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a d : ℝ → ι → V × V → ℝ)
    (ha : ∀ t j, Measurable (a t j)) (ha₁ : ∀ t j z, |a t j z| ≤ 1)
    {J : Set ℝ} {B : ℝ} (hB : 0 < B)
    (hd : ∀ t ∈ J, ∀ j, Measurable (d t j)) (hdB : ∀ t ∈ J, ∀ j z, |d t j z| ≤ B)
    (hdc : ∀ j ∈ I, ∀ z, ContinuousOn (fun t => d t j z) J)
    (hTaylor : ∀ τ ∈ J, ∀ j ∈ I, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * d τ j z| ≤ ε * |t - τ|)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
    (hF : ∀ t ∈ J, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' t) J t)
    (hF' : ContinuousOn F' J)
    (u u' : ℝ → Packet) (hu : ∀ t ∈ J, HasDerivAt u (u' t) t) (hu' : ContinuousOn u' J) :
    let U (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u t)
    let dU (t : J) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u' t) +
      finiteRootVelocityActivation I p hp hb ψ hψ (d t) (hd t t.2) hB (hdB t t.2) (u t)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let P (t : ℝ) := affinePhysicalLeray (D t)
    let dP (t : ℝ) := affinePhysicalLerayMetricDerivative (D t) (affineFrameLerayMetricDerivative (F t) (F' t))
    let W (t : ℝ) := rootPacketRealProjection (P t (U t))
    let dW (t : J) := rootPacketRealProjection (dP t (U t) + P t (dU t))
    ∃ du : ℝ → Packet, ContinuousOn du J ∧
      ∀ t (ht : t ∈ J), du t = dW ⟨t, ht⟩ ∧ HasDerivWithinAt W (du t) J t := by
  classical
  intro U dU D P dP W dW
  have hMask (j : ι) (hj : j ∈ I) (z : V × V) : ContinuousOn (fun t => a t j z) J := by
    intro τ hτ
    have hDer : HasDerivAt (fun t => a t j z) (d τ j z) τ := by
      rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
      intro ε hε
      filter_upwards [hTaylor τ hτ j hj ε hε] with t ht
      simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (d τ j z)] using ht z
    exact hDer.continuousAt.continuousWithinAt
  have huCont : Continuous (fun t : J => u t) :=
    continuousOn_iff_continuous_restrict.mp (fun t ht => (hu t ht).continuousAt.continuousWithinAt)
  have hDu (t : J) : HasDerivAt U (dU t) t :=
    hasDerivAt_finiteRootVelocity_of_activation I p hp hb ψ hψ hB a ha ha₁
      (d t) (hd t t.2) (hdB t t.2) (hTaylor t t.2) (hu t t.2)
  have hUc : Continuous (fun t : J => U t) := continuousOn_iff_continuous_restrict.mp
    (fun t ht => (hDu ⟨t, ht⟩).continuousAt.continuousWithinAt)
  have hMaskDu : Continuous (fun t : J =>
      finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u' t)) :=
    continuous_finiteRootVelocity_of_pointwise_continuous I p hp hb ψ hψ
      (fun t : J => a t) (fun t => ha t) (fun t => ha₁ t)
      (fun j hj z => continuousOn_iff_continuous_restrict.mp (hMask j hj z))
      (continuousOn_iff_continuous_restrict.mp hu')
  have hActivation : Continuous (fun t : J =>
      finiteRootVelocityActivation I p hp hb ψ hψ (d t) (hd t t.2) hB (hdB t t.2) (u t)) := by
    let e (t : J) (j : ι) (z : V × V) := d t j z / B
    let he (t : J) (j : ι) : Measurable (e t j) := (hd t t.2 j).div_const B
    have he₁ (t : J) (j : ι) (z : V × V) : |e t j z| ≤ 1 := by
      dsimp only [e]
      rw [abs_div, abs_of_pos hB]
      exact (div_le_one₀ hB).2 (hdB t t.2 j z)
    have hec (j : ι) (hj : j ∈ I) (z : V × V) : Continuous (fun t : J => e t j z) :=
      ((continuousOn_iff_continuous_restrict.mp (hdc j hj z))).div_const B
    unfold finiteRootVelocityActivation
    exact (continuous_finiteRootVelocity_of_pointwise_continuous I p hp hb ψ hψ e he he₁ hec huCont).const_smul B
  have hdUc : Continuous dU := hMaskDu.add hActivation
  have hFc : ContinuousOn (fun t => (F t).toContinuousLinearMap) J :=
    fun t ht => (hF t ht).continuousWithinAt
  have hFi : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    fun t ht => (affineFrame_symm_hasDerivWithinAt (hF t ht)).continuousWithinAt
  have hPc : Continuous (fun t : J => P t) := continuousOn_iff_continuous_restrict.mp
    (continuousOn_affineFramePhysicalLeray F hFc hFi)
  have hdPc : Continuous (fun t : J => dP t) :=
    continuous_affineFramePhysicalLerayDerivative
      (F := fun t : J => F t) (F' := fun t : J => F' t)
      (continuousOn_iff_continuous_restrict.mp hFc)
      (continuousOn_iff_continuous_restrict.mp hFi)
      (continuousOn_iff_continuous_restrict.mp hF')
  have hdW : Continuous dW :=
    rootPacketRealProjection.continuous.comp ((hdPc.clm_apply hUc).add (hPc.clm_apply hdUc))
  let du (t : ℝ) : Packet := if ht : t ∈ J then dW ⟨t, ht⟩ else 0
  have hdu (t : ℝ) (ht : t ∈ J) : du t = dW ⟨t, ht⟩ := dif_pos ht
  have hduc : ContinuousOn du J := continuousOn_iff_continuous_restrict.mpr
    (hdW.congr (fun t : J => (hdu t t.2).symm))
  refine ⟨du, hduc, fun t ht => ⟨hdu t ht, ?_⟩⟩
  rw [hdu t ht]
  exact hasDerivWithinAt_rootRealAffineProjected (hF t ht) (hDu ⟨t, ht⟩).hasDerivWithinAt

#print axioms exists_continuous_derivative_realAffineProjected_finiteRootVelocity

end NavierStokes
