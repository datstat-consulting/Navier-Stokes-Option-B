import PeriodicAffinePressureTest
import AffineResidualBridge

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- The real part of a complex test pairs with a real physical vector
    through the real part of the complex Euclidean inner product. -/
theorem re_inner_complexAffineVelocity_left (g : Space) (w : C³) :
    (⟪complexAffineVelocity g, w⟫_ℂ).re = dotVelocity (fun i => (w i).re) g := by
  rw [PiLp.inner_apply]
  change Complex.reCLM (∑ i, ⟪(g i : ℂ), w i⟫_ℂ) = ∑ i, (w i).re * g i
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change (⟪(g i : ℂ), w i⟫_ℂ).re = (w i).re * g i
  simp only [RCLike.inner_apply', Complex.conj_ofReal, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

set_option maxHeartbeats 6000000 in
/-- A complex affine Leray-adjoint test cancels the cutoff pressure when
    its real part is paired with the real momentum equation. -/
theorem SolvesOn.integrable_and_integral_periodicCutoffPressure_complexAdjoint_zero
    {T ν τ origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (ht : physicalTime scale origin τ ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (Φ : V → C³) (v : Packet)
    (hΦ : ∀ᵐ y ∂vol,
      (affinePhysicalLeray (affineFrameInverseTranspose (F τ))).adjoint v y = Φ y) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure clock center B p
    let Q : Pressure := fun z => χ (chart.symm z.1) * P z
    Integrable (fun y : V => dotVelocity (fun i => (Φ y i).re) (spatialPressureGradient Q (chart y, τ))) ∧
      (∫ y : V, dotVelocity (fun i => (Φ y i).re) (spatialPressureGradient Q (chart y, τ))) = 0 := by
  intro clock B P Q
  obtain ⟨φ, g, _hφ, hg, hzero⟩ :=
    hu.exists_periodicCutoffPressure_lerayAdjoint_pairing_zero scale center F ht χ hχ hc
  let w : Packet := (affinePhysicalLeray (affineFrameInverseTranspose (F τ))).adjoint v
  have hi : Integrable (fun y : V => (⟪(g.toLp 2 vol) y, w y⟫_ℂ).re) :=
    Complex.reCLM.integrable_comp (L2.integrable_inner (g.toLp 2 vol) w)
  have hae : (fun y : V => (⟪(g.toLp 2 vol) y, w y⟫_ℂ).re) =ᵐ[vol]
      fun y => dotVelocity (fun i => (Φ y i).re) (spatialPressureGradient Q (chart y, τ)) := by
    filter_upwards [g.coeFn_toLp 2 vol, hΦ] with y hgy hwy
    rw [hgy, hg y, hwy, re_inner_complexAffineVelocity_left]
  refine ⟨hi.congr hae, ?_⟩
  have hpair : (⟪g.toLp 2 vol, w⟫_ℂ).re = 0 := hzero v
  calc
    (∫ y : V, dotVelocity (fun i => (Φ y i).re) (spatialPressureGradient Q (chart y, τ))) =
        ∫ y : V, (⟪(g.toLp 2 vol) y, w y⟫_ℂ).re := integral_congr_ae hae.symm
    _ = (⟪g.toLp 2 vol, w⟫_ℂ).re := by
      rw [L2.inner_def]
      exact integral_re (𝕜 := ℂ) (L2.integrable_inner (g.toLp 2 vol) w)
    _ = 0 := hpair

end NavierStokes
