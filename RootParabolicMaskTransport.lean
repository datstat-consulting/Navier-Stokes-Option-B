import RootVectorMaskTransport
import RootFourierMaskTransport
import RootAffineMaskTransport

/-!
# Finite collars in relative parabolic coordinates

The scalar dilation amplitude belongs to the `L²` isometry. A
constant matrix outside that isometry accounts for the velocity scale
and the action on the covector components.
-/

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

/-- Normalized pullback by `x ↦ A (q • x) + b`. -/
noncomputable def rootParabolicSignalTransport
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V) : Signal →L[ℂ] Signal :=
  (rootScalarDilationL2 q hq).toContinuousLinearMap.comp
    ((rootSignalTranslation (A.symm b)).toContinuousLinearMap.comp
      (Lp.compMeasurePreservingₗᵢ ℂ A (affine_measurePreserving_of_det_one A hdet)).toContinuousLinearMap)

theorem quasiMeasurePreserving_rootParabolicSignalArgument
    {q : ℝ} (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V) :
    Measure.QuasiMeasurePreserving (fun x : V => A (q • x) + b) vol vol :=
  (measurePreserving_add_right vol b).quasiMeasurePreserving.comp
    ((affine_measurePreserving_of_det_one A hdet).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_rootScalarDilation q hq))

theorem coeFn_rootParabolicSignalTransport
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V) (u : Signal) :
    (rootParabolicSignalTransport q hq A hdet b u : V → ℂ) =ᵐ[vol]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • u (A (q • x) + b) := by
  let c := A.symm b
  let hA := affine_measurePreserving_of_det_one A hdet
  let v : Signal := Lp.compMeasurePreserving A hA u
  have hq' := quasiMeasurePreserving_rootScalarDilation q hq
  have ht := (coeFn_rootSignalTranslation c v).comp_tendsto hq'.tendsto_ae
  have hpre := (measurePreserving_add_right vol c).quasiMeasurePreserving.comp hq'
  have hv := (Lp.coeFn_compMeasurePreserving u hA).comp_tendsto hpre.tendsto_ae
  filter_upwards [coeFn_rootScalarDilationL2 q hq (rootSignalTranslation c v), ht, hv] with x hx ht' hv'
  change (rootSignalTranslation c v) (q • x) = v (q • x + c) at ht'
  change v (q • x + c) = u (A (q • x + c)) at hv'
  change (rootScalarDilationL2 q hq (rootSignalTranslation c v)) x = _
  rw [hx, ht', hv', map_add]
  simp only [c, ContinuousLinearEquiv.apply_symm_apply]

theorem coeFn_rootVectorSignalTransport_of_weighted_pullback
    (U : Signal →L[ℂ] Signal) (F : V → V) (hF : Measure.QuasiMeasurePreserving F vol vol) (c : ℂ)
    (hU : ∀ f : Signal, (U f : V → ℂ) =ᵐ[vol] fun x => c • f (F x)) (u : Packet) :
    (rootVectorSignalTransport U u : V → C³) =ᵐ[vol] fun x => c • u (F x) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  have hcoord (i : Fin 3) := (ae_vectorL2Coordinates vol u i).comp_tendsto hF.tendsto_ae
  filter_upwards [ae_vectorL2Coordinates_symm vol (WithLp.toLp 2 (fun i => U (C u i))),
    ae_all_iff.mpr (fun i => hU (C u i)), ae_all_iff.mpr hcoord] with x hx hux hc
  change rootVectorSignalTransport U u x = _ at hx
  rw [hx]
  apply WithLp.ofLp_injective 2
  funext i
  change U (C u i) x = c • u (F x) i
  exact (hux i).trans (congrArg (c • ·) (hc i))

/-- The normalized pullback and the compensated covector map act on
    the underlying velocity field by a single physical amplitude. -/
theorem coeFn_rootParabolicVelocityTransport
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (amp : ℂ) (D : C³ →L[ℂ] C³) (u : Packet) :
    let U := rootParabolicSignalTransport q hq A hdet b
    let L := (amp / (Real.sqrt (q ^ 3) : ℂ)) • D
    (L.compLpL 2 vol (rootVectorSignalTransport U u) : V → C³) =ᵐ[vol]
      fun x => amp • D (u (A (q • x) + b)) := by
  intro U L
  have hF := quasiMeasurePreserving_rootParabolicSignalArgument hq A hdet b
  have hU := coeFn_rootVectorSignalTransport_of_weighted_pullback U _ hF _
    (coeFn_rootParabolicSignalTransport q hq A hdet b) u
  have hsq : (↑(Real.sqrt (q ^ 3)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (pow_pos hq _)).ne'
  filter_upwards [L.coeFn_compLpL (rootVectorSignalTransport U u), hU] with x hx hv
  rw [hx, hv]
  change (amp / (Real.sqrt (q ^ 3) : ℂ)) • D ((Real.sqrt (q ^ 3) : ℂ) • _) = _
  rw [map_smul, smul_smul, div_mul_cancel₀ _ hsq]

/-- Transport one selected band and mask across the full spatial chart
    change. Its root symbol, window and phase-space mask are explicit. -/
theorem rootBandedChannel_rootParabolic
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (p pRoot : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpRoot : Measurable pRoot) (hbRoot : ∀ ξ, |pRoot ξ| ≤ 1)
    (hSelected : ∀ ξ, pRoot ξ = p (A.symm.toContinuousLinearMap.adjoint (q⁻¹ • ξ)))
    (ψ ψRoot : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    (hψRoot : (∫⁻ x : V, ‖ψRoot x‖ₑ ^ (2 : ℕ)) = 1)
    (hWindow : ψRoot = rootSchwartzDilation q hq (transportedWindow A ψ))
    (a aRoot : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1)
    (haRoot : Measurable aRoot) (habRoot : ∀ z, |aRoot z| ≤ 1)
    (hMask : aRoot = (a ∘ transportedPhase A) ∘
      (rootPhaseTranslation (A.symm b) ∘ rootPhaseDilation q)) (w : Signal) :
    let U := rootParabolicSignalTransport q hq A hdet b
    let B := rootFourierBand p hp hb
    let BRoot := rootFourierBand pRoot hpRoot hbRoot
    BRoot (shortTimeAntiWick ψRoot hψRoot aRoot haRoot habRoot (BRoot (U w))) =
      U (B (shortTimeAntiWick ψ hψ a ha hab (B w))) := by
  subst ψRoot
  subst aRoot
  let pA := p ∘ A.symm.toContinuousLinearMap.adjoint
  have hpA : Measurable pA := hp.comp A.symm.toContinuousLinearMap.adjoint.continuous.measurable
  have hbA (ξ : V) : |pA ξ| ≤ 1 := hb _
  let ψA := transportedWindow A ψ
  let aA := a ∘ transportedPhase A
  let hκ := measurePreserving_transportedPhase A hdet
  have haA : Measurable aA := ha.comp hκ.measurable
  have habA (z : V × V) : |aA z| ≤ 1 := hab _
  let wA : Signal := Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet) w
  have hframe := rootBandedChannel_affinePullback A hdet p pA hp hb hpA hbA
    (fun _ => rfl) ψ hψ a ha hab w
  have hscale := rootBandedChannel_rootScalarTranslation q hq (A.symm b) pA pRoot hpA hbA hpRoot
    hbRoot hSelected ψA (transportedWindow_normalized ψ hψ A hdet) aA haA habA wA
  exact hscale.trans (congrArg
    (fun f => rootScalarDilationL2 q hq (rootSignalTranslation (A.symm b) f)) hframe)

/-- Conjugate the finite velocity collar for the selected child and root
    chart data. The same compensated covector map transports both velocities. -/
theorem finiteRootVelocity_rootParabolic_of_matched_data {ι : Type*} (S : Finset ι)
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (p pRoot : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpRoot : ∀ j, Measurable (pRoot j)) (hbRoot : ∀ j ξ, |pRoot j ξ| ≤ 1)
    (ψ ψRoot : ι → 𝓢(V, ℂ))
    (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (hψRoot : ∀ j, (∫⁻ y : V, ‖ψRoot j y‖ₑ ^ (2 : ℕ)) = 1)
    (a aRoot : ι → V × V → ℝ)
    (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (haRoot : ∀ j, Measurable (aRoot j)) (habRoot : ∀ j z, |aRoot j z| ≤ 1)
    (hSelected : ∀ j ∈ S, ∀ ξ, pRoot j ξ = p j (A.symm.toContinuousLinearMap.adjoint (q⁻¹ • ξ)))
    (hWindow : ∀ j ∈ S, ψRoot j = rootSchwartzDilation q hq (transportedWindow A (ψ j)))
    (hMask : ∀ j ∈ S, aRoot j = (a j ∘ transportedPhase A) ∘
      (rootPhaseTranslation (A.symm b) ∘ rootPhaseDilation q))
    (amp : ℂ) (D : C³ →L[ℂ] C³) (u : Packet) :
    let U := rootParabolicSignalTransport q hq A hdet b
    let L := (amp / (Real.sqrt (q ^ 3) : ℂ)) • D
    finiteRootVelocity S pRoot hpRoot hbRoot ψRoot hψRoot aRoot haRoot habRoot
        (L.compLpL 2 vol (rootVectorSignalTransport U u)) =
      L.compLpL 2 vol
        (rootVectorSignalTransport U (finiteRootVelocity S p hp hb ψ hψ a ha hab u)) := by
  intro U L
  refine finiteRootVelocity_transport_of_matched_channels S p pRoot hp hb hpRoot hbRoot
    ψ ψRoot hψ hψRoot a aRoot ha hab haRoot habRoot U L ?_ u
  intro j hj w
  exact rootBandedChannel_rootParabolic q hq A hdet b (p j) (pRoot j)
    (hp j) (hb j) (hpRoot j) (hbRoot j) (hSelected j hj)
    (ψ j) (ψRoot j) (hψ j) (hψRoot j) (hWindow j hj)
    (a j) (aRoot j) (ha j) (hab j) (haRoot j) (habRoot j) (hMask j hj) w

end NavierStokes
