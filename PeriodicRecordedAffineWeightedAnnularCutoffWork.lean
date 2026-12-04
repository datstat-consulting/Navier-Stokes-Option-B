import AffineQuadraticCutoffWork
import PeriodicRecordedAffineWeightedAnnularStress
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

set_option maxHeartbeats 3300000 in
/-- In the weighted annular stress discrepancy, both spatial cutoff
    corrections are bounded by the kinetic energy on the transition region. -/
theorem abs_integral_periodicTerminalWeightedAnnular_cutoffCorrections_le
    (scale : ℝˣ) (F : Space ≃L[ℝ] Space) (center : Space)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (g : WaveVector → ℝ)
    {χ : Space → ℝ} {Ψ : Space → Space}
    (hχ : ContDiff ℝ 1 χ) (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    {S : Set Space} (hS : MeasurableSet S)
    (hOutside : ∀ x ∉ S, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ χ =ᶠ[𝓝 x] fun _ => c)
    {C K L L' : ℝ} (hC : 0 ≤ C) (hFrame : ‖affineSharp F‖ ≤ C)
    (hK : 0 ≤ K) (hL' : 0 ≤ L')
    (hχRange : ∀ x ∈ S, χ x ∈ Icc (0 : ℝ) 1)
    (hGrad : ∀ x ∈ S, ‖fderiv ℝ χ x‖ ≤ K)
    (hTest : ∀ x ∈ S, ‖Ψ x‖ ≤ L)
    (hTestGrad : ∀ x ∈ S, ‖fderiv ℝ Ψ x‖ ≤ L') :
    let v := periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w)
    let B := parabolicFrame (fun _ : ℝ => scale) (fun _ => F) 0
    let X (x : Space) := B x + center
    let A := spatialTranspose B.toContinuousLinearMap
    let W (x : Space) := A (v (X x))
    let b := affineSharp F ∘ W
    let σ := (scale : ℝ)⁻¹ ^ 2
    IntegrableOn (fun x => ‖W x‖ ^ 2) S →
    |∫ x, dotVelocity (Ψ x)
        ((χ x ^ 2 - χ x) • A (σ • transportVelocity v v (X x)) +
          (2 * χ x * fderiv ℝ χ x (b x)) • W x)| ≤
      3 * C * (L' / 4 + K * L) * ∫ x in S, ‖W x‖ ^ 2 := by
  intro v B X A W b σ hEnergy
  have hv := smoothPeriodicSolenoidal_periodicTerminalWeightedSectionRead hw O g
  have hdiff : Differentiable ℝ v := hv.1.differentiable (by simp)
  have hDiv (x : Space) : spatialDivergence v x = 0 := by
    have hpartial (i : Fin 3) : coordinateDerivative i (fun y => v y i) x =
        fderiv ℝ v x (basis i) i := by
      have h := (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt.comp x
        (hdiff x).hasFDerivAt
      exact congrArg (fun f : Space →L[ℝ] ℝ => f (basis i)) h.fderiv
    unfold spatialDivergence
    simp_rw [hpartial]
    exact hv.2.2 x
  have hRaise (x : Space) : b x = (scale : ℝ)⁻¹ • F.symm (v (X x)) := by
    change affineSharp F (spatialTranspose B.toContinuousLinearMap (v (X x))) = _
    rw [show B.toContinuousLinearMap = (scale : ℝ)⁻¹ • F.toContinuousLinearMap from
      parabolicFrame_toCLM _ _ _, map_smul, ContinuousLinearMap.smul_apply, map_smul,
      affineSharp_spatialTranspose]
  have hbDiv (x : Space) : spatialDivergence b x = 0 := by
    rw [funext hRaise]
    simpa only [X, B, parabolicFrame_apply] using
      spatialDivergence_parabolicAffineVelocity scale F center hdiff hDiv x
  have hX : ContDiff ℝ 1 X := B.contDiff.add contDiff_const
  have hW : ContDiff ℝ 1 W := A.contDiff.comp ((hv.1.of_le (by simp)).comp hX)
  have hb : ContDiff ℝ 1 b := (affineSharp F).contDiff.comp hW
  have hbBound (x : Space) (_ : x ∈ S) : ‖b x‖ ≤ C * ‖W x‖ :=
    (affineSharp F).le_of_opNorm_le hFrame (W x)
  have hTransport (x : Space) :
      fderiv ℝ W x (b x) = A (σ • transportVelocity v v (X x)) := by
    have hBv : B (b x) = σ • v (X x) := by
      rw [hRaise, map_smul, show B (F.symm (v (X x))) = (scale : ℝ)⁻¹ • v (X x) by
        rw [parabolicFrame_apply, F.apply_symm_apply], smul_smul]
      rw [show σ = (scale : ℝ)⁻¹ * (scale : ℝ)⁻¹ by dsimp only [σ]; ring]
    have hx : HasFDerivAt X B.toContinuousLinearMap x := B.toContinuousLinearMap.hasFDerivAt.add_const center
    have h : HasFDerivAt W (A.comp ((fderiv ℝ v (X x)).comp B.toContinuousLinearMap)) x :=
      A.hasFDerivAt.comp x ((hdiff (X x)).hasFDerivAt.comp x hx)
    rw [h.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change A (fderiv ℝ v (X x) (B (b x))) = _
    rw [hBv, map_smul (fderiv ℝ v (X x)),
      transportVelocity_eq_fderiv_terminal hv.1 v]
  have hWork := abs_integral_affineQuadraticCutoffCorrection_le hχ hW hb hΨ hΨc hbDiv
    hS hOutside hC hK hL' hχRange hGrad hTest hTestGrad hbBound hEnergy
  simpa only [affineQuadraticCutoffCorrection, hTransport] using hWork

set_option maxHeartbeats 2500000 in
/-- On a chart interval, the same bounds for the entire test family
    control the absolute work by the integrated shell kinetic energy. -/
theorem integral_abs_periodicTerminalWeightedAnnular_cutoffCorrections_le
    {a b : ℝ} (hab : a ≤ b) (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space)
    (center : ℝ → Space) (w : ℝ → Space → Space)
    (hw : ∀ t ∈ Icc a b, SmoothPeriodicSolenoidal (w t))
    (O : Finset WaveVector) (g : ℝ → WaveVector → ℝ)
    {χ : Space → ℝ} (Ψ : ℝ → Space → Space) (hχ : ContDiff ℝ 1 χ)
    (hΨ : ∀ t ∈ Icc a b, ContDiff ℝ 1 (Ψ t) ∧ HasCompactSupport (Ψ t))
    {S : Set Space} (hS : MeasurableSet S)
    (hOutside : ∀ x ∉ S, ∃ c : ℝ, (c = 0 ∨ c = 1) ∧ χ =ᶠ[𝓝 x] fun _ => c)
    {C K L L' : ℝ} (hC : 0 ≤ C) (hFrame : ∀ t ∈ Icc a b, ‖affineSharp (F t)‖ ≤ C)
    (hK : 0 ≤ K) (hL' : 0 ≤ L')
    (hχRange : ∀ x ∈ S, χ x ∈ Icc (0 : ℝ) 1)
    (hGrad : ∀ x ∈ S, ‖fderiv ℝ χ x‖ ≤ K)
    (hTest : ∀ t ∈ Icc a b, ∀ x ∈ S, ‖Ψ t x‖ ≤ L)
    (hTestGrad : ∀ t ∈ Icc a b, ∀ x ∈ S, ‖fderiv ℝ (Ψ t) x‖ ≤ L') :
    let v (t : ℝ) := periodicTerminalWeightedSectionRead O (g t) (velocityFourierCoeff (w t))
    let B := parabolicFrame (fun _ => scale) F
    let X (t : ℝ) (x : Space) := B t x + center t
    let A (t : ℝ) := spatialTranspose (B t).toContinuousLinearMap
    let W (t : ℝ) (x : Space) := A t (v t (X t x))
    let raised (t : ℝ) := affineSharp (F t) ∘ W t
    let σ := (scale : ℝ)⁻¹ ^ 2
    let work (t : ℝ) := ∫ x, dotVelocity (Ψ t x)
      ((χ x ^ 2 - χ x) • A t (σ • transportVelocity (v t) (v t) (X t x)) +
        (2 * χ x * fderiv ℝ χ x (raised t x)) • W t x)
    let energy (t : ℝ) := ∫ x in S, ‖W t x‖ ^ 2
    (∀ t ∈ Icc a b, IntegrableOn (fun x => ‖W t x‖ ^ 2) S) →
    IntervalIntegrable work volume a b → IntervalIntegrable energy volume a b →
    (∫ t in a..b, |work t|) ≤ 3 * C * (L' / 4 + K * L) * ∫ t in a..b, energy t := by
  intro v B X A W raised σ work energy hEnergy hWork hEnergyInt
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |work t| ≤ 3 * C * (L' / 4 + K * L) * energy t := by
    have h := abs_integral_periodicTerminalWeightedAnnular_cutoffCorrections_le
      scale (F t) (center t) (hw t ht) O (g t) hχ (hΨ t ht).1 (hΨ t ht).2 hS hOutside
      hC (hFrame t ht) hK hL' hχRange hGrad (hTest t ht) (hTestGrad t ht)
    simpa only [v, B, X, A, W, raised, σ, work, energy, parabolicFrame] using h (hEnergy t ht)
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab hWork.abs (hEnergyInt.const_mul _) hpoint

#print axioms abs_integral_periodicTerminalWeightedAnnular_cutoffCorrections_le
#print axioms integral_abs_periodicTerminalWeightedAnnular_cutoffCorrections_le

end NavierStokes
