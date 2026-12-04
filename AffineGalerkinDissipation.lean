import AffineGalerkinRigidity
import AffineGradientExtraction

/-!
# Ancient rigidity from stripwise dissipation estimates

A single diagonal subsequence supplies the coherent cutoff gradient
limits in the affine energy argument.
-/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

private noncomputable abbrev stripVolume (a b : ℝ) :=
  (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc a b))

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private noncomputable abbrev cutoff (χ : Space → ℝ) (k : ℕ) := scaledCutoff (↑(k + 1) : ℝ) χ

private theorem measurable_affine_dissipation_density {F : ℝ → Space ≃L[ℝ] Space}
    {g : Spacetime → SpatialGradientTensor}
    (hF : Measurable fun r => (F r).symm.toContinuousLinearMap) (hg : Measurable g) :
    Measurable fun z : Spacetime => ‖affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap (g z)‖ ^ 2 := by
  let A (z : Spacetime) := affineGradientTensorOperator (F z.2).symm.toContinuousLinearMap
  have hFinv : Measurable (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) := hF.comp measurable_snd
  have hA : Measurable A := continuous_affineGradientTensorOperator.measurable.comp hFinv
  let q (z : Spacetime) := (A z, g z)
  have hq : Measurable q := hA.prodMk hg
  let d (z : (SpatialGradientTensor →L[ℝ] SpatialGradientTensor) × SpatialGradientTensor) := ‖z.1 z.2‖ ^ 2
  have hd : Continuous d := (continuous_fst.clm_apply continuous_snd).norm.pow 2
  change Measurable (d ∘ q)
  exact hd.measurable.comp hq

set_option maxHeartbeats 950000 in
/-- Stripwise dissipation bounds give the coherent gradient subsequence
    for the signed energy argument. The same subsequence preserves the
    endpoint convergence and the physical residual-work limit. -/
theorem ancient_zero_of_affine_galerkin_dissipation_bounds_of_signed_balances_of_spatial_slices
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {w R : ℕ → Velocity} {B : ℝ → ℝ → ℝ} {C : ℕ → ℝ}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hlimFm : Measurable fun r => (F r).symm.toContinuousLinearMap)
    (hwMeas : ∀ n, Measurable (w n))
    (hw : ∀ n t, t ≤ 0 → ContDiff ℝ ∞ (fun x : Space => w n (x, t)))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hInv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n,
      ContinuousOn (fun r => (frame n r).symm.toContinuousLinearMap) (Icc s t))
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hgradLp : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (hgradBound : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k)
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hSigned : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) t + ν *
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n r) (w n) (x, r)) ≤
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) s +
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 *
          dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) +
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  obtain ⟨φ, g, hφ, hg, hgradient⟩ :=
    exists_coherent_affineCutoffGradient_subsequence_of_strip hgradLp C hgradBound
  have hsub := hφ.tendsto_atTop
  have hcut (s t : ℝ) (ht : t ≤ 0) (k : ℕ) :=
    hgradient s t ht (contDiff_expandingCutoff hχ k).continuous (hasCompactSupport_expandingCutoff hχc k)
      (fun x => hχb ((↑(k + 1) : ℝ)⁻¹ • x))
  let localTensor (s t : ℝ) (k : ℕ) : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure (cutoff χ k) s t) :=
    if ht : t ≤ 0 then (hcut s t ht k).choose else 0
  have hlocal (s t : ℝ) (ht : t ≤ 0) (k : ℕ) : ∀ᵐ z ∂affineCutoffCylinderMeasure (cutoff χ k) s t,
      localTensor s t k z = cutoff χ k z.1 • g z := by
    rw [show localTensor s t k = (hcut s t ht k).choose from dif_pos ht]
    exact (hcut s t ht k).choose_spec.1
  have hd := measurable_affine_dissipation_density hlimFm hg
  let sourceTensor (s t : ℝ) (ht : t ≤ 0) (k n : ℕ) :=
    affineCutoffGradientLp_of_strip (contDiff_expandingCutoff hχ k).continuous
      (hasCompactSupport_expandingCutoff hχc k)
      (memLp_affineSpatialGradient_of_ancient_strips (hgradLp (φ n)) (a := s) ht)
  refine ancient_zero_of_affine_galerkin_product_limits_of_signed_balances_of_spatial_slices (ν := ν) (M := M) (D := D)
    (F := F) (g := g) (u := u) (W := W) (B := B)
    (w := w ∘ φ) (R := R ∘ φ)
    (snapshots := snapshots ∘ φ) (frame := frame ∘ φ)
    (localTensor := localTensor) (sourceTensor := sourceTensor)
    hχ hχc hν hD hχb hχone hu hcompact (fun n => hsnapshots (φ n)) ?_
    hW hWmeas hg hd (fun n => hwMeas (φ n)) (fun n => hw (φ n)) hframe (fun n => hFM (φ n))
    (fun s t hst ht n => hInv s t hst ht (φ n)) hlimFc
    (fun s t hst ht ε hε => hsub.eventually (hframes s t hst ht ε hε))
    (fun n => hsnapshotRep (φ n)) (fun s t k _ ht => hlocal s t ht k)
    (fun s t ht k n => ae_affineCutoffGradientLp_of_strip_eq (contDiff_expandingCutoff hχ k).continuous
      (hasCompactSupport_expandingCutoff hχc k)
      (memLp_affineSpatialGradient_of_ancient_strips (hgradLp (φ n)) (a := s) ht))
    (fun s t _ ht k z => ?_)
    (fun s t hst ht k => (hResidualWork s t hst ht k).comp hsub)
    (fun s t hst ht k => hsub.eventually (hSigned s t hst ht k))
  · intro k
    exact Metric.tendstoUniformlyOn_iff.mpr fun ε hε =>
      hsub.eventually (Metric.tendstoUniformlyOn_iff.mp (hsnapshotLimit k) ε hε)
  · rw [show localTensor s t k = (hcut s t ht k).choose from dif_pos ht]
    exact (hcut s t ht k).choose_spec.2 z

set_option maxHeartbeats 900000 in
/-- The smooth signed-balance endpoint follows from the spatial slice
    statement using the same stripwise dissipation estimates. -/
theorem ancient_zero_of_affine_galerkin_dissipation_bounds_of_signed_balances
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {w R : ℕ → Velocity} {B : ℝ → ℝ → ℝ} {C : ℕ → ℝ}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hlimFm : Measurable fun r => (F r).symm.toContinuousLinearMap)
    (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hInv : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n,
      ContinuousOn (fun r => (frame n r).symm.toContinuousLinearMap) (Icc s t))
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hgradLp : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (hgradBound : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k)
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hSigned : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) t + ν *
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n r) (w n) (x, r)) ≤
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) s +
        (∫ r in s..t, ∫ x, cutoff χ k x ^ 2 *
          dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) +
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 :=
  ancient_zero_of_affine_galerkin_dissipation_bounds_of_signed_balances_of_spatial_slices hχ hχc hν hD hχb hχone
    hu hcompact hsnapshots hsnapshotLimit hW hWmeas hlimFm
    (fun n => (hw n).continuous.measurable) (fun n _ _ => (hw n).comp (contDiff_id.prodMk contDiff_const))
    hframe hFM hInv hlimFc hframes hsnapshotRep hgradLp hgradBound hResidualWork hSigned

set_option maxHeartbeats 1300000 in
/-- The smooth affine momentum equation supplies the signed balances
    needed by the stripwise dissipation limit. -/
theorem ancient_zero_of_affine_galerkin_dissipation_bounds_of_residualWork
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν γ M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {frameDerivative : ℕ → ℝ → Space →L[ℝ] Space}
    {w v R : ℕ → Velocity} {p : ℕ → Pressure} {B : ℝ → ℝ → ℝ} {C : ℕ → ℝ}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hlimFm : Measurable fun r => (F r).symm.toContinuousLinearMap)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t →
      HasDerivWithinAt (fun q => (frame n q).toContinuousLinearMap) (frameDerivative n r) (Icc s t) r)
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ≤ 0 → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ≤ 0 → ∀ x,
      spatialDivergence (fun y => affineSharp (frame n t) (w n (y, t))) x = 0)
    (hEq : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t → ∀ x,
      HasDerivWithinAt (fun q => w n (x, q))
        (spatialTranspose (frameDerivative n r)
          (spatialTranspose (frame n r).symm.toContinuousLinearMap (w n (x, r))) +
          (ν • affineDiffusion (frame n r) (w n) (x, r) - spatialFDeriv (w n) (x, r) (v n (x, r)) -
            γ • spatialPressureGradient (p n) (x, r) + R n (x, r))) (Icc s t) r)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hgradLp : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (hgradBound : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k)
    (hResidualWork : ∀ s t, s ≤ t → t ≤ 0 → ∀ k,
      Tendsto (fun n => ∫ r in s..t, ∫ x,
        cutoff χ k x ^ 2 * dotVelocity (affineSharp (frame n r) (w n (x, r))) (R n (x, r))) atTop (𝓝 0))
    (hboundary : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      (∫ r in s..t, ∫ x, affineCutoffBoundaryWork (cutoff χ k) (frame n) (w n) (v n) (p n) ν γ (x, r)) ≤
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  refine ancient_zero_of_affine_galerkin_dissipation_bounds_of_signed_balances (B := B)
    hχ hχc hν hD hχb hχone hu hcompact hsnapshots hsnapshotLimit hW hWmeas hlimFm
    hw hframe hFM
    (fun s t hst ht n r hr => (affineFrame_symm_hasDerivWithinAt (hF s t hst ht n r hr)).continuousWithinAt)
    hlimFc hframes hsnapshotRep hgradLp hgradBound hResidualWork ?_
  intro s t hst ht k
  filter_upwards [hboundary s t hst ht k] with n hn
  have h := affineCutoffEnergy_balance hst (contDiff_expandingCutoff hχ k)
    (hasCompactSupport_expandingCutoff hχc k) (hw n) (hv n) (hp n) (hR n)
    (hF s t hst ht n) (fun r hr => hdiv n r (hr.2.trans ht))
    (fun r hr => hsharp n r (hr.2.trans ht)) (hEq s t hst ht n)
  linarith [h, hn]

set_option maxHeartbeats 950000 in
/-- Stripwise dissipation and local Sobolev control of the residuals
    give the physical residual-work limit required by ancient rigidity. -/
theorem ancient_zero_of_affine_galerkin_dissipation_bounds
    [MeasurableSpace AffinePacketVectorL2] [BorelSpace AffinePacketVectorL2]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν γ M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    {snapshots : ℕ → ℝ → AffinePacketVectorL2} {u : ℝ → AffinePacketVectorL2}
    {W : Velocity}
    {F : ℝ → Space ≃L[ℝ] Space} {frame : ℕ → ℝ → Space ≃L[ℝ] Space}
    {frameDerivative : ℕ → ℝ → Space →L[ℝ] Space}
    {w v R : ℕ → Velocity} {p : ℕ → Pressure} {B : ℝ → ℝ → ℝ} {C : ℕ → ℝ}
    (hu : Continuous u) (hcompact : IsCompact (closure (u '' Iic 0)))
    (hsnapshots : ∀ n, Continuous (snapshots n))
    (hsnapshotLimit : ∀ k : ℕ, TendstoUniformlyOn snapshots u atTop (Icc (-(k : ℝ)) 0))
    (hW : ∀ t ≤ 0, ∀ᵐ x ∂volume, u t x = complexAffineVelocity (W (chart x, t)))
    (hWmeas : Measurable W)
    (hlimFm : Measurable fun r => (F r).symm.toContinuousLinearMap)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hv : ∀ n, ContDiff ℝ ∞ (v n))
    (hp : ∀ n, ContDiff ℝ ∞ (p n)) (hR : ∀ n, Continuous (R n))
    (hframe : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFM : ∀ n t, t ≤ 0 → ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧
      ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hF : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t →
      HasDerivWithinAt (fun q => (frame n q).toContinuousLinearMap) (frameDerivative n r) (Icc s t) r)
    (hlimFc : ∀ s t : ℝ, s ≤ t → t ≤ 0 →
      ContinuousOn (fun r => (F r).symm.toContinuousLinearMap) (Icc s t))
    (hframes : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ ε > 0, ∀ᶠ n in atTop, ∀ r ∈ Icc s t,
      ‖(frame n r).toContinuousLinearMap - (F r).toContinuousLinearMap‖ < ε)
    (hdiv : ∀ n t, t ≤ 0 → ∀ x, spatialDivergence (fun y => v n (y, t)) x = 0)
    (hsharp : ∀ n t, t ≤ 0 → ∀ x,
      spatialDivergence (fun y => affineSharp (frame n t) (w n (y, t))) x = 0)
    (hEq : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ n r, r ∈ Icc s t → ∀ x,
      HasDerivWithinAt (fun q => w n (x, q))
        (spatialTranspose (frameDerivative n r)
          (spatialTranspose (frame n r).symm.toContinuousLinearMap (w n (x, r))) +
          (ν • affineDiffusion (frame n r) (w n) (x, r) - spatialFDeriv (w n) (x, r) (v n (x, r)) -
            γ • spatialPressureGradient (p n) (x, r) + R n (x, r))) (Icc s t) r)
    (hsnapshotRep : ∀ n t, t ≤ 0 → ∀ᵐ x ∂volume,
      snapshots n t x = complexAffineVelocity (w n (chart x, t)))
    (hgradLp : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (hgradBound : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k)
    (hSobolev : ∀ s t, s ≤ t → t ≤ 0 → ∀ k, AffineCutoffSobolevControl (cutoff χ k) s t w R)
    (hboundary : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      (∫ r in s..t, ∫ x, affineCutoffBoundaryWork (cutoff χ k) (frame n) (w n) (v n) (p n) ν γ (x, r)) ≤
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B s t) :
    ∀ t ≤ 0, u t = 0 := by
  refine ancient_zero_of_affine_galerkin_dissipation_bounds_of_residualWork
    hχ hχc hν hD hχb hχone hu hcompact hsnapshots hsnapshotLimit hW hWmeas hlimFm
    hw hv hp hR hframe hFM hF hlimFc hframes hdiv hsharp hEq hsnapshotRep hgradLp hgradBound ?_ hboundary
  intro s t hst ht k
  exact (hSobolev s t hst ht k).tendsto_residualWork_zero (contDiff_expandingCutoff hχ k)
    (hasCompactSupport_expandingCutoff hχc k) hst ((norm_nonneg _).trans (hFM 0 t ht).2)
    (fun n r hr => (affineFrame_symm_hasDerivWithinAt (hF s t hst ht n r hr)).continuousWithinAt)
    (fun n r hr => (hFM n r (hr.2.trans ht)).2)

end NavierStokes
