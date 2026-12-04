import AffineGalerkinDissipation
import RootAncientVelocityRepresentative
import RootClampedStripGradient

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev cutoff (χ : Space → ℝ) (k : ℕ) := scaledCutoff (↑(k + 1) : ℝ) χ

set_option maxHeartbeats 2200000 in
/-- An ancient limit of the finite root packets must vanish when the
    signed physical cutoff balances have vanishing residual work and the
    stripwise Fourier dissipation is bounded. The balances are required
    on the valid portions of the original root clocks. -/
theorem ancient_zero_of_bandedRoot_signedCutoffBalances
    [MeasurableSpace Packet] [BorelSpace Packet]
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {ν M D : ℝ} (hν : 0 < ν)
    (hD : ∀ x, ‖fderiv ℝ χ x‖ ≤ D) (hχb : ∀ x, |χ x| ≤ 1)
    (hχone : ∀ x, ‖x‖ ≤ 1 → χ x = 1)
    (length : ℕ → ℝ) (hLength₀ : ∀ n, 0 ≤ length n) (hLength : Tendsto length atTop atTop)
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n)) (u : ℕ → ℝ → Packet) (W : C(ℝ, Packet))
    (hcompact : IsCompact (closure (W '' Iic 0)))
    (hU : ∀ n, ContinuousOn (u n) (Icc (-(length n)) 0))
    (hW : ∀ k : ℕ, TendstoUniformlyOn u W atTop (Icc (-(k : ℝ)) 0))
    (hBand : ∀ n t, t ∈ Icc (-(length n)) 0 → u n t ∈ packetFourierBand (K n))
    (hReal : ∀ n t, t ∈ Icc (-(length n)) 0 → rootPacketRealProjection (u n t) = u n t)
    (hWReal : ∀ t ≤ 0, rootPacketRealProjection (W t) = W t)
    (frame : ℕ → ℝ → Space ≃L[ℝ] Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hFrame : ∀ n, ContinuousOn (fun t => (frame n t).symm.toContinuousLinearMap) (Icc (-(length n)) 0))
    (hFrameBound : ∀ n t, t ∈ Icc (-(length n)) 0 →
      ‖(frame n t).toContinuousLinearMap‖ ≤ M ∧ ‖(frame n t).symm.toContinuousLinearMap‖ ≤ M)
    (hF : Continuous (fun t => (F t).symm.toContinuousLinearMap))
    (hFBound : ∀ t ≤ 0, ‖(F t).toContinuousLinearMap‖ ≤ M ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ M)
    (hFrameLimit : ∀ k : ℕ, TendstoUniformlyOn (fun n t => (frame n t).toContinuousLinearMap)
      (fun t => (F t).toContinuousLinearMap) atTop (Icc (-(k : ℝ)) 0))
    (R : ℕ → Velocity) (B : ℝ → ℝ → ℝ) (C : ℕ → ℝ) :
    let μ (k : ℕ) := (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)
    let w (n : ℕ) := rootBandRealVelocity (K n) (hK n) (u n)
    let work (k n : ℕ) (t : ℝ) := ∫ x, cutoff χ k x ^ 2 *
      dotVelocity (affineSharp (frame n t) (w n (x, t))) (R n (x, t))
    (∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ t, (∫ ξ, ‖radialFourierGradient (u n t) ξ‖ ^ 2) ∂μ k) ≤ C k) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k, Tendsto (fun n => ∫ t in a..b, work k n t) atTop (𝓝 0)) →
    (∀ a b, a ≤ b → b ≤ 0 → ∀ k, ∀ᶠ n in atTop,
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) b + ν *
        (∫ t in a..b, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n t) (w n) (x, t)) ≤
      affineCutoffEnergy (cutoff χ k) (frame n) (w n) a + (∫ t in a..b, work k n t) +
        (2 * (((↑(k + 1) : ℝ)⁻¹) * D)) * B a b) →
    ∀ t ≤ 0, W t = 0 := by
  intro μ w work hBudget hWork hSigned
  let τ (n : ℕ) := affineTimeClamp (-(length n)) 0
  let U (n : ℕ) := u n ∘ τ n
  let v (n : ℕ) := rootBandRealVelocity (K n) (hK n) (U n)
  let G (n : ℕ) := frame n ∘ τ n
  have hClamp (n : ℕ) (t : ℝ) := affineTimeClamp_mem (neg_nonpos.mpr (hLength₀ n)) t
  have hG (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(length n)) 0) : G n t = frame n t :=
    congrArg (frame n) (affineTimeClamp_eq ht)
  have hSlice (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(length n)) 0) :
      (fun x => v n (x, t)) = fun x => w n (x, t) := by
    funext x
    change rootBandRealEvaluation (K n) (hK n) x (u n (τ n t)) = _
    rw [show τ n t = t from affineTimeClamp_eq ht]
    rfl
  obtain ⟨hUC, hVC, hVS, hRep, hGrad, hGradBound⟩ :=
    clampedRootVelocity_physicalGradient_of_radialBudgets length hLength₀ hLength K hK u hU hBand hReal C hBudget
  have hULim (k : ℕ) : TendstoUniformlyOn U W atTop (Icc (-(k : ℝ)) 0) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [tendsto_atTop.mp hLength (k : ℝ), Metric.tendstoUniformlyOn_iff.mp (hW k) ε hε]
      with n hn hDist t ht
    rw [show U n t = u n t from congrArg (u n) (affineTimeClamp_eq (Icc_subset_Icc_left (neg_le_neg hn) ht))]
    exact hDist t ht
  obtain ⟨Vlim, hVlim, hVrep⟩ := exists_measurable_ancientVelocity_of_uniform_snapshots U W v
    (fun n => (hVC n).measurable) hULim (fun _ => Eventually.of_forall fun n t _ => hRep n t) hWReal
  have hGC (n : ℕ) : Continuous (fun t => (G n t).symm.toContinuousLinearMap) :=
    (hFrame n).comp_continuous (continuous_affineTimeClamp _ _) (hClamp n)
  have hWindow (a b : ℝ) (hb : b ≤ 0) :
      ∀ᶠ n in atTop, Icc a b ⊆ Icc (-(length n)) 0 := by
    filter_upwards [tendsto_atTop.mp hLength (-a)] with n hn
    exact Icc_subset_Icc (neg_le.mp hn) hb
  have hFrames (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 0) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, ∀ t ∈ Icc a b, ‖(G n t).toContinuousLinearMap - (F t).toContinuousLinearMap‖ < ε := by
    obtain ⟨k, hk⟩ := exists_nat_ge (-a)
    have hSub : Icc a b ⊆ Icc (-(k : ℝ)) 0 := Icc_subset_Icc (neg_le.mp hk) hb
    filter_upwards [hWindow a b hb, Metric.tendstoUniformlyOn_iff.mp (hFrameLimit k) ε hε]
      with n hIn hDist t ht
    rw [hG n t (hIn ht)]
    simpa only [dist_comm, dist_eq_norm] using hDist t (hSub ht)
  let workG (k n : ℕ) (t : ℝ) := ∫ x, cutoff χ k x ^ 2 *
    dotVelocity (affineSharp (G n t) (v n (x, t))) (R n (x, t))
  have hWorkG (a b : ℝ) (hab : a ≤ b) (hb : b ≤ 0) (k : ℕ) :
      (fun n => ∫ t in a..b, work k n t) =ᶠ[atTop] (fun n => ∫ t in a..b, workG k n t) := by
    filter_upwards [hWindow a b hb] with n hIn
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp only [work, workG, hG n t (hIn ht), congrFun (hSlice n t (hIn ht))]
  refine ancient_zero_of_affine_galerkin_dissipation_bounds_of_signed_balances_of_spatial_slices
    (M := M) (ν := ν) (D := D) (u := W) (snapshots := U) (F := F) (frame := G)
    (w := v) (W := Vlim) (R := R) (B := B) (C := C)
    hχ hχc hν hD hχb hχone W.continuous hcompact hUC hULim hVrep hVlim hF.measurable
    (fun n => (hVC n).measurable) (fun n t _ => hVS n t) hFBound
    (fun n t _ => hFrameBound n _ (hClamp n t)) (fun _ _ _ _ n => (hGC n).continuousOn)
    (fun _ _ _ _ => hF.continuousOn) hFrames (fun n t _ => hRep n t) hGrad hGradBound
    (fun a b hab hb k => (hWork a b hab hb k).congr' (hWorkG a b hab hb k)) ?_
  intro a b hab hb k
  filter_upwards [hWindow a b hb, hSigned a b hab hb k, hWorkG a b hab hb k] with n hIn hn hForce
  have hEnergy (t : ℝ) (ht : t ∈ Icc a b) :
      affineCutoffEnergy (cutoff χ k) (G n) (v n) t = affineCutoffEnergy (cutoff χ k) (frame n) (w n) t := by
    simp only [affineCutoffEnergy, hG n t (hIn ht), congrFun (hSlice n t (hIn ht))]
  have hDiss :
      (∫ t in a..b, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (G n t) (v n) (x, t)) =
        ∫ t in a..b, ∫ x, cutoff χ k x ^ 2 * affineOneFormDissipation (frame n t) (w n) (x, t) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hab] at ht
    simp only [affineOneFormDissipation, spatialFDeriv, hG n t (hIn ht), hSlice n t (hIn ht)]
  change affineCutoffEnergy (cutoff χ k) (G n) (v n) b + ν * _ ≤
    affineCutoffEnergy (cutoff χ k) (G n) (v n) a + (∫ t in a..b, workG k n t) + _
  rw [hEnergy b ⟨hab, le_rfl⟩, hEnergy a ⟨le_rfl, hab⟩, hDiss, ← hForce]
  exact hn

#print axioms ancient_zero_of_bandedRoot_signedCutoffBalances

end NavierStokes
