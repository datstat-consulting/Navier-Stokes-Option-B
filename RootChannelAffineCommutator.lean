import RootChannelAffineMomentAdjoint
import RootChannelMomentOperator

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Field" => 𝓢(V, ℂ)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVol

set_option maxHeartbeats 850000 in
theorem rootFourierBand_adjoint (p : V → ℝ) (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) :
    (rootFourierBand p hp hb).adjoint = rootFourierBand p hp hb := by
  let F : Signal ≃ₗᵢ[ℂ] Signal := Lp.fourierTransformₗᵢ V ℂ
  let M : Signal →L[ℂ] Signal := realL2Multiplier p hp hb
  have hM : M.adjoint = M := realL2Multiplier_adjoint_eq p hp hb
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro f g
  change ⟪F.symm (M (F f)), g⟫_ℂ = ⟪f, F.symm (M (F g))⟫_ℂ
  calc
    _ = ⟪M (F f), F g⟫_ℂ := by
      have h := F.inner_map_map (F.symm (M (F f))) g
      rw [F.apply_symm_apply] at h
      exact h.symm
    _ = ⟪F f, M (F g)⟫_ℂ := by rw [← M.adjoint_inner_right, hM]
    _ = _ := by
      have h := F.inner_map_map f (F.symm (M (F g)))
      rw [F.apply_symm_apply] at h
      exact h

theorem norm_rootFourierBand_apply_le (p : V → ℝ) (hp : Measurable p) (hb : ∀ x, |p x| ≤ 1) (f : Signal) :
    ‖rootFourierBand p hp hb f‖ ≤ ‖f‖ := by
  let F : Signal ≃ₗᵢ[ℂ] Signal := Lp.fourierTransformₗᵢ V ℂ
  change ‖F.symm (realL2Multiplier p hp hb (F f))‖ ≤ ‖f‖
  rw [F.symm.norm_map, ← F.norm_map f]
  exact norm_realL2Multiplier_apply_le hp hb (F f)

/-- Analysis after the channel's inner frequency projection. -/
noncomputable def rootBandedChannelAnalysis
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : Field) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) : Signal →L[ℂ] PhasePacket :=
  (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.comp (rootFourierBand p hp hb)

/-- The two directions of the affine moment readout give the bounded
commutator, including the zeroth-order divergence term. -/
noncomputable def rootRankOneChannelCommutator
    (A : Signal →L[ℂ] PhasePacket) (D : PhasePacket →L[ℂ] Signal)
    (R : PhasePacket →L[ℂ] PhasePacket) (c : ℝ) : Signal →L[ℂ] Signal :=
  let TQ := D.comp (R.comp A)
  let Q := A.adjoint.comp (R.comp A)
  TQ + TQ.adjoint + (c : ℂ) • Q

set_option maxHeartbeats 1150000 in
private theorem rankOneChannel_exact_of_lift (b d : V) (Q TQ : Signal →L[ℂ] Signal)
    (hQ : Q.adjoint = Q)
    (hLift : ∀ u : Signal, ∃ w : Field, w.toLp 2 vol = Q u ∧
      TQ u = (rootChannelSpatialGradientMoment b d w).toLp 2 vol) (f : Field) :
    ∃ w : Field, w.toLp 2 vol = Q (f.toLp 2 vol) ∧
      TQ (f.toLp 2 vol) + TQ.adjoint (f.toLp 2 vol) + (⟪d, b⟫_ℝ : ℂ) • Q (f.toLp 2 vol) =
        (rootChannelSpatialGradientMoment b d w).toLp 2 vol -
          Q ((rootChannelSpatialGradientMoment b d f).toLp 2 vol) := by
  let c : ℝ := ⟪d, b⟫_ℝ
  let S := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  have hRight : -TQ.adjoint (S f) - (c : ℂ) • Q (S f) =
      Q (S (rootChannelSpatialGradientMoment b d f)) := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨w, hw, hwd⟩ := hLift u
    have hMap : S (-rootChannelSpatialGradientMoment b d w - (c : ℂ) • w) =
        -S (rootChannelSpatialGradientMoment b d w) - (c : ℂ) • S w := by
      rw [map_sub, map_neg, map_smul]
    have hPair := inner_rootChannelSpatialGradientMoment_adjoint b d w f
    change ⟪S w, S (rootChannelSpatialGradientMoment b d f)⟫_ℂ =
      ⟪S (-rootChannelSpatialGradientMoment b d w - (c : ℂ) • w), S f⟫_ℂ at hPair
    rw [hMap, inner_sub_left, inner_neg_left, inner_smul_left, Complex.conj_ofReal] at hPair
    have hMoveQ (z : Signal) : ⟪u, Q z⟫_ℂ = ⟪S w, z⟫_ℂ := by
      calc
        _ = ⟪Q.adjoint u, z⟫_ℂ := (Q.adjoint_inner_left z u).symm
        _ = _ := congrArg (fun v : Signal => ⟪v, z⟫_ℂ)
          ((congrArg (fun L : Signal →L[ℂ] Signal => L u) hQ).trans hw.symm)
    calc
      _ = -⟪S (rootChannelSpatialGradientMoment b d w), S f⟫_ℂ -
          (c : ℂ) * ⟪S w, S f⟫_ℂ := by
        rw [inner_sub_right, inner_neg_right, inner_smul_right, TQ.adjoint_inner_right,
          show TQ u = S (rootChannelSpatialGradientMoment b d w) from hwd, hMoveQ]
      _ = ⟪S w, S (rootChannelSpatialGradientMoment b d f)⟫_ℂ := hPair.symm
      _ = _ := (hMoveQ _).symm
  obtain ⟨w, hw, hwd⟩ := hLift (S f)
  refine ⟨w, hw, ?_⟩
  calc
    _ = TQ (S f) - (-TQ.adjoint (S f) - (c : ℂ) • Q (S f)) := by abel
    _ = _ := congrArg₂ (fun x y : Signal => x - y) hwd hRight

set_option maxHeartbeats 2000000 in
/-- The bounded rank-one commutator extends the exact Schwartz identity.
Both operators outside the moving phase multiplier are chosen before the mask. -/
theorem exists_rootRankOneChannelCommutator
    (p : V → ℝ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : Field) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (b d : V) :
    let P := rootFourierBand p hp.continuous.measurable hb
    let A := rootBandedChannelAnalysis p hp.continuous.measurable hb ψ hψ
    ∃ C ≥ (0 : ℝ), ∃ D : PhasePacket →L[ℂ] Signal,
      ∀ (a : V × V → ℝ) (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1),
        (∀ᵐ z ∂phaseVol, z ∉ K → a z = 0) →
        let Q := P.comp ((shortTimeAntiWick ψ hψ a ha hab).comp P)
        let U := rootRankOneChannelCommutator A D (realL2Multiplier a ha hab) ⟪d, b⟫_ℝ
        (∀ u, ‖U u‖ ≤ C * ‖u‖) ∧
        ∀ f : Field, ∃ w : Field, w.toLp 2 vol = Q (f.toLp 2 vol) ∧
          U (f.toLp 2 vol) = (rootChannelSpatialGradientMoment b d w).toLp 2 vol -
            Q ((rootChannelSpatialGradientMoment b d f).toLp 2 vol) := by
  intro P A
  obtain ⟨C, hC, M, hM, hRep⟩ := exists_rootChannelPhaseGradientMomentOperator p hp hpc hb ψ hψ hK b
  let c : ℝ := ⟪d, b⟫_ℝ
  let D := M d
  have hP : P.adjoint = P := rootFourierBand_adjoint p hp.continuous.measurable hb
  have hNormP (u : Signal) : ‖P u‖ ≤ ‖u‖ := norm_rootFourierBand_apply_le p hp.continuous.measurable hb u
  have hNormA (u : Signal) : ‖A u‖ ≤ ‖u‖ := by
    change ‖shortTimeFourierIsometry ψ hψ (P u)‖ ≤ ‖u‖
    rw [(shortTimeFourierIsometry ψ hψ).norm_map]
    exact hNormP u
  have hCa : 0 ≤ C * ‖d‖ := mul_nonneg hC (norm_nonneg _)
  refine ⟨2 * (C * ‖d‖) + |c|, by positivity, D, fun a ha hab haK => ?_⟩
  intro Q U
  let R : PhasePacket →L[ℂ] PhasePacket := realL2Multiplier a ha hab
  let TQ := D.comp (R.comp A)
  have hQR : Q = A.adjoint.comp (R.comp A) := by
    change P.comp ((shortTimeAntiWick ψ hψ a ha hab).comp P) =
      ((shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.comp P).adjoint.comp
        (R.comp ((shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.comp P))
    rw [ContinuousLinearMap.adjoint_comp, hP]
    rfl
  have hQ : Q.adjoint = Q := by
    rw [hQR, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      show R.adjoint = R from realL2Multiplier_adjoint_eq a ha hab, ContinuousLinearMap.adjoint_adjoint]
    rfl
  have hU (u : Signal) : U u = TQ u + TQ.adjoint u + (c : ℂ) • Q u := by
    change TQ u + TQ.adjoint u + (c : ℂ) • (A.adjoint.comp (R.comp A)) u = _
    exact congrArg (fun W : Signal →L[ℂ] Signal => TQ u + TQ.adjoint u + (c : ℂ) • W u) hQR.symm
  have hV (u : Signal) : ‖TQ u‖ ≤ (C * ‖d‖) * ‖u‖ :=
    (hM d (R (A u))).trans (mul_le_mul_of_nonneg_left
      ((norm_realL2Multiplier_apply_le ha hab (A u)).trans (hNormA u)) hCa)
  have hNormV : ‖TQ‖ ≤ C * ‖d‖ := TQ.opNorm_le_bound hCa hV
  have hNormQ (u : Signal) : ‖Q u‖ ≤ ‖u‖ := by
    change ‖P (shortTimeAntiWick ψ hψ a ha hab (P u))‖ ≤ ‖u‖
    exact (hNormP _).trans ((norm_antiWick_apply_le (shortTimeFourierIsometry ψ hψ) ha hab (P u)).trans (hNormP _))
  constructor
  · intro u
    rw [hU]
    have hVa : ‖TQ.adjoint u‖ ≤ (C * ‖d‖) * ‖u‖ :=
      TQ.adjoint.le_of_opNorm_le (by simpa only [ContinuousLinearMap.adjoint.norm_map] using hNormV) u
    have hQ' : ‖(c : ℂ) • Q u‖ ≤ |c| * ‖u‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hNormQ u) (abs_nonneg _)
    exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (hV u) hVa)) hQ')).trans_eq (by ring)
  · have hLift (u : Signal) : ∃ w : Field, w.toLp 2 vol = Q u ∧
        TQ u = (rootChannelSpatialGradientMoment b d w).toLp 2 vol := by
      obtain ⟨w, hw, hwd⟩ := hRep a ha hab haK (P u)
      exact ⟨w, hw, hwd d⟩
    intro f
    exact (rankOneChannel_exact_of_lift b d Q TQ hQ hLift f).imp fun w hw =>
      ⟨hw.1, (hU (f.toLp 2 vol)).trans hw.2⟩

end NavierStokes
