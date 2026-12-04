import AffineResidualBridge
import LacunaryCompactness
import ParabolicAffineMomentum
import PeriodicTorus
import Restart

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem reset_complexVelocity_norm_le (v : Space) :
    ‖complexAffineVelocity v‖ ≤ 3 * ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i : Fin 3, ‖v i‖ ^ 2 := by
      simp only [complexAffineVelocity, WithLp.ofLp_toLp, Complex.norm_real]
    _ ≤ ∑ _ : Fin 3, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = 3 * ‖v‖ ^ 2 := by simp [nsmul_eq_mul]
    _ ≤ _ := by nlinarith [sq_nonneg ‖v‖]

private theorem reset_complexVelocity_zero : complexAffineVelocity 0 = 0 := by
  apply PiLp.ext
  intro i
  simp [complexAffineVelocity]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Uniformly bounded spatial slices give an inverse-scale bound on
    the exact cutoff affine one-form. -/
theorem exists_cutoff_parabolicAffineSlice_inverseScale_of_uniform_bound
    {E U : ℝ} (hE : 0 ≤ E) (hU₀ : 0 ≤ U)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ B ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) →
      ∀ (center : Space) (F : Space ≃L[ℝ] Space), ‖F.toContinuousLinearMap‖ ≤ E →
      ∀ (w : Space → Space), (∀ x, ‖w x‖ ≤ U) → ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity (χ y • ((scale : ℝ)⁻¹ •
        spatialTranspose F.toContinuousLinearMap (w (affinePosition (scale : ℝ) center F (chart y)))))) →
      ‖v‖ ≤ B / (scale : ℝ) := by
  let K := tsupport χ
  have hK : IsCompact K := hc
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  obtain ⟨B₁, hB₁⟩ := hK.exists_bound_of_continuousOn hχ.continuousOn
  let C := |B₁|
  have hC (x : V) : |χ x| ≤ C := by
    by_cases hx : x ∈ K
    · exact ((Real.norm_eq_abs _).symm.le.trans (hB₁ x hx)).trans (le_abs_self B₁)
    · have hχzero : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [hχzero, abs_zero, C, abs_nonneg]
  let A := 3 * (C * (‖spatialTranspose‖ * E * U))
  have hA : 0 ≤ A := by dsimp only [A, C]; positivity
  let m := (vol K).toReal
  let B := Real.sqrt m * A
  have hm : 0 ≤ m := ENNReal.toReal_nonneg
  refine ⟨B, mul_nonneg (Real.sqrt_nonneg _) hA, ?_⟩
  intro scale hscale center F hF w hU v hv
  let a : ℝ := scale
  have ha : 0 < a := hscale
  have hna : 0 ≤ A / a := div_nonneg hA ha.le
  have hpoint (x : V) : ‖complexAffineVelocity
      (χ x • (a⁻¹ • spatialTranspose F.toContinuousLinearMap (w (affinePosition a center F (chart x)))))‖ ≤ A / a := by
    let value := w (affinePosition a center F (chart x))
    let L := F.toContinuousLinearMap
    have hw : ‖value‖ ≤ U := hU _
    have hL : ‖L‖ ≤ E := hF
    have htrans : ‖spatialTranspose L value‖ ≤ ‖spatialTranspose‖ * E * U := by
      calc
        _ ≤ ‖spatialTranspose L‖ * ‖value‖ := (spatialTranspose L).le_opNorm value
        _ ≤ (‖spatialTranspose‖ * E) * U :=
          mul_le_mul ((spatialTranspose.le_opNorm L).trans
            (mul_le_mul_of_nonneg_left hL (norm_nonneg _))) hw (norm_nonneg _) (by positivity)
    change ‖complexAffineVelocity (χ x • (a⁻¹ • spatialTranspose L value))‖ ≤ A / a
    calc
      _ ≤ 3 * ‖χ x • (a⁻¹ • spatialTranspose L value)‖ := reset_complexVelocity_norm_le _
      _ = 3 * (|χ x| * (a⁻¹ * ‖spatialTranspose L value‖)) := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
      _ ≤ 3 * (C * (a⁻¹ * (‖spatialTranspose‖ * E * U))) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul (hC x)
          (mul_le_mul_of_nonneg_left htrans (inv_nonneg.mpr ha.le)) (by positivity) (abs_nonneg _)) (by norm_num)
      _ = A / a := by dsimp only [A]; rw [div_eq_mul_inv]; ring
  have hi : Integrable (fun x : V => ‖v x‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have hwhole : (∫ x in K, ‖v x‖ ^ 2) = ‖v‖ ^ 2 := by
    rw [← integral_indicator hKm, ← integral_sq_norm_lp_eq v]
    apply integral_congr_ae
    filter_upwards [hv] with x hx
    by_cases hk : x ∈ K
    · rw [indicator_of_mem hk]
    · rw [indicator_of_notMem hk, hx, image_eq_zero_of_notMem_tsupport hk, zero_smul,
        reset_complexVelocity_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  letI : IsFiniteMeasure ((volume : Measure V).restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hcint : Integrable (fun _ : V => (A / a) ^ 2) ((volume : Measure V).restrict K) := integrable_const _
  have hconstEq : (∫ _ : V in K, (A / a) ^ 2) = m * (A / a) ^ 2 := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def]
  have hsq : ‖v‖ ^ 2 ≤ m * (A / a) ^ 2 := by
    rw [← hwhole, ← hconstEq]
    apply integral_mono_ae hi.integrableOn hcint
    filter_upwards [hv.filter_mono (ae_mono Measure.restrict_le_self)] with x hx
    rw [hx]
    exact pow_le_pow_left₀ (norm_nonneg _) (hpoint x) 2
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hA
  apply (sq_le_sq₀ (norm_nonneg _) (div_nonneg hB ha.le)).mp
  calc
    ‖v‖ ^ 2 ≤ m * (A / a) ^ 2 := hsq
    _ = (Real.sqrt m * (A / a)) ^ 2 := by
      rw [mul_pow (Real.sqrt m) (A / a), Real.sq_sqrt hm]
    _ = (B / a) ^ 2 := by
      dsimp only [B]
      simp only [div_eq_mul_inv, mul_assoc]

#print axioms exists_cutoff_parabolicAffineSlice_inverseScale_of_uniform_bound

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- On a fixed regular slice, the norm of every cutoff parabolic one-form is
    bounded by a common constant divided by its scale. The constant depends
    on the cutoff and the frame bound, uniformly over centers and clocks. -/
theorem SolvesOn.exists_periodicAffine_cutoff_reset_inverseScale
    {T ν reset E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ B ≥ (0 : ℝ), ∀ (scale : ℝˣ), 0 < (scale : ℝ) →
      ∀ (clock : ℝ → ℝ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ),
      clock t = reset → ‖(F t).toContinuousLinearMap‖ ≤ E → ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity
        (χ y • affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (chart y, t))) →
      ‖v‖ ≤ B / (scale : ℝ) := by
  have hslice := hu.smoothPeriodicSolenoidal_slice hr
  obtain ⟨B₀, hB₀⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_periodicTorusLift hslice.2.1 hslice.1.continuous).continuousOn
  let U := |B₀|
  have hU (x : Space) : ‖u (x, reset)‖ ≤ U := by
    have h := hB₀ (torusPoint x) (mem_univ _)
    rw [periodicTorusLift_torusPoint hslice.2.1] at h
    exact h.trans (le_abs_self B₀)
  obtain ⟨B, hB, hBound⟩ := exists_cutoff_parabolicAffineSlice_inverseScale_of_uniform_bound hE
    (abs_nonneg B₀) χ hχ hc
  refine ⟨B, hB, ?_⟩
  intro scale hscale clock center F t ht hF v hv
  refine hBound scale hscale (center t) (F t) hF (fun x => u (x, reset)) hU v ?_
  filter_upwards [hv] with y hy
  simpa only [parabolicOneForm_eq, ht, affinePosition] using hy

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Above a scale fixed before the choice of chart and packet, every bounded
    packet pairing with the cutoff state lies below the reset frontier. -/
theorem SolvesOn.exists_periodicAffine_cutoff_reset_below_frontier
    {T ν reset E detectorBound frontier : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : reset ∈ Ico 0 T) (hE : 0 ≤ E)
    (hdetectorBound : 0 ≤ detectorBound) (hfrontier : 0 < frontier)
    (χ : V → ℝ) (hχ : Continuous χ) (hc : HasCompactSupport χ) :
    ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      ∀ (clock : ℝ → ℝ) (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space) (t : ℝ),
      clock t = reset → ‖(F t).toContinuousLinearMap‖ ≤ E → ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity
        (χ y • affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (chart y, t))) →
      ∀ ψ : Packet, ‖ψ‖ ≤ detectorBound → |⟪v, ψ⟫_ℝ| < frontier := by
  obtain ⟨B, hB, hnorm⟩ := hu.exists_periodicAffine_cutoff_reset_inverseScale hr hE χ hχ hc
  let Λ := 1 + B * detectorBound / frontier
  have hΛ : 1 ≤ Λ := le_add_of_nonneg_right (div_nonneg (mul_nonneg hB hdetectorBound) hfrontier.le)
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale clock center F t ht hF v hv ψ hψ
  have ha : 0 < (scale : ℝ) := zero_lt_one.trans_le (hΛ.trans hscale)
  have hlower : B * detectorBound / frontier < (scale : ℝ) := by
    apply lt_of_lt_of_le _ hscale
    dsimp only [Λ]
    linarith
  have hprod : B * detectorBound < (scale : ℝ) * frontier :=
    (div_lt_iff₀ hfrontier).mp hlower
  calc
    |⟪v, ψ⟫_ℝ| ≤ ‖v‖ * ‖ψ‖ := abs_real_inner_le_norm _ _
    _ ≤ (B / (scale : ℝ)) * detectorBound :=
      mul_le_mul (hnorm scale ha clock center F t ht hF v hv) hψ (norm_nonneg _) (div_nonneg hB ha.le)
    _ < frontier := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ ha, mul_comm frontier]
      exact hprod

end NavierStokes
