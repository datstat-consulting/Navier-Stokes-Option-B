import AffineMetricLeakageOffBandBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem exists_leakage_scale_threshold {A δ : ℝ} (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, A * scale ^ (-(1 / 9 : ℝ)) < δ := by
  have hlim : Tendsto (fun x : ℝ => x ^ ((1 / 9 : ℝ))) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨L, hL⟩ := tendsto_atTop_atTop.mp hlim (A / δ + 1)
  refine ⟨max 1 L, le_max_left _ _, fun scale hscale => ?_⟩
  have hpos : 0 < scale := zero_lt_one.trans_le ((le_max_left _ _).trans hscale)
  have hr := hL scale ((le_max_right _ _).trans hscale)
  have hpow : 0 < scale ^ (1 / 9 : ℝ) := Real.rpow_pos_of_pos hpos _
  rw [Real.rpow_neg hpos.le, ← div_eq_mul_inv]
  apply (div_lt_iff₀ hpow).mpr
  have hh := (div_lt_iff₀ hδ).mp ((lt_add_one (A / δ)).trans_le hr)
  simpa only [mul_comm] using hh

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2500000 in
/-- The two heat-floor coefficient exponents overcome the square-root
    growth of the cell energy norm. One scale threshold suppresses the
    full metric and drift commutator trace for every test of bounded norm
    and every window of the fixed maximum length. -/
theorem exists_affineMetricLeakageFamilyTrace_small_above_scale
    {ι : Type*} {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {G₀ S₀ T₀ M₀ B₀ E Z H δ : ℝ}
    (hG₀ : 0 ≤ G₀) (hS₀ : 0 ≤ S₀) (hT₀ : 0 ≤ T₀) (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hE : 0 ≤ E) (hZ : 0 ≤ Z) (hH : 0 ≤ H) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∀ a b : ℝ, a ≤ b → b - a ≤ H →
    ∀ (G S T : ℝ → Packet →L[ℝ] Packet) (U s : ℝ → Packet)
      (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)),
    (∀ t ∈ Icc a b, ‖G t‖ ≤ G₀) →
    (∀ t ∈ Icc a b, ‖S t‖ ≤ S₀ * scale ^ (-(11 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, ‖T t‖ ≤ T₀ * scale ^ (-(19 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, ∀ l y, |ρ t l y| ≤ M₀ * scale ^ (-(19 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, ∀ y, |schwartzDriftDivergence (ρ t) y| ≤ B₀ * scale ^ (-(19 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, ‖U t‖ ≤ E * Real.sqrt scale) →
    (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
    (∀ i t, t ∈ Icc a b → w i t ∈ packetFourierBand K ∧ ‖w i t‖ ≤ Z) →
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    let leak := affineMetricLeakageFamilyTrace P C G S T U s w ρ
    (∀ i, ContinuousOn (leak i) (Icc a b)) →
    ∀ i, |∫ t in a..b, leak i t| < δ := by
  let C₀ := ((S₀ + T₀) * (1 + 3 * G₀) + 2 * (((9 * (2 * Real.pi) * M₀) * ‖C‖) + B₀)) * Z * E
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  obtain ⟨Λ, hΛ, hsmall⟩ := exists_leakage_scale_threshold (A := H * C₀) hδ
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale a b hab hlen G S T U s w ρ hG hS hT hρ hdiv hU hs hw
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P leak hcontinuous i
  have hscale₁ : 1 ≤ scale := hΛ.trans hscale
  have hpositive : 0 < scale := zero_lt_one.trans_le hscale₁
  let d := scale ^ (-(11 / 18 : ℝ))
  let e := scale ^ (-(19 / 18 : ℝ))
  have hd : 0 ≤ d := Real.rpow_nonneg hpositive.le _
  have he : 0 ≤ e := Real.rpow_nonneg hpositive.le _
  have hdge : e ≤ d := Real.rpow_le_rpow_of_exponent_le hscale₁ (by norm_num)
  have hcombine : d * Real.sqrt scale = scale ^ (-(1 / 9 : ℝ)) := by
    dsimp only [d]
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hpositive]
    norm_num
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) : |leak i t| ≤ C₀ * scale ^ (-(1 / 9 : ℝ)) := by
    have hb := affineMetricLeakageFamilyTrace_le_cutoff_norm hK C hC G S T U s w ρ i t
      (mul_nonneg hM₀ he) (mul_nonneg hB₀ he) (hρ t ht) (hdiv t ht) (hs t ht) (hw i t ht).1
    have hT' : ‖T t‖ ≤ T₀ * d :=
      (hT t ht).trans (mul_le_mul_of_nonneg_left hdge hT₀)
    have hM' : M₀ * e ≤ M₀ * d := mul_le_mul_of_nonneg_left hdge hM₀
    have hB' : B₀ * e ≤ B₀ * d := mul_le_mul_of_nonneg_left hdge hB₀
    have hS' : ‖S t‖ ≤ S₀ * d := hS t ht
    have hb' :
        (((‖S t‖ + ‖T t‖) * (1 + 3 * ‖G t‖)) + 2 * ((9 * (2 * Real.pi) * (M₀ * e)) * ‖C‖ + B₀ * e)) *
          ‖w i t‖ * ‖U t‖ ≤
        ((((S₀ * d + T₀ * d) * (1 + 3 * G₀)) +
          2 * ((9 * (2 * Real.pi) * (M₀ * d)) * ‖C‖ + B₀ * d)) * Z) * (E * Real.sqrt scale) := by
      have hg' : 1 + 3 * ‖G t‖ ≤ 1 + 3 * G₀ :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hG t ht) (by norm_num))
      have hhead : (‖S t‖ + ‖T t‖) * (1 + 3 * ‖G t‖) ≤
          (S₀ * d + T₀ * d) * (1 + 3 * G₀) :=
        mul_le_mul (add_le_add hS' hT') hg' (by positivity) (by positivity)
      have htail : ((9 * (2 * Real.pi) * (M₀ * e)) * ‖C‖ + B₀ * e) ≤
          ((9 * (2 * Real.pi) * (M₀ * d)) * ‖C‖ + B₀ * d) :=
        add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hM' (by positivity)) (norm_nonneg C)) hB'
      have hsum := add_le_add hhead (mul_le_mul_of_nonneg_left htail (by norm_num : (0 : ℝ) ≤ 2))
      exact mul_le_mul
        (mul_le_mul hsum (hw i t ht).2 (norm_nonneg _) (by positivity))
        (hU t ht) (norm_nonneg _) (by positivity)
    refine hb.trans (hb'.trans_eq ?_)
    rw [← hcombine]
    dsimp only [C₀]
    ring
  calc
    _ ≤ ∫ t in a..b, |leak i t| := by
      simpa only [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm (f := leak i) hab
    _ ≤ ∫ _ in a..b, C₀ * scale ^ (-(1 / 9 : ℝ)) :=
      intervalIntegral.integral_mono_on hab ((hcontinuous i).abs.intervalIntegrable_of_Icc hab)
        intervalIntegrable_const hpoint
    _ = (b - a) * (C₀ * scale ^ (-(1 / 9 : ℝ))) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ H * (C₀ * scale ^ (-(1 / 9 : ℝ))) :=
      mul_le_mul_of_nonneg_right hlen (by positivity)
    _ < δ := by rw [← mul_assoc]; exact hsmall scale hscale

end NavierStokes
