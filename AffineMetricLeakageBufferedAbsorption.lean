import AffineMetricLeakageOffBandBound
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem buffered_adjoint_apply_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : H →L[ℝ] H) (x : H) :
    ‖A.adjoint x‖ ≤ ‖A‖ * ‖x‖ := by
  have h := A.adjoint.le_opNorm x
  rw [ContinuousLinearMap.adjoint.norm_map] at h
  exact h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2800000 in
/-- The exact five-term leakage is small on bounded windows with a buffered
    Fourier projection and a small Leray defect on that same band. The
    order-one drift commutator transposes to the band-limited test. -/
theorem exists_affineMetricLeakageFamilyTrace_small_of_buffered_band
    {ι : Type*} {K : Set V} (hK : IsCompact K)
    (C : Packet →L[ℝ] Packet)
    (hC : ∀ v ∈ packetFourierBand K, RepresentsFourierSobolev 1 v (C v))
    {G₀ S₀ T₀ M₀ B₀ E₀ L₀ Z H δ : ℝ}
    (hG₀ : 0 ≤ G₀) (hS₀ : 0 ≤ S₀) (hT₀ : 0 ≤ T₀) (hM₀ : 0 ≤ M₀) (hB₀ : 0 ≤ B₀)
    (hE₀ : 0 ≤ E₀) (hL₀ : 0 ≤ L₀) (hZ : 0 ≤ Z) (hδ : 0 < δ) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
    ∀ a b : ℝ, a ≤ b → b - a ≤ H →
    ∀ (G S T : ℝ → Packet →L[ℝ] Packet) (U s : ℝ → Packet)
      (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)),
    (∀ t ∈ Icc a b, ‖G t‖ ≤ G₀) →
    (∀ t ∈ Icc a b, ‖S t‖ ≤ S₀ * scale ^ (-(11 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, ‖T t‖ ≤ T₀ * scale ^ (17 / 18 : ℝ)) →
    (∀ t ∈ Icc a b, ∀ l y, |ρ t l y| ≤ M₀ * scale ^ (17 / 18 : ℝ)) →
    (∀ t ∈ Icc a b, ∀ y, |schwartzDriftDivergence (ρ t) y| ≤ B₀ * scale ^ (-(1 / 18 : ℝ))) →
    (∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) →
    (∀ i t, t ∈ Icc a b → w i t ∈ packetFourierBand K ∧ ‖w i t‖ ≤ Z) →
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    (∀ t ∈ Icc a b, ‖U t - P (U t)‖ ≤ E₀ * scale ^ (-(3 / 2 : ℝ))) →
    (∀ t ∈ Icc a b, ‖P (U t) - G t (P (U t))‖ ≤ L₀ * scale ^ (-(1 : ℝ))) →
    let leak := affineMetricLeakageFamilyTrace P C G S T U s w ρ
    (∀ i, ContinuousOn (leak i) (Icc a b)) →
    ∀ i, |∫ t in a..b, leak i t| < δ := by
  let B := ((9 * (2 * Real.pi) * M₀) * ‖C‖ + B₀)
  let D := (1 + 2 * G₀) * E₀ + L₀
  let A := ((S₀ + T₀) * D + B * E₀) * Z
  have hD₀ : 0 ≤ D := by dsimp only [D]; positivity
  have hA : 0 ≤ A := by dsimp only [A, B]; positivity
  have hlim : Tendsto (fun x : ℝ => x ^ (1 / 18 : ℝ)) atTop atTop :=
    tendsto_rpow_atTop (by norm_num)
  obtain ⟨Λ, hΛ⟩ := tendsto_atTop_atTop.mp hlim (H * A / δ + 1)
  refine ⟨max 1 Λ, le_max_left _ _, ?_⟩
  intro scale hLarge a b hab hLength G S T U s w ρ hG hS hT hρ hdiv hs hw
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  intro P hOff hLeray leak hContinuous i
  have hOne : 1 ≤ scale := (le_max_left _ _).trans hLarge
  have hScale : 0 < scale := zero_lt_one.trans_le hOne
  let m := scale ^ (17 / 18 : ℝ)
  let e := scale ^ (-(1 : ℝ))
  let r := scale ^ (-(1 / 18 : ℝ))
  have hm : 0 ≤ m := Real.rpow_nonneg hScale.le _
  have he : 0 ≤ e := Real.rpow_nonneg hScale.le _
  have hr : 0 ≤ r := Real.rpow_nonneg hScale.le _
  have hOffRate : scale ^ (-(3 / 2 : ℝ)) ≤ e := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  have hSRate : scale ^ (-(11 / 18 : ℝ)) ≤ m := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  have hDivRate : r ≤ m := Real.rpow_le_rpow_of_exponent_le hOne (by norm_num)
  have hRate : m * e = r := by
    dsimp only [m, e, r]
    rw [← Real.rpow_add hScale]
    norm_num
  have hPoint (t : ℝ) (ht : t ∈ Icc a b) : |leak i t| ≤ A * r := by
    have hOff' : ‖U t - P (U t)‖ ≤ E₀ * e :=
      (hOff t ht).trans (mul_le_mul_of_nonneg_left hOffRate hE₀)
    let d : Packet := U t - P (U t)
    let l : Packet := P (U t) - G t (P (U t))
    let g : Packet := U t - G t (U t)
    have hSplit : g = d + l - G t d := by
      dsimp only [d, l, g]
      rw [map_sub]
      abel
    have hD : ‖g‖ + ‖G t‖ * ‖d‖ ≤ D * e := by
      have hg : ‖g‖ ≤ ‖d‖ + ‖l‖ + ‖G t‖ * ‖d‖ := by
        rw [hSplit]
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) ((G t).le_opNorm d))
      have hgd : ‖G t‖ * ‖d‖ ≤ G₀ * (E₀ * e) :=
        mul_le_mul (hG t ht) hOff' (norm_nonneg _) hG₀
      calc
        _ ≤ ‖d‖ + ‖l‖ + ‖G t‖ * ‖d‖ + ‖G t‖ * ‖d‖ := add_le_add hg le_rfl
        _ ≤ E₀ * e + L₀ * e + G₀ * (E₀ * e) + G₀ * (E₀ * e) :=
          add_le_add (add_le_add (add_le_add hOff' (hLeray t ht)) hgd) hgd
        _ = _ := by dsimp only [D]; ring
    have hTAdj := buffered_adjoint_apply_le (T t) (w i t)
    have hOps : ‖S t‖ * ‖w i t‖ + ‖(T t).adjoint (w i t)‖ ≤ ((S₀ + T₀) * m) * Z := by
      calc
        _ ≤ (‖S t‖ + ‖T t‖) * ‖w i t‖ := by
          rw [add_mul]
          exact add_le_add le_rfl hTAdj
        _ ≤ ((S₀ + T₀) * m) * Z := by
          refine mul_le_mul ?_ (hw i t ht).2 (norm_nonneg _) (by positivity)
          rw [add_mul]
          exact add_le_add ((hS t ht).trans (mul_le_mul_of_nonneg_left hSRate hS₀)) (hT t ht)
    let head : ℝ := ⟪S t g, w i t⟫_ℝ + ⟪S t (G t d), w i t⟫_ℝ -
      ⟪g, (T t).adjoint (w i t)⟫_ℝ - ⟪G t d, (T t).adjoint (w i t)⟫_ℝ
    have hCore : |head| ≤ ((S₀ + T₀) * m * Z) * (D * e) :=
      (affineMetricProjected_leakage_bound P (G t) (S t) (T t) (U t) (w i t)).trans
        (mul_le_mul hOps hD (by positivity) (by positivity))
    have hComm := affineBand_commutator_le_offBand hK C hC (ρ t) (mul_nonneg hM₀ hm)
      (mul_nonneg hB₀ hr) (hρ t ht) (hdiv t ht) (U t) (s t) (w i t) (hs t ht) (hw i t ht).1
    have hCoeff : (9 * (2 * Real.pi) * (M₀ * m)) * ‖C‖ + B₀ * r ≤ B * m := by
      calc
        _ ≤ (9 * (2 * Real.pi) * (M₀ * m)) * ‖C‖ + B₀ * m :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hDivRate hB₀)
        _ = _ := by dsimp only [B]; ring
    have hComm' : |⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ| ≤
        B * m * Z * (E₀ * e) := hComm.trans (mul_le_mul
          (mul_le_mul hCoeff (hw i t ht).2 (norm_nonneg _) (by dsimp only [B]; positivity))
          hOff' (norm_nonneg _) (by dsimp only [B]; positivity))
    let comm : ℝ := ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ
    change |head - comm| ≤ _
    refine (abs_sub _ _).trans ((add_le_add hCore hComm').trans_eq ?_)
    rw [← hRate]
    dsimp only [A]
    ring
  calc
    _ ≤ ∫ t in a..b, |leak i t| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f := leak i) hab
    _ ≤ ∫ _ in a..b, A * r := intervalIntegral.integral_mono_on hab
      ((hContinuous i).abs.intervalIntegrable_of_Icc hab) intervalIntegrable_const hPoint
    _ = (b - a) * (A * r) := by rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ H * (A * r) := mul_le_mul_of_nonneg_right hLength (mul_nonneg hA hr)
    _ < δ := by
      have hLower := hΛ scale ((le_max_right _ _).trans hLarge)
      have hp : 0 < scale ^ (1 / 18 : ℝ) := Real.rpow_pos_of_pos hScale _
      rw [← mul_assoc, show r = (scale ^ (1 / 18 : ℝ))⁻¹ from Real.rpow_neg hScale.le _, ← div_eq_mul_inv]
      apply (div_lt_iff₀ hp).mpr
      have hStrict := (div_lt_iff₀ hδ).mp ((lt_add_one (H * A / δ)).trans_le hLower)
      simpa only [mul_comm] using hStrict

#print axioms exists_affineMetricLeakageFamilyTrace_small_of_buffered_band

end NavierStokes
