import AffineBesselDirection
import AffineProjectedBesselDiffusion
import RootTerminalStressDivergence

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem affineBesselStressDivergence_sub (G : C³ ≃L[ℂ] C³) (s : ℝ) (hs : 1 ≤ s)
    (S T : Stress) :
    affineBesselStressDivergence G s hs (S - T) =
      affineBesselStressDivergence G s hs S - affineBesselStressDivergence G s hs T := by
  apply eq_sub_iff_add_eq.mpr
  rw [← affineBesselStressDivergence_add, sub_add_cancel]

private theorem negativeBesselSnapshot_sub_smul {s : ℝ} (hs : 0 ≤ s) (ν : ℝ) (u v : Packet) :
    negativeBesselSnapshot (F := C³) s hs (u - ν • v) =
      negativeBesselSnapshot (F := C³) s hs u - ν • negativeBesselSnapshot (F := C³) s hs v := by
  let J : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  change J (u - ν • v) = J u - ν • J v
  rw [map_sub, map_smul]

set_option maxHeartbeats 1200000 in
/-- The pressure-free quadratic work and viscous work in a collar
    discrepancy combine with the derivative of the signed velocity
    discrepancy. All three terms lie in the same root time norm. -/
theorem exists_memLp_rootSignedOverlapMomentum
    {μ : Measure ℝ} {s ν : ℝ} (hs : 1 ≤ s) (hν : 0 ≤ ν)
    (U W z₁ z₂ : ℝ → Packet) (J : Set ℝ)
    (A : ℝ → V ≃L[ℝ] V) (G : ℝ → C³ ≃L[ℂ] C³) (Snew Sold : ℝ → Stress)
    (h₁ : ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (U t - W t) (z₁ t))
    (h₂ : ∀ᵐ t ∂μ, RepresentsFourierSobolev 2 (U t - W t) (z₂ t)) :
    let d (t : ℝ) := derivWithin (fun r => U r - W r) J t
    let T (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs) (d t)
    let Visc (t : ℝ) := affineBesselMetricDiffusion s hs (A t) (z₁ t)
    let Quad (t : ℝ) := affineBesselStressDivergence (G t) s hs (Snew t - Sold t)
    let R (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs)
        (d t - ν • affinePhysicalMetricDiffusion (A t) (z₂ t)) +
      (affineBesselStressDivergence (G t) s hs (Snew t) - affineBesselStressDivergence (G t) s hs (Sold t))
    ∀ (hT : MemLp T (4 / 3) μ) (hV : MemLp Visc (4 / 3) μ) (hQ : MemLp Quad (4 / 3) μ),
      ∃ hR : MemLp R (4 / 3) μ,
        hR.toLp R = hT.toLp T - ν • hV.toLp Visc + hQ.toLp Quad ∧
        ‖hR.toLp R‖ ≤ ‖hT.toLp T‖ + ν * ‖hV.toLp Visc‖ + ‖hQ.toLp Quad‖ := by
  intro d T Visc Quad R hT hV hQ
  have hEq : R =ᵐ[μ] fun t => T t - ν • Visc t + Quad t := by
    filter_upwards [h₁, h₂] with t hz₁ hz₂
    have hphys := (represents_affineBesselMetricDiffusion_of_orderTwo hs (A t) hz₁ hz₂).unique
      (represents_negativeBesselSnapshot s (zero_le_one.trans hs)
        (affinePhysicalMetricDiffusion (A t) (z₂ t)))
    dsimp only [R, T, Visc, Quad]
    rw [← affineBesselStressDivergence_sub, negativeBesselSnapshot_sub_smul, ← hphys]
  let ViscScaled (t : ℝ) := ν • Visc t
  have hv : MemLp ViscScaled (4 / 3) μ := hV.const_smul ν
  let Q := (T - ViscScaled) + Quad
  have hQsum : MemLp Q (4 / 3) μ := (hT.sub hv).add hQ
  have hR : MemLp R (4 / 3) μ := hQsum.ae_eq hEq.symm
  let t₀ : Lp Packet (4 / 3) μ := hT.toLp T
  let v₀ : Lp Packet (4 / 3) μ := hV.toLp Visc
  let q₀ : Lp Packet (4 / 3) μ := hQ.toLp Quad
  have htoLp : hR.toLp R = hT.toLp T - ν • hV.toLp Visc + hQ.toLp Quad := by
    change hR.toLp R = t₀ - ν • v₀ + q₀
    apply Lp.ext
    filter_upwards [hR.coeFn_toLp, hEq, hT.coeFn_toLp, hV.coeFn_toLp, hQ.coeFn_toLp,
      Lp.coeFn_add (t₀ - ν • v₀) q₀, Lp.coeFn_sub t₀ (ν • v₀), Lp.coeFn_smul ν v₀]
      with t hrt ht hTt hVt hQt ha hb hc
    change (t₀ - ν • v₀ + q₀) t = (t₀ - ν • v₀) t + q₀ t at ha
    change (t₀ - ν • v₀) t = t₀ t - (ν • v₀) t at hb
    change (ν • v₀) t = ν • v₀ t at hc
    change t₀ t = T t at hTt
    change v₀ t = Visc t at hVt
    change q₀ t = Quad t at hQt
    calc
      _ = R t := hrt
      _ = T t - ν • Visc t + Quad t := ht
      _ = _ := by rw [ha, hb, hc, hTt, hVt, hQt]
  refine ⟨hR, htoLp, ?_⟩
  rw [htoLp]
  calc
    _ ≤ ‖hT.toLp T - ν • hV.toLp Visc‖ + ‖hQ.toLp Quad‖ := norm_add_le _ _
    _ ≤ _ := by
      have hvnorm : ‖ν • v₀‖ = ν * ‖v₀‖ := by rw [norm_smul, Real.norm_of_nonneg hν]
      exact add_le_add (by simpa only [hvnorm] using norm_sub_le t₀ (ν • v₀)) le_rfl

end NavierStokes
