import AffineMetricUniformLeakageBound
import AffineMetricLeakageTime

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

set_option maxHeartbeats 6000000 in
/-- On a compact time set, fixed continuous state and operator paths and a
    uniformly bounded adjoint family give one cap for the complete leakage. -/
theorem exists_compactTime_affineMetric_leakage_family_bound
    {ι : Type*} {I : Set ℝ} (hI : IsCompact I)
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U s : ℝ → Packet) (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
    {A D W : ℝ} (hG : ContinuousOn G I) (hS : ContinuousOn S I)
    (hTbound : ∀ t ∈ I, ∀ v : Packet, ‖(T t).adjoint v‖ ≤ A * ‖v‖)
    (hU : ContinuousOn U I) (hs : ContinuousOn s I) (hρ : ∀ t ∈ I, ∀ i x, |ρ t i x| ≤ D)
    (hw : ∀ i t, t ∈ I → ‖w i t‖ ≤ W) :
    ∃ R ≥ (1 : ℝ), ∀ i t, t ∈ I →
      |⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
          ⟪U t - G t (U t), (T t).adjoint (w i t)⟫_ℝ -
          ⟪G t (U t - P (U t)), (T t).adjoint (w i t)⟫_ℝ -
          ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ| ≤
        (R * R + R * R) * ((R + R * R) + R * (R + R * R)) +
          (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R := by
  obtain ⟨BG, hBG⟩ := hI.exists_bound_of_continuousOn hG
  obtain ⟨BS, hBS⟩ := hI.exists_bound_of_continuousOn hS
  obtain ⟨BU, hBU⟩ := hI.exists_bound_of_continuousOn hU
  obtain ⟨BV, hBV⟩ := hI.exists_bound_of_continuousOn hs
  let R := 1 + ‖P‖ + ‖C‖ + |D| + |W| + |BG| + |BS| + |A| + |BU| + |BV|
  have hP0 : 0 ≤ ‖P‖ := norm_nonneg _
  have hC0 : 0 ≤ ‖C‖ := norm_nonneg _
  have hD0 := abs_nonneg D
  have hW0 := abs_nonneg W
  have hBG0 := abs_nonneg BG
  have hBS0 := abs_nonneg BS
  have hA0 := abs_nonneg A
  have hBU0 := abs_nonneg BU
  have hBV0 := abs_nonneg BV
  have hDle := le_abs_self D
  have hWle := le_abs_self W
  have hBGle := le_abs_self BG
  have hBSle := le_abs_self BS
  have hAle := le_abs_self A
  have hBUle := le_abs_self BU
  have hBVle := le_abs_self BV
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hPR : ‖P‖ ≤ R := by dsimp only [R]; linarith
  have hCR : ‖C‖ ≤ R := by dsimp only [R]; linarith
  have hDR : D ≤ R := by dsimp only [R]; linarith
  have hWR : W ≤ R := by dsimp only [R]; linarith
  have hBGR : BG ≤ R := by dsimp only [R]; linarith
  have hBSR : BS ≤ R := by dsimp only [R]; linarith
  have hAR : A ≤ R := by dsimp only [R]; linarith
  have hBUR : BU ≤ R := by dsimp only [R]; linarith
  have hBVR : BV ≤ R := by dsimp only [R]; linarith
  refine ⟨R, hR, ?_⟩
  intro i t ht
  have hTapply (v : Packet) : ‖(T t).adjoint v‖ ≤ R * ‖v‖ := by
    exact (hTbound t ht v).trans (mul_le_mul_of_nonneg_right hAR (norm_nonneg _))
  exact affineMetricProjected_complete_leakage_uniform_bound P (G t) (S t) (T t) C
    (U t) (s t) (w i t) (ρ t) hR hPR ((hBG t ht).trans hBGR) ((hBS t ht).trans hBSR)
    hTapply hCR ((hBU t ht).trans hBUR) ((hBV t ht).trans hBVR) ((hw i t ht).trans hWR)
    (fun k x => (hρ t ht k x).trans hDR)

end NavierStokes
