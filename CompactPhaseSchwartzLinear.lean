import CompactPhaseKernelIntegral
import ShortTimeFourierAdjointIntegral

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
private noncomputable abbrev phaseVol := (volume : Measure V).prod (volume : Measure V)
local notation "PhaseL2" => Lp ℂ 2 phaseVol

private noncomputable def compactPhaseSchwartzReadout
    {K : Set Phase} (hK : IsCompact K) {S : Set V} (hS : IsCompact S)
    {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k)
    (hSupport : ∀ z x, x ∉ S → k (z, x) = 0) (g : PhaseL2) : 𝓢(V, ℂ) := by
  let u (x : V) := ∫ z in K, g z • k (z, x) ∂phaseVol
  have hu : HasCompactSupport u := hS.of_isClosed_subset isClosed_closure <| by
    apply closure_minimal _ hS.isClosed
    intro x hx
    by_contra hNot
    apply hx
    simp only [u, hSupport _ _ hNot, smul_zero, integral_zero]
  exact hu.toSchwartzMap (contDiff_compactPhaseKernelIntegral hK
    (integrableOn_shortTimeFourierPhaseCoefficient hK g) hk)

/-- Compact phase coefficients integrate to a Schwartz map whenever the
jointly smooth kernel has a fixed compact output support. -/
noncomputable def compactPhaseSchwartzLinearMap
    {K : Set Phase} (hK : IsCompact K) {S : Set V} (hS : IsCompact S)
    {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) (hSupport : ∀ z x, x ∉ S → k (z, x) = 0) :
    PhaseL2 →ₗ[ℂ] 𝓢(V, ℂ) where
  toFun := compactPhaseSchwartzReadout hK hS hk hSupport
  map_add' g f := by
    apply SchwartzMap.ext
    intro x
    change (∫ z in K, (g + f : PhaseL2) z • k (z, x) ∂phaseVol) =
      (∫ z in K, g z • k (z, x) ∂phaseVol) + (∫ z in K, f z • k (z, x) ∂phaseVol)
    have hSlice : Continuous (fun z : Phase => k (z, x)) :=
      hk.continuous.comp (continuous_id.prodMk continuous_const)
    rw [← integral_add (integrableOn_phaseKernel_smul_of_continuous hK
      (integrableOn_shortTimeFourierPhaseCoefficient hK g) hSlice)
      (integrableOn_phaseKernel_smul_of_continuous hK
        (integrableOn_shortTimeFourierPhaseCoefficient hK f) hSlice)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add g f)] with z hz
    change (g + f : PhaseL2) z = g z + f z at hz
    change (g + f : PhaseL2) z • k (z, x) = g z • k (z, x) + f z • k (z, x)
    rw [hz, add_smul]
  map_smul' c g := by
    apply SchwartzMap.ext
    intro x
    change (∫ z in K, (c • g : PhaseL2) z • k (z, x) ∂phaseVol) =
      c • ∫ z in K, g z • k (z, x) ∂phaseVol
    calc
      _ = ∫ z in K, c • (g z • k (z, x)) ∂phaseVol := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul c g)] with z hz
        change (c • g : PhaseL2) z = c • g z at hz
        rw [hz, smul_smul]
        rfl
      _ = _ := integral_smul _ _

theorem compactPhaseSchwartzLinearMap_apply
    {K : Set Phase} (hK : IsCompact K) {S : Set V} (hS : IsCompact S)
    {k : Phase × V → ℂ} (hk : ContDiff ℝ ∞ k) (hSupport : ∀ z x, x ∉ S → k (z, x) = 0)
    (g : PhaseL2) (x : V) :
    compactPhaseSchwartzLinearMap hK hS hk hSupport g x = ∫ z in K, g z • k (z, x) ∂phaseVol := rfl

end NavierStokes
