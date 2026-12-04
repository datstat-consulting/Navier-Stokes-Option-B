import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace NavierStokes

/-- Volume of the normalized spherical layer containing the lattice cells
    of a frequency strip around radius `r`. -/
noncomputable def periodicAnnularBoundaryLayerVolume (r width scale : ℝ) : ℝ :=
  (4 * Real.pi / 3) *
    ((((r + width) / (2 * Real.pi)) + 2 / scale) ^ 3 -
      (((r - width) / (2 * Real.pi)) - 2 / scale) ^ 3)

/-- Fix the width of the smooth transition before setting the lower bound
    on scale. Beyond that bound both boundary layers have arbitrarily
    small total normalized volume. -/
theorem exists_periodicAnnularBoundaryLayerVolume_lt
    {lo hi δ : ℝ} (hlo : 0 < lo) (hhi : lo < hi) (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ε < lo ∧ lo + ε ≤ hi - ε ∧
      ∃ scale₀ : ℝ, 1 ≤ scale₀ ∧ ∀ scale ≥ scale₀,
        2 ≤ (lo - ε) * scale / (2 * Real.pi) ∧
        periodicAnnularBoundaryLayerVolume lo ε scale +
          periodicAnnularBoundaryLayerVolume hi ε scale < δ := by
  let c := 2 * Real.pi
  have hc : 0 < c := by dsimp only [c]; positivity
  let layer (r t : ℝ) := (4 * Real.pi / 3) * ((r / c + t) ^ 3 - (r / c - t) ^ 3)
  have hLayer (r : ℝ) : Continuous (layer r) :=
    continuous_const.mul (((continuous_const.add continuous_id).pow 3).sub
      ((continuous_const.sub continuous_id).pow 3))
  have hcont : ContinuousAt (fun t => layer lo t + layer hi t) (0 : ℝ) :=
    ((hLayer lo).add (hLayer hi)).continuousAt
  obtain ⟨ρ, hρ, hSmall⟩ := Metric.continuousAt_iff.mp hcont δ hδ
  let ε := min (lo / 2) (min ((hi - lo) / 4) (c * ρ / 4))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  have hεlo : ε < lo := (min_le_left _ _).trans_lt (by linarith)
  have hεgap : ε ≤ (hi - lo) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hεcap : ε ≤ c * ρ / 4 := (min_le_right _ _).trans (min_le_right _ _)
  let scale₀ := max 1 (max (8 / ρ) (2 * c / (lo - ε)))
  have hscale₀ : 1 ≤ scale₀ := le_max_left _ _
  refine ⟨ε, hε, hεlo, by linarith, scale₀, hscale₀, ?_⟩
  intro scale hscale₀'
  have hs : 0 < scale := (zero_lt_one.trans_le hscale₀).trans_le hscale₀'
  have hlarge : 2 * c / (lo - ε) ≤ scale :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hscale₀'
  have hinner : 2 ≤ (lo - ε) * scale / c := (le_div_iff₀ hc).mpr (by
    simpa only [mul_comm scale] using (div_le_iff₀ (sub_pos.mpr hεlo)).mp hlarge)
  have hscaleρ : 8 / ρ ≤ scale :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hscale₀'
  have hcell : 2 / scale ≤ ρ / 4 := (div_le_iff₀ hs).mpr (by
    have h8 := (div_le_iff₀ hρ).mp hscaleρ
    rw [div_mul_eq_mul_div]
    linarith only [h8, show ρ * scale = scale * ρ from mul_comm _ _])
  have hwidth : ε / c ≤ ρ / 4 := (div_le_iff₀ hc).mpr (by
    simpa only [div_mul_eq_mul_div, mul_comm c] using hεcap)
  let t := ε / c + 2 / scale
  have ht₀ : 0 ≤ t := add_nonneg (div_nonneg hε.le hc.le) (div_nonneg (by norm_num) hs.le)
  have ht : dist t 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht₀]
    dsimp only [t]
    linarith only [hcell, hwidth, hρ]
  have hvol (r : ℝ) : periodicAnnularBoundaryLayerVolume r ε scale = layer r t := by
    dsimp only [periodicAnnularBoundaryLayerVolume, layer, t, c]
    ring
  have hBound := hSmall ht
  simp only [Real.dist_eq, layer, add_zero, sub_zero, sub_self, mul_zero] at hBound
  refine ⟨hinner, ?_⟩
  rw [hvol, hvol]
  exact (le_abs_self _).trans_lt (by simpa only [layer, add_zero] using hBound)

#print axioms exists_periodicAnnularBoundaryLayerVolume_lt

end NavierStokes
