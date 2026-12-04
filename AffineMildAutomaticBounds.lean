import AffineMildSobolevConvergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

/-- Strong Lp convergence supplies a uniform eventual Lp bound. -/
theorem eventually_eLpNorm_le_of_strong_convergence
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure X} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {v : ℕ → X → H} {v₀ : X → H}
    (hv : ∀ n, MemLp (v n) p μ) (hv₀ : MemLp v₀ p μ)
    (hlim : Tendsto (fun n => (eLpNorm (fun t => v n t - v₀ t) p μ).toReal)
      atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (eLpNorm (v n) p μ).toReal ≤ C := by
  refine ⟨1 + (eLpNorm v₀ p μ).toReal, ?_⟩
  have hevent : ∀ᶠ n in atTop, (eLpNorm (fun t => v n t - v₀ t) p μ).toReal < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hevent] with n hn
  let d (t : X) := v n t - v₀ t
  have hd : MemLp d p μ := by
    simpa only [d, Pi.sub_apply] using (hv n).sub hv₀
  have hsum := eLpNorm_add_le hd.aestronglyMeasurable hv₀.aestronglyMeasurable hp
  have hfun : d + v₀ = v n := by
    funext t
    simp only [Pi.add_apply, d, sub_add_cancel]
  rw [hfun] at hsum
  have hfin := ENNReal.add_ne_top.mpr ⟨hd.eLpNorm_lt_top.ne, hv₀.eLpNorm_lt_top.ne⟩
  have h := ENNReal.toReal_mono hfin hsum
  rw [ENNReal.toReal_add hd.eLpNorm_lt_top.ne hv₀.eLpNorm_lt_top.ne] at h
  have hn' : (eLpNorm d p μ).toReal ≤ 1 := by simpa only [d] using hn.le
  linarith only [h, hn']

set_option maxHeartbeats 2000000 in
/-- Strong convergence of both opposite Sobolev coordinates is enough
    for convergence of physical residual work; no separate bound on
    the approximating adjoint tests is required. -/
theorem tendsto_integral_physicalResidualPairing_of_strong_coordinates_auto
    {F X : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [IsScalarTower ℝ ℂ F] [MeasurableSpace X] {μ : Measure X} {s : ℝ}
    {r u d z : ℕ → X → L² F} {r₀ u₀ d₀ z₀ : X → L² F}
    (hd : ∀ n, MemLp (d n) (4 / 3) μ) (hd₀ : MemLp d₀ (4 / 3) μ)
    (hz : ∀ n, MemLp (z n) 4 μ) (hz₀ : MemLp z₀ 4 μ)
    (hdlim : Tendsto (fun n => (eLpNorm (fun t => d n t - d₀ t) (4 / 3) μ).toReal)
      atTop (𝓝 0))
    (hzlim : Tendsto (fun n => (eLpNorm (fun t => z n t - z₀ t) 4 μ).toReal)
      atTop (𝓝 0))
    (hr : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r n t) (d n t))
    (hu : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u n t) (z n t))
    (hr₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r₀ t) (d₀ t))
    (hu₀ : ∀ᵐ t ∂μ, RepresentsFourierSobolev s (u₀ t) (z₀ t)) :
    Tendsto (fun n => ∫ t, (⟪r n t, u n t⟫_ℂ).re ∂μ) atTop
      (𝓝 (∫ t, (⟪r₀ t, u₀ t⟫_ℂ).re ∂μ)) := by
  obtain ⟨C, hbound⟩ := eventually_eLpNorm_le_of_strong_convergence
    (show (1 : ℝ≥0∞) ≤ 4 by norm_num) hz hz₀ hzlim
  exact tendsto_integral_physicalResidualPairing_of_strong_coordinates
    hd hd₀ hz hz₀ hbound hdlim hzlim hr hu hr₀ hu₀

end NavierStokes
