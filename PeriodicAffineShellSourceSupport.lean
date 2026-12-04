import PeriodicAffineHighSourceShell

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The actual cutoff-shell source vanishes outside the spatial support of
    the fixed cutoff on every regular chart slice. -/
theorem SolvesOn.periodicAffine_shellSource_zero_off_cutoff
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (χ : V → ℝ) :
    let χS (x : Space) := χ (chart.symm x)
    ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ,
      periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t) = 0 := by
  intro χS t ht y hy
  have hevent : ∀ᶠ y' in 𝓝 y, χ y' = 0 := by
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hy] with y' hy'
    exact image_eq_zero_of_notMem_tsupport hy'
  have hconst : χS =ᶠ[𝓝 (chart y)] fun _ => 0 := by
    have h := (chart.symm.continuous.tendsto (chart y)).eventually (by
      simpa only [chart.symm_apply_apply] using hevent)
    exact h
  exact hu.periodicAffineLowCutoffShellSource_zero_of_locally_constant scale F center χS
    (chart y, t) (hclock ht) (Or.inl rfl) hconst

end NavierStokes
