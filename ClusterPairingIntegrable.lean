import ClusterPointwisePayment

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- A finite ownership cluster is square-integrable when its sector tests
    are square-integrable and its ownership intervals are measurable. -/
theorem memLp_ownedSectorCluster {ι ρ H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {μ : Measure ℝ}
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → H)
    (hinterval : ∀ i ∈ primary, MeasurableSet (intervals i))
    (hG : ∀ i ∈ primary, ∀ j ∈ sectors, MemLp (G i j) 2 μ) :
    MemLp (ownedSectorCluster primary sectors intervals coeff G) 2 μ := by
  classical
  have hsum : MemLp (fun t => ∑ i ∈ primary,
      (intervals i).indicator (fun t => coeff i • ∑ j ∈ sectors, G i j t) t) 2 μ := by
    apply memLp_finset_sum
    intro i hi
    have hi' : MemLp (fun t => ∑ j ∈ sectors, G i j t) 2 μ :=
      memLp_finset_sum sectors (fun j hj => hG i hi j hj)
    exact (hi'.const_smul (coeff i)).indicator (hinterval i hi)
  refine MemLp.ae_eq ?_ hsum
  filter_upwards with t
  unfold ownedSectorCluster
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases ht : t ∈ intervals i
  · simp [ht]
  · simp [ht]

/-- The raw source pairs integrably with a finite measurable ownership
    cluster whenever its sector tests are square-integrable. -/
theorem integrable_ownedSectorCluster_pairing {ι ρ H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μ : Measure ℝ}
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → H) (F : ℝ → H)
    (hinterval : ∀ i ∈ primary, MeasurableSet (intervals i))
    (hG : ∀ i ∈ primary, ∀ j ∈ sectors, MemLp (G i j) 2 μ) (hF : MemLp F 2 μ) :
    Integrable (fun t => ⟪F t, ownedSectorCluster primary sectors intervals coeff G t⟫_ℂ) μ := by
  let P := ownedSectorCluster primary sectors intervals coeff G
  have hP := memLp_ownedSectorCluster primary sectors intervals coeff G hinterval hG
  refine (L2.integrable_inner (𝕜 := ℂ) (hF.toLp F) (hP.toLp P)).congr ?_
  filter_upwards [hF.coeFn_toLp, hP.coeFn_toLp] with t hFt hPt
  rw [hFt, hPt]

end NavierStokes
