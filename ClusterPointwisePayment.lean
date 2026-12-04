import SourcePayment

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

/-- The complete sector cluster at one time, retaining a single
    coefficient per primary detector. -/
noncomputable def ownedSectorCluster {ι ρ H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → H) (t : ℝ) : H := by
  classical
  exact ∑ i ∈ primary.filter (fun i => t ∈ intervals i), coeff i • ∑ j ∈ sectors, G i j t

set_option maxHeartbeats 6000000 in
/-- The paper's pointwise cluster bound depends on the number of active
    ownership intervals and sectors, not on the total number of primaries. -/
theorem norm_ownedSectorCluster_le {ι ρ H : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [NormedSpace ℂ H]
    (primary : Finset ι) (sectors : Finset ρ) (intervals : ι → Set ℝ)
    (coeff : ι → ℂ) (G : ι → ρ → ℝ → H) (t C : ℝ) (M : ℕ)
    (hC : 0 ≤ C) (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : (primary.filter (fun i => t ∈ intervals i)).card ≤ M)
    (hsector : ∀ i ∈ primary, t ∈ intervals i → ∀ j ∈ sectors, ‖G i j t‖ ≤ C) :
    ‖ownedSectorCluster primary sectors intervals coeff G t‖ ≤
      (sectors.card : ℝ) * C * Real.sqrt M := by
  classical
  let active := primary.filter (fun i => t ∈ intervals i)
  let A : ℝ := (sectors.card : ℝ) * C
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hcard : (active.card : ℝ) ≤ (M : ℝ) := by exact_mod_cast hoverlap
  have hcoeffActive : (∑ i ∈ active, ‖coeff i‖ ^ 2) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => sq_nonneg ‖coeff i‖)).trans hcoeff
  have hsum : ∑ i ∈ active, ‖coeff i‖ ≤ Real.sqrt M := by
    have hcs := Real.sum_mul_le_sqrt_mul_sqrt active (fun _ => (1 : ℝ)) (fun i => ‖coeff i‖)
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
    have hroot : Real.sqrt (∑ i ∈ active, ‖coeff i‖ ^ 2) ≤ 1 := by
      simpa using Real.sqrt_le_sqrt hcoeffActive
    calc
      _ ≤ Real.sqrt (active.card : ℝ) * Real.sqrt (∑ i ∈ active, ‖coeff i‖ ^ 2) := hcs
      _ ≤ Real.sqrt (M : ℝ) * 1 :=
        mul_le_mul (Real.sqrt_le_sqrt hcard) hroot (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := mul_one _
  have hinner (i : ι) (hi : i ∈ active) : ‖∑ j ∈ sectors, G i j t‖ ≤ A := by
    calc
      _ ≤ ∑ j ∈ sectors, ‖G i j t‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ sectors, C := Finset.sum_le_sum fun j hj =>
        hsector i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2 j hj
      _ = A := by simp [A, nsmul_eq_mul]
  change ‖∑ i ∈ active, coeff i • ∑ j ∈ sectors, G i j t‖ ≤ A * Real.sqrt M
  calc
    _ ≤ ∑ i ∈ active, ‖coeff i • ∑ j ∈ sectors, G i j t‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ active, ‖coeff i‖ * A := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hinner i hi) (norm_nonneg _)
    _ = A * ∑ i ∈ active, ‖coeff i‖ := by rw [← Finset.sum_mul, mul_comm]
    _ ≤ A * Real.sqrt M := mul_le_mul_of_nonneg_left hsum hA

set_option maxHeartbeats 6000000 in
/-- A charged cluster with bounded overlap pays physical dissipation at
    the root wavelength, uniformly in the number of primary tests. -/
theorem SolvesOn.root_payment_of_ownedSectorCluster
    {ι ρ : Type*} [DecidableEq ι] {T ν scale origin r s d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (base : Space)
    (primary : Finset ι) (sectors : Finset ρ) (hsectors : sectors.Nonempty)
    (intervals : ι → Set ℝ) (coeff : ι → ℂ)
    (G : ι → ρ → ℝ → Lp ℂ 2 ((normalizedFrequencyMeasure scale).prod (normalizedFrequencyMeasure scale)))
    (C : ℝ) (hC : 0 < C) (M : ℕ) (hM : 0 < M)
    (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : ∀ᵐ t ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      (primary.filter (fun i => t ∈ intervals i)).card ≤ M)
    (hsector : ∀ᵐ t ∂volume.restrict (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)),
      ∀ i ∈ primary, t ∈ intervals i → ∀ j ∈ sectors, ‖G i j t‖ ≤ C)
    (hpair : IntegrableOn (fun t => ⟪normalizedFourierSourceAt hu hscale origin t,
      ownedSectorCluster primary sectors intervals coeff G t⟫_ℂ)
      (Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)))
    (hcharge : d ≤ ‖∫ t in Ioc (normalizedTime scale origin r) (normalizedTime scale origin s),
      ⟪normalizedFourierSourceAt hu hscale origin t, ownedSectorCluster primary sectors intervals coeff G t⟫_ℂ‖) :
    (ν * d / ((sectors.card : ℝ) * C * Real.sqrt M)) * scale⁻¹ ≤
      (dissipationMeasure T ν base u (Ioc r s)).toReal := by
  classical
  have hcount : 0 < (sectors.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hsectors
  have hM' : 0 < (M : ℝ) := by exact_mod_cast hM
  have hK : 0 < (sectors.card : ℝ) * C * Real.sqrt M :=
    mul_pos (mul_pos hcount hC) (Real.sqrt_pos.mpr hM')
  apply root_payment_of_periodic_source_charge hu hν hscale hr hrs hs base hK
    (ownedSectorCluster primary sectors intervals coeff G) hpair _ hcharge
  filter_upwards [hoverlap, hsector] with t ht hbound
  exact norm_ownedSectorCluster_le primary sectors intervals coeff G t C M hC.le hcoeff ht hbound

end NavierStokes
