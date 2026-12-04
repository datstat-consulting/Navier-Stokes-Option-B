import ClusterPointwisePayment
import PeriodicAffineOwnedRootPayment

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 10000000 in
/-- A moving affine source test with a pointwise energy bound has a
    physical-time norm bounded by the root scale times that bound. -/
theorem norm_scaled_affineMovingResidualPhysicalTest_le
    {duration origin M E R L K : ℝ} (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hK : 0 ≤ K)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
      ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1)
    (geom : MovingAffineTestGeometry duration R L e Ψ)
    (henergy : ∀ t ∈ Icc 0 duration, affineResidualTestEnergy E R (Ψ t) ≤ K ^ 2)
    {q : ℝ} (hq : normalizedTime scale origin q ∈ Icc 0 duration) :
    ‖(((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ≤
      (scale : ℝ) * K := by
  let a : ℝ := scale
  let t := normalizedTime scale origin q
  let g := (((scale : ℝ) : ℂ) ^ 2) • affineMovingResidualPhysicalTest scale origin M S center e Ψ q
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨Q, hQ, hsmooth, hsupp, _, _⟩ := geom.support
  have hΨc : HasCompactSupport (Ψ t) := hQ.of_isClosed_subset (isClosed_tsupport _) (hsupp t hq)
  have hs := norm_sq_finiteAffineResidualSource_le_core_energy_decay hM ha hMscale hE hR hlarge S hS
    (e t) (hdet t hq) (hframe t hq).1 (hframe t hq).2 (center t) (hsmooth t hq) hΨc (geom.core t hq)
  change ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 ≤
    a⁻¹ ^ 2 * affineResidualTestEnergy E R (Ψ t) at hs
  have hs' := hs.trans (mul_le_mul_of_nonneg_left (henergy t hq) (sq_nonneg a⁻¹))
  have hnormg : ‖g‖ ^ 2 = a ^ 4 * ‖affineMovingResidualPhysicalTest scale origin M S center e Ψ q‖ ^ 2 := by
    dsimp only [g, a]
    rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ha0.le]
    ring
  have hsq : ‖g‖ ^ 2 ≤ (a * K) ^ 2 := by
    rw [hnormg]
    calc
      _ ≤ a ^ 4 * (a⁻¹ ^ 2 * K ^ 2) := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ = _ := by field_simp [ha0.ne'] <;> ring
  change ‖g‖ ≤ a * K
  nlinarith [norm_nonneg g, mul_nonneg ha0.le hK]

set_option maxHeartbeats 12000000 in
/-- A cluster of moving affine source tests with bounded interval overlap
    pays physical dissipation at the root wavelength. -/
theorem SolvesOn.root_payment_of_movingAffineSectorCluster
    {ι ρ : Type*} [DecidableEq ι] {T ν duration origin M E R L K d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (scale : ℝˣ) (ha : 1 ≤ (scale : ℝ))
    (hM : 1 ≤ M) (hMscale : M ≤ (scale : ℝ)) (hE : 1 ≤ E) (hR : 0 ≤ R)
    (hlarge : 2 * R < (scale : ℝ)) (hK : 0 < K)
    (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (primary : Finset ι) (sectors : Finset ρ) (hsectors : sectors.Nonempty)
    (intervals : ι → Set ℝ) (coeff : ι → ℂ) (overlap : ℕ) (hoverlap0 : 0 < overlap)
    (center : ι → ρ → ℝ → Space) (frame : ι → ρ → ℝ → Space ≃L[ℝ] Space)
    (Ψ : ι → ρ → ℝ → Space → Space)
    (hframe : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      ‖(frame i j t).toContinuousLinearMap‖ ≤ E ∧ ‖(frame i j t).symm.toContinuousLinearMap‖ ≤ E)
    (hdet : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      LinearMap.det (frame i j t).toLinearEquiv.toLinearMap = 1)
    (geom : ∀ i ∈ primary, ∀ j ∈ sectors, MovingAffineTestGeometry duration R L (frame i j) (Ψ i j))
    (henergy : ∀ i ∈ primary, ∀ j ∈ sectors, ∀ t ∈ Icc 0 duration,
      affineResidualTestEnergy E R (Ψ i j t) ≤ K ^ 2)
    {t₀ t₁ : ℝ} (ht₀ : t₀ ∈ Icc 0 duration) (ht₁ : t₁ ∈ Icc 0 duration) (htt : t₀ < t₁)
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hcoeff : ∑ i ∈ primary, ‖coeff i‖ ^ 2 ≤ 1)
    (hoverlap : ∀ᵐ q ∂volume.restrict (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁)),
      (primary.filter (fun i => q ∈ intervals i)).card ≤ overlap)
    (hpair : IntegrableOn (fun q => ⟪normalizedFourierSourceAt hu zero_lt_one 0 q,
      ownedSectorCluster primary sectors intervals coeff
        (fun i j q => (((scale : ℝ) : ℂ) ^ 2) •
          affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q) q⟫_ℂ)
      (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁)))
    (hcharge : d ≤ ‖∫ q in Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁),
      ⟪normalizedFourierSourceAt hu zero_lt_one 0 q,
        ownedSectorCluster primary sectors intervals coeff
          (fun i j q => (((scale : ℝ) : ℂ) ^ 2) •
            affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q) q⟫_ℂ‖) :
    (ν * d / ((sectors.card : ℝ) * ((scale : ℝ) * K) * Real.sqrt overlap)) ≤
      (dissipationMeasure T ν 0 u (Ioc (physicalTime scale origin t₀) (physicalTime scale origin t₁))).toReal := by
  let start := physicalTime scale origin t₀
  let finish := physicalTime scale origin t₁
  let G (i : ι) (j : ρ) (q : ℝ) := (((scale : ℝ) : ℂ) ^ 2) •
    affineMovingResidualPhysicalTest scale origin M S (center i j) (frame i j) (Ψ i j) q
  have ha0 : 0 < (scale : ℝ) := zero_lt_one.trans_le ha
  have hr : 0 ≤ start := (hclock ht₀).1
  have hs : finish < T := (hclock ht₁).2
  have hrs : start ≤ finish := by
    dsimp only [start, finish, physicalTime]
    linarith only [mul_lt_mul_of_pos_left htt (sq_pos_of_pos (inv_pos.mpr ha0))]
  have hnorm (t : ℝ) : normalizedTime scale origin (physicalTime scale origin t) = t := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [scale.ne_zero]
    <;> ring
  have hmap : MapsTo (normalizedTime scale origin) (Icc start finish) (Icc 0 duration) := by
    intro q hq
    exact ⟨ht₀.1.trans ((hnorm t₀).symm.trans_le (normalizedTime_monotone scale origin hq.1)),
      ((normalizedTime_monotone scale origin hq.2).trans_eq (hnorm t₁)).trans ht₁.2⟩
  have hsector : ∀ᵐ q ∂volume.restrict (Ioc start finish), ∀ i ∈ primary,
      q ∈ intervals i → ∀ j ∈ sectors, ‖G i j q‖ ≤ (scale : ℝ) * K := by
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc start finish) from measurableSet_Ioc)] with q hq i hi _ j hj
    exact norm_scaled_affineMovingResidualPhysicalTest_le scale ha hM hMscale hE hR hlarge hK.le S hS
      (center i j) (frame i j) (Ψ i j) (hframe i hi j hj) (hdet i hi j hj)
      (geom i hi j hj) (henergy i hi j hj) (hmap (Ioc_subset_Icc_self hq))
  have hpay := hu.root_payment_of_ownedSectorCluster (scale := 1) (origin := 0) hν zero_lt_one hr hrs hs 0
    primary sectors hsectors intervals coeff G ((scale : ℝ) * K) (mul_pos ha0 hK) overlap hoverlap0 hcoeff
    (by simpa [normalizedTime] using hoverlap) (by simpa [normalizedTime] using hsector)
    (by simpa [normalizedTime] using hpair) (by simpa [normalizedTime] using hcharge)
  simpa [normalizedTime] using hpay

end NavierStokes
