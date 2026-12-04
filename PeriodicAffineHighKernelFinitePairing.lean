import PeriodicAffineHighDerivativeKernel

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A finite section of the affine high-convection kernel pairs exactly
    with the two-input physical source. -/
theorem SolvesOn.inner_affineHighDerivativeKernel_finite
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space) (Ψ : Space → Space)
    (S : Set WaveVector) (j i : Fin 3) (N K : Finset WaveVector)
    (hN : ∀ n ∈ N, n ∈ S) (hN0 : (0 : WaveVector) ∉ N) (hK0 : (0 : WaveVector) ∉ K) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    let J := (N.product {j}).product (K.product {i})
    ⟪finitePeriodicSourceTest 1 J H, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑ n ∈ N, ∑ k ∈ K, c n j * c k i *
        affineScalarFourierTest (scale⁻¹ • e.toContinuousLinearMap) center
          (affineHighDerivativeProfile scale e Ψ j i) (n + k) := by
  classical
  intro c H J
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    have hpair := Finset.mem_product.mp hz
    have hn := (Finset.mem_product.mp hpair.1).1
    have hk := (Finset.mem_product.mp hpair.2).1
    exact ⟨fun h => hN0 (h ▸ hn), fun h => hK0 (h ▸ hk)⟩
  have ht' : physicalTime (1 : ℝ) 0 t ∈ Ico 0 T := by simpa [physicalTime] using ht
  have hsource := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hJ H
  have hclock : physicalTime (1 : ℝ) 0 t = t := by simp [physicalTime]
  simp only [hclock] at hsource
  rw [hsource]
  have hsum (f : PeriodicSourceIndex → ℂ) :
      (∑ z ∈ J, f z) = ∑ n ∈ N, ∑ k ∈ K, f ((n, j), (k, i)) := by
    dsimp only [J]
    calc
      _ = ∑ p ∈ N.product {j}, ∑ q ∈ K.product {i}, f (p, q) :=
        Finset.sum_product _ _ f
      _ = ∑ n ∈ N, ∑ j' ∈ ({j} : Finset (Fin 3)), ∑ q ∈ K.product {i}, f ((n, j'), q) :=
        Finset.sum_product _ _ (fun p => ∑ q ∈ K.product {i}, f (p, q))
      _ = _ := by
        simp only [Finset.sum_singleton]
        apply Finset.sum_congr rfl
        intro n _
        calc
          _ = ∑ k ∈ K, ∑ i' ∈ ({i} : Finset (Fin 3)), f ((n, j), (k, i')) :=
            Finset.sum_product _ _ (fun q => f ((n, j), q))
          _ = _ := by simp only [Finset.sum_singleton]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro k hk
  simp [H, c, affineHighDerivativeKernel, hN n hn]

/-- Each finite coefficient sum is the integral of the corresponding
    affine Fourier modes against the compact derivative profile. -/
theorem integral_affineHighDerivativeProfile_finite
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (j i : Fin 3) (N K : Finset WaveVector) (a b : WaveVector → ℂ) :
    let B := scale⁻¹ • e.toContinuousLinearMap
    let F := affineHighDerivativeProfile scale e Ψ j i
    (∫ y, ∑ n ∈ N, ∑ k ∈ K, a n * b k * (F y * modeCharacter (n + k) (B y + center))) =
      ∑ n ∈ N, ∑ k ∈ K, a n * b k * affineScalarFourierTest B center F (n + k) := by
  intro B F
  have hF : Continuous F := continuous_affineHighDerivativeProfile scale e hΨ j i
  have hFc : HasCompactSupport F := hc.of_isClosed_subset (isClosed_tsupport _)
    (tsupport_affineHighDerivativeProfile_subset scale e Ψ j i)
  have hI (n k : WaveVector) : Integrable (fun y => F y * modeCharacter (n + k) (B y + center)) := by
    have hcont : Continuous (fun y => F y * modeCharacter (n + k) (B y + center)) :=
      hF.mul ((smooth_modeCharacter (n + k)).continuous.comp (B.continuous.add continuous_const))
    apply hcont.integrable_of_hasCompactSupport
    apply hFc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun y hy hz => hy (by simp [hz])
  rw [integral_finset_sum _ (fun n _ => integrable_finset_sum _ fun k _ => (hI n k).const_mul _)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_finset_sum _ (fun k _ => (hI n k).const_mul _)]
  apply Finset.sum_congr rfl
  intro k hk
  exact integral_const_mul (a n * b k) (fun y => F y * modeCharacter (n + k) (B y + center))

/-- The finite affine Fourier work is exactly the corresponding
    two-input physical source pairing. -/
theorem SolvesOn.integral_affineHighDerivativeKernel_finite_pairing
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hc : HasCompactSupport Ψ)
    (S : Set WaveVector) (j i : Fin 3) (N K : Finset WaveVector)
    (hN : ∀ n ∈ N, n ∈ S) (hN0 : (0 : WaveVector) ∉ N) (hK0 : (0 : WaveVector) ∉ K) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let B := scale⁻¹ • e.toContinuousLinearMap
    let F := affineHighDerivativeProfile scale e Ψ j i
    let H := affineHighDerivativeKernel scale e center Ψ S j i
    let J := (N.product {j}).product (K.product {i})
    (∫ y, ∑ n ∈ N, ∑ k ∈ K, c n j * c k i * (F y * modeCharacter (n + k) (B y + center))) =
      ⟪finitePeriodicSourceTest 1 J H, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ := by
  intro c B F H J
  calc
    _ = ∑ n ∈ N, ∑ k ∈ K, c n j * c k i * affineScalarFourierTest B center F (n + k) :=
      integral_affineHighDerivativeProfile_finite scale e center hΨ hc j i N K (fun n => c n j) (fun k => c k i)
    _ = _ := (hu.inner_affineHighDerivativeKernel_finite ht scale e center Ψ S j i N K hN hN0 hK0).symm

end NavierStokes
