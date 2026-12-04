import PeriodicAffineResidualSource

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The two independent Fourier input sets for a truncated affine
    low-source test. -/
noncomputable def affineResidualInputPairs (M : ℝ) (S : Finset WaveVector) : Finset PeriodicSourceIndex :=
  ((annularCutoffModes M).product (Finset.univ : Finset (Fin 3))).product
    (S.product (Finset.univ : Finset (Fin 3)))

private theorem sum_four_comm (D S : Finset WaveVector) (f : WaveVector → Fin 3 → WaveVector → Fin 3 → ℂ) :
    (∑ i : Fin 3, ∑ k ∈ S, ∑ j : Fin 3, ∑ n ∈ D, f n j k i) =
      ∑ n ∈ D, ∑ j : Fin 3, ∑ k ∈ S, ∑ i : Fin 3, f n j k i := by
  calc
    _ = ∑ i : Fin 3, ∑ k ∈ S, ∑ n ∈ D, ∑ j : Fin 3, f n j k i := by
      apply Finset.sum_congr rfl; intro i _
      apply Finset.sum_congr rfl; intro k _
      exact Finset.sum_comm
    _ = ∑ i : Fin 3, ∑ n ∈ D, ∑ k ∈ S, ∑ j : Fin 3, f n j k i := by
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    _ = ∑ n ∈ D, ∑ i : Fin 3, ∑ k ∈ S, ∑ j : Fin 3, f n j k i := Finset.sum_comm
    _ = ∑ n ∈ D, ∑ i : Fin 3, ∑ j : Fin 3, ∑ k ∈ S, f n j k i := by
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro i _
      exact Finset.sum_comm
    _ = ∑ n ∈ D, ∑ j : Fin 3, ∑ i : Fin 3, ∑ k ∈ S, f n j k i := by
      apply Finset.sum_congr rfl; intro n _
      exact Finset.sum_comm
    _ = ∑ n ∈ D, ∑ j : Fin 3, ∑ k ∈ S, ∑ i : Fin 3, f n j k i := by
      apply Finset.sum_congr rfl; intro n _
      apply Finset.sum_congr rfl; intro j _
      exact Finset.sum_comm

/-- The finite affine Fourier work is exactly the real part of a
    two-input physical source pairing. -/
theorem SolvesOn.affineLowFourierTrace_eq_bilinearSource
    {T ν origin M t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (scale : ℝˣ) (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : Space → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ) :
    parabolicAffineLowFourierTrace S scale origin M u center e Ψ t =
      (⟪finitePeriodicSourceTest 1 (affineResidualInputPairs M S)
          (affineResidualSourceKernel scale (e t) (center t) Ψ),
        normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re := by
  classical
  let w (x : Space) := u (x, physicalTime scale origin t)
  let H := affineResidualSourceKernel scale (e t) (center t) Ψ
  let D := annularCutoffModes M
  let J := affineResidualInputPairs M S
  have hJ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_product.mp hz
    obtain ⟨hn, _⟩ := Finset.mem_product.mp hz₁
    obtain ⟨hk, _⟩ := Finset.mem_product.mp hz₂
    exact ⟨(mem_annularCutoffModes.mp hn).1, fun h => hS (h ▸ hk)⟩
  have hphysical : physicalTime 1 0 (physicalTime scale origin t) ∈ Ico 0 T := by
    simpa [physicalTime] using ht
  have hsource := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one hphysical J hJ H
  have hclockOne (q : ℝ) : physicalTime 1 0 q = q := by simp [physicalTime]
  simp only [hclockOne] at hsource
  have hproduct (f : PeriodicSourceIndex → ℂ) :
      (∑ z ∈ J, f z) = ∑ n ∈ D, ∑ j : Fin 3, ∑ k ∈ S, ∑ i : Fin 3, f ((n, j), (k, i)) := by
    dsimp only [J, D, affineResidualInputPairs]
    calc
      _ = ∑ p ∈ (annularCutoffModes M).product (Finset.univ : Finset (Fin 3)),
            ∑ q ∈ S.product (Finset.univ : Finset (Fin 3)), f (p, q) :=
        Finset.sum_product _ _ f
      _ = ∑ n ∈ annularCutoffModes M, ∑ j : Fin 3,
            ∑ q ∈ S.product (Finset.univ : Finset (Fin 3)), f ((n, j), q) :=
        Finset.sum_product _ _ (fun p => ∑ q ∈ S.product (Finset.univ : Finset (Fin 3)), f (p, q))
      _ = _ := by
        apply Finset.sum_congr rfl; intro n _
        apply Finset.sum_congr rfl; intro j _
        exact Finset.sum_product _ _ (fun q => f ((n, j), q))
  change parabolicAffineLowFourierTrace S scale origin M u center e Ψ t =
    (⟪finitePeriodicSourceTest 1 J H,
      normalizedFourierSourceAt hu zero_lt_one 0 (physicalTime scale origin t)⟫_ℂ).re
  rw [hsource, hproduct]
  unfold parabolicAffineLowFourierTrace
  simp_rw [affineFourierTestCoefficient_lowReceiver_eq_sum (hu.smoothPeriodicSolenoidal_slice ht)
    M scale (e t) (center t) hΨ hΨc]
  simp only [Finset.mul_sum, Complex.re_sum]
  let F (n : WaveVector) (j : Fin 3) (k : WaveVector) (i : Fin 3) :=
    velocityFourierCoeff w n j * velocityFourierCoeff w k i * H ((n, j), (k, i))
  have hcomm := congrArg Complex.re (sum_four_comm D S F)
  simp only [Complex.re_sum] at hcomm
  simpa only [D, H, w, F, mul_assoc,
    mul_comm, mul_left_comm] using hcomm

end NavierStokes
