import PeriodicAffineHighReceiver
import PeriodicAffineHighKernelFinitePairing
import PeriodicConvectionWorkBounds
import Restart

open Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

/-- The convolution work tested against a general output. The output
    multiplier precedes the Leray projection. -/
noncomputable def periodicRawConvectionWork (E N : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) : ℂ :=
  ∑ q ∈ E, ∑ n ∈ N, (frequencyUnit * waveDot q (a n)) *
    (∑ i : Fin 3, star (v q i) * b (q - n) i)

private theorem periodicRawConvectionWork_add_output (E N : Finset WaveVector)
    (a b v w : WaveVector → ComplexVelocity) :
    periodicRawConvectionWork E N a b (v + w) =
      periodicRawConvectionWork E N a b v + periodicRawConvectionWork E N a b w := by
  simp only [periodicRawConvectionWork, Pi.add_apply, star_add, add_mul,
    Finset.sum_add_distrib, mul_add]

private theorem periodicRawConvectionWork_eq_convectionWork
    (E N : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) (ha : ∀ n ∉ N, a n = 0)
    (hv : ∀ q ∈ E, waveDot q (v q) = 0) :
    periodicRawConvectionWork E N a b v = periodicConvectionWork E a b v := by
  unfold periodicRawConvectionWork periodicConvectionWork
  exact (inner_periodicModeSynthesis_projectedConvection_eq_sum N E a b v ha hv).symm

/-- The finite receiver work can be indexed by the two input modes when
    the section contains every nonzero sum of those modes. -/
theorem periodicRawConvectionWork_eq_sum_input_pairs
    {E N K : Finset WaveVector}
    (hSum : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E)
    (a b v : WaveVector → ComplexVelocity) :
    periodicRawConvectionWork E N a (fun m => if m ∈ K then b m else 0) v =
      ∑ n ∈ N, ∑ m ∈ K, (frequencyUnit * waveDot (n + m) (a n)) *
        (∑ i : Fin 3, star (v (n + m) i) * b m i) := by
  classical
  unfold periodicRawConvectionWork
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  let J := K.image fun m => n + m
  let f (q : WaveVector) := (frequencyUnit * waveDot q (a n)) *
    (∑ i : Fin 3, star (v q i) * (if q - n ∈ K then b (q - n) else 0) i)
  change (∑ q ∈ E, f q) = _
  have hf₀ : f 0 = 0 := by simp [f]
  have hJ : J ⊆ insert 0 E := by
    intro q hq
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hq
    by_cases h : n + m = 0
    · exact Finset.mem_insert.mpr (Or.inl h)
    · exact Finset.mem_insert.mpr (Or.inr (hSum n hn m hm h))
  have hE : E ⊆ insert 0 E := Finset.subset_insert _ _
  have hPad : (∑ q ∈ E, f q) = ∑ q ∈ insert 0 E, f q := by
    exact Finset.sum_subset hE fun q hq hqE => by
      have hq₀ := (Finset.mem_insert.mp hq).resolve_right hqE
      rw [hq₀, hf₀]
  calc
    _ = ∑ q ∈ insert 0 E, f q := hPad
    _ = ∑ q ∈ J, f q := (Finset.sum_subset hJ fun q _ hq => by
      have hm : q - n ∉ K := fun hm => hq (Finset.mem_image.mpr ⟨q - n, hm, by abel⟩)
      simp [f, hm]).symm
    _ = ∑ m ∈ K, f (n + m) := Finset.sum_image (fun x _ y _ h => add_left_cancel h)
    _ = _ := Finset.sum_congr rfl fun m hm => by simp [f, hm]

set_option maxHeartbeats 2300000 in
/-- The exact finite two-input affine source work, summed over the
    component pairs, tests convection against the original chart receiver. -/
theorem SolvesOn.sum_inner_affineHighDerivativeKernel_eq_rawWork
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (S : Set WaveVector) (E N K : Finset WaveVector)
    (hN : ∀ n ∈ N, n ∈ S) (hN₀ : (0 : WaveVector) ∉ N) (hK₀ : (0 : WaveVector) ∉ K)
    (hSum : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let b (m : WaveVector) := if m ∈ K then c m else 0
    let v := affineHighOutputReceiver scale e center Ψ
    (∑ j : Fin 3, ∑ i : Fin 3,
      ⟪finitePeriodicSourceTest 1 ((N.product {j}).product (K.product {i}))
        (affineHighDerivativeKernel scale e center Ψ S j i),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ) =
      -periodicRawConvectionWork E N c b v := by
  classical
  intro c b v
  let F (j i : Fin 3) (n m : WaveVector) :=
    -(frequencyUnit * ((n + m) j : ℂ) * c n j) * (star (v (n + m) i) * c m i)
  have hpair (j i : Fin 3) :
      ⟪finitePeriodicSourceTest 1 ((N.product {j}).product (K.product {i}))
        (affineHighDerivativeKernel scale e center Ψ S j i),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ = ∑ n ∈ N, ∑ m ∈ K, F j i n m := by
    rw [hu.inner_affineHighDerivativeKernel_finite ht scale e center Ψ S j i N K hN hN₀ hK₀]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hΨ hΨc]
    change c n j * c m i * (-(frequencyUnit * ((n + m) j : ℂ)) * star (v (n + m) i)) =
      F j i n m
    dsimp only [F]
    ring
  rw [show b = (fun m => if m ∈ K then c m else 0) from rfl,
    periodicRawConvectionWork_eq_sum_input_pairs hSum]
  calc
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ n ∈ N, ∑ m ∈ K, F j i n m := by simp only [hpair]
    _ = ∑ j : Fin 3, ∑ n ∈ N, ∑ m ∈ K, ∑ i : Fin 3, F j i n m := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ n ∈ N, ∑ m ∈ K, ∑ j : Fin 3, ∑ i : Fin 3, F j i n m := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
      let g (j : Fin 3) := frequencyUnit * ((n + m) j : ℂ) * c n j
      let h (i : Fin 3) := star (v (n + m) i) * c m i
      have hg : (∑ j, g j) = frequencyUnit * waveDot (n + m) (c n) := by
        rw [waveDot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      change (∑ j : Fin 3, ∑ i : Fin 3, -g j * h i) =
        -((frequencyUnit * waveDot (n + m) (c n)) * (∑ i : Fin 3, h i))
      calc
        _ = (∑ j : Fin 3, -g j) * (∑ i : Fin 3, h i) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        _ = _ := by rw [Finset.sum_neg_distrib, hg, neg_mul]

/-- Decompose the receiver in the exact set of output modes seen by the
    work. The longitudinal contribution is an explicit additive term. -/
theorem periodicRawConvectionWork_eq_projected_add_longitudinal
    (E N : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (ha : ∀ n ∉ N, a n = 0) :
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
    periodicRawConvectionWork E N a b v =
      periodicConvectionWork E a b vP + periodicRawConvectionWork E N a b vL := by
  classical
  intro vP vL
  have hv (q : WaveVector) (hq : q ∈ E) : v q = (vP + vL) q := by
    change v q = (if q ∈ E then lerayMode q (v q) else 0) + vL q
    rw [if_pos hq]
    change v q = v q - vL q + vL q
    exact (sub_add_cancel _ _).symm
  have hvsol (q : WaveVector) (hq : q ∈ E) : waveDot q (vP q) = 0 := by
    simp [vP, hq]
  calc
    _ = periodicRawConvectionWork E N a b (vP + vL) := by
      unfold periodicRawConvectionWork
      exact Finset.sum_congr rfl fun q hq => by rw [← hv q hq]
    _ = _ := by
      rw [periodicRawConvectionWork_add_output,
        periodicRawConvectionWork_eq_convectionWork E N a b vP ha hvsol]

set_option maxHeartbeats 3000000 in
/-- The same finite source work is the signed three-packet form of the
    two selected inputs and the projected actual receiver, with the
    receiver's longitudinal work retained in the equality. -/
theorem SolvesOn.exists_sum_inner_affineHighDerivativeKernel_eq_analysisSum
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {Ψ : Space → Space} (hΨ : ContDiff ℝ 1 Ψ) (hΨc : HasCompactSupport Ψ)
    (S : Set WaveVector) (E N K : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (hNE : N ⊆ E) (hKE : K ⊆ E)
    (hN : ∀ n ∈ N, n ∈ S)
    (hSum : ∀ n ∈ N, ∀ m ∈ K, n + m ≠ 0 → n + m ∈ E) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a (n : WaveVector) := if n ∈ N then c n else 0
    let b (m : WaveVector) := if m ∈ K then c m else 0
    let v := affineHighOutputReceiver scale e center Ψ
    let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
    let vL (q : WaveVector) := (waveDot q (v q) / (waveLengthSq q : ℂ)) • complexWave q
    let C : Fin 3 → WaveVector → ComplexVelocity := ![a, b, vP]
    ∃ J : Finset ℕ,
      (∑ j : Fin 3, ∑ i : Fin 3,
        ⟪finitePeriodicSourceTest 1 ((N.product {j}).product (K.product {i}))
          (affineHighDerivativeKernel scale e center Ψ S j i),
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ) =
        -(periodicDyadicConvectionAnalysisSum J
          (fun r => periodicSolenoidalSectionSignal E hE₀ (C r)) (fun _ _ _ _ => 1) +
          periodicRawConvectionWork E N a b vL) := by
  classical
  intro c a b v vP vL C
  have hc (n : WaveVector) : waveDot n (c n) = 0 :=
    velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice ht) n
  have ha (n : WaveVector) (hn : n ∉ N) : a n = 0 := if_neg hn
  have hsupport (r : Fin 3) (n : WaveVector) (hn : n ∉ E) : C r n = 0 := by
    fin_cases r
    · exact ha n (fun hnN => hn (hNE hnN))
    · exact if_neg (fun hnK => hn (hKE hnK))
    · exact if_neg hn
  have hsol (r : Fin 3) (n : WaveVector) : waveDot n (C r n) = 0 := by
    fin_cases r
    · change waveDot n (a n) = 0
      by_cases hn : n ∈ N <;> simp [a, hn, hc]
    · change waveDot n (b n) = 0
      by_cases hn : n ∈ K <;> simp [b, hn, hc]
    · change waveDot n (vP n) = 0
      by_cases hn : n ∈ E <;> simp [vP, hn]
  obtain ⟨J, hJ⟩ := exists_periodicConvectionAnalysisSum_eq_work E hE₀
  refine ⟨J, ?_⟩
  have hAnalysis := hJ C hsupport hsol
  change periodicConvectionWork E a b vP = _ at hAnalysis
  have hsource := hu.sum_inner_affineHighDerivativeKernel_eq_rawWork ht scale e center
    hΨ hΨc S E N K hN (fun hn => hE₀ (hNE hn)) (fun hn => hE₀ (hKE hn)) hSum
  have hcut : periodicRawConvectionWork E N c b v = periodicRawConvectionWork E N a b v := by
    unfold periodicRawConvectionWork
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n hn => ?_
    rw [show a n = c n from if_pos hn]
  rw [hsource, hcut, periodicRawConvectionWork_eq_projected_add_longitudinal E N a b v ha]
  exact congrArg Neg.neg (congrArg (fun w : ℂ => w + periodicRawConvectionWork E N a b vL) hAnalysis)

end NavierStokes
