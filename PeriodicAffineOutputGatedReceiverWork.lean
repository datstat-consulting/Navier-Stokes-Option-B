import PeriodicAffineOutputGatedSource
import PeriodicAffineHighReceiver
import PeriodicAffineDetector
import FourierProducts

open MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

private def affineHighOutputReindex :
    WaveVector × ((Fin 3 × Fin 3) × WaveVector) ≃ PeriodicSourceIndex where
  toFun p := ((p.2.2, p.2.1.1), (p.1 - p.2.2, p.2.1.2))
  invFun z := (z.1.1 + z.2.1, (z.1.2, z.2.2), z.1.1)
  left_inv := by
    rintro ⟨q, ⟨j, i⟩, n⟩
    simp only
    rw [show n + (q - n) = q by abel]
  right_inv := by
    rintro ⟨⟨n, j⟩, m, i⟩
    simp only
    rw [show n + m - n = m by abel]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
private theorem tsum_outputGated_affineHighKernel_eq_scalarConvolution
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u)
    (scale : ℝ) (e : Space ≃L[ℝ] Space) (center : Space)
    {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ)
    (S : Set WaveVector) (j i : Fin 3) (E : Finset WaveVector)
    (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) (hE : ∀ q ∉ E, v q = 0) :
    let c := velocityFourierCoeff u
    let a (n : WaveVector) := if n ∈ S then c n else 0
    let r := affineHighOutputReceiver scale e center θ
    (∑' z : PeriodicSourceIndex, (v (z.1.1 + z.2.1) : ℂ) *
        (c z.1.1 z.1.2 * c z.2.1 z.2.2 * affineHighDerivativeKernel scale e center θ S j i z)) =
      ∑ q ∈ E, -((v q : ℂ) * ((frequencyUnit * (q j : ℂ)) *
        scalarConvolution (fun n => a n j) (fun n => c n i) q)) * star (r q i) := by
  intro c a r
  let H := affineHighDerivativeKernel scale e center θ S j i
  let f (z : PeriodicSourceIndex) :=
    (v (z.1.1 + z.2.1) : ℂ) * (c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z)
  let F := f ∘ affineHighOutputReindex
  have hf : Summable f := by
    apply Summable.of_norm
    apply (summable_norm_affineHighKernel_source_terms hu scale e center θ S j i).of_nonneg_of_le
      (fun _ => norm_nonneg _)
    intro z
    have hvz := hv (z.1.1 + z.2.1)
    change ‖f z‖ ≤ ‖c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z‖
    rw [show ‖f z‖ = v (z.1.1 + z.2.1) * ‖c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z‖ by
      simp only [f, norm_mul, Complex.norm_real, Real.norm_of_nonneg hvz.1]]
    exact mul_le_of_le_one_left (norm_nonneg _) hvz.2
  have hF : Summable F := (affineHighOutputReindex.summable_iff (f := f)).mpr hf
  have hsum (q : WaveVector) (p : (Fin 3 × Fin 3) × WaveVector) : F (q, p) =
      if p.1 = (j, i) then
        (a p.2 j * c (q - p.2) i) * (-(v q : ℂ) * (frequencyUnit * (q j : ℂ)) * star (r q i))
      else 0 := by
    rcases p with ⟨⟨k, l⟩, n⟩
    have hq : n + (q - n) = q := by abel
    change (v (n + (q - n)) : ℂ) *
        (c n k * c (q - n) l * H ((n, k), (q - n, l))) = _
    rw [hq]
    by_cases hk : k = j <;> by_cases hl : l = i
    · subst k l
      by_cases hn : n ∈ S
      · simp only [H, affineHighDerivativeKernel, Set.indicator_apply, Set.mem_setOf_eq, hn, hq,
          and_self, if_true, a]
        rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hθ hθc]
        ring
      · simp [H, affineHighDerivativeKernel, hn, a]
    · simp [H, affineHighDerivativeKernel, hl]
    · simp [H, affineHighDerivativeKernel, hk]
    · simp [H, affineHighDerivativeKernel, hk, hl]
  have hOff (q : WaveVector) (hq : q ∉ E) : (∑' p, F (q, p)) = 0 := by
    simp only [hsum, hE q hq, Complex.ofReal_zero, neg_zero, zero_mul, mul_zero, ite_self, tsum_zero]
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hu 0
  have hA : Summable (fun n => ‖a n j‖) := by
    apply hc.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro n
    by_cases hn : n ∈ S
    · exact (by simpa only [a, if_pos hn] using norm_le_pi_norm (c n) j)
    · simp [a, hn]
  have hB : Summable (fun n => ‖c n i‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => norm_le_pi_norm (c n) i)
  change (∑' z, f z) = _
  rw [← affineHighOutputReindex.tsum_eq f]
  change (∑' p, F p) = _
  rw [hF.tsum_prod, tsum_eq_sum (s := E) hOff]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [(hF.prod_factor q).tsum_prod, tsum_fintype]
  have hFixed (p : Fin 3 × Fin 3) :
      (∑' n : WaveVector, F (q, p, n)) =
        if p = (j, i) then
          (scalarConvolution (fun n => a n j) (fun n => c n i) q) *
            (-(v q : ℂ) * (frequencyUnit * (q j : ℂ)) * star (r q i))
        else 0 := by
    by_cases hp : p = (j, i)
    · simp only [hsum, hp, if_true]
      exact (summable_norm_scalarConvolution_terms hA hB q).of_norm.tsum_mul_right _
    · simp only [hsum, hp, if_false, tsum_zero]
  simp only [hFixed, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4500000 in
/-- A finite output multiplier on the full affine high source gives the
    negative Fourier work of the actual conservative convection, with no
    truncation of either input. -/
theorem SolvesOn.inner_outputGate_affineHighSource_eq_bandPairing
    {T ν t scale : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space}
    (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) {S : Set WaveVector}
    {g : PhysicalPeriodicSource} (hG : AffineHighDerivativeSourceBundle scale e center θ S g)
    (E : Finset WaveVector) (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1)
    (hE : ∀ q ∉ E, v q = 0) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let a (n : WaveVector) := if n ∈ S then c n else 0
    let r (q : WaveVector) := (v q : ℂ) • affineHighOutputReceiver scale e center θ q
    ⟪physicalSourceOutputRealMultiplier v hv g, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      -periodicBandPairing E r (fullConvection a c) := by
  classical
  intro c a r
  have hreg := hu.smoothPeriodicSolenoidal_slice ht
  have hc : Summable (fun n => ‖c n‖) := by
    simpa only [c, waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hreg 0
  have ha : Summable (fun n => ‖a n‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => by
      by_cases hn : n ∈ S <;> simp [a, hn])
  rw [hu.inner_outputGate_affineHighSource_eq_tsum ht hmean hG v hv]
  simp_rw [tsum_outputGated_affineHighKernel_eq_scalarConvolution hreg scale e center hθ hθc S
    _ _ E v hv hE]
  rw [Finset.sum_comm, periodicBandPairing, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fullConvection_component_eq_sum ha hc, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [r, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.star_def]
  ring

#print axioms SolvesOn.inner_outputGate_affineHighSource_eq_bandPairing

end NavierStokes
