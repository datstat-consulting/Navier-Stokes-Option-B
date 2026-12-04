import PhaseSpaceCompactness

/-!
# Spacetime norms of fixed-band fields

The Fourier band bounds the essential supremum of each snapshot.
Interpolating this bound with the snapshot energy gives all finite
integer exponents at least two, including the cubic and quartic norms
used in the nonlinear energy estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform NNReal Topology

namespace NavierStokes

private theorem eLpNorm_nat_pow_eq_lintegral {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] {μ : Measure X} (f : X → E) {p : ℕ} (hp : p ≠ 0) :
    eLpNorm f (p : ℝ≥0∞) μ ^ p = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (f := f) (μ := μ) (p := (p : ℝ≥0)) (by exact_mod_cast hp)
  simpa only [ENNReal.coe_natCast, NNReal.coe_natCast, ENNReal.rpow_natCast] using h

private theorem lintegral_norm_pow_le_of_snapshot_bound {X E G : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedAddCommGroup G] {μ : Measure X}
    {f : X → E} {u : X → G} {B : ℝ} (hf : AEStronglyMeasurable f μ)
    (hlink : ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖f x‖) (hbound : ∀ᵐ x ∂μ, ‖f x‖ ≤ B) (n : ℕ) :
    (∫⁻ x, ‖u x‖ₑ ^ (n + 2) ∂μ) ≤ ENNReal.ofReal B ^ n * eLpNorm f 2 μ ^ (2 : ℕ) := by
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal B ^ n * ‖f x‖ₑ ^ (2 : ℕ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hlink, hbound] with x hx hb
      have hm : ‖u x‖ₑ ≤ ‖f x‖ₑ := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal hx
      have hB : ‖u x‖ₑ ≤ ENNReal.ofReal B := by
        simpa only [ofReal_norm] using ENNReal.ofReal_le_ofReal (hx.trans hb)
      rw [pow_add]
      exact mul_le_mul' (pow_le_pow_left' hB n) (pow_le_pow_left' hm 2)
    _ = _ := by
      rw [lintegral_const_mul'' _ (hf.enorm.pow_const 2),
        ← eLpNorm_nat_pow_eq_lintegral f (by decide : (2 : ℕ) ≠ 0)]
      rfl

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- A fixed-band snapshot satisfies all the integer (L^p) estimates
    above (L^2), with constants given by its energy and the band volume. -/
theorem memLp_and_eLpNorm_nat_pow_le_of_compact_fourier_support
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : Set V} (hK : IsCompact K) (f : Lp F 2 (volume : Measure V))
    (hsupp : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 f) ξ = 0) (n : ℕ) :
    MemLp (f : V → F) (↑(n + 2) : ℝ≥0∞) volume ∧
      (eLpNorm (f : V → F) (↑(n + 2) : ℝ≥0∞) volume).toReal ^ (n + 2) ≤
        (Real.sqrt ((volume : Measure V) K).toReal * ‖f‖) ^ n * ‖f‖ ^ 2 := by
  let B := Real.sqrt ((volume : Measure V) K).toReal * ‖f‖
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have h := lintegral_norm_pow_le_of_snapshot_bound (Lp.aestronglyMeasurable f)
    (Eventually.of_forall fun x => le_rfl (a := ‖f x‖)) (ae_norm_le_of_compact_fourier_support hK f hsupp) n
  rw [← eLpNorm_nat_pow_eq_lintegral _ (by omega : n + 2 ≠ 0), ← Lp.enorm_def, ← ofReal_norm] at h
  have htop : ENNReal.ofReal B ^ n * ENNReal.ofReal ‖f‖ ^ (2 : ℕ) < ∞ :=
    ENNReal.mul_lt_top (ENNReal.pow_lt_top_iff.mpr (Or.inl ENNReal.ofReal_lt_top))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl ENNReal.ofReal_lt_top))
  refine ⟨⟨Lp.aestronglyMeasurable f, ?_⟩, ?_⟩
  · exact ((ENNReal.pow_lt_top_iff.mp (h.trans_lt htop)).resolve_right (by omega))
  · simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB,
      ENNReal.toReal_ofReal (norm_nonneg f)] using ENNReal.toReal_mono htop.ne h

/-- The bound is uniform on a finite time strip. The norm comparison permits
    real velocity fields to use their complex Fourier snapshots. -/
theorem memLp_spacetime_of_compact_fourier_snapshots
    {T E F : Type*} [MeasurableSpace T] [NormedAddCommGroup E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {μ : Measure T} [IsFiniteMeasure μ]
    {K : Set V} (hK : IsCompact K) {M : ℝ} (hM : 0 ≤ M)
    {U : V × T → E} (hU : AEStronglyMeasurable U (volume.prod μ))
    {w : T → Lp F 2 (volume : Measure V)}
    (hmass : ∀ᵐ t ∂μ, ‖w t‖ ≤ M)
    (hsupp : ∀ᵐ t ∂μ, ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 (w t)) ξ = 0)
    (hlink : ∀ᵐ t ∂μ, ∀ᵐ x ∂(volume : Measure V), ‖U (x, t)‖ ≤ ‖w t x‖)
    (n : ℕ) :
    MemLp U (↑(n + 2) : ℝ≥0∞) (volume.prod μ) ∧
      (eLpNorm U (↑(n + 2) : ℝ≥0∞) (volume.prod μ)).toReal ^ (n + 2) ≤
        (μ univ).toReal * ((Real.sqrt ((volume : Measure V) K).toReal * M) ^ n * M ^ 2) := by
  let B := Real.sqrt ((volume : Measure V) K).toReal * M
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) hM
  have hslices : ∀ᵐ t ∂μ, (∫⁻ x, ‖U (x, t)‖ₑ ^ (n + 2)) ≤
      ENNReal.ofReal B ^ n * (ENNReal.ofReal M) ^ (2 : ℕ) := by
    filter_upwards [hmass, hsupp, hlink] with t ht hs hl
    have hb : ∀ᵐ x ∂(volume : Measure V), ‖w t x‖ ≤ B :=
      (ae_norm_le_of_compact_fourier_support hK (w t) hs).mono fun _ hx =>
        hx.trans (mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg _))
    refine (lintegral_norm_pow_le_of_snapshot_bound (Lp.aestronglyMeasurable (w t)) hl hb n).trans ?_
    rw [← Lp.enorm_def, ← ofReal_norm]
    exact mul_le_mul' le_rfl (pow_le_pow_left' (ENNReal.ofReal_le_ofReal ht) 2)
  have hI : eLpNorm U (↑(n + 2) : ℝ≥0∞) (volume.prod μ) ^ (n + 2) ≤
      μ univ * (ENNReal.ofReal B ^ n * ENNReal.ofReal M ^ (2 : ℕ)) := by
    rw [eLpNorm_nat_pow_eq_lintegral _ (by omega : n + 2 ≠ 0),
      lintegral_prod_symm _ (hU.enorm.pow_const _)]
    exact (lintegral_mono_ae hslices).trans_eq (by rw [lintegral_const, mul_comm])
  have hfinite : μ univ * (ENNReal.ofReal B ^ n * ENNReal.ofReal M ^ (2 : ℕ)) < ∞ :=
    ENNReal.mul_lt_top (measure_lt_top μ _) <| ENNReal.mul_lt_top
      (ENNReal.pow_lt_top_iff.mpr (Or.inl ENNReal.ofReal_lt_top))
      (ENNReal.pow_lt_top_iff.mpr (Or.inl ENNReal.ofReal_lt_top))
  refine ⟨⟨hU, ?_⟩, ?_⟩
  · exact ((ENNReal.pow_lt_top_iff.mp (hI.trans_lt hfinite)).resolve_right (by omega))
  · simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hM]
      using ENNReal.toReal_mono hfinite.ne hI

/-- The (L^4) Bernstein constant on a compact Fourier band is the
    fourth root of the band volume. -/
theorem eLpNorm_four_le_of_compact_fourier_support
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : Set V} (hK : IsCompact K) (f : Lp F 2 (volume : Measure V))
    (hsupp : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 f) ξ = 0) :
    (eLpNorm (f : V → F) 4 volume).toReal ≤
      Real.sqrt (Real.sqrt ((volume : Measure V) K).toReal) * ‖f‖ := by
  let B := Real.sqrt ((volume : Measure V) K).toReal
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have h := (memLp_and_eLpNorm_nat_pow_le_of_compact_fourier_support hK f hsupp 2).2
  change (eLpNorm (f : V → F) 4 volume).toReal ^ (4 : ℕ) ≤ (B * ‖f‖) ^ 2 * ‖f‖ ^ 2 at h
  apply (pow_le_pow_iff_left₀ ENNReal.toReal_nonneg (by positivity) (by decide : (4 : ℕ) ≠ 0)).mp
  calc
    _ ≤ (B * ‖f‖) ^ 2 * ‖f‖ ^ 2 := h
    _ = ((Real.sqrt B) ^ 2 * ‖f‖ ^ 2) ^ 2 := by rw [Real.sq_sqrt hB]; ring
    _ = _ := by rw [← mul_pow, ← pow_mul]

/-- Strong (L^2) convergence on a common compact Fourier band gives
    strong (L^4) convergence of the snapshots. -/
theorem tendsto_eLpNorm_four_sub_of_common_fourier_support
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {K : Set V} (hK : IsCompact K) {u : ℕ → Lp F 2 (volume : Measure V)} {w : Lp F 2 (volume : Measure V)}
    (hlim : Tendsto u atTop (𝓝 w))
    (hband : ∀ n, ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 (u n)) ξ = 0) :
    Tendsto (fun n => (eLpNorm ((u n - w : Lp F 2 (volume : Measure V)) : V → F) 4 volume).toReal)
      atTop (𝓝 0) := by
  let B := Real.sqrt (Real.sqrt ((volume : Measure V) K).toReal)
  have hw := ae_fourier_support_of_tendsto hK.isClosed.measurableSet hlim hband
  have hsub (n : ℕ) : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 (u n - w)) ξ = 0 := by
    have he : 𝓕 (u n - w) = 𝓕 (u n) - 𝓕 w := (Lp.fourierTransformₗᵢ V F).map_sub _ _
    filter_upwards [hband n, hw, Lp.coeFn_sub (𝓕 (u n)) (𝓕 w)] with ξ hn hz hcoe hξ
    rw [he, hcoe, Pi.sub_apply, hn hξ, hz hξ, sub_zero]
  refine squeeze_zero' (g := fun n => B * ‖u n - w‖)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
    (Eventually.of_forall fun n => eLpNorm_four_le_of_compact_fourier_support hK (u n - w) (hsub n)) ?_
  simpa only [mul_zero] using (tendsto_iff_norm_sub_tendsto_zero.mp hlim).const_mul B

end NavierStokes
