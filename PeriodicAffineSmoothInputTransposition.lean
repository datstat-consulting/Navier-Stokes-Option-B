import PeriodicAffineSmoothInputSourceSplit
import PeriodicAffineFiniteRetainedSource

open Filter MeasureTheory Set
open scoped Classical ENNReal InnerProductSpace

namespace NavierStokes

/-- Apply a real Fourier multiplier in the output frequency of a quadratic
    source pair. -/
noncomputable def physicalSourceOutputRealMultiplier (v : WaveVector → ℝ)
    (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) : PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource :=
  physicalSourceRealMultiplier (fun z => v (z.1.1 + z.2.1)) (fun z => hv (z.1.1 + z.2.1))

private theorem ae_physicalSourceRealMultiplier (w : PeriodicSourceIndex → ℝ)
    (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) (g : PhysicalPeriodicSource) :
    (physicalSourceRealMultiplier w hw g : PeriodicSourceIndex → ℂ)
      =ᵐ[(normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)]
        fun z => (w z : ℂ) * g z :=
  coeFn_realL2Multiplier (measurable_of_countable w)
    (fun z => (abs_of_nonneg (hw z).1).trans_le (hw z).2) g

theorem norm_physicalSourceOutputRealMultiplier_le (v : WaveVector → ℝ)
    (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) (g : PhysicalPeriodicSource) :
    ‖physicalSourceOutputRealMultiplier v hv g‖ ≤ ‖g‖ :=
  norm_realL2Multiplier_apply_le
    (a := fun z : PeriodicSourceIndex => v (z.1.1 + z.2.1)) (measurable_of_countable _)
    (fun z => (abs_of_nonneg (hv (z.1.1 + z.2.1)).1).trans_le (hv (z.1.1 + z.2.1)).2) g

theorem physicalSourceOutputRealMultiplier_one (g : PhysicalPeriodicSource) :
    physicalSourceOutputRealMultiplier (fun _ => 1) (fun _ => right_mem_Icc.mpr zero_le_one) g =
      g := by
  apply Lp.ext
  filter_upwards [ae_physicalSourceRealMultiplier (fun _ => 1)
    (fun _ => right_mem_Icc.mpr zero_le_one) g] with z hz
  simpa only [physicalSourceOutputRealMultiplier, Complex.ofReal_one, one_mul] using hz

/-- An output projection acts as the identity on the source already
    restricted by a high gate supported where the projection is one. -/
theorem physicalSourceOutputRealMultiplier_eq_of_gate_support {v b : WaveVector → ℝ}
    (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) (hb : ∀ q, b q ∈ Icc (0 : ℝ) 1)
    (hcover : ∀ q, b q ≠ 0 → v q = 1) (g : PhysicalPeriodicSource) :
    physicalSourceOutputRealMultiplier v hv (physicalSourceOutputRealMultiplier b hb g) =
      physicalSourceOutputRealMultiplier b hb g := by
  let G := physicalSourceOutputRealMultiplier b hb g
  have hG := ae_physicalSourceRealMultiplier (fun z => b (z.1.1 + z.2.1))
    (fun z => hb (z.1.1 + z.2.1)) g
  have hvG := ae_physicalSourceRealMultiplier (fun z => v (z.1.1 + z.2.1))
    (fun z => hv (z.1.1 + z.2.1)) G
  change physicalSourceOutputRealMultiplier v hv G = G
  apply Lp.ext
  filter_upwards [hG, hvG] with z hGz hvGz
  change (G : PeriodicSourceIndex → ℂ) z = _ at hGz
  change (physicalSourceOutputRealMultiplier v hv G : PeriodicSourceIndex → ℂ) z = _ at hvGz
  rw [hvGz, hGz]
  by_cases hz : b (z.1.1 + z.2.1) = 0
  · simp only [hz, Complex.ofReal_zero, zero_mul, mul_zero]
  · simp only [hcover _ hz, Complex.ofReal_one, one_mul]

private theorem physicalSourceRealMultiplier_mul_mem_Icc
    {a b : PeriodicSourceIndex → ℝ}
    (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1) (hb : ∀ z, b z ∈ Icc (0 : ℝ) 1)
    (z : PeriodicSourceIndex) : a z * b z ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (ha z).1 (hb z).1, (mul_le_of_le_one_left (hb z).1 (ha z).2).trans (hb z).2⟩

/-- Applying two real source multipliers uses the product of their symbols. -/
theorem physicalSourceRealMultiplier_mul_apply
    {a b : PeriodicSourceIndex → ℝ}
    (ha : ∀ z, a z ∈ Icc (0 : ℝ) 1) (hb : ∀ z, b z ∈ Icc (0 : ℝ) 1)
    (g : PhysicalPeriodicSource) :
    physicalSourceRealMultiplier (fun z => a z * b z) (physicalSourceRealMultiplier_mul_mem_Icc ha hb) g =
      physicalSourceRealMultiplier a ha (physicalSourceRealMultiplier b hb g) := by
  let G := physicalSourceRealMultiplier b hb g
  apply Lp.ext
  filter_upwards [ae_physicalSourceRealMultiplier _ (physicalSourceRealMultiplier_mul_mem_Icc ha hb) g,
    ae_physicalSourceRealMultiplier b hb g, ae_physicalSourceRealMultiplier a ha G] with z hmul hbz haz
  change _ = (physicalSourceRealMultiplier a ha G : PeriodicSourceIndex → ℂ) z
  change (G : PeriodicSourceIndex → ℂ) z = _ at hbz
  rw [hmul, haz, hbz, Complex.ofReal_mul, mul_assoc]

/-- A finite multiplier restricts a physical source kernel to the same finite test. -/
theorem physicalSourceRealMultiplier_periodicSourceTest_eq_finite
    (H : PeriodicSourceIndex → ℂ) (hH : Summable (periodicSourceKernelWeight H))
    (J : Finset PeriodicSourceIndex) (w : PeriodicSourceIndex → ℝ)
    (hw : ∀ z, w z ∈ Icc (0 : ℝ) 1) (hzero : ∀ z ∉ J, w z = 0) :
    physicalSourceRealMultiplier w hw (periodicSourceTest zero_lt_one H hH) =
      finitePeriodicSourceTest 1 J (fun z => (w z : ℂ) * H z) := by
  let g := periodicSourceTest zero_lt_one H hH
  let a := physicalSourceRealMultiplier w hw
  let f := finitePeriodicSourceTest 1 J (fun z => (w z : ℂ) * H z)
  have hg :
      (g : PeriodicSourceIndex → ℂ) =ᵐ[(normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)]
        fun z => (starRingEnd ℂ) (H z) / ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ)) := by
    unfold g periodicSourceTest
    exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z => by
      change (1 : ℂ) ^ 4 * (starRingEnd ℂ) (H z) / _ = _
      simp only [one_pow, one_mul])
  have hf :
      (f : PeriodicSourceIndex → ℂ) =ᵐ[(normalizedFrequencyMeasure 1).prod (normalizedFrequencyMeasure 1)]
        (↑J : Set PeriodicSourceIndex).indicator
          (fun z => (starRingEnd ℂ) ((w z : ℂ) * H z) /
            ((frequencyMagnitude z.1.1 : ℂ) * (frequencyMagnitude z.2.1 : ℂ))) := by
    unfold f finitePeriodicSourceTest
    exact (MemLp.coeFn_toLp _).trans (Eventually.of_forall fun z => by
      change (↑J : Set PeriodicSourceIndex).indicator
        (fun q => (1 : ℂ) ^ 4 * (starRingEnd ℂ) ((w q : ℂ) * H q) /
          ((frequencyMagnitude q.1.1 : ℂ) * (frequencyMagnitude q.2.1 : ℂ))) z = _
      simp only [one_pow, one_mul])
  have ha := ae_physicalSourceRealMultiplier w hw g
  change a g = f
  apply Lp.ext
  filter_upwards [hg, hf, ha] with z hgz hfz haz
  change (a g) z = (w z : ℂ) * g z at haz
  rw [haz, hgz, hfz]
  by_cases hz : z ∈ J
  · simp only [Set.indicator_of_mem hz, map_mul, Complex.conj_ofReal, mul_div_assoc]
  · simp only [Set.indicator_of_notMem hz, hzero z hz, Complex.ofReal_zero, zero_mul]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6300000 in
/-- Smooth input transposition with an output multiplier at the summed
    frequency. The finite work uses the same derivative profiles as the
    original physical source. -/
theorem SolvesOn.inner_smoothInputGate_affineHighSource_eq_outputGated_mode_work
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space} {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R)
    (v : WaveVector → ℝ) (hv : ∀ q, v q ∈ Icc (0 : ℝ) 1) :
    let D := affineRetainedInputModes M (4 * R)
    let B := D.product (Finset.univ : Finset (Fin 3))
    let J := B.product B
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    ⟪physicalSourceOutputRealMultiplier v hv gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑ ji : Fin 3 × Fin 3, ∑ z ∈ J, (v (z.1.1 + z.2.1) : ℂ) *
        (c z.1.1 z.1.2 * c z.2.1 z.2.2 *
          affineHighDerivativeKernel scale e center θ univ ji.1 ji.2 z) := by
  intro D B J c gRet
  let b (z : PeriodicSourceIndex) := v (z.1.1 + z.2.1) * retainedInputPairWeight w z
  have hb : ∀ z, b z ∈ Icc (0 : ℝ) 1 := physicalSourceRealMultiplier_mul_mem_Icc
    (fun z => hv (z.1.1 + z.2.1)) (retainedInputPairWeight_mem_Icc hw)
  let a := physicalSourceRealMultiplier b hb
  let S : Set WaveVector := {n | floor < frequencyMagnitude n}
  let H (ji : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center θ S ji.1 ji.2
  let F := normalizedFourierSourceAt hu zero_lt_one 0 t
  have hzero (z : PeriodicSourceIndex) (hz : z ∉ J) : retainedInputPairWeight w z = 0 := by
    by_contra h
    obtain ⟨_, h₀, h₁⟩ := retainedInputPairWeight_firstHigh_of_ne_zero hSupport hfloor h
    have hz₀ : z.1.1 ∈ D := (mem_affineRetainedInputModes hM.le).mpr h₀
    have hz₁ : z.2.1 ∈ D := (mem_affineRetainedInputModes hM.le).mpr h₁
    exact hz (Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hz₀, Finset.mem_univ _⟩,
      Finset.mem_product.mpr ⟨hz₁, Finset.mem_univ _⟩⟩)
  have hD₀ (n : WaveVector) (hn : n ∈ D) : n ≠ 0 := by
    intro h
    have hpos := hM.trans ((mem_affineRetainedInputModes hM.le).mp hn).1
    rw [h, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hpos
    exact (lt_irrefl 0 hpos)
  have hJ₀ (z : PeriodicSourceIndex) (hz : z ∈ J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
    exact ⟨hD₀ _ (Finset.mem_product.mp hz₀).1, hD₀ _ (Finset.mem_product.mp hz₁).1⟩
  have hbzero (z : PeriodicSourceIndex) (hz : z ∉ J) : b z = 0 := by
    simp only [b, hzero z hz, mul_zero]
  have hOutput : physicalSourceOutputRealMultiplier v hv gRet = a g :=
    (physicalSourceRealMultiplier_mul_apply (fun z => hv (z.1.1 + z.2.1))
      (retainedInputPairWeight_mem_Icc hw) g).symm
  obtain ⟨hH, hg⟩ := hG
  have hFinite (ji : Fin 3 × Fin 3) : a (periodicSourceTest zero_lt_one (H ji) (hH ji.1 ji.2)) =
      finitePeriodicSourceTest 1 J (fun z => (b z : ℂ) * H ji z) :=
    physicalSourceRealMultiplier_periodicSourceTest_eq_finite (H ji) (hH ji.1 ji.2) J b hb hbzero
  change ⟪physicalSourceOutputRealMultiplier v hv gRet, F⟫_ℂ = _
  rw [hOutput, hg, map_sum, sum_inner]
  refine Finset.sum_congr rfl fun ji _ => ?_
  rw [show a (periodicSourceTest zero_lt_one (H ji) (hH ji.1 ji.2)) = _ from hFinite ji]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by simpa [physicalTime] using ht
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hJ₀
    (fun z => (b z : ℂ) * H ji z)]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hKernel : (retainedInputPairWeight w z : ℂ) * H ji z =
      (retainedInputPairWeight w z : ℂ) * affineHighDerivativeKernel scale e center θ univ ji.1 ji.2 z := by
    by_cases h : retainedInputPairWeight w z = 0
    · simp only [h, Complex.ofReal_zero, zero_mul]
    · have hHigh := (retainedInputPairWeight_firstHigh_of_ne_zero hSupport hfloor h).1
      simp [H, S, affineHighDerivativeKernel, Set.indicator_apply, hHigh]
  change (_ : ℂ) * _ * ((b z : ℂ) * H ji z) = _
  have hOutputKernel : (b z : ℂ) * H ji z = (v (z.1.1 + z.2.1) : ℂ) *
      ((retainedInputPairWeight w z : ℂ) * affineHighDerivativeKernel scale e center θ univ ji.1 ji.2 z) := by
    rw [show (b z : ℂ) = (v (z.1.1 + z.2.1) : ℂ) * (retainedInputPairWeight w z : ℂ) from
      Complex.ofReal_mul _ _, mul_assoc, hKernel]
  rw [hOutputKernel]
  simp only [physicalTime, inv_one, one_pow, one_mul, add_zero, c, Pi.smul_apply, smul_eq_mul,
    retainedInputPairWeight, Complex.ofReal_mul]
  ring

/-- The smooth retained source pairs with the two velocity modes after
    the smooth gate is applied to each input. On their support the
    original lower first-input selector is automatic. -/
theorem SolvesOn.inner_smoothInputGate_affineHighSource_eq_gated_mode_work
    {T ν t scale floor M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space} {g : PhysicalPeriodicSource}
    (hG : AffineHighDerivativeSourceBundle scale e center θ {n | floor < frequencyMagnitude n} g)
    (w : WaveVector → ℝ) (hw : ∀ n, w n ∈ Icc (0 : ℝ) 1) (hM : 0 < M) (hfloor : floor ≤ M)
    (hSupport : ∀ n, w n ≠ 0 → M < frequencyMagnitude n ∧ frequencyMagnitude n < 4 * R) :
    let D := affineRetainedInputModes M (4 * R)
    let B := D.product (Finset.univ : Finset (Fin 3))
    let J := B.product B
    let c (n : WaveVector) := (w n : ℂ) • velocityFourierCoeff (fun x => u (x, t)) n
    let gRet := physicalSourceRealMultiplier (retainedInputPairWeight w) (retainedInputPairWeight_mem_Icc hw) g
    ⟪gRet, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
      ∑ ji : Fin 3 × Fin 3, ∑ z ∈ J, c z.1.1 z.1.2 * c z.2.1 z.2.2 *
        affineHighDerivativeKernel scale e center θ univ ji.1 ji.2 z := by
  simpa only [physicalSourceOutputRealMultiplier_one, Complex.ofReal_one, one_mul] using
    hu.inner_smoothInputGate_affineHighSource_eq_outputGated_mode_work ht hG w hw hM hfloor hSupport
      (fun _ => 1) (fun _ => right_mem_Icc.mpr zero_le_one)

#print axioms norm_physicalSourceOutputRealMultiplier_le
#print axioms physicalSourceOutputRealMultiplier_eq_of_gate_support
#print axioms SolvesOn.inner_smoothInputGate_affineHighSource_eq_outputGated_mode_work
#print axioms SolvesOn.inner_smoothInputGate_affineHighSource_eq_gated_mode_work

end NavierStokes
