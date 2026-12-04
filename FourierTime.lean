import FourierRegularity
import FourierSynthesis
import Mathlib.Topology.Order.ProjIcc

/-!
# Time differentiation of the synthesized modes

Continuous derivatives on a closed interval are extended by projection onto
that interval. Taking their primitives allows termwise differentiation at
both endpoints as well as in the interior.
-/

open Set MeasureTheory
open scoped ContDiff Topology

namespace NavierStokes

/-- Extend a primitive by extending its derivative constantly past each endpoint. -/
noncomputable def intervalPrimitiveExtension {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (a d : ℝ → E) (t : ℝ) : E :=
  a 0 + ∫ r in 0..t, d (projIcc 0 T hT r)

theorem intervalPrimitiveExtension_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {a d : ℝ → E} (hc : ContinuousOn d (Icc 0 T)) (t : ℝ) :
    HasDerivAt (intervalPrimitiveExtension hT a d) (d (projIcc 0 T hT t)) t := by
  have hD : Continuous (fun s => d (projIcc 0 T hT s)) := hc.restrict.comp continuous_projIcc
  exact (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 t)
    (hD.stronglyMeasurableAtFilter volume (𝓝 t)) hD.continuousAt).const_add (a 0)

theorem intervalPrimitiveExtension_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {a d : ℝ → E} (hc : ContinuousOn d (Icc 0 T))
    (hd : ∀ s ∈ Icc 0 T, HasDerivWithinAt a (d s) (Icc 0 T) s) {t : ℝ} (ht : t ∈ Icc 0 T) :
    intervalPrimitiveExtension hT a d t = a t := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
    (fun r hr => (hd r (hsub hr)).continuousWithinAt.mono hsub)
    (fun r hr => ((hd r (hsub ⟨hr.1.le, hr.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hr.1 (hr.2.trans_le ht.2))).hasDerivWithinAt)
    ((hc.mono hsub).intervalIntegrable_of_Icc ht.1)
  have hI : (∫ r in 0..t, d (projIcc 0 T hT r)) = ∫ r in 0..t, d r := by
    apply intervalIntegral.integral_congr
    intro r hr
    change d (projIcc 0 T hT r) = d r
    rw [projIcc_of_mem hT (hsub (uIcc_of_le ht.1 ▸ hr))]
  rw [intervalPrimitiveExtension, hI, he]
  abel

theorem norm_intervalPrimitiveExtension_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) {a d : ℝ → E} {M : ℝ} (hM : ∀ s ∈ Icc 0 T, ‖d s‖ ≤ M) (t : ℝ) :
    ‖intervalPrimitiveExtension hT a d t‖ ≤ ‖a 0‖ + M * |t| := by
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  simpa only [sub_zero] using intervalIntegral.norm_integral_le_of_norm_le_const
    (a := 0) (b := t) (f := fun r => d (projIcc 0 T hT r)) (fun r _ => hM _ (projIcc 0 T hT r).property)

theorem hasDerivWithinAt_tsum_Icc {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) {f f' : ι → ℝ → E} {g : ι → ℝ}
    (hg : Summable g) (h0 : Summable (fun n => f n 0))
    (hc : ∀ n, ContinuousOn (f' n) (Icc 0 T))
    (hf : ∀ n s, s ∈ Icc 0 T → HasDerivWithinAt (f n) (f' n s) (Icc 0 T) s)
    (hbound : ∀ n s, s ∈ Icc 0 T → ‖f' n s‖ ≤ g n)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => ∑' n, f n s) (∑' n, f' n t) (Icc 0 T) t := by
  let D (n : ι) (s : ℝ) := f' n (projIcc 0 T hT s)
  let P (n : ι) := intervalPrimitiveExtension hT (f n) (f' n)
  have hP (n : ι) (s : ℝ) : HasDerivAt (P n) (D n s) s := intervalPrimitiveExtension_hasDerivAt hT (hc n) s
  have hP₀ : Summable (fun n => P n 0) := by
    simpa only [P, intervalPrimitiveExtension, intervalIntegral.integral_same, add_zero] using h0
  have hSum := hasDerivAt_tsum hg hP
    (fun n s => hbound n (projIcc 0 T hT s) (projIcc 0 T hT s).property) hP₀ t
  have he : (∑' n, D n t) = ∑' n, f' n t := tsum_congr fun n => by
    change f' n (projIcc 0 T hT t) = f' n t
    rw [projIcc_of_mem hT ht]
  rw [he] at hSum
  exact hSum.hasDerivWithinAt.congr_of_mem
    (fun s hs => tsum_congr fun n => (intervalPrimitiveExtension_eq hT (hc n) (hf n) hs).symm) ht

theorem velocityFourierSeries_hasDerivWithinAt {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 ≤ T)
    {v : ℝ → WaveVector → ComplexVelocity} (hv : UniformFourierDecayOn (Icc 0 T) v)
    (hd : ∀ k s, s ∈ Icc 0 T → HasDerivWithinAt (fun u => v u k) (fourierRhs ν (v s) k) (Icc 0 T) s)
    (x : Space) {t : ℝ} (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => velocityFourierSeries (v s) x)
      (velocityFourierSeries (fourierRhs ν (v t)) x) (Icc 0 T) t := by
  have hc (k : WaveVector) : ContinuousOn (fun s => v s k) (Icc 0 T) :=
    fun s hs => (hd k s hs).continuousWithinAt
  obtain ⟨g, hg, _, hbound⟩ := (hv.fourierRhs hν).summable_majorant 0
  obtain ⟨B, _, hmass⟩ := hv.uniform_mass
  have h0 : Summable (fun k => ‖v 0 k‖) := (hmass 0 ⟨le_rfl, hT⟩).1
  apply hasDerivWithinAt_pi.mpr
  intro i
  change HasDerivWithinAt (fun s => ∑' k, v s k i * modeCharacter k x)
    (∑' k, fourierRhs ν (v t) k i * modeCharacter k x) (Icc 0 T) t
  refine hasDerivWithinAt_tsum_Icc (E := ℂ)
    (f := fun k s => v s k i * modeCharacter k x)
    (f' := fun k s => fourierRhs ν (v s) k i * modeCharacter k x) hT hg ?_ ?_ ?_ ?_ ht
  · apply Summable.of_norm
    apply h0.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    simpa only [norm_mul, norm_modeCharacter, mul_one] using norm_le_pi_norm (v 0 k) i
  · intro k
    exact ((continuous_apply i).comp_continuousOn (continuousOn_fourierRhs hv hc ν k)).mul continuousOn_const
  · intro k s hs
    have h := (hasDerivWithinAt_pi.mp (hd k s hs)) i
    let L : ℂ →L[ℝ] ℂ := modeCharacter k x • ContinuousLinearMap.id ℝ ℂ
    have h' := L.hasFDerivAt.comp_hasDerivWithinAt s h
    change HasDerivWithinAt (fun u => modeCharacter k x * v u k i)
      (modeCharacter k x * fourierRhs ν (v s) k i) (Icc 0 T) s at h'
    simpa only [mul_comm] using h'
  · intro k s hs
    have h : ‖fourierRhs ν (v s) k‖ ≤ g k := by
      simpa only [waveWeight, pow_zero, one_mul] using hbound s hs k
    simpa only [norm_mul, norm_modeCharacter, mul_one] using
      (norm_le_pi_norm (fourierRhs ν (v s) k) i).trans h

noncomputable def pressureFourierSeries (v : WaveVector → ComplexVelocity) : Space → ℂ :=
  scalarFourierSeries (fourierPressure v)

theorem smooth_pressureFourierSeries {J : Type*} {I : Set J} {v : J → WaveVector → ComplexVelocity}
    (hv : UniformFourierDecayOn I v) {t : J} (ht : t ∈ I) : ContDiff ℝ ∞ (pressureFourierSeries (v t)) := by
  apply smooth_scalarFourierSeries
  intro p
  obtain ⟨_, _, h⟩ := hv.fourierPressure.uniform_moment p
  exact (h t ht).1

theorem continuousOn_pressureFourierSeries {J : Type*} [TopologicalSpace J] {I : Set J}
    {v : J → WaveVector → ComplexVelocity} (hv : UniformFourierDecayOn I v)
    (hc : ∀ k, ContinuousOn (fun t => v t k) I) :
    ContinuousOn (fun z : Space × J => pressureFourierSeries (v z.2) z.1) (univ ×ˢ I) := by
  obtain ⟨g, hg, _, h⟩ := hv.fourierPressure.summable_majorant 0
  exact continuousOn_scalarFourierSeries_family hg (continuousOn_fourierPressure hv hc)
    (fun t ht k => by simpa only [waveWeight, pow_zero, one_mul] using h t ht k)

end NavierStokes
