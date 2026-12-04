import FourierConvection
import Mathlib.Topology.Order.ProjIcc

/-!
# Passage to the infinite Fourier equation

The full mass convergence controls the quadratic convolution uniformly in
time at each output frequency. Passing to the limit in the integrated mode
equations gives a time derivative for each limiting amplitude.
-/

open Set Filter MeasureTheory
open scoped Topology

namespace NavierStokes

noncomputable def fourierRhs (ν : ℝ) (a : WaveVector → ComplexVelocity)
    (k : WaveVector) : ComplexVelocity :=
  -fullProjectedConvection a a k - (viscousRate ν k : ℂ) • a k

theorem fourierRhs_modeValue {S : Finset WaveVector} (ν : ℝ) (a : ModeState S)
    (k : {k // k ∈ S}) : fourierRhs ν (modeValue S a) k = galerkinRhs ν S a k := by
  simp only [fourierRhs, fullProjectedConvection_modeValue, modeValue_of_mem _ k.property,
    projectedConvection, galerkinRhs]

private theorem tendsto_intervalIntegral_of_uniformlyOn {F : ℕ → ℝ → ComplexVelocity}
    {G : ℝ → ComplexVelocity} {t : ℝ} (ht : 0 ≤ t)
    (hF : ∀ n, ContinuousOn (F n) (Icc 0 t)) (hG : ContinuousOn G (Icc 0 t))
    (hu : TendstoUniformlyOn F G atTop (Icc 0 t)) :
    Tendsto (fun n => ∫ s in 0..t, F n s) atTop (𝓝 (∫ s in 0..t, G s)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / (t + 1)
  have htp : 0 < t + 1 := by linarith
  have hδ : 0 < δ := div_pos hε htp
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu δ hδ] with n hn
  rw [dist_eq_norm, ← intervalIntegral.integral_sub ((hF n).intervalIntegrable_of_Icc ht)
    (hG.intervalIntegrable_of_Icc ht)]
  calc
    _ ≤ δ * |t - 0| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s hs
      rw [uIoc_of_le ht] at hs
      rw [← dist_eq_norm, dist_comm]
      exact (hn s ⟨hs.1.le, hs.2⟩).le
    _ < ε := by
      rw [sub_zero, abs_of_nonneg ht]
      have he : δ * (t + 1) = ε := by dsimp only [δ]; field_simp
      exact (mul_lt_mul_of_pos_left (by linarith) hδ).trans_eq he

/-- Limit of the finite Galerkin equations for any sequence of cutoffs which eventually
contains each fixed frequency. The limiting equations hold up to the initial time. -/
theorem galerkin_limit_solves_fourier {ν M T : ℝ} {c : WaveVector → ComplexVelocity}
    (hν : 0 < ν) (hM : 0 ≤ M) (hT : 0 ≤ T) (hc : Summable (fun k => ‖c k‖))
    (S : ℕ → Finset WaveVector) (a : (n : ℕ) → ℝ → ModeState (S n))
    (hcover : ∀ k, ∀ᶠ n in atTop, k ∈ S n)
    (hini : ∀ n (k : {k // k ∈ S n}), a n 0 k = c k)
    (ha : ∀ n t, t ∈ Icc 0 T → HasDerivAt (a n) (galerkinRhs ν (S n) (a n t)) t)
    (hbound : ∀ n t, t ∈ Icc 0 T → modeMass (S n) (a n t) ≤ M) :
    ∃ (φ : ℕ → ℕ) (v : ℝ → WaveVector → ComplexVelocity), StrictMono φ ∧
      (∀ k, TendstoUniformlyOn (fun n t => modeValue (S (φ n)) (a (φ n) t) k)
        (fun t => v t k) atTop (Icc 0 T)) ∧
      (∀ t ∈ Icc 0 T, Summable (fun k => ‖v t k‖) ∧ fourierMass (v t) ≤ M) ∧
      (∀ k, v 0 k = c k) ∧
      (∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => v s k) (fourierRhs ν (v t) k) (Icc 0 T) t) := by
  obtain ⟨φ, hφ, w, hmode, hmass, hstrong⟩ := galerkin_subseq_uniform_mass hν hM hT hc S a hini ha hbound
  let A (n : ℕ) (t : ℝ) := modeValue (S (φ n)) (a (φ n) t)
  let v (t : ℝ) (k : WaveVector) := w k (projIcc 0 T hT t)
  have hv (t : Icc (0 : ℝ) T) (k : WaveVector) : v t k = w k t := by
    change w k (projIcc 0 T hT t) = w k t
    rw [projIcc_of_mem hT t.property]
  have hvMass (t : Icc (0 : ℝ) T) : Summable (fun k => ‖v t k‖) ∧ fourierMass (v t) ≤ M := by
    simp only [hv, fourierMass]
    exact hmass t
  have hlim (k : WaveVector) : TendstoUniformlyOn (fun n t => A n t k)
      (fun t => v t k) atTop (Icc 0 T) := by
    apply tendstoUniformlyOn_iff_restrict.mpr
    change TendstoUniformly (fun n (t : Icc (0 : ℝ) T) => A n t k) (fun t => v t k) atTop
    simpa only [A, hv] using hmode k
  have hN (k : WaveVector) : TendstoUniformlyOn
      (fun n t => fullProjectedConvection (A n t) (A n t) k)
      (fun t => fullProjectedConvection (v t) (v t) k) atTop (Icc 0 T) := by
    apply tendstoUniformlyOn_iff_restrict.mpr
    refine tendstoUniformly_fullProjectedConvection (J := Icc (0 : ℝ) T) hM ?_ hvMass ?_ k
    · intro n t
      change Summable (fun k => ‖modeValue (S (φ n)) (a (φ n) t) k‖) ∧
        fourierMass (modeValue (S (φ n)) (a (φ n) t)) ≤ M
      exact ⟨summable_modeValue_norm _, (fourierMass_modeValue _).trans_le (hbound (φ n) t t.property)⟩
    · intro ε hε
      simpa only [fourierMass, Pi.sub_apply, hv, A] using hstrong ε hε
  have hRhs (k : WaveVector) : TendstoUniformlyOn (fun n t => fourierRhs ν (A n t) k)
      (fun t => fourierRhs ν (v t) k) atTop (Icc 0 T) := by
    let L : ComplexVelocity →L[ℂ] ComplexVelocity :=
      (viscousRate ν k : ℂ) • ContinuousLinearMap.id ℂ ComplexVelocity
    have hL := L.uniformContinuous.comp_tendstoUniformlyOn (hlim k)
    exact (hN k).neg.sub hL
  have hRhsCont (n : ℕ) (k : WaveVector) : ContinuousOn (fun t => fourierRhs ν (A n t) k) (Icc 0 T) := by
    have hac : ContinuousOn (a (φ n)) (Icc 0 T) := fun t ht => (ha (φ n) t ht).continuousAt.continuousWithinAt
    simpa only [A, fourierRhs, fullProjectedConvection_modeValue] using
      (((continuous_projectedConvection_diag (S (φ n)) k).comp_continuousOn hac).neg.sub
        (((smooth_modeValue (S := S (φ n)) k).continuous.comp_continuousOn hac).const_smul (viscousRate ν k : ℂ)))
  have hVrhs (k : WaveVector) : Continuous (fun t => fourierRhs ν (v t) k) := by
    have hct := (hRhs k).continuousOn (Frequently.of_forall fun n => hRhsCont n k)
    have hglobal := hct.restrict.comp (continuous_projIcc (h := hT))
    change Continuous (fun s => fourierRhs ν (v (projIcc 0 T hT s)) k) at hglobal
    have he (s : ℝ) : v (projIcc 0 T hT s) = v s := funext (hv (projIcc 0 T hT s))
    simpa only [he] using hglobal
  have hzero : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hpresent (k : WaveVector) : ∀ᶠ n in atTop, k ∈ S (φ n) := hφ.tendsto_atTop.eventually (hcover k)
  have hInit (k : WaveVector) : v 0 k = c k := by
    refine tendsto_nhds_unique_of_eventuallyEq ((hlim k).tendsto_at hzero) tendsto_const_nhds ?_
    filter_upwards [hpresent k] with n hn
    exact (modeValue_of_mem _ hn).trans (hini (φ n) ⟨k, hn⟩)
  have hIntegral (k : WaveVector) (t : ℝ) (ht : t ∈ Icc 0 T) :
      v t k = c k + ∫ s in 0..t, fourierRhs ν (v s) k := by
    have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
    have hI := tendsto_intervalIntegral_of_uniformlyOn ht.1
      (fun n => (hRhsCont n k).mono hsub) (hVrhs k).continuousOn ((hRhs k).mono hsub)
    refine tendsto_nhds_unique_of_eventuallyEq ((hlim k).tendsto_at ht) (tendsto_const_nhds.add hI) ?_
    filter_upwards [hpresent k] with n hn
    let j : {k // k ∈ S (φ n)} := ⟨k, hn⟩
    have hder (s : ℝ) (hs : s ∈ Icc 0 t) :
        HasDerivAt (fun u => A n u k) (fourierRhs ν (A n s) k) s := by
      have hd := (ContinuousLinearMap.proj j : ModeState (S (φ n)) →L[ℝ] ComplexVelocity).hasFDerivAt
        |>.comp_hasDerivAt s (ha (φ n) s (hsub hs))
      change HasDerivAt (fun u => a (φ n) u j) (galerkinRhs ν (S (φ n)) (a (φ n) s) j) s at hd
      change HasDerivAt (fun u => modeValue (S (φ n)) (a (φ n) u) k)
        (fourierRhs ν (modeValue (S (φ n)) (a (φ n) s)) (j : WaveVector)) s
      rw [fourierRhs_modeValue]
      simpa only [modeValue_of_mem _ hn] using hd
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hder s (uIcc_of_le ht.1 ▸ hs)) ((hRhsCont n k).mono hsub |>.intervalIntegrable_of_Icc ht.1)
    change (∫ s in 0..t, fourierRhs ν (A n s) k) = A n t k - A n 0 k at he
    rw [he, show A n 0 k = c k from (modeValue_of_mem _ hn).trans (hini (φ n) j)]
    abel
  refine ⟨φ, v, hφ, hlim, fun t ht => hvMass ⟨t, ht⟩, hInit, fun k t ht => ?_⟩
  have hD := intervalIntegral.integral_hasDerivAt_right ((hVrhs k).intervalIntegrable 0 t)
    ((hVrhs k).stronglyMeasurableAtFilter volume (𝓝 t)) (hVrhs k).continuousAt
  exact (hD.const_add (c k)).hasDerivWithinAt.congr (fun s hs => hIntegral k s hs) (hIntegral k t ht)

end NavierStokes
