import FourierSmooth
import PeriodicTime

/-!
# Smooth local existence for physical periodic data

Real parts of the synthesized fields give a solution on the spacetime
prefix. Within derivatives agree with the spatial and temporal slice
derivatives there, including at the initial time.
-/

open Set
open scoped ContDiff

namespace NavierStokes

private theorem coordinateDerivative_re {f : Space → ℂ} (hf : Differentiable ℝ f)
    (i : Fin 3) (x : Space) :
    coordinateDerivative i (fun y => (f y).re) x = (complexSpatialDerivative i f x).re := by
  have hd := Complex.reCLM.hasFDerivAt.comp x (hf x).hasFDerivAt
  have he : fderiv ℝ (fun y => (f y).re) x = Complex.reCLM.comp (fderiv ℝ f x) := hd.fderiv
  rw [coordinateDerivative, he]
  rfl

private theorem smooth_complexSpatialDerivative {f : Space → ℂ} (hf : ContDiff ℝ ∞ f) (i : Fin 3) :
    ContDiff ℝ ∞ (complexSpatialDerivative i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem PeriodicFourierSolutionOn.solvesOn_synthesis {ν T : ℝ} {u₀ : Space → Space}
    {v : ℝ → WaveVector → ComplexVelocity} (h : PeriodicFourierSolutionOn ν T u₀ v)
    (hT : 0 < T) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀) :
    SolvesOn (before T) ν u₀ (fun z i => (velocityFourierSeries (v z.2) z.1 i).re)
      (fun z => (pressureFourierSeries (v z.2) z.1).re) := by
  let U (z : Spacetime) := velocityFourierSeries (v z.2) z.1
  let P (z : Spacetime) := pressureFourierSeries (v z.2) z.1
  let u : Velocity := fun z i => (U z i).re
  let p : Pressure := fun z => (P z).re
  have hsub : before T ⊆ (univ : Set Space) ×ˢ Icc 0 T :=
    fun _ hz => ⟨hz.1, Ico_subset_Icc_self hz.2⟩
  have hU : ContDiffOn ℝ ∞ U (before T) := (h.smooth_velocity_spacetime hT hν).mono hsub
  have hP : ContDiffOn ℝ ∞ P (before T) := (h.smooth_pressure_spacetime hT hν).mono hsub
  have hu : ContDiffOn ℝ ∞ u (before T) := by
    apply contDiffOn_pi.mpr
    intro i
    exact Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_pi.mp hU i)
  have hp : ContDiffOn ℝ ∞ p (before T) := Complex.reCLM.contDiff.comp_contDiffOn hP
  have hud := hu.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hpd := hp.differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hUs (t : ℝ) (ht : t ∈ Ico 0 T) (i : Fin 3) : ContDiff ℝ ∞ (fun x => U (x, t) i) :=
    (contDiff_apply ℝ ℂ i).comp (smooth_space_slice hU ht)
  have huSpace (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) (i j : Fin 3) :
      spacePartial j u (x, t) (before T) i = (complexSpatialDerivative j (fun y => U (y, t) i) x).re := by
    rw [← coordinateDerivative_vector_slice hud ht i j x]
    exact coordinateDerivative_re ((hUs t ht i).differentiable (by simp)) j x
  have hpSpace (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) (i : Fin 3) :
      spacePartial i p (x, t) (before T) = (complexSpatialDerivative i (fun y => P (y, t)) x).re := by
    rw [← coordinateDerivative_scalar_slice hpd ht i x]
    exact coordinateDerivative_re ((smooth_space_slice hP ht).differentiable (by simp)) i x
  have huSpace₂ (t : ℝ) (ht : t ∈ Ico 0 T) (x : Space) (i j : Fin 3) :
      spacePartial j (fun y => spacePartial j u y (before T)) (x, t) (before T) i =
        (complexSpatialDerivative j (complexSpatialDerivative j (fun y => U (y, t) i)) x).re := by
    have hf := (smooth_spacePartial_before hu j).differentiableOn (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    rw [← coordinateDerivative_vector_slice hf ht i j x]
    have he : (fun y => spacePartial j u (y, t) (before T) i) =
        fun y => (complexSpatialDerivative j (fun x => U (x, t) i) y).re := funext fun y => huSpace t ht y i j
    rw [he]
    exact coordinateDerivative_re ((smooth_complexSpatialDerivative (hUs t ht i) j).differentiable (by simp)) j x
  have hspec (t : ℝ) (ht : t ∈ Icc 0 T) (m : ℕ) : Summable (fun k => waveWeight m k * ‖v t k‖) := by
    obtain ⟨_, _, hm⟩ := h.decay.uniform_moment m
    exact (hm t ht).1
  have him (t : ℝ) (ht : t ∈ Icc 0 T) (x : Space) (i : Fin 3) : (U (x, t) i).im = 0 := by
    have hm : Summable (fun k => ‖v t k‖) := by simpa only [waveWeight, pow_zero, one_mul] using hspec t ht 0
    exact velocityFourierSeries_im_zero hm (h.hermitian t ht) x i
  change SolvesOn (before T) ν u₀ u p
  refine ⟨hu, hp, ?_, ?_, ?_, ?_, ?_⟩
  · intro z _ i
    funext j
    change (velocityFourierSeries (v z.2) (z.1 + basis i) j).re = (velocityFourierSeries (v z.2) z.1 j).re
    rw [velocityFourierSeries_periodic]
  · intro z _ i
    simp only [p, P, pressureFourierSeries, scalarFourierSeries, modeCharacter_periodic]
  · intro x
    funext i
    change (velocityFourierSeries (v 0) x i).re = u₀ x i
    rw [h.initial_velocity hu₀ x, complexifyVelocity_apply, Complex.ofReal_re]
  · rintro ⟨x, t⟩ hz
    have ht := (mem_before (x, t) T).mp hz
    have ht' := Ico_subset_Icc_self ht
    unfold divergence
    simp_rw [huSpace t ht x, ← Complex.re_sum]
    rw [velocityFourierSeries_solenoidal (hspec t ht') (h.solenoidal t ht') x, Complex.zero_re]
  · rintro ⟨x, t⟩ hz
    have ht := (mem_before (x, t) T).mp hz
    have ht' := Ico_subset_Icc_self ht
    funext i
    let C := fun y => U (y, t) i
    let Q := fun y => P (y, t)
    let adv := ∑ j : Fin 3, U (x, t) j * complexSpatialDerivative j C x
    let rhs := (ν : ℂ) * complexSpatialLaplacian C x - complexSpatialDerivative i Q x - adv
    have hDt : HasDerivWithinAt (fun s => U (x, s) i) rhs (Ico 0 T) t :=
      (h.momentum hν hT.le x ht' i).mono Ico_subset_Icc_self
    have hReal := Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t hDt
    have htime := (hasDerivWithinAt_pi.mp (time_slice_hasDerivWithinAt hud ht x)) i
    have huniq := uniqueDiffOn_Ico 0 T t ht
    have heT : timePartial u (x, t) (before T) i = rhs.re :=
      (htime.derivWithin huniq).symm.trans (hReal.derivWithin huniq)
    have heL : laplacian u (x, t) (before T) i = (complexSpatialLaplacian C x).re := by
      simp only [laplacian, Finset.sum_apply, huSpace₂ t ht x i, complexSpatialLaplacian, C, Complex.re_sum]
    have heP : gradient p (x, t) (before T) i = (complexSpatialDerivative i Q x).re := hpSpace t ht x i
    have hvec : (u (x, t), (0 : ℝ)) = ∑ j : Fin 3, u (x, t) j • (basis j, (0 : ℝ)) := by
      apply Prod.ext
      · ext j
        simp [Prod.fst_sum, Finset.sum_apply, basis, Pi.single_apply]
      · simp [Prod.snd_sum]
    have heAdv : advection u (x, t) (before T) i = adv.re := by
      unfold advection adv
      rw [hvec, map_sum]
      simp only [map_smul, Finset.sum_apply, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [Complex.mul_re, him t ht' x j, zero_mul, sub_zero]
      change u (x, t) j * spacePartial j u (x, t) (before T) i = _
      rw [huSpace t ht x i j]
    change timePartial u (x, t) (before T) i + advection u (x, t) (before T) i =
      ν * laplacian u (x, t) (before T) i - gradient p (x, t) (before T) i
    rw [heT, heAdv, heL, heP]
    simp only [rhs, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring

theorem PeriodicFourierSolutionOn.hasSolutionBefore {ν T : ℝ} {u₀ : Space → Space}
    {v : ℝ → WaveVector → ComplexVelocity} (h : PeriodicFourierSolutionOn ν T u₀ v)
    (hT : 0 < T) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀) : HasSolutionBefore ν u₀ T :=
  ⟨_, _, h.solvesOn_synthesis hT hν hu₀⟩

theorem periodic_local_existence {ν : ℝ} (hν : 0 < ν) {u₀ : Space → Space}
    (hu₀ : SmoothPeriodicSolenoidal u₀) : ∃ T > (0 : ℝ), HasSolutionBefore ν u₀ T := by
  obtain ⟨T, hT, v, hv⟩ := exists_periodicFourierSolutionOn hν hu₀
  exact ⟨T, hT, hv.hasSolutionBefore hT hν.le hu₀⟩

/-- A common lifespan for smooth data whose absolute Fourier mass is at most `M`. -/
noncomputable def periodicFourierLifespan (ν M : ℝ) : ℝ := ν / (192 * (M + 1)) ^ 2

theorem periodicFourierLifespan_pos {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    0 < periodicFourierLifespan ν M := by
  unfold periodicFourierLifespan
  positivity

theorem periodic_local_existence_of_fourierMass_le {ν M : ℝ} (hν : 0 < ν) {u₀ : Space → Space}
    (hu₀ : SmoothPeriodicSolenoidal u₀) (hM : fourierMass (velocityFourierCoeff u₀) ≤ M) :
    HasSolutionBefore ν u₀ (periodicFourierLifespan ν M) := by
  have hM₀ := (fourierMass_nonneg (velocityFourierCoeff u₀)).trans hM
  have hT := periodicFourierLifespan_pos hν hM₀
  let B := 2 * (M + 1)
  have hsqrt : Real.sqrt (periodicFourierLifespan ν M) = Real.sqrt ν / (192 * (M + 1)) := by
    rw [periodicFourierLifespan, Real.sqrt_div hν.le, Real.sqrt_sq (by positivity)]
  have hcoef : (24 * B ^ 2 / Real.sqrt ν) * (Real.sqrt ν / (192 * (M + 1))) = (M + 1) / 2 := by
    dsimp [B]
    have hM₁ : 0 < M + 1 := by positivity
    field_simp [hM₁.ne', (Real.sqrt_pos.2 hν).ne']
    ring
  have hsmall : fourierMass (velocityFourierCoeff u₀) +
      (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt (periodicFourierLifespan ν M) < B := by
    rw [hsqrt, hcoef]
    dsimp [B]
    linarith
  obtain ⟨v, hv⟩ := exists_periodicFourierSolutionOn_of_mass hν hT.le hu₀ hsmall
  exact hv.hasSolutionBefore hT hν.le hu₀

theorem meanZeroLocalExistence : MeanZeroLocalExistence :=
  fun _ hν _ hu₀ _ => periodic_local_existence hν hu₀

end NavierStokes
