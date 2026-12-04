import InitialFourierData

/-!
# Recovery of the synthesized Fourier coefficients

The continuous-map series converges in the uniform norm. Each torus
coefficient is a bounded linear functional given by the corresponding
Hilbert basis element.
-/

open MeasureTheory

namespace NavierStokes

private theorem scalarFourierSeries_periodic (c : WaveVector → ℂ) (x : Space) (i : Fin 3) :
    scalarFourierSeries c (x + basis i) = scalarFourierSeries c x := by
  simp only [scalarFourierSeries, modeCharacter_periodic]

theorem periodicFourierCoeff_scalarFourierSeries {c : WaveVector → ℂ}
    (hc : Summable (fun k => ‖c k‖)) (k : WaveVector) :
    periodicFourierCoeff (scalarFourierSeries c) k = c k := by
  classical
  letI : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := instIsProbabilityMeasureUnitAddCircleVolume
  let X := UnitAddTorus (Fin 3)
  let Φ : WaveVector → C(X, ℂ) := fun l => c l • UnitAddTorus.mFourier l
  have hΦ : Summable Φ := by
    apply Summable.of_norm
    refine hc.congr fun l => ?_
    dsimp only [Φ]
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
  have hLift : periodicTorusLift (scalarFourierSeries c) = ⇑(∑' l, Φ l) := by
    funext y
    obtain ⟨x, rfl⟩ := isOpenQuotientMap_torusPoint.surjective y
    rw [periodicTorusLift_torusPoint (scalarFourierSeries_periodic c)]
    have he := (ContinuousMap.evalCLM ℂ (torusPoint x)).map_tsum hΦ
    simpa only [Φ, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
      scalarFourierSeries, modeCharacter_eq_mFourier] using he.symm
  let L : C(X, ℂ) →L[ℂ] ℂ :=
    (innerSL ℂ (UnitAddTorus.mFourierBasis k)).comp (ContinuousMap.toLp 2 volume ℂ)
  have hL (f : C(X, ℂ)) : L f = UnitAddTorus.mFourierCoeff f k := by
    rw [← UnitAddTorus.mFourierCoeff_toLp f, ← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]
    rfl
  have hmode (l : WaveVector) : L (UnitAddTorus.mFourier l) = if k = l then 1 else 0 := by
    change inner ℂ (UnitAddTorus.mFourierBasis k) (UnitAddTorus.mFourierLp 2 l) = _
    rw [UnitAddTorus.coe_mFourierBasis]
    exact orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier k l
  rw [periodicFourierCoeff, hLift, ← hL, L.map_tsum hΦ]
  simp only [Φ, map_smul, hmode]
  rw [tsum_eq_single k]
  · simp
  · intro l hl
    simp [Ne.symm hl]

theorem periodicFourierCoeff_velocityFourierSeries {c : WaveVector → ComplexVelocity}
    (hc : Summable (fun k => ‖c k‖)) (k : WaveVector) :
    periodicFourierCoeff (velocityFourierSeries c) k = c k := by
  have hi (i : Fin 3) : Summable (fun l => ‖c l i‖) :=
    hc.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => norm_le_pi_norm (c l) i)
  have hf : Continuous (velocityFourierSeries c) :=
    continuous_pi fun i => continuous_scalarFourierSeries (hi i)
  funext i
  rw [← periodicFourierCoeff_component hf (velocityFourierSeries_periodic c) k i]
  exact periodicFourierCoeff_scalarFourierSeries (hi i) k

theorem velocityFourierCoeff_real_synthesis {c : WaveVector → ComplexVelocity}
    (hc : Summable (fun k => ‖c k‖)) (hreal : ∀ k, c (-k) = conjugateVelocity (c k)) (k : WaveVector) :
    velocityFourierCoeff (fun x i => (velocityFourierSeries c x i).re) k = c k := by
  have hf : (fun x => complexifyVelocity (fun i => (velocityFourierSeries c x i).re)) = velocityFourierSeries c := by
    funext x i
    apply Complex.ext
    · simp
    · simpa only [complexifyVelocity_apply, Complex.ofReal_im] using (velocityFourierSeries_im_zero hc hreal x i).symm
  rw [velocityFourierCoeff, hf]
  exact periodicFourierCoeff_velocityFourierSeries hc k

end NavierStokes
