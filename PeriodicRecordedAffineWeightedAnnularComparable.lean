import PeriodicRecordedAffineAnnularComparableSplit
import PeriodicRecordedAffineWeightedAnnularForces
import PeriodicAffineAnnularMovingSymbol

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

theorem periodicAffineAnnularSymbolSample_even
    (a : ℝ) (F : Space ≃L[ℝ] Space) (m : V → ℝ) (hm : ∀ ξ, m (-ξ) = m ξ)
    (k : WaveVector) :
    periodicAffineAnnularSymbolSample a F m (-k) = periodicAffineAnnularSymbolSample a F m k := by
  have hNeg : euclideanWaveVector (-k) = -euclideanWaveVector k := by
    ext i
    exact Int.cast_neg _
  unfold periodicAffineAnnularSymbolSample
  rw [hNeg, map_neg, hm]

theorem smoothPeriodicSolenoidal_periodicTerminalWeightedSectionRead
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (g : WaveVector → ℝ) :
    SmoothPeriodicSolenoidal (periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w)) := by
  apply smoothPeriodicSolenoidal_periodicTerminalSectionRead
  intro k _
  rw [waveDot_smul, velocityFourierCoeff_solenoidal hw k, mul_zero]

/-- The real section has exactly the weighted coefficients when the
    annular weights and its finite guard are even. -/
theorem velocityFourierCoeff_periodicTerminalWeightedSectionRead
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (g : WaveVector → ℝ) (hg : ∀ k, g (-k) = g k)
    (k : WaveVector) :
    velocityFourierCoeff (periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w)) k =
      if k ∈ O then (g k : ℂ) • velocityFourierCoeff w k else 0 := by
  classical
  let c (j : WaveVector) := if j ∈ O then (g j : ℂ) • velocityFourierCoeff w j else 0
  have hc : Summable (fun j => ‖c j‖) :=
    summable_of_ne_finset_zero (s := O) fun j hj => by simp [c, hj]
  have hreal (j : WaveVector) : c (-j) = conjugateVelocity (c j) := by
    by_cases hj : j ∈ O
    · simp only [c, if_pos hj, if_pos ((hO j).mpr hj), hg, conjugateVelocity_smul,
        Complex.conj_ofReal, velocityFourierCoeff_hermitian hw j]
    · have hnj : -j ∉ O := fun h => hj ((hO j).mp h)
      simp [c, hj, hnj]
  have heq : (fun x i => (velocityFourierSeries c x i).re) =
      periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w) := by
    funext x i
    change (∑' j, c j i * modeCharacter j x).re = (scalarPolynomial O _ x).re
    rw [tsum_eq_sum (s := O) (fun j hj => by simp [c, hj]), scalarPolynomial]
    exact congrArg Complex.re (Finset.sum_congr rfl fun j hj => by simp only [c, if_pos hj])
  rw [← heq]
  exact velocityFourierCoeff_real_synthesis hc hreal k

/-- The signed high source of the weighted equation splits into the
    same weighted section's self-convection and two input complements.
    The output weights are applied to each term after convolution. -/
theorem SolvesOn.periodicTerminalWeightedAnnularHigh_eq_comparable_add_input_complement
    {T ν t M origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (g : WaveVector → ℝ) (hg : ∀ k, g (-k) = g k)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin t ∈ Set.Ico 0 T) (χ : Space → ℝ) (x : Space) :
    let B := parabolicFrame (fun _ => scale) F
    let w (y : Space) := u (y, physicalTime scale origin t)
    let a := velocityFourierCoeff w
    let b := velocityFourierCoeff (periodicLowFrequencyVelocity M w)
    let v := velocityFourierCoeff (periodicTerminalWeightedSectionRead O g a)
    let read (c : WaveVector → ComplexVelocity) :=
      -(χ x • spatialTranspose (B t).toContinuousLinearMap
        ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalWeightedSectionRead O g c (B t x + center t)))
    read (fullConvection a a - fullConvection b a) =
      read (fullConvection v v) +
        read (fullConvection (a - b - v) a + fullConvection v (a - v)) := by
  intro B w a b v read
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  have ha : Summable (fun k => ‖a k‖) := by
    simpa only [a, waveWeight, pow_zero, one_mul] using (summable_weighted_velocityFourierCoeff hw 0)
  have hb : Summable (fun k => ‖b k‖) := by
    apply ha.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [show b k = _ from velocityFourierCoeff_periodicLowFrequencyVelocity hw M k]
    by_cases hk : k ∈ annularCutoffModes M <;> simp [a, w, hk]
  classical
  have hv : Summable (fun k => ‖v k‖) := summable_of_ne_finset_zero (s := O) fun k hk => by
    change ‖velocityFourierCoeff (periodicTerminalWeightedSectionRead O g (velocityFourierCoeff w)) k‖ = 0
    rw [velocityFourierCoeff_periodicTerminalWeightedSectionRead hw O hO g hg, if_neg hk, norm_zero]
  have hCoeff : fullConvection a a - fullConvection b a =
      fullConvection v v + (fullConvection (a - b - v) a + fullConvection v (a - v)) :=
    funext (fullConvection_sub_comparable ha hb hv)
  rw [hCoeff]
  simp only [read, periodicTerminalWeightedSectionRead_add, smul_add, map_add, neg_add_rev]
  exact add_comm _ _

#print axioms velocityFourierCoeff_periodicTerminalWeightedSectionRead
#print axioms SolvesOn.periodicTerminalWeightedAnnularHigh_eq_comparable_add_input_complement

end NavierStokes
