import PeriodicRecordedAffineAnnularFactoredForces
import PeriodicRecordedAffineAnnularSolenoidalProjection
import FourierRecovery

open Set

namespace NavierStokes

theorem fullConvection_sub_comparable
    {a b v : WaveVector → ComplexVelocity}
    (ha : Summable (fun k => ‖a k‖)) (hb : Summable (fun k => ‖b k‖))
    (hv : Summable (fun k => ‖v k‖)) (k : WaveVector) :
    fullConvection a a k - fullConvection b a k =
      fullConvection v v k +
        (fullConvection (a - b - v) a k + fullConvection v (a - v) k) := by
  have hLeft : Summable (fun k => ‖(a - b - v) k‖) :=
    summable_fourier_norm_sub (summable_fourier_norm_sub ha hb) hv
  have hRight : Summable (fun k => ‖(a - v) k‖) := summable_fourier_norm_sub ha hv
  have h₀ := (summable_norm_convectionSummand ha ha k).of_norm
  have h₁ := (summable_norm_convectionSummand hb ha k).of_norm
  have h₂ := (summable_norm_convectionSummand hv hv k).of_norm
  have h₃ : Summable (convectionSummand k (a - b - v) a) :=
    (summable_norm_convectionSummand hLeft ha k).of_norm
  have h₄ : Summable (convectionSummand k v (a - v)) :=
    (summable_norm_convectionSummand hv hRight k).of_norm
  have hTerm (l : WaveVector) :
      convectionSummand k a a l - convectionSummand k b a l =
        convectionSummand k v v l +
          (convectionSummand k (a - b - v) a l + convectionSummand k v (a - v) l) := by
    simp only [convectionSummand, Pi.sub_apply, waveDot_sub_value, sub_smul, smul_sub]
    abel
  unfold fullConvection
  rw [← smul_sub, ← h₀.tsum_sub h₁]
  simp_rw [hTerm]
  rw [h₂.tsum_add (h₃.add h₄), h₃.tsum_add h₄, smul_add, smul_add]

/-- Separate the comparable self-interaction and the two remaining input
    interactions inside the exact signed hard-output high source. -/
theorem SolvesOn.periodicTerminalAnnularCutoffHigh_eq_comparable_add_input_complement
    {T ν t M origin : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (ht : physicalTime scale origin t ∈ Ico 0 T) (χ : Space → ℝ) (x : Space) :
    let B := parabolicFrame (fun _ => scale) F
    let w (y : Space) := u (y, physicalTime scale origin t)
    let a := velocityFourierCoeff w
    let b := velocityFourierCoeff (periodicLowFrequencyVelocity M w)
    let v (k : WaveVector) := if k ∈ O then a k else 0
    let read (c : WaveVector → ComplexVelocity) :=
      -(χ x • spatialTranspose (B t).toContinuousLinearMap
        ((scale : ℝ)⁻¹ ^ 2 • periodicTerminalSectionRead O c (B t x + center t)))
    velocityFourierCoeff (periodicTerminalAnnularVelocity O w) = v ∧
      periodicTerminalAnnularCutoffHigh M scale origin O F center χ u (x, t) =
        read (fullConvection v v) +
          read (fullConvection (a - b - v) a + fullConvection v (a - v)) := by
  intro B w a b v read
  have hw := hu.smoothPeriodicSolenoidal_slice ht
  refine ⟨funext (velocityFourierCoeff_periodicTerminalAnnularVelocity hw O hO), ?_⟩
  have ha : Summable (fun k => ‖a k‖) := by
    simpa only [a, waveWeight, pow_zero, one_mul] using (summable_weighted_velocityFourierCoeff hw 0)
  have hb : Summable (fun k => ‖b k‖) := by
    apply ha.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    rw [show b k = _ from velocityFourierCoeff_periodicLowFrequencyVelocity hw M k]
    by_cases hk : k ∈ annularCutoffModes M <;> simp [a, w, hk]
  have hv : Summable (fun k => ‖v k‖) := by
    apply ha.of_nonneg_of_le (fun _ => norm_nonneg _)
    intro k
    by_cases hk : k ∈ O <;> simp [v, hk]
  have hCoeff : fullConvection a a - fullConvection b a =
      fullConvection v v + (fullConvection (a - b - v) a + fullConvection v (a - v)) :=
    funext (fullConvection_sub_comparable ha hb hv)
  change read (fullConvection a a - fullConvection b a) = _
  rw [hCoeff]
  simp only [read, periodicTerminalSectionRead_add, smul_add, map_add, neg_add_rev]
  exact add_comm _ _

#print axioms SolvesOn.periodicTerminalAnnularCutoffHigh_eq_comparable_add_input_complement

end NavierStokes
