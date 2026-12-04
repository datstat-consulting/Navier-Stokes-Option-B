import PeriodicAffineMovingSubsetParents
import PeriodicDynamicAffineAutomaticSource
import PeriodicAffineSubsetUniformHorizon
import PeriodicAffineMovingScaledSource
import PeriodicModePhaseBound

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- Explicit moving-test bound, retaining parabolic scale factors and the
    finite frequency weight of the two-input source. -/
noncomputable def affineMovingScaledTestBound
    (a M E R L duration : ℝ) (S : Finset WaveVector) : ℝ :=
  1 + a * ((a⁻¹ ^ 3 * E ^ 3 * (3 * M) + a⁻¹ ^ 2 * E ^ 2 *
    (2 + a⁻¹ * (3 * M) * R)) * L *
      Real.sqrt (∑ z ∈ affineResidualInputPairs M S,
        (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹)) * Real.sqrt duration

set_option maxHeartbeats 6000000 in
/-- Dynamic tests have exact input-cluster parents with an explicit
    scale-sensitive source bound. The root threshold precedes the prefix. -/
theorem SolvesOn.exists_recurrent_dynamicAffine_subset_scaled
    {T ν t₀ duration θ R E L d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (ht₀ : t₀ ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ b < T, ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, t₀)) M ≤ d ∧
      ∀ origin : ℝ, 0 ≤ origin → ∃ bound > (0 : ℝ),
      bound = affineMovingScaledTestBound a M E R L duration S ∧
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space),
        MapsTo (physicalTime scale origin) (Icc 0 duration) (Icc 0 b) →
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale origin t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧ ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
      ∀ (ι : Type*) (labels : Finset ι) (Ψ : Finset FloorTaylorEvent → ι → ℝ → Space → Space),
        (∀ active i, i ∈ labels → MovingAffineTestGeometry duration R L e (Ψ active i)) →
        ∀ active i, i ∈ labels → ∀ t ∈ Icc 0 duration,
          2 * d < |∫ τ in (0 : ℝ)..t,
            parabolicAffineMovingLowSourceTrace scale origin M u center e (Ψ active i) τ| →
          ∃ P : Finset OwnershipInteractionPacketIndex, P.Nonempty ∧
            (∀ z ∈ P, z.2 ∈ J ∧
              (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
              (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
            (d / (2 * bound)) ^ 2 ≤
              (∑ z ∈ P, ‖∫ q in Ioc origin (physicalTime scale origin t),
                ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin t) z q,
                  normalizedFourierSourceAt hu zero_lt_one 0 q⟫_ℂ‖ ^ 2) ∧
            ∃ x ∈ events, x.1 = recurrentOwnershipInputs P ∧
              AffineGlobalParent hu origin (physicalTime scale origin t) x := by
  obtain ⟨Λ, hΛ, hprefix⟩ := hu.exists_recurrent_affineMoving_subset_uniform_horizon
    hν hmean ht₀ hduration hθ₁ hθ₂ hE hL hd
  refine ⟨Λ, hΛ, ?_⟩
  intro b hb
  obtain ⟨S, hS, hstage⟩ := hprefix b hb
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  obtain ⟨hreset, hstage'⟩ := hstage scale hscale
  refine ⟨hreset, ?_⟩
  intro origin horigin
  have ha : 0 < a := zero_lt_one.trans_le (hΛ.trans hscale)
  have hM : 0 ≤ M := (Real.rpow_pos_of_pos ha _).le
  have hE0 : 0 ≤ E := zero_le_one.trans hE
  have hW : 0 ≤ ∑ z ∈ affineResidualInputPairs M S,
      (frequencyMagnitude z.1.1 ^ 2 * frequencyMagnitude z.2.1 ^ 2)⁻¹ :=
    Finset.sum_nonneg fun _ _ => by positivity
  let bound := affineMovingScaledTestBound a M E R L duration S
  have hbound : 0 < bound := by dsimp only [bound, affineMovingScaledTestBound]; positivity
  obtain ⟨J, events, hparents⟩ := hstage' origin horigin bound hbound
  refine ⟨bound, hbound, rfl, J, events, ?_⟩
  intro center e hclock hflow hframe ι labels Ψ hgeometry active i hi t ht hbad
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := (hgeometry active i hi).support
  have hsupp' : ∃ K : Set Space, IsCompact K ∧ ∀ t ∈ Icc 0 duration,
      ContDiff ℝ 1 (Ψ active i t) ∧ tsupport (Ψ active i t) ⊆ K :=
    ⟨K, hK, fun t ht => ⟨hsmooth t ht, hsupp t ht⟩⟩
  have hbound' (t : ℝ) (ht : t ∈ Icc 0 duration) (hg : MemLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
      affineMovingResidualPhysicalTest scale origin M S center e (Ψ active i) q)
      2 (ownershipTimeMeasure origin (physicalTime scale origin t))) :
      ‖hg.toLp (fun q => (((scale : ℝ) : ℂ) ^ 2) •
        affineMovingResidualPhysicalTest scale origin M S center e (Ψ active i) q)‖ ≤ bound := by
    have h := norm_affineMovingResidualPhysicalTest_le_scaled scale ha hduration hE hR
      (show 0 ≤ 3 * M by positivity) hL S hS (fun n hn => norm_modePhase_le_cutoff hn)
      center e (Ψ active i) hframe hsupp' (hgeometry active i hi).core
      (hgeometry active i hi).testBound ht hg
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  exact hparents center e hclock hflow hframe (Ψ active i) K hK hsmooth hsupp hΨ hDΨ
    (hgeometry active i hi).core (hgeometry active i hi).testBound t ht (hbound' t ht) hbad

end NavierStokes
