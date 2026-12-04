import PeriodicAffineSmoothOutputRecombination

open scoped Classical

namespace NavierStokes

private theorem periodicSolenoidalSectionSignal_restrict_input
    (E D : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hDE : D ⊆ E)
    (c : WaveVector → ComplexVelocity) (i : Fin 3) :
    periodicSolenoidalSectionSignal E hE₀ (fun q => if q ∈ D then c q else 0) i =
      periodicSolenoidalSectionSignal D (fun h => hE₀ (hDE h)) c i := by
  rw [periodicSolenoidalSectionSignal_eq_on_support (fun h => hE₀ (hDE h)) hE₀ hDE _
    (fun _ h => if_neg h) i]
  apply Subtype.ext
  change periodicModeSynthesis D (fun q => lerayMode q (if q ∈ D then c q else 0) i) = _
  unfold periodicModeSynthesis
  exact Finset.sum_congr rfl fun q hq => by simp only [if_pos hq]

private theorem periodicSolenoidalSectionSignal_weighted_output
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (v : WaveVector → ComplexVelocity) (w : WaveVector → ℂ) (i : Fin 3) :
    periodicSolenoidalSectionSignal E hE₀ (affineRetainedWeightedOutputReceiver E w v) i =
      periodicSolenoidalSectionSignal E hE₀ (fun q => w q • v q) i := by
  apply Subtype.ext
  change periodicModeSynthesis E (fun q => lerayMode q (affineRetainedWeightedOutputReceiver E w v q) i) = _
  unfold periodicModeSynthesis
  refine Finset.sum_congr rfl fun q hq => ?_
  have hL (x : ComplexVelocity) : lerayMode q (w q • x) = w q • lerayMode q x := by
    change periodicLerayModeLinear q (w q • x) = w q • periodicLerayModeLinear q x
    exact map_smul _ _ _
  simp only [affineRetainedWeightedOutputReceiver, if_pos hq, hL, lerayMode_idem]

/-- The three signals in the signed smooth recombination are the exact
    input sections and the single weighted output used in the tail estimate. -/
theorem retainedSmoothHighSignals_eq_weightedSections
    (E N K : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (hNE : N ⊆ E) (hKE : K ⊆ E)
    (c v : WaveVector → ComplexVelocity) (w : WaveVector → ℂ) :
    let a (q : WaveVector) := if q ∈ N then c q else 0
    let b (q : WaveVector) := if q ∈ K then c q else 0
    let high : Fin 3 → WaveVector → ComplexVelocity := ![a, b, affineRetainedWeightedOutputReceiver E w v]
    (fun r => periodicSolenoidalSectionSignal E hE₀ (high r)) =
      ![periodicSolenoidalSectionSignal N (fun h => hE₀ (hNE h)) c,
        periodicSolenoidalSectionSignal K (fun h => hE₀ (hKE h)) c,
        periodicSolenoidalSectionSignal E hE₀ (fun q => w q • v q)] := by
  intro a b high
  funext r i
  fin_cases r
  · exact periodicSolenoidalSectionSignal_restrict_input E N hE₀ hNE c i
  · exact periodicSolenoidalSectionSignal_restrict_input E K hE₀ hKE c i
  · exact periodicSolenoidalSectionSignal_weighted_output E hE₀ v w i

#print axioms retainedSmoothHighSignals_eq_weightedSections

end NavierStokes
