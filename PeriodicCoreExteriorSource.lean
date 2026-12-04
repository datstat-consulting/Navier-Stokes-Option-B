import PeriodicCoreExteriorResidual
import PeriodicCoreRestrictedTransposition
import PeriodicCoreMixedPairing

open MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

attribute [local instance] periodicSignalL2_isScalarTower

/-- The first exterior residual is the full physical source paired with a
    test that restricts only the first input to the exterior. -/
theorem real_inner_periodicCoreResidual_six_eq_source {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    (ν scale : ℝ) (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O) :
    let c := velocityFourierCoeff u
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∉ O}
    let v := periodicCoreSourceProfile O scale ((periodicCoreEnergyMap O P).adjoint z)
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 6), z⟫_ℝ =
      (⟪periodicRestrictedConvectionSourceTest zero_lt_one O hO v S,
        normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ).re := by
  classical
  intro c S v
  rw [real_inner_periodicCoreResidual_six_eq_exterior, real_inner_periodicCoreMixedModes_eq_pairing,
    periodicBandPairing_eq_inner]
  have he : (fun k : WaveVector => if k ∈ (↑O : Set WaveVector)ᶜ then c k else 0) =
      c - modeValue O (fun k => c k) := by
    funext k
    by_cases hk : k ∈ O <;> simp [hk, modeValue_of_mem, modeValue_of_notMem]
  have hall : (fun k : WaveVector => if k ∈ (Set.univ : Set WaveVector) then c k else 0) = c := by
    funext k
    simp
  have h := inner_periodicRestrictedConvectionSourceTest_eq_mixed hu hmean O hO
    ((↑O : Set WaveVector)ᶜ) Set.univ v (fun k _ => waveDot_periodicCoreSourceProfile O scale _ k)
  dsimp only at h
  have hS : {j : PeriodicSourceIndex | j.1.1 ∈ (↑O : Set WaveVector)ᶜ ∧ j.2.1 ∈ Set.univ} = S := by
    ext j
    simp [S]
  rw [hS] at h
  dsimp only [c] at he hall
  simp only [Set.mem_compl_iff, Finset.mem_coe, Set.mem_univ, if_true] at h he hall
  rw [he] at h
  exact (congrArg Complex.re h).symm

/-- The second exterior residual restricts its first input to the core and
    its second input to the exterior. -/
theorem real_inner_periodicCoreResidual_seven_eq_source {u : Space → Space}
    (hu : SmoothPeriodicSolenoidal u) (hmean : velocityFourierCoeff u 0 = 0)
    (ν scale : ℝ) (O : Finset WaveVector) (hO : 0 ∉ O)
    (P P' : ModeState O →L[ℝ] ModeState O) (z : PeriodicCoreEnergySpace O) :
    let c := velocityFourierCoeff u
    let S : Set PeriodicSourceIndex := {j | j.1.1 ∈ O ∧ j.2.1 ∉ O}
    let v := periodicCoreSourceProfile O scale ((periodicCoreEnergyMap O P).adjoint z)
    ⟪periodicCoreEnergyTransport O scale (periodicCoreResidualModes ν scale P P' c 7), z⟫_ℝ =
      (⟪periodicRestrictedConvectionSourceTest zero_lt_one O hO v S,
        normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ).re := by
  classical
  intro c S v
  rw [real_inner_periodicCoreResidual_seven_eq_exterior, real_inner_periodicCoreMixedModes_eq_pairing,
    periodicBandPairing_eq_inner]
  have he : (fun k : WaveVector => if k ∈ (↑O : Set WaveVector)ᶜ then c k else 0) =
      c - modeValue O (fun k => c k) := by
    funext k
    by_cases hk : k ∈ O <;> simp [hk, modeValue_of_mem, modeValue_of_notMem]
  have hw : (fun k : WaveVector => if k ∈ (↑O : Set WaveVector) then c k else 0) =
      modeValue O (fun k => c k) := by
    funext k
    by_cases hk : k ∈ O <;> simp [hk, modeValue_of_mem, modeValue_of_notMem]
  have h := inner_periodicRestrictedConvectionSourceTest_eq_mixed hu hmean O hO
    (↑O : Set WaveVector) ((↑O : Set WaveVector)ᶜ) v
    (fun k _ => waveDot_periodicCoreSourceProfile O scale _ k)
  change ⟪periodicRestrictedConvectionSourceTest zero_lt_one O hO v S,
      normalizedFourierSource hu.1 hu.2.1 zero_lt_one⟫_ℂ = _ at h
  dsimp only [c] at hw he
  simp only [Set.mem_compl_iff, Finset.mem_coe] at h hw he
  rw [hw, he] at h
  exact (congrArg Complex.re h).symm

end NavierStokes
