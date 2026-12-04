import PeriodicCollarParentContinuumFourierProfile
import PeriodicEuclideanConvolution
import AnnularCutoffTail

open Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem hasCompactSupport_terminal_sum {α : Type*} (S : Finset α) (f : α → V → ℂ)
    (hf : ∀ i ∈ S, HasCompactSupport (f i)) : HasCompactSupport (fun x => ∑ i ∈ S, f i x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact HasCompactSupport.zero
  | @insert j S hj ih =>
    simp only [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j S)).add (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

/-- Express the Euclidean frequency in the sampled atom's shell units. -/
noncomputable def terminalAtomFrequencyDilation (z : GridPhase) : V ≃L[ℝ] Space :=
  (Units.mk0 ((periodicDyadicScale z.1)⁻¹) (inv_ne_zero (periodicDyadicScale_pos _).ne')) • chart

private theorem terminalAtomFrequencyDilation_sample (z : GridPhase) (n : WaveVector) :
    terminalAtomFrequencyDilation z (euclideanWaveVector n) =
      fun i => (n i : ℝ) / periodicDyadicScale z.1 := by
  funext i
  change (periodicDyadicScale z.1)⁻¹ * (n i : ℝ) = _
  rw [div_eq_mul_inv, mul_comm]

/-- The exact continuum Fourier synthesis of the retained input collar. -/
noncomputable def periodicCollarParentContinuumFourierProfile (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (anchor : GridPhase → Space) (i : Fin 3) (ξ : V) : ℂ :=
  ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) *
    periodicTerminalAtomContinuumFourierProfile z (anchor z) i j (terminalAtomFrequencyDilation z ξ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- The selected collar has a Euclidean Schwartz lift whose compact
    Fourier profile samples its exact periodic velocity detector. It uses
    the original coefficients, centers, bands, and Leray factors. -/
theorem exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_profile (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) (anchor : GridPhase → Space)
    (hAnchor : ∀ z, torusPoint (anchor z) = periodicPacketGridPoint z.2.1) :
    let J := periodicConvectionGridOwnershipInputs H
    ∃ ψ : Fin 3 → 𝓢(V, ℂ),
      (∀ i, HasCompactSupport (𝓕 (ψ i) : 𝓢(V, ℂ))) ∧
      (∀ ξ i, (𝓕 (ψ i) : 𝓢(V, ℂ)) ξ = periodicCollarParentContinuumFourierProfile H (fun p => s * a p) anchor i ξ) ∧
        ∀ n i, (𝓕 (ψ i) : 𝓢(V, ℂ)) (euclideanWaveVector n) = s * ownershipClusterVelocityTest J a n i := by
  classical
  intro J
  let G (i : Fin 3) (z : GridPhase) (j : Fin 3) (ξ : V) := (s * a (Sum.inr z, j)) *
    periodicTerminalAtomContinuumFourierProfile z (anchor z) i j (terminalAtomFrequencyDilation z ξ)
  let P (i : Fin 3) (ξ : V) := periodicCollarParentContinuumFourierProfile H (fun p => s * a p) anchor i ξ
  have hGs (i : Fin 3) (z : GridPhase) (j : Fin 3) : ContDiff ℝ ∞ (G i z j) :=
    contDiff_const.mul ((contDiff_periodicTerminalAtomContinuumFourierProfile z (anchor z) i j).comp
      (terminalAtomFrequencyDilation z).contDiff)
  have hGc (i : Fin 3) (z : GridPhase) (j : Fin 3) : HasCompactSupport (G i z j) :=
    ((hasCompactSupport_periodicTerminalAtomContinuumFourierProfile z (anchor z) i j).comp_homeomorph
      (terminalAtomFrequencyDilation z).toHomeomorph).mul_left
  have hP (i : Fin 3) : ContDiff ℝ ∞ (P i) := ContDiff.sum fun z _ => ContDiff.sum fun j _ => hGs i z j
  have hPc (i : Fin 3) : HasCompactSupport (P i) :=
    hasCompactSupport_terminal_sum _ _ (fun z _ => hasCompactSupport_terminal_sum _ _ (fun j _ => hGc i z j))
  let T (i : Fin 3) : 𝓢(V, ℂ) := (hPc i).toSchwartzMap (hP i)
  let ψ (i : Fin 3) : 𝓢(V, ℂ) := 𝓕⁻ (T i)
  have hFourier (i : Fin 3) : (𝓕 (ψ i) : 𝓢(V, ℂ)) = T i := FourierTransform.fourier_fourierInv_eq _
  refine ⟨ψ, fun i => by rw [hFourier]; exact hPc i, fun ξ i => congrArg (fun w : 𝓢(V, ℂ) => w ξ) (hFourier i), ?_⟩
  intro n i
  rw [hFourier]
  change P i (euclideanWaveVector n) = _
  change _ = s * ownershipClusterVelocityTest (periodicConvectionGridOwnershipInputs H) a n i
  simp only [P, periodicCollarParentContinuumFourierProfile, terminalAtomFrequencyDilation_sample,
    periodicTerminalAtomContinuumFourierProfile_sample _ _ (hAnchor _) _ _ n,
    ownershipClusterVelocityTest_grid_eq_sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_assoc]

/-- The exact continuum lift also records the original finite samples
    when only the choice of physical anchors is needed. -/
theorem exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) (anchor : GridPhase → Space)
    (hAnchor : ∀ z, torusPoint (anchor z) = periodicPacketGridPoint z.2.1) :
    let J := periodicConvectionGridOwnershipInputs H
    ∃ ψ : Fin 3 → 𝓢(V, ℂ),
      (∀ i, HasCompactSupport (𝓕 (ψ i) : 𝓢(V, ℂ))) ∧
        ∀ n i, (𝓕 (ψ i) : 𝓢(V, ℂ)) (euclideanWaveVector n) = s * ownershipClusterVelocityTest J a n i := by
  obtain ⟨ψ, hs, _, h⟩ := exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_profile H a s anchor hAnchor
  exact ⟨ψ, hs, h⟩

/-- Integer changes of the physical representatives leave the exact
    sampled cluster detector unchanged. -/
theorem exists_schwartz_lift_ownershipClusterVelocityTest_grid (H : Finset GridPhase)
    (a : OwnershipInputPacketIndex → ℂ) (s : ℂ) :
    let J := periodicConvectionGridOwnershipInputs H
    ∃ ψ : Fin 3 → 𝓢(V, ℂ),
      (∀ i, HasCompactSupport (𝓕 (ψ i) : 𝓢(V, ℂ))) ∧
        ∀ n i, (𝓕 (ψ i) : 𝓢(V, ℂ)) (euclideanWaveVector n) = s * ownershipClusterVelocityTest J a n i := by
  classical
  choose anchor hAnchor using fun z : GridPhase =>
    isOpenQuotientMap_torusPoint.surjective (periodicPacketGridPoint z.2.1)
  exact exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors H a s anchor hAnchor

#print axioms exists_schwartz_lift_ownershipClusterVelocityTest_grid
#print axioms exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_anchors
#print axioms exists_schwartz_lift_ownershipClusterVelocityTest_grid_with_profile

end NavierStokes
