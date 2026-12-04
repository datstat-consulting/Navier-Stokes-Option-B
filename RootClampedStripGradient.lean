import AffineStripFourierDissipation
import RootCompactBandGradientTime
import PeriodicAffineHighClampedBundle

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 1500000 in
/-- Extend the finite-root velocity by its endpoint values. Its physical
    gradient is square integrable on each finite backward strip, and the
    original radial Fourier budgets still hold eventually on each strip. -/
theorem clampedRootVelocity_physicalGradient_of_radialBudgets
    (length : ℕ → ℝ) (hLength₀ : ∀ n, 0 ≤ length n) (hLength : Tendsto length atTop atTop)
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n)) (u : ℕ → ℝ → Packet)
    (hu : ∀ n, ContinuousOn (u n) (Icc (-(length n)) 0))
    (hBand : ∀ n t, t ∈ Icc (-(length n)) 0 → u n t ∈ packetFourierBand (K n))
    (hReal : ∀ n t, t ∈ Icc (-(length n)) 0 → rootPacketRealProjection (u n t) = u n t)
    (C : ℕ → ℝ) :
    let μ (k : ℕ) := (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)
    let U (n : ℕ) := u n ∘ affineTimeClamp (-(length n)) 0
    let W (n : ℕ) := rootBandRealVelocity (K n) (hK n) (U n)
    let g (n : ℕ) (z : Spacetime) := spatialGradientTensor (spatialFDeriv (W n) z)
    (∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ t, (∫ ξ, ‖radialFourierGradient (u n t) ξ‖ ^ 2) ∂μ k) ≤ C k) →
    (∀ n, Continuous (U n)) ∧ (∀ n, Continuous (W n)) ∧
    (∀ n t, ContDiff ℝ ∞ (fun x : Space => W n (x, t))) ∧
    (∀ n t, ∀ᵐ x ∂vol, U n t x = complexAffineVelocity (W n (chart x, t))) ∧
    (∀ n k : ℕ, MemLp (g n) 2 (affineGradientStripMeasure (-(k : ℝ)) 0)) ∧
    (∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖g n z‖ ^ 2 ∂affineGradientStripMeasure (-(k : ℝ)) 0) ≤ C k) := by
  intro μ U W g hBudget
  have hClamp (n : ℕ) (t : ℝ) :=
    affineTimeClamp_mem (neg_nonpos.mpr (hLength₀ n)) t
  have hU (n : ℕ) : Continuous (U n) := (hu n).comp_continuous (continuous_affineTimeClamp _ _) (hClamp n)
  have hUBand (n : ℕ) (t : ℝ) : U n t ∈ packetFourierBand (K n) := hBand n _ (hClamp n t)
  have hUReal (n : ℕ) (t : ℝ) : rootPacketRealProjection (U n t) = U n t := hReal n _ (hClamp n t)
  have hReconstruct (n : ℕ) (t : ℝ) : ∀ᵐ x ∂vol, U n t x = complexAffineVelocity (W n (chart x, t)) := by
    have hProjection := coeFn_rootPacketRealProjection (U n t)
    rw [hUReal n t] at hProjection
    filter_upwards [hProjection, ae_rootBandRealEvaluation (hK n) (hUBand n t)] with x hx hy
    exact hx.trans (congrArg complexAffineVelocity hy)
  have hGrad (n k : ℕ) : MemLp (g n) 2 (affineGradientStripMeasure (-(k : ℝ)) 0) ∧
      (∫ z, ‖g n z‖ ^ 2 ∂affineGradientStripMeasure (-(k : ℝ)) 0) =
        ∫ t, (∫ ξ, ‖radialFourierGradient (U n t) ξ‖ ^ 2) ∂μ k := by
    obtain ⟨_, _, Q, _, hQ⟩ := exists_radialFourierGradient_operator (hK n)
    have hCoordinate (t : ℝ) : MemLp (radialFourierGradient (U n t)) 2 vol :=
      (Lp.memLp (Q (U n t))).ae_eq (hQ _ (hUBand n t))
    have hDensityEq (t : ℝ) : (∫ ξ, ‖radialFourierGradient (U n t) ξ‖ ^ 2) = ‖Q (U n t)‖ ^ 2 := by
      rw [← integral_sq_norm_lp_eq (Q (U n t))]
      exact integral_congr_ae ((hQ _ (hUBand n t)).symm.mono fun _ ht => congrArg (fun x => ‖x‖ ^ 2) ht)
    have hInt : Integrable (fun t => (∫ ξ, ‖radialFourierGradient (U n t) ξ‖ ^ 2)) (μ k) := by
      simp only [hDensityEq]
      exact ((Q.continuous.comp (hU n)).norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact memLp_and_integral_rootBandRealVelocity_gradient_eq_radialFourierGradient
      (hK n) (U n) (hU n).continuousOn (fun t _ => hUBand n t)
      (Eventually.of_forall (hUReal n)) (Eventually.of_forall hCoordinate) hInt
  refine ⟨hU, fun n => ?_, fun n t => contDiff_rootBandRealEvaluation (K n) (hK n) (U n t),
    hReconstruct, fun n k => (hGrad n k).1, fun k => ?_⟩
  · simpa only [prod_univ, preimage_univ, continuousOn_univ] using
      continuousOn_rootBandRealVelocity (hK n) (J := Set.univ) (hU n).continuousOn
  · filter_upwards [hBudget k, tendsto_atTop.mp hLength (k : ℝ)] with n hn hkn
    rw [(hGrad n k).2]
    refine (integral_congr_ae ?_).trans_le hn
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioc (a := -(k : ℝ)) (b := 0))]
      with t ht
    have ht' := Icc_subset_Icc_left (neg_le_neg hkn) (Ioc_subset_Icc_self ht)
    rw [show U n t = u n t from congrArg (u n) (affineTimeClamp_eq ht')]

#print axioms clampedRootVelocity_physicalGradient_of_radialBudgets

end NavierStokes
