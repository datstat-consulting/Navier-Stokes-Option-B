import PeriodicTransitionContinuity

/-!
# Integrated convection work for a static recurrent registry

The signed transition form uses the actual Leray-localized velocity and its
residual. The shell cutoff is uniform over finite sections of a regular
block. The spatial collar estimate and the cutoff error both hold on every
partial time interval of the block.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- The signed work of both residual placements for one static collar. -/
noncomputable def periodicMixedTransitionSum {L : ℝ} (S : Finset ℕ)
    (f v : Fin 3 → PeriodicMeanZeroL2) (core exterior : Set Phase)
    (hc : MeasurableSet core) (he : MeasurableSet exterior) : ℝ :=
  ((PeriodicConvectionCollarRegions.ofCoreExterior L false core exterior hc he).transitionSum S
      (periodicMixedConvectionSignals f v false) +
    (PeriodicConvectionCollarRegions.ofCoreExterior L true core exterior hc he).transitionSum S
      (periodicMixedConvectionSignals f v true)).re

theorem continuousOn_periodicMixedTransitionSum {X : Type*} [TopologicalSpace X] {I : Set X} {L : ℝ}
    (S : Finset ℕ) (f v : X → Fin 3 → PeriodicMeanZeroL2)
    (hf : ∀ j, ContinuousOn (fun t => f t j) I) (hv : ∀ j, ContinuousOn (fun t => v t j) I)
    (core exterior : Set Phase) (hc : MeasurableSet core) (he : MeasurableSet exterior) :
    ContinuousOn (fun t => periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hc he) I := by
  classical
  have hterm (second : Bool) : ContinuousOn (fun t =>
      (PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hc he).transitionSum S
        (periodicMixedConvectionSignals (f t) (v t) second)) I := by
    let regions := PeriodicConvectionCollarRegions.ofCoreExterior L second core exterior hc he
    refine continuousOn_periodicDyadicConvectionAnalysisSum S
      (fun t => periodicMixedConvectionSignals (f t) (v t) second) ?_
      (fun a b c => (regions.transition a b c).indicator (fun _ => 1))
      (fun a b c => measurable_const.indicator (regions.measurable_transition a b c)) ?_
    · intro i j
      cases second <;> fin_cases i <;> first | exact hf j | exact hv j | exact (hf j).sub (hv j)
    · intro a b c z
      change ‖(regions.transition a b c).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split <;> simp
  exact Complex.continuous_re.comp_continuousOn ((hterm false).add (hterm true))

set_option maxHeartbeats 1600000 in
/-- On a regular block the error between the paired-mask convection work
    and its finite transition registry has constants fixed before choosing
    any Fourier section or spatial hull. -/
theorem SolvesOn.integral_pairedSoftUnion_section_work_sub_registry_le {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {pressure : Pressure}
    (hu : SolvesOn (before T) ν u₀ u pressure) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (m : ℕ) :
    ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ {ι : Type*} (K : Finset ℤ) (D E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E),
      (∀ n, -n ∈ D ↔ n ∈ D) → (∀ n, -n ∈ E ↔ n ∈ E) → D ⊆ E →
      (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) → (∀ n ∈ D, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) →
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ)
      {A L cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 0 < L → ∀ {count : ℕ},
      (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ count) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase)
      (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (count : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let c (t : ℝ) (n : WaveVector) := if n ∈ D then velocityFourierCoeff (fun x => u (x, t)) n else 0
      let f (t : ℝ) := periodicSolenoidalSectionSignal E hE₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (c t)
      let work (t : ℝ) := (periodicConvectionWork E (c t) (c t) (periodicDyadicLerayLocalizedModes E a ha ha₁ (c t))).re
      ∃ S ⊆ Finset.range N, ∀ q ∈ Icc r s,
        |(∫ t in r..q, work t) - ∫ t in r..q,
          periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior| ≤
          (q - r) * (Cᵢ * Real.exp (-(A * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A)) + Cₗ / L ^ m) + ε := by
  classical
  obtain ⟨C₀, hC₀, C, hC, P₀, hP₀, P, hP, G, hG, hWork⟩ :=
    exists_re_periodicConvectionWork_paired_sub_transition_le m
  choose M hM hPower using fun p => hu.uniform_coefficientPower_of_fourierSection hs p
  let F := 2 * M 2 ^ 2 * M 0
  let Cᵢ := F * (C₀ * G ^ 2 * (Real.sqrt 3 * 4 * P₀))
  let Cₒ := F * (C₀ * G ^ 2 * (Real.sqrt 3 * P₀))
  let Cₗ := F * (C₀ * G ^ 2 * ((Real.sqrt 3 * 4 + Real.sqrt 3) * P) + C * G ^ 3)
  have hF : 0 ≤ F := mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (hM 0)
  have hCᵢ : 0 ≤ Cᵢ := by dsimp only [Cᵢ]; positivity
  have hCₒ : 0 ≤ Cₒ := by dsimp only [Cₒ]; positivity
  have hCₗ : 0 ≤ Cₗ := by dsimp only [Cₗ]; positivity
  refine ⟨Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, fun ε hε => ?_⟩
  let η := ε / (s - r + 1)
  have htime : 0 < s - r + 1 := by linarith only [hrs]
  have hη : 0 < η := div_pos hε htime
  obtain ⟨N, hcut⟩ := hu.exists_uniform_mixedConvectionCutoff hs hη
  refine ⟨N, ?_⟩
  intro ι K D E hE₀ hDR hER hDE hEK hcover H ρ A L cIn cOut hA hL count hcount hρ
    core exterior hcore hexterior hinner houter a ha ha₁ c f v work
  let R₁ := PeriodicConvectionCollarRegions.ofCoreExterior L false core exterior hcore hexterior
  let R₂ := PeriodicConvectionCollarRegions.ofCoreExterior L true core exterior hcore hexterior
  let Γ := Cᵢ * Real.exp (-(A * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A)) + Cₗ / L ^ m
  obtain ⟨S, hS⟩ := hWork E hE₀ hER
  let S₀ := S.filter (fun k => k < N)
  refine ⟨S₀, fun k hk => Finset.mem_range.mpr (Finset.mem_filter.mp hk).2, ?_⟩
  let trans (J : Finset ℕ) (t : ℝ) := periodicMixedTransitionSum (L := L) J (f t) (v t) core exterior hcore hexterior
  have hD₀ : (0 : WaveVector) ∉ D := fun h => hE₀ (hDE h)
  have hc₀ (t : ℝ) (n : WaveVector) (hn : n ∉ D) : c t n = 0 := if_neg hn
  have hf (t : ℝ) (j : Fin 3) : f t j = periodicSolenoidalSectionSignal D hD₀
      (velocityFourierCoeff (fun x => u (x, t))) j := by
    change periodicSolenoidalSectionSignal E hE₀ (c t) j = _
    rw [periodicSolenoidalSectionSignal_eq_on_support hD₀ hE₀ hDE (c t) (hc₀ t) j]
    apply Subtype.ext
    change periodicModeSynthesis D (fun n => lerayMode n (c t n) j) =
      periodicModeSynthesis D (fun n => lerayMode n (velocityFourierCoeff (fun x => u (x, t)) n) j)
    exact Finset.sum_congr rfl fun n hn => by simp only [c, if_pos hn]
  have hpoint₀ (t : ℝ) (ht : t ∈ Icc 0 s) : |work t - trans S t| ≤ Γ := by
    have hreg := hu.smoothPeriodicSolenoidal_slice ⟨ht.1, ht.2.trans_lt hs⟩
    have hrefl (n : WaveVector) : c t (-n) = conjugateVelocity (c t n) := by
      by_cases hn : n ∈ D
      · simpa only [c, if_pos hn, if_pos ((hDR n).mpr hn)] using velocityFourierCoeff_hermitian hreg n
      · simp only [c, if_neg hn, if_neg (fun h => hn ((hDR n).mp h)), conjugateVelocity_zero]
    have hsol (n : WaveVector) : waveDot n (c t n) = 0 := by
      by_cases hn : n ∈ D
      · simpa only [c, if_pos hn] using velocityFourierCoeff_solenoidal hreg n
      · simp [c, hn, waveDot]
    have hMpower (p : ℕ) (_ : p ≤ 2) :
        (∑ j : Fin 3, periodicDyadicCoefficientPower p univ (periodicDyadicGaussianIsometry (f t j))) ≤
          ENNReal.ofReal (M p ^ 2) := by
      simp only [hf]
      exact hPower p t ht D hD₀
    have hwork := hS K D hDE hEK hcover H ρ hA hL hcount hρ core exterior hcore hexterior hinner houter
      (c t) (hc₀ t) hrefl hsol R₁ R₂ M hM hMpower
      (by dsimp only [R₁]; exact (PeriodicConvectionCollarRegions.ofCoreExterior_residual L false core exterior hcore hexterior).le)
      (by dsimp only [R₂]; exact (PeriodicConvectionCollarRegions.ofCoreExterior_residual L true core exterior hcore hexterior).le)
      (by dsimp only [R₁]; exact (PeriodicConvectionCollarRegions.ofCoreExterior_exterior L false core exterior hcore hexterior).le)
      (by dsimp only [R₂]; exact (PeriodicConvectionCollarRegions.ofCoreExterior_exterior L true core exterior hcore hexterior).le)
    let α := Real.sqrt 3 * 4 * (P₀ * Real.exp (-(A * Real.exp (-cIn))) + P / L ^ m)
    let β := Real.sqrt 3 * (P₀ * Real.exp (-(cOut * A)) + P / L ^ m)
    have hbound : |work t - trans S t| ≤ 2 * (C₀ * G ^ 2 * (α + β) + (C / (1 + L) ^ m) * G ^ 3) * M 2 ^ 2 * M 0 := by
      exact hwork
    have hfrac : C / (1 + L) ^ m ≤ C / L ^ m :=
      div_le_div_of_nonneg_left hC (pow_pos hL _) (pow_le_pow_left₀ hL.le (by linarith) _)
    calc
      _ ≤ _ := hbound
      _ = F * (C₀ * G ^ 2 * (α + β) + (C / (1 + L) ^ m) * G ^ 3) := by dsimp only [F]; ring
      _ ≤ F * (C₀ * G ^ 2 * (α + β) + (C / L ^ m) * G ^ 3) :=
        mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hfrac (by positivity))) hF
      _ = Γ := by dsimp only [Γ, Cᵢ, Cₒ, Cₗ, α, β]; ring
  have hpoint₁ (t : ℝ) (ht : t ∈ Icc 0 s) : |trans S t - trans S₀ t| < η := by
    let sel (R : PeriodicConvectionCollarRegions L) (a b c : ℕ) := (R.transition a b c).indicator (fun _ => (1 : ℂ))
    have hsel (R : PeriodicConvectionCollarRegions L) (a b c : ℕ) (z : PacketTriple) : ‖sel R a b c z‖ ≤ 1 := by
      dsimp only [sel]
      rw [Set.indicator_apply]
      split <;> simp
    have ha₀ (z : Phase) := (periodicPairedSoftUnionMask_bounds K H ρ (L := L) hA z).1
    have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a (k, z) = 0 := if_neg hk
    have hnorm := hcut t ht K D E hE₀ hDE hEK hcover a ha ha₀ ha₁ haK S (sel R₁) (sel R₂) (hsel R₁) (hsel R₂)
    dsimp only [trans, periodicMixedTransitionSum]
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans_lt hnorm
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc 0 s) := by
    by_cases hn : n ∈ D
    · simpa only [c, if_pos hn] using hu.continuousOn_velocityFourierCoeff hs n
    · simpa only [c, if_neg hn] using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ComplexVelocity)) (Icc 0 s))
  have hcDecay : UniformFourierDecayOn (Icc 0 s) c := by
    intro p
    obtain ⟨B, hB, hdec⟩ := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs p
    refine ⟨B, hB, fun t ht n => ?_⟩
    by_cases hn : n ∈ D
    · simpa only [c, if_pos hn] using hdec t ht n
    · simpa only [c, if_neg hn, norm_zero, mul_zero] using hB
  have hw : ContinuousOn work (Icc 0 s) := Complex.continuous_re.comp_continuousOn
    (continuousOn_periodicConvectionWork E hcDecay hcDecay hc hc (continuousOn_periodicLerayLocalizedModes E a ha ha₁ c hc))
  have ht : ContinuousOn (trans S₀) (Icc 0 s) := continuousOn_periodicMixedTransitionSum (L := L) S₀ f v
    (continuousOn_periodicSolenoidalSectionSignal E hE₀ c hc)
    (continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ c hc) core exterior hcore hexterior
  intro q hq
  have hsub : Icc r q ⊆ Icc 0 s := fun t ht => ⟨hr.trans ht.1, ht.2.trans hq.2⟩
  change |(∫ t in r..q, work t) - ∫ t in r..q, trans S₀ t| ≤ (q - r) * Γ + ε
  rw [← intervalIntegral.integral_sub (μ := volume) ((hw.mono hsub).intervalIntegrable_of_Icc hq.1)
    ((ht.mono hsub).intervalIntegrable_of_Icc hq.1)]
  calc
    _ ≤ (Γ + η) * |q - r| := by
      rw [← Real.norm_eq_abs]
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro t ht
      rw [uIoc_of_le hq.1] at ht
      have htime := hsub ⟨ht.1.le, ht.2⟩
      rw [Real.norm_eq_abs]
      exact (abs_sub_le _ (trans S t) _).trans (add_le_add (hpoint₀ t htime) (hpoint₁ t htime).le)
    _ = (q - r) * Γ + (q - r) * η := by rw [abs_of_nonneg (sub_nonneg.mpr hq.1)]; ring
    _ ≤ _ := by
      have hle : q - r ≤ s - r + 1 := by linarith only [hq.2]
      exact add_le_add (le_refl _) ((mul_le_mul_of_nonneg_right hle hη.le).trans_eq (by dsimp only [η]; field_simp))

private theorem periodicPairedSoftUnionMask_eq_on_empty_padding {ι : Type*} {K K' : Finset ℤ}
    (hKK' : K ⊆ K') (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (A L : ℝ) :
    periodicPairedSoftUnionMask K' (fun k => if k ∈ K then H k else ∅) ρ A L =
      periodicPairedSoftUnionMask K H ρ A L := by
  funext z
  by_cases hk : z.1 ∈ K
  · simp only [periodicPairedSoftUnionMask, periodicSoftUnionMask, if_pos hk, if_pos (hKK' hk)]
  · by_cases hk' : z.1 ∈ K' <;> simp [periodicPairedSoftUnionMask, periodicSoftUnionMask, hk, hk', softUnionMask]

private theorem biUnion_dyadicBandModes_neg {ι : Type*} (S : Finset ι) (scale : ι → ℤ) (n : WaveVector) :
    -n ∈ S.biUnion (fun k => periodicDyadicBandModes (scale k)) ↔
      n ∈ S.biUnion (fun k => periodicDyadicBandModes (scale k)) := by
  simp only [Finset.mem_biUnion, mem_periodicDyadicBandModes, frequencyMagnitude_neg]

private theorem zero_notMem_biUnion_dyadicBandModes {ι : Type*} (S : Finset ι) (scale : ι → ℤ) :
    (0 : WaveVector) ∉ S.biUnion (fun k => periodicDyadicBandModes (scale k)) := by
  intro h
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp h
  exact periodicDyadicBandModes_zero_notMem (scale k) hk

set_option maxHeartbeats 600000 in
/-- The same registry bound holds for the physical convection inputs. The
    registry itself only needs the active mask bands and the retained
    low shells. Added Fourier bands have empty mask labels and cannot meet
    the scale neighborhood of the certified core. -/
theorem SolvesOn.integral_pairedSoftUnion_work_sub_registry_le {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {pressure : Pressure}
    (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (m : ℕ) :
    ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ {ι : Type*} (K : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ)
      {A L cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 0 < L → ∀ {count : ℕ},
      (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ count) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase)
      (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K ∧ ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (count : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
      ∀ hEreg₀ : (0 : WaveVector) ∉ Ereg,
      let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg hEreg₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal Ereg hEreg₀ a ha ha₁ (c t)
      let work (t : ℝ) := (periodicConvectionWork E (c t) (c t) (periodicDyadicLerayLocalizedModes E a ha ha₁ (c t))).re
      ∃ S ⊆ Finset.range N, ∀ q ∈ Icc r s,
        |(∫ t in r..q, work t) - ∫ t in r..q,
          periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior| ≤
          (q - r) * (Cᵢ * Real.exp (-(A * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A)) + Cₗ / L ^ m) + ε := by
  classical
  obtain ⟨Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hsections⟩ :=
    hu.integral_pairedSoftUnion_section_work_sub_registry_le hr hrs hs m
  refine ⟨Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, fun ε hε => ?_⟩
  obtain ⟨N, hsection⟩ := hsections (ε / 2) (half_pos hε)
  refine ⟨N, ?_⟩
  intro ι K E hE₀ hER hEK H ρ A L cIn cOut hA hL count hcount hρ core exterior hcore hexterior hinner houter
    a ha ha₁ c Ereg hEreg₀ f v work
  let D (j : ℕ) := (waveBox j).erase (0 : WaveVector)
  have hDR (j : ℕ) (n : WaveVector) : -n ∈ D j ↔ n ∈ D j := by
    simp only [D, Finset.mem_erase, neg_ne_zero, mem_waveBox, Pi.neg_apply, Int.cast_neg, abs_neg]
  choose cover hcover using fun j => exists_periodicDyadicScaleCover (D j)
  let K' (j : ℕ) := K ∪ cover j
  let E' (j : ℕ) := Ereg ∪ (D j ∪ (K' j).biUnion periodicDyadicBandModes)
  have hE'₀ (j : ℕ) : (0 : WaveVector) ∉ E' j := by
    intro h
    rcases Finset.mem_union.mp h with h | h
    · exact hEreg₀ h
    rcases Finset.mem_union.mp h with h | h
    · exact (Finset.mem_erase.mp h).1 rfl
    · exact zero_notMem_biUnion_dyadicBandModes (K' j) id h
  have hE'R (j : ℕ) (n : WaveVector) : -n ∈ E' j ↔ n ∈ E' j := by
    have hs : -n ∈ (K' j).biUnion periodicDyadicBandModes ↔ n ∈ (K' j).biUnion periodicDyadicBandModes :=
      biUnion_dyadicBandModes_neg (K' j) id n
    simp only [E', Ereg, Finset.mem_union, hER n, hDR j n,
      biUnion_dyadicBandModes_neg (Finset.range N) (fun k => (k : ℤ)) n, hs]
  have hEregE' (j : ℕ) : Ereg ⊆ E' j := Finset.subset_union_left
  have hEEreg : E ⊆ Ereg := Finset.subset_union_left
  have haK (k : ℤ) (hk : k ∉ K) (z : PacketPoint) : a (k, z) = 0 := if_neg hk
  let cut (j : ℕ) (t : ℝ) (n : WaveVector) := if n ∈ D j then c t n else 0
  let work' (j : ℕ) (t : ℝ) := (periodicConvectionWork (E' j) (cut j t) (cut j t)
    (periodicDyadicLerayLocalizedModes (E' j) a ha ha₁ (cut j t))).re
  have hlim : TendstoUniformlyOn (fun j q => ∫ t in r..q, work' j t) (fun q => ∫ t in r..q, work t) atTop (Icc r s) :=
    hu.tendstoUniformlyOn_integral_periodicLocalizedConvection_padded_waveBox hν hu₀ hmean hr hs K E hEK hE₀ E'
      (fun j => hEEreg.trans (hEregE' j)) hE'₀ a ha ha₁ haK
  have hlarge : ∀ᶠ j in atTop, ∀ n ∈ Ereg, n ∈ D j := (eventually_all_finset Ereg).mpr fun n hn =>
    (eventually_mem_waveBox n).mono fun _ h => Finset.mem_erase.mpr ⟨fun he => hEreg₀ (he ▸ hn), h⟩
  obtain ⟨j, hconv, hj⟩ := ((Metric.tendstoUniformlyOn_iff.mp hlim (ε / 2) (half_pos hε)).and hlarge).exists
  let H' (k : ℤ) := if k ∈ K then H k else ∅
  have hH'count (k : ℤ) (_ : k ∈ K' j) : ((H' k).product (Finset.univ : Finset Bool)).card ≤ count := by
    by_cases hk : k ∈ K
    · simpa only [H', if_pos hk] using hcount k hk
    · simp [H', hk]
  have hρ' (k : ℤ) (_ : k ∈ K' j) (i : ι) (hi : i ∈ H' k) : Measurable (ρ k i) := by
    by_cases hk : k ∈ K
    · exact hρ k hk i (by simpa only [H', if_pos hk] using hi)
    · simp [H', hk] at hi
  have hinner' (z : Phase) (hz : z ∈ core) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) (_ : w.1 ∈ K' j) :
      ∃ i ∈ H' w.1, ∃ b : Bool, ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L := by
    obtain ⟨hk, hi⟩ := hinner z hz w hzw hwz hd
    simpa only [H', if_pos hk] using hi
  have houter' (z : Phase) (hz : z ∈ exterior) (w : Phase) (hzw : z.1 ≤ w.1 + 1) (hwz : w.1 ≤ z.1 + 1)
      (hd : periodicDyadicPhaseDistance z w < L) (_ : w.1 ∈ K' j) (i : ι) (hi : i ∈ H' w.1) (b : Bool) :
      cOut * A + Real.log (2 + A * (count : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L := by
    by_cases hk : w.1 ∈ K
    · exact houter z hz w hzw hwz hd hk i (by simpa only [H', if_pos hk] using hi) b
    · simp [H', hk] at hi
  have hmask : periodicPairedSoftUnionMask (K' j) H' ρ A L = a :=
    periodicPairedSoftUnionMask_eq_on_empty_padding (K := K) Finset.subset_union_left H ρ A L
  have hsect := hsection (K' j) (D j) (E' j) (hE'₀ j) (hDR j) (hE'R j)
    (fun n hn => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hn))))
    (fun k hk n hn => Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, hk, hn⟩)))))
    (fun n hn k hk => Finset.mem_union_right _ (hcover j n hn k hk))
    H' ρ hA hL hH'count hρ' core exterior hcore hexterior hinner' houter'
  obtain ⟨S, hS, happrox⟩ := hsect
  have hagree (t : ℝ) (n : WaveVector) (hn : n ∈ Ereg) : c t n = cut j t n := (if_pos (hj n hn)).symm
  have hSreg (k : ℕ) (hk : k ∈ S) : periodicDyadicBandModes (k : ℤ) ⊆ Ereg :=
    fun n hn => Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨k, hS hk, hn⟩))
  have hreg (t : ℝ) : periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior =
      periodicMixedTransitionSum (L := L) S (periodicSolenoidalSectionSignal (E' j) (hE'₀ j) (cut j t))
        (periodicLerayLocalizedSectionSignal (E' j) (hE'₀ j) a ha ha₁ (cut j t)) core exterior hcore hexterior := by
    dsimp only [periodicMixedTransitionSum, PeriodicConvectionCollarRegions.transitionSum, f, v]
    refine congrArg Complex.re (congrArg₂ (· + ·) ?_ ?_) <;>
      exact periodicDyadicMixedConvectionAnalysisSum_eq_of_section_agreement K S Ereg (E' j) (hEregE' j)
        hEreg₀ (hE'₀ j) (fun k hk => (hEK k hk).trans hEEreg) hSreg a ha ha₁ haK (c t) (cut j t) (hagree t) _ _
  refine ⟨S, hS, fun q hq => ?_⟩
  let difference (b : Phase → ℝ) (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) : ℝ :=
    |(∫ t in r..q, (periodicConvectionWork (E' j) (cut j t) (cut j t)
      (periodicDyadicLerayLocalizedModes (E' j) b hb hb₁ (cut j t))).re) - ∫ t in r..q,
      periodicMixedTransitionSum (L := L) S (periodicSolenoidalSectionSignal (E' j) (hE'₀ j) (cut j t))
        (periodicLerayLocalizedSectionSignal (E' j) (hE'₀ j) b hb hb₁ (cut j t)) core exterior hcore hexterior|
  have hcongr {b b' : Phase → ℝ} (h : b = b') (hb : Measurable b) (hb' : Measurable b')
      (hb₁ : ∀ z, |b z| ≤ 1) (hb'₁ : ∀ z, |b' z| ≤ 1) : difference b hb hb₁ = difference b' hb' hb'₁ := by
    subst b'
    rfl
  have hb : difference (periodicPairedSoftUnionMask (K' j) H' ρ A L)
      (periodicPairedSoftUnionMask_measurable (K' j) H' ρ A L hρ')
      (periodicPairedSoftUnionMask_abs_le_one (K' j) H' ρ (L := L) hA) ≤ _ := happrox q hq
  rw [hcongr hmask _ ha _ ha₁] at hb
  change |(∫ t in r..q, work' j t) - ∫ t in r..q,
    periodicMixedTransitionSum (L := L) S (periodicSolenoidalSectionSignal (E' j) (hE'₀ j) (cut j t))
      (periodicLerayLocalizedSectionSignal (E' j) (hE'₀ j) a ha ha₁ (cut j t)) core exterior hcore hexterior| ≤ _ at hb
  have heq := intervalIntegral.integral_congr (μ := volume) (a := r) (b := q) (fun t _ => hreg t)
  rw [← heq] at hb
  have hδ : |(∫ t in r..q, work t) - ∫ t in r..q, work' j t| < ε / 2 := by
    simpa only [Real.dist_eq] using hconv q hq
  exact ((abs_sub_le _ (∫ t in r..q, work' j t) _).trans (add_le_add hδ.le hb)).trans (by linarith)

set_option maxHeartbeats 1600000 in
/-- The finite-block paired-mask energy estimate with the signed physical
    convection work replaced by its finite transition registry. The
    remaining terms depend on the regular block and mask parameters. -/
theorem SolvesOn.integral_pairedSoftUnion_energy_le_registry {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {pressure : Pressure}
    (hu : SolvesOn (before T) ν u₀ u pressure) (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hmean : spatialMean u₀ = 0) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (m : ℕ) :
    ∃ A₀ ≥ (0 : ℝ), ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ {A L B J cIn cOut : ℝ}, ∀ hA : 0 ≤ A, 1 ≤ L → 0 ≤ B → 0 ≤ J →
      6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1) ≤ L →
      ∀ (K : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ),
      (∀ k ∈ K, ∀ h ∈ H k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K, ∀ h ∈ H k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K, ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ {count : ℕ}, (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ count) →
      ∀ (hρ : ∀ k ∈ K, ∀ i ∈ H k, Measurable (ρ k i)) (core exterior : Set Phase)
      (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
      (∀ z ∈ core, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K ∧ ∃ i ∈ H w.1, ∃ b : Bool,
          ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ w : Phase, z.1 ≤ w.1 + 1 → w.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z w < L → w.1 ∈ K → ∀ i ∈ H w.1, ∀ b : Bool,
          cOut * A + Real.log (2 + A * (count : ℝ)) ≤ ρ w.1 i (w.2.1, if b then -w.2.2 else w.2.2) / L) →
      ∀ x₀ : Space,
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
      ∀ hEreg₀ : (0 : WaveVector) ∉ Ereg,
      let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg hEreg₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal Ereg hEreg₀ a ha ha₁ (c t)
      ∃ S ⊆ Finset.range N,
        (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
          ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) +
          (∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior) ≤
          ((108 * B * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) +
            (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A)) + Cₗ / L ^ m) + ε := by
  obtain ⟨A₀, hA₀, hex⟩ := hu.integral_periodicPairedSoftUnion_energy_le_work (ι := ι) hν hr hrs hs
  obtain ⟨Cdiff, hCdiff, hEnergy⟩ := hex m
  obtain ⟨Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hWork⟩ := hu.integral_pairedSoftUnion_work_sub_registry_le hν hu₀ hmean hr hrs hs m
  refine ⟨A₀, hA₀, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, fun ε hε => ?_⟩
  obtain ⟨N, hregistry⟩ := hWork ε hε
  refine ⟨N, ?_⟩
  intro A L B J cIn cOut hA hL hB hJ habsorb K E hE₀ hER hEK H ρ hsmooth hgrad hvar count hcount hρ
    core exterior hcore hexterior hinner houter x₀ a ha ha₁ c Q F D Ereg hEreg₀ f v
  obtain ⟨_, _, hdiff⟩ := hEnergy hL hA hB hJ habsorb K E H ρ hEK hE₀ hsmooth hgrad hvar x₀
  obtain ⟨S, hS, happrox⟩ := hregistry K E hE₀ hER hEK H ρ hA (zero_lt_one.trans_le hL) hcount hρ
    core exterior hcore hexterior hinner houter hEreg₀
  refine ⟨S, hS, ?_⟩
  let convection := ∫ t in r..s, (periodicConvectionWork E (c t) (c t) (periodicDyadicLerayLocalizedModes E a ha ha₁ (c t))).re
  let registry := ∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  let error := (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A)) + Cₗ / L ^ m) + ε
  have hbound : |convection - registry| ≤ error := happrox s ⟨hrs, le_rfl⟩
  have hreplace : registry ≤ convection + error := by
    linarith only [(neg_le_abs (convection - registry)).trans hbound]
  change (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
    ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) + convection ≤ _ at hdiff
  change (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
    ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) + registry ≤ _
  dsimp only [error] at hreplace
  linarith only [hreplace, hdiff]

end NavierStokes
