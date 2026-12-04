import PeriodicRecurrentRegistryCrossing
import PeriodicRecurrentTraceCrossing

/-!
# Energy on a saturated recurrent block

The convection approximation fixes one finite signed registry for the
entire block. Once each running cell pairing obeys its tolerance, the
static energy inequality bounds the energy supremum and the integrated
localized dissipation with the same registry budget.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "PacketPoint" => PacketTorus × WaveVector
local notation "Phase" => PeriodicFramePhase
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

/-- Padding a section leaves the mask energy unchanged when all active
    bands are already included. -/
private theorem periodicDyadicAmbientAntiWick_quadratic_eq_of_active_agreement
    (K : Finset ℤ) (E : Finset WaveVector) (hKE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (f g : PeriodicMeanZeroL2)
    (hfg : ∀ n ∈ E, UnitAddTorus.mFourierCoeff (f : PeriodicSignalL2) n =
      UnitAddTorus.mFourierCoeff (g : PeriodicSignalL2) n) :
    ⟪periodicDyadicAmbientAntiWick a ha ha₁ f, (f : PeriodicSignalL2)⟫_ℂ =
      ⟪periodicDyadicAmbientAntiWick a ha ha₁ g, (g : PeriodicSignalL2)⟫_ℂ := by
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  have hQ : Q (f : PeriodicSignalL2) = Q (g : PeriodicSignalL2) := by
    change periodicDyadicAmbientAntiWick a ha ha₁ f = periodicDyadicAmbientAntiWick a ha ha₁ g
    rw [periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK f,
      periodicDyadicAmbientAntiWick_eq_sum_shellSynthesis K a ha ha₁ haK g]
    apply Finset.sum_congr rfl
    intro k hk
    have hband : periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) (f : PeriodicSignalL2) =
        periodicFourierBand (periodicDyadicBandModes k) (periodicDyadicBand k) (g : PeriodicSignalL2) := by
      unfold periodicFourierBand periodicModeSynthesis
      exact Finset.sum_congr rfl fun n hn => by simp only [hfg n (hKE k hk hn)]
    simp only [periodicDyadicMaskedShellCoefficients, hband]
  have hfinite : Q (f : PeriodicSignalL2) = periodicModeSynthesis E
      (fun n => UnitAddTorus.mFourierCoeff (Q (f : PeriodicSignalL2)) n) :=
    periodicAmbientAntiWick_eq_finite_synthesis (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) a ha ha₁ (K : Set ℤ) haK E hKE f
  change ⟪Q (f : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ = ⟪Q (g : PeriodicSignalL2), (g : PeriodicSignalL2)⟫_ℂ
  rw [← hQ, hfinite]
  simp only [periodicModeSynthesis, sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
  exact Finset.sum_congr rfl fun n hn => by rw [hfg n hn]

/-- A synthesis on the active bands has the same mask quadratic form
    after extending its Fourier section. -/
theorem periodicDyadicAmbientAntiWick_quadratic_synthesis_padding
    (K : Finset ℤ) (E E' : Finset WaveVector) (hEE' : E ⊆ E')
    (hE₀ : (0 : WaveVector) ∉ E) (hE'₀ : (0 : WaveVector) ∉ E')
    (hKE : ∀ k ∈ K, periodicDyadicBandModes k ⊆ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haK : ∀ k ∉ K, ∀ z : PacketPoint, a (k, z) = 0) (c : WaveVector → ℂ) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    ⟪Q (periodicModeSynthesis E c), periodicModeSynthesis E c⟫_ℂ =
      ⟪Q (periodicModeSynthesis E' c), periodicModeSynthesis E' c⟫_ℂ := by
  intro Q
  have hzero (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S) :
      periodicModeSynthesis S c ∈ periodicMeanZero := by
    apply (mem_periodicMeanZero _).mpr
    rw [mFourierCoeff_periodicModeSynthesis, if_neg hS]
  let f : PeriodicMeanZeroL2 := ⟨periodicModeSynthesis E c, hzero E hE₀⟩
  let g : PeriodicMeanZeroL2 := ⟨periodicModeSynthesis E' c, hzero E' hE'₀⟩
  change ⟪Q (f : PeriodicSignalL2), (f : PeriodicSignalL2)⟫_ℂ =
    ⟪Q (g : PeriodicSignalL2), (g : PeriodicSignalL2)⟫_ℂ
  apply periodicDyadicAmbientAntiWick_quadratic_eq_of_active_agreement K E hKE a ha ha₁ haK f g
  intro n hn
  change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E c) n =
    UnitAddTorus.mFourierCoeff (periodicModeSynthesis E' c) n
  rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hn, if_pos (hEE' hn)]

set_option maxHeartbeats 2600000 in
/-- The signed tolerance bounds at an endpoint control the mask energy on
    the padded section there. Bounds throughout the block also control the
    energy supremum and the total diffusion. -/
theorem SolvesOn.periodicTraceBlock_energy_le_tolerances {ι : Type*} {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (m : ℕ) :
    ∃ L₀ : ℝ, ∃ hL₀ : 1 ≤ L₀, ∃ Cdiff ≥ (0 : ℝ), ∃ Cᵢ ≥ (0 : ℝ), ∃ Cₒ ≥ (0 : ℝ), ∃ Cₗ ≥ (0 : ℝ),
      ∀ ε > (0 : ℝ), ∃ N : ℕ,
      ∀ (K : Finset ℤ) (E : Finset WaveVector), (0 : WaveVector) ∉ E →
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K, periodicDyadicBandModes k ⊆ E) →
      ∀ (H : ℤ → Finset ι) (Ω : ℤ → ι → Set PacketPoint)
        (hΩ : ∀ k ∈ K, ∀ j ∈ H k, (Ω k j).Nonempty),
      ∀ (count : ℕ), (∀ k ∈ K, ((H k).product (Finset.univ : Finset Bool)).card ≤ count) →
      ∀ (A L : ℝ) (hA : 0 ≤ A) (hL : L₀ ≤ L) (x₀ : Space),
      let hLpos : 0 < L := zero_lt_one.trans_le (hL₀.trans hL)
      let ρ := periodicDyadicTraceCollar hLpos Ω
      let hρ (k : ℤ) (hk : k ∈ K) (j : ι) (hj : j ∈ H k) :=
        periodicTraceCollar_measurable (periodicDyadicScale_pos k) hLpos (hΩ k hk j hj)
      let core := periodicTraceCore K H Ω L
      let exterior := periodicTraceExterior K H Ω ((A + Real.log (2 + A * (count : ℝ)) + 4) * L)
      let hcore := measurableSet_periodicTraceCore hΩ L
      let hexterior := measurableSet_periodicTraceExterior hΩ ((A + Real.log (2 + A * (count : ℝ)) + 4) * L)
      let a := periodicPairedSoftUnionMask K H ρ A L
      let ha := periodicPairedSoftUnionMask_measurable K H ρ A L hρ
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K H ρ (L := L) hA
      let Q := periodicDyadicAmbientAntiWick a ha ha₁
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
      let D := periodicSpectralDerivative E
      let energy (q : ℝ) := ∑ i : Fin 3, (⟪Q (F i q), F i q⟫_ℂ).re
      let dissipation (q : ℝ) := ∫ t in r..q, ∑ i : Fin 3, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re
      let error := ((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) +
        (s - r) * (Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m) + ε
      let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
      ∀ hEreg₀ : (0 : WaveVector) ∉ Ereg,
      let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg hEreg₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal Ereg hEreg₀ a ha ha₁ (c t)
      ∃ S ⊆ Finset.range N,
        let cells := periodicTransitionLabels L N
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∀ (τ : CellLabel → ℝ),
          (∀ q ∈ Icc r s, (∀ i ∈ cells, |run i q| ≤ τ i) →
            (∑ i : Fin 3, (⟪Q (f q i), (f q i : PeriodicSignalL2)⟫_ℂ).re) ≤
              energy r + 2 * (error + ∑ i ∈ cells, τ i) ∧
            energy q + ν * dissipation q ≤ energy r + 2 * (error + ∑ i ∈ cells, τ i)) ∧
          ((∀ i ∈ cells, ∀ q ∈ Icc r s, |run i q| ≤ τ i) → ∀ scale : ℝ, 0 ≤ scale →
            (∀ q ∈ Icc r s, scale * (energy q + ν * dissipation q) ≤
              scale * (energy r + 2 * (error + ∑ i ∈ cells, τ i))) ∧
            scale * (sSup (energy '' Icc r s) + ν * dissipation s) ≤
              2 * (scale * (energy r + 2 * (error + ∑ i ∈ cells, τ i)))) := by
  obtain ⟨A₀, _, hDiff⟩ := exists_integral_periodicPairedSoftUnion_energy_le_work (ι := ι)
  obtain ⟨Cdiff, hCdiff, hDiff⟩ := hDiff m
  obtain ⟨Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, hWork⟩ :=
    hu.integral_pairedSoftUnion_work_sub_registry_le hν hu₀ hmean hr hrs hs m
  let absorb := 6 * (36 * (Real.sqrt (Real.exp 1) * A₀) ^ 2 + 1)
  let L₀ := max (1 : ℝ) absorb
  refine ⟨L₀, le_max_left _ _, Cdiff, hCdiff, Cᵢ, hCᵢ, Cₒ, hCₒ, Cₗ, hCₗ, ?_⟩
  intro ε hε
  obtain ⟨N, hWork⟩ := hWork ε hε
  refine ⟨N, ?_⟩
  intro K E hE₀ hER hKE H Ω hΩ count hcount A L hA hL x₀ hLpos ρ hρ core exterior hcore hexterior
    a ha ha₁ Q c F D energy dissipation error Ereg hEreg₀ f v
  have hL₁ : 1 ≤ L := (le_max_left 1 absorb).trans hL
  have habsorb : 6 * (1 : ℝ) * (36 * (Real.sqrt (Real.exp 1) * A₀) ^ 2 + 1) ≤ L := by
    simpa only [mul_one] using (le_max_right 1 absorb).trans hL
  have hsmooth k hk j hj n := periodicTraceCollar_contDiff (periodicDyadicScale_pos k) hLpos (hΩ k hk j hj) n
  have hgrad k hk j hj i n x := periodicTraceCollar_fderiv_basis_le
    (periodicDyadicScale_pos k) hLpos (hΩ k hk j hj) i n x
  have hvar (k : ℤ) (hk : k ∈ K) (z y : PacketPoint)
      (hnear : periodicPacketDistance (periodicDyadicScale k) z y < L) (j : ι) (hj : j ∈ H k) :
      ρ k j y - ρ k j z ≤ 1 * L := by
    rw [one_mul]
    exact ((abs_sub_le_iff.mp (periodicTraceCollar_abs_sub_le (periodicDyadicScale_pos k) hLpos
      (hΩ k hk j hj) z y)).2.trans hnear.le)
  have hi (z : Phase) (hz : z ∈ core) (w : Phase) (h₁ : z.1 ≤ w.1 + 1) (h₂ : w.1 ≤ z.1 + 1)
      (hnear : periodicDyadicPhaseDistance z w < L) :
      w.1 ∈ K ∧ ∃ j ∈ H w.1, ∃ b : Bool, ρ w.1 j (w.2.1, if b then -w.2.2 else w.2.2) ≤ 3 * L := by
    have hz' : z ∈ periodicTraceCore K H Ω ((1 : ℝ) * L) := by simpa only [one_mul] using hz
    simpa only [show (1 : ℝ) + 2 = 3 by norm_num] using
      periodicDyadicTraceCollar_core_buffer hΩ hLpos hz' h₁ h₂ hnear
  have ho (z : Phase) (hz : z ∈ exterior) (w : Phase) (h₁ : z.1 ≤ w.1 + 1) (h₂ : w.1 ≤ z.1 + 1)
      (hnear : periodicDyadicPhaseDistance z w < L) (hk : w.1 ∈ K) (j : ι) (hj : j ∈ H w.1) (b : Bool) :
      1 * A + Real.log (2 + A * (count : ℝ)) ≤ ρ w.1 j (w.2.1, if b then -w.2.2 else w.2.2) / L := by
    rw [one_mul]
    exact periodicDyadicTraceCollar_exterior_buffer hΩ hLpos hz h₁ h₂ hnear hk j hj b
  obtain ⟨S, hS, happrox⟩ := hWork K E hE₀ hER hKE H ρ (cIn := 3) (cOut := 1) hA hLpos hcount hρ
    core exterior hcore hexterior hi ho hEreg₀
  refine ⟨S, hS, ?_⟩
  intro cells run τ
  let tail := Cᵢ * Real.exp (-(A * Real.exp (-3))) + Cₒ * Real.exp (-A) + Cₗ / L ^ m
  let budget := energy r + 2 * (error + ∑ i ∈ cells, τ i)
  let d (i : Fin 3) (t : ℝ) := ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re
  let conv (t : ℝ) := (periodicConvectionWork E (c t) (c t) (periodicDyadicLerayLocalizedModes E a ha ha₁ (c t))).re
  let reg (t : ℝ) := periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  have ha₀ (z : Phase) : 0 ≤ a z := (periodicPairedSoftUnionMask_bounds K H ρ (L := L) hA z).1
  have henergy₀ (t : ℝ) : 0 ≤ energy t := by
    apply Finset.sum_nonneg
    intro i _
    have hF₀ : UnitAddTorus.mFourierCoeff (F i t) 0 = 0 := by
      rw [show F i t = periodicModeSynthesis E (fun n => c t n i) from rfl, mFourierCoeff_periodicModeSynthesis, if_neg hE₀]
    exact periodicAmbientAntiWick_quadratic_nonneg (fun k => periodicGaussianWindow (periodicDyadicScale k))
      periodicDyadicBandModes periodicDyadicBand (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
      (fun _ hn => tsum_periodicDyadicBandWeight_eq_one hn) a ha ha₁ ha₀ ⟨F i t, (mem_periodicMeanZero _).mpr hF₀⟩
  have hd₀ (i : Fin 3) (t : ℝ) : 0 ≤ d i t := Finset.sum_nonneg fun j _ =>
    periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg a ha ha₁ ha₀ E j (F i t)
  have hdiss₀ (q : ℝ) (hq : r ≤ q) : 0 ≤ dissipation q :=
    intervalIntegral.integral_nonneg_of_forall hq (fun t => Finset.sum_nonneg fun i _ => hd₀ i t)
  have htail : 0 ≤ tail := by dsimp only [tail]; positivity
  have hc (n : WaveVector) : ContinuousOn (fun t => c t n) (Icc r s) :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hf := continuousOn_periodicSolenoidalSectionSignal Ereg hEreg₀ c hc
  have hv := continuousOn_periodicLerayLocalizedSectionSignal Ereg hEreg₀ a ha ha₁ c hc
  have hF (i : Fin 3) : ContinuousOn (F i) (Icc r s) :=
    continuousOn_finset_sum E fun n _ => ((continuous_apply i).comp_continuousOn (hc n)).smul continuousOn_const
  have hD (i j : Fin 3) : ContinuousOn (fun t => D j (F i t)) (Icc r s) :=
    (D j).continuous.comp_continuousOn (hF i)
  have hd (i : Fin 3) : ContinuousOn (d i) (Icc r s) := continuousOn_finset_sum Finset.univ fun j _ =>
    Complex.continuous_re.comp_continuousOn ((Q.continuous.comp_continuousOn (hD i j)).inner (hD i j))
  have hbudget (q : ℝ) (hq : q ∈ Icc r s) (hτ : ∀ i ∈ cells, |run i q| ≤ τ i) :
      energy q + ν * dissipation q ≤ budget := by
    have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
    obtain ⟨_, _, hbalance⟩ := hDiff hu hν hr hq.1 (hq.2.trans_lt hs) hL₁ hA zero_le_one zero_le_one habsorb
      K E H ρ hKE hE₀ hsmooth (fun k hk j hj i n x => by simpa only [one_mul] using hgrad k hk j hj i n x) hvar x₀
    change (∑ i : Fin 3, ((⟪Q (F i q), F i q⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
      ν / 2 * (∫ t in r..q, d i t))) + (∫ t in r..q, conv t) ≤
      ((108 * 1 * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) at hbalance
    have hsplit : (∑ i : Fin 3, ((⟪Q (F i q), F i q⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
      ν / 2 * (∫ t in r..q, d i t))) = (energy q - energy r) / 2 + ν / 2 * dissipation q := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div,
        ← Finset.mul_sum, ← intervalIntegral.integral_finset_sum (fun i _ => ((hd i).mono hsub).intervalIntegrable_of_Icc hq.1)]
      dsimp only [energy, dissipation, d]
      ring
    rw [hsplit, mul_one] at hbalance
    have hdiff : |(∫ t in r..q, conv t) - (∫ t in r..q, reg t)| ≤ (q - r) * tail + ε := by
      simpa only [one_mul] using happrox q hq
    have hreg : |∫ t in r..q, reg t| ≤ ∑ i ∈ cells, τ i := by
      have hsum := integral_periodicMixedTransitionSum_eq_sum_cells hq.1 hLpos.le S N
        (fun k hk => (Finset.mem_range.mp (hS hk)).le) f v (fun i => (hf i).mono hsub)
        (fun i => (hv i).mono hsub) core exterior hcore hexterior
      change (∫ t in r..q, reg t) = ∑ i ∈ cells, run i q at hsum
      rw [hsum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hτ)
    have htime := mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 r) htail
    have hreplace := (neg_le_abs ((∫ t in r..q, conv t) - (∫ t in r..q, reg t))).trans hdiff
    have hsigned := (neg_le_abs (∫ t in r..q, reg t)).trans hreg
    change energy q + ν * dissipation q ≤ energy r + 2 *
      ((((108 * Cdiff ^ 2) / L ^ m) * (cellEnergy x₀ u₀ / 2) + (s - r) * tail + ε) + ∑ i ∈ cells, τ i)
    linarith only [hbalance, hreplace, hsigned, htime]
  refine ⟨?_, ?_⟩
  · intro q hq hτ
    have hw := hu.smoothPeriodicSolenoidal_slice (show q ∈ Ico 0 T from ⟨hr.trans hq.1, hq.2.trans_lt hs⟩)
    have hpad (i : Fin 3) : ⟪Q (F i q), F i q⟫_ℂ = ⟪Q (f q i), (f q i : PeriodicSignalL2)⟫_ℂ := by
      have hF₀ : UnitAddTorus.mFourierCoeff (F i q) 0 = 0 := by
        rw [show F i q = periodicModeSynthesis E (fun n => c q n i) from rfl, mFourierCoeff_periodicModeSynthesis, if_neg hE₀]
      let F₀ : PeriodicMeanZeroL2 := ⟨F i q, (mem_periodicMeanZero _).mpr hF₀⟩
      change ⟪Q (F₀ : PeriodicSignalL2), (F₀ : PeriodicSignalL2)⟫_ℂ = _
      apply periodicDyadicAmbientAntiWick_quadratic_eq_of_active_agreement K E hKE a ha ha₁ (fun k hk z => if_neg hk)
      intro n hn
      change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E (fun m => c q m i)) n =
        UnitAddTorus.mFourierCoeff (periodicModeSynthesis Ereg (fun m => lerayMode m (c q m) i)) n
      have hleray : lerayMode n (c q n) = c q n := lerayMode_of_solenoidal (velocityFourierCoeff_solenoidal hw n)
      rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos hn,
        if_pos (show n ∈ Ereg from Finset.mem_union_left _ hn), hleray]
    have heq : (∑ i : Fin 3, (⟪Q (f q i), (f q i : PeriodicSignalL2)⟫_ℂ).re) = energy q :=
      Finset.sum_congr rfl fun i _ => congrArg Complex.re (hpad i).symm
    rw [heq]
    exact ⟨(le_add_of_nonneg_right (mul_nonneg hν.le (hdiss₀ q hq.1))).trans (hbudget q hq hτ), hbudget q hq hτ⟩
  intro hτ scale hscale
  have hfull (q : ℝ) (hq : q ∈ Icc r s) : energy q + ν * dissipation q ≤ budget :=
    hbudget q hq (fun i hi => hτ i hi q hq)
  have hsup : sSup (energy '' Icc r s) ≤ budget := by
    apply csSup_le
    · exact ⟨energy r, r, left_mem_Icc.mpr hrs, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact (le_add_of_nonneg_right (mul_nonneg hν.le (hdiss₀ q hq.1))).trans (hfull q hq)
  have htotal : ν * dissipation s ≤ budget :=
    (le_add_of_nonneg_left (henergy₀ s)).trans (hfull s (right_mem_Icc.mpr hrs))
  refine ⟨fun q hq => mul_le_mul_of_nonneg_left (hfull q hq) hscale, ?_⟩
  calc
    _ ≤ scale * (budget + budget) := mul_le_mul_of_nonneg_left (add_le_add hsup htotal) hscale
    _ = _ := by dsimp only [budget]; ring

end NavierStokes
