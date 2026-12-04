import PeriodicRecurrentRegeneratedRetest

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

abbrev SolvesOn.FourierFrontierRetestAlternative
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (basePoint : Space)
    (seedSet : ℝ → Finset WaveVector → Finset WaveVector) : Prop :=
    ∃ w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint,
      let scale n := (w n).paid.scale
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) ∧
      Tendsto scale atTop atTop ∧ Tendsto (fun n => (w n).paid.left) atTop (𝓝 T) ∧
      Summable (fun n => (scale n)⁻¹) ∧
      ∃ roots : ℕ → ℕ, StrictMono roots ∧ (∀ k, FutureMinimum scale (roots k)) ∧
        ((∃ M : ℕ, ∀ k m, shellOccupation scale R (roots k) m ≤ M) ∨
          ∃ shell : ℕ → ℕ, Tendsto (fun k => shellOccupation scale R (roots k) (shell k)) atTop atTop ∧
          ∀ ledgerEnd ∈ Ico 0 T, ∀ m : ℕ, 0 < m →
            let lower k := R ^ shell k * scale (roots k)
            let floor k := lower k ^ (5 / 9 : ℝ) / 4
            let detector := fourierFrontierEnergy ν / R / 4
            let B := 3072 * R
            let charge := detector / 8
            ∃ testConstant > (0 : ℝ), ∃ aboveTestConstant > (0 : ℝ),
            ∃ r ∈ Ico 0 T, ledgerEnd < r ∧
            ∃ pick : ℕ → ℕ, StrictMono pick ∧ Tendsto (lower ∘ pick) atTop atTop ∧
            ∃ visits : ℕ → Finset ℕ, ∃ terminal : ℕ → ℕ, StrictMono terminal ∧
              Tendsto (fun n => (w (terminal n)).paid.right) atTop (𝓝 T) ∧
              (∀ n, n + 1 ≤ (visits n).card ∧ terminal n ∈ visits n ∧
                ∀ j ∈ visits n, j ∈ RelativeShell scale R (roots (pick n)) (shell (pick n)) ∧
                  r < (w j).paid.left ∧ (w j).paid.right ≤ (w (terminal n)).paid.right) ∧
              (∀ n, fourierFrontierEnergy ν / R ≤ lower (pick n) *
                ∑ k ∈ (visits n).biUnion (fun j => (w j).output),
                  velocityModeEnergy (fun x => u (x, (w (terminal n)).paid.right)) k) ∧
            ∃ exits : ∀ n, RecurrentBlockBandExit hu r (w (terminal n)).paid.right
              (lower (pick n)) B (floor (pick n)) charge detector testConstant aboveTestConstant
              (seedSet (lower (pick n)) ((visits n).biUnion fun j => (w j).output)),
            ∃ payment > (0 : ℝ), (dissipationMeasure T ν 0 u (Ioo r T)).toReal < payment ∧
            ∃ calibration > (0 : ℝ), ∃ physical > (0 : ℝ),
              (dissipationMeasure T ν 0 u (Ioo r T)).toReal < physical ∧
              (∀ coreRadius : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
                LowFrequencyTaylorBounds u T (8 * floor (pick n)) (lower (pick n)) coreRadius ε ∧
                LowFrequencyTaylorBounds u T (4 * RecurrentBlockBandExit.heatInputFloor (lower (pick n)))
                  (lower (pick n)) coreRadius ε) ∧
              (∀ c₀ > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀,
                ∀ᶠ n in atTop,
                  (exits n).HasStrainQueue basePoint payment calibration (fourierFrontierEnergy ν / R)
                    K C c₀ δ (1 + physical / ν)) ∧
              ∀ b < T, ∀ᶠ n in atTop,
                ∃ regs : (exits n).RegeneratedInputRegistries b payment, ∃ initial,
                  regs.InitialRegeneration initial ∧
                  8 * RecurrentBlockBandExit.heatInputFloor (lower (pick n)) ≤ floor (pick n) ∧
                  1 ≤ min (floor (pick n)) (RecurrentBlockBandExit.heatInputFloor (lower (pick n)) / 4) / 2 ∧
                  regs.HasFixedCapRetest basePoint initial (fourierFrontierEnergy ν / R) calibration ∧
                  ShortLowFrequencyCharts ν r (w (terminal n)).paid.right (8 * floor (pick n)) 2 1
                    (Units.mk0 (lower (pick n)) (zero_lt_one.trans_le (exits n).scale_ge_one).ne') u p basePoint)

private theorem FiniteTerminalTime.exists_chronological_fourierFrontier_retest_alternative_with_seeds
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hR : 1 < R) (basePoint : Space) (seedSet : ℝ → Finset WaveVector → Finset WaveVector)
    (hRetest : ∀ (w : ℕ → FourierFrontierInterval (T := T) (ν := ν) u basePoint),
      (∀ n, (w n).paid.right < (w (n + 1)).paid.left) →
      Tendsto (fun n => (w n).paid.scale) atTop atTop → Tendsto (fun n => (w n).paid.left) atTop (𝓝 T) →
      ∀ (roots shell : ℕ → ℕ), StrictMono roots →
      Tendsto (fun k => shellOccupation (fun n => (w n).paid.scale) R (roots k) (shell k)) atTop atTop →
      ∀ ledgerEnd ∈ Ico 0 T, ∀ m : ℕ, 0 < m →
        hu.DiagonalRecurrentSignedRetestsAfter (R := R) (ledgerEnd := ledgerEnd) w roots shell seedSet) :
    hu.FourierFrontierRetestAlternative (R := R) basePoint seedSet := by
  classical
  unfold SolvesOn.FourierFrontierRetestAlternative
  obtain ⟨w, hchrono, hscale, hleft⟩ := hT.exists_chronological_fourierFrontier_intervals hu hν hu₀ hmean basePoint
  let chain := chargedScaleChain_of_chronological_intervals hu hν.le basePoint hR
    (div_pos (mul_pos hν (by positivity)) fourierCrossingDissipationConstant_pos) (fun n => (w n).paid) hchrono hscale
  have hsummable := (reciprocal_budget chain.scalePositive chain.rootChargePositive chain.rootPayment chain.prefixBudget).1
  obtain ⟨roots, hroots, hfuture, _, _⟩ := exists_futureMinimum_subsequence hscale
  refine ⟨w, hchrono, hscale, hleft, hsummable, roots, hroots, hfuture, ?_⟩
  rcases shellOccupation_alternative hscale hR (fun n => (w n).paid.scalePositive) hfuture with
    hbounded | ⟨shell, hvisit⟩
  · exact Or.inl hbounded
  refine Or.inr ⟨shell, hvisit, ?_⟩
  intro ledgerEnd hledger m hm lower floor detector B charge
  obtain ⟨testConstant, htest, aboveTestConstant, habove, r, hr, hafter, pick, hpick, hlower,
    visits, terminal, hterminal, htime, hvisits, exits, hretests⟩ :=
    hRetest w hchrono hscale hleft roots shell hroots hvisit ledgerEnd hledger m hm
  refine ⟨testConstant, htest, aboveTestConstant, habove, r, hr, hafter, pick, hpick, hlower,
    visits, terminal, hterminal, htime, hvisits, ?_, exits, hretests⟩
  intro n
  let visit := w (terminal n)
  let f x := u (x, visit.paid.right)
  have hmem := (hvisits n).2.1
  have hshell := ((hvisits n).2.2 (terminal n) hmem).1
  have hscale_bound : visit.paid.scale ≤ R * lower (pick n) := by
    dsimp only [lower]
    simpa only [pow_succ', mul_assoc] using hshell.2.2.le
  have houtput : visit.output ⊆ (visits n).biUnion (fun j => (w j).output) :=
    fun _ hk => Finset.mem_biUnion.mpr ⟨terminal n, hmem, hk⟩
  apply (div_le_iff₀ (zero_lt_one.trans hR)).mpr
  calc
    _ ≤ visit.paid.scale * ∑ k ∈ visit.output, velocityModeEnergy f k := visit.terminalEnergy
    _ ≤ (R * lower (pick n)) * ∑ k ∈ visit.output, velocityModeEnergy f k :=
      mul_le_mul_of_nonneg_right hscale_bound (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg f k)
    _ ≤ (R * lower (pick n)) * ∑ k ∈ (visits n).biUnion (fun j => (w j).output), velocityModeEnergy f k :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg houtput
        (fun k _ _ => velocityModeEnergy_nonneg f k)) (visit.paid.scalePositive.le.trans hscale_bound)
    _ = _ := by ring

/-- The same charged chain and future-minimum roots determine both occupation
    alternatives. Each recurrent retest includes the fixed annular modes and
    inherits its lower energy frontier from the original Fourier visit. -/
theorem FiniteTerminalTime.exists_chronological_fourierFrontier_annular_retest_alternative
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hR : 1 < R) (basePoint : Space) (O : ℝ → Finset WaveVector)
    (hO : ∀ a ≥ (1 : ℝ), ∀ k ∈ O a,
      a ^ (5 / 9 : ℝ) < frequencyMagnitude k ∧ frequencyMagnitude k < 768 * (R * a)) :
    hu.FourierFrontierRetestAlternative (R := R) basePoint (fun a D => D ∪ O a) :=
  hT.exists_chronological_fourierFrontier_retest_alternative_with_seeds hu hν hu₀ hmean hR basePoint
    (fun a D => D ∪ O a) (fun w hc hs hl roots shell hroots hv _ hr m hm =>
      hu.exists_diagonal_recurrent_signedRetests_after_with_annulus hν hu₀ hmean hR hr w hc hs hl
        roots shell hroots hv m hm O hO)

/-- Retest each original recurrent Fourier section on the same chain. -/
theorem FiniteTerminalTime.exists_chronological_fourierFrontier_retest_alternative
    {T ν R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hT : FiniteTerminalTime ν u₀ T) (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    (hR : 1 < R) (basePoint : Space) :
    hu.FourierFrontierRetestAlternative (R := R) basePoint (fun _ D => D) :=
  hT.exists_chronological_fourierFrontier_retest_alternative_with_seeds hu hν hu₀ hmean hR basePoint
    (fun _ D => D) (fun w hc hs hl roots shell hroots hv _ hr m hm =>
      hu.exists_diagonal_recurrent_signedRetests_after hν hu₀ hmean hR hr w hc hs hl roots shell hroots hv m hm)

end NavierStokes
