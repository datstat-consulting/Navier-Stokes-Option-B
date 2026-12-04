import RootRegistryEnergySubintervals
import AffineAnnularEnergyTest
import AffineCutoffGradientProduct

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private noncomputable abbrev prefixVolume (n : ℕ) := (volume : Measure ℝ).restrict (Ioc (-(n : ℝ)) 0)

set_option maxHeartbeats 1650000 in
/-- Test finitely many expanding cutoffs on each prefix interval and choose
    one registry stage for that prefix. Every fixed cutoff and time strip
    then has vanishing registry work along the same stages. -/
theorem exists_diagonal_rootRegistryEnergyWork_for_expandingCutoffs
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n))
    {s D : ℝ} (hs : 0 ≤ s) (hD : 0 ≤ D)
    (base : ℕ → ℕ) (δ E : ℕ → ℝ) (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (A : ℕ → ℝ → C³ →L[ℂ] C³) (u : ℕ → ℝ → Packet)
    (hA : ∀ n, AEStronglyMeasurable (A n) (prefixVolume n))
    (hu : ∀ n, AEStronglyMeasurable (u n) (prefixVolume n))
    (hBand : ∀ n, ∀ᵐ t ∂prefixVolume n, ∀ᵐ ξ ∂vol, ξ ∉ K n → (𝓕 (u n t) : Packet) ξ = 0)
    (hACap : ∀ n, ∀ᵐ t ∂prefixVolume n, ‖A n t‖ ≤ D)
    (huCap : ∀ n, ∀ᵐ t ∂prefixVolume n, ‖u n t‖ ≤ E n)
    (tail : ∀ n, ℕ → Lp Packet (4 / 3) (prefixVolume n))
    (hTail : ∀ n, Tendsto (tail n) atTop (𝓝 0)) :
    let test (n k : ℕ) (t : ℝ) := affineLocalizedEnergyVelocity
      (realAffineCutoffSchwartz (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k))
      1 one_ne_zero (A n t) (u n t)
    ∃ (coordinate : ∀ n, ℕ → Lp Packet 4 (prefixVolume n)) (stage : ℕ → ℕ),
      StrictMono stage ∧ (∀ n, base n ≤ stage n) ∧
      (∀ n k, ∀ᵐ t ∂prefixVolume n, RepresentsFourierSobolev s (test n k t) (coordinate n k t)) ∧
      ∀ a b, a ≤ b → b ≤ 0 → ∀ k,
        let ν := (volume : Measure ℝ).restrict (Ioc a b)
        let work (n : ℕ) (t : ℝ) := realSobolevResidualPairing (tail n (stage n) t) (coordinate n k t)
        (∀ᶠ n in atTop, (∀ᵐ t ∂ν, RepresentsFourierSobolev s (test n k t) (coordinate n k t)) ∧
          Integrable (work n) ν ∧ |∫ t, work n t ∂ν| ≤ δ n) ∧
        Tendsto (fun n => ∫ t, work n t ∂ν) atTop (𝓝 0) := by
  classical
  intro test
  have hCoordinate (n k : ℕ) : ∃ φ : Lp Packet 4 (prefixVolume n),
      ∀ᵐ t ∂prefixVolume n, RepresentsFourierSobolev s (test n k t) (φ t) := by
    letI : IsFiniteMeasure (prefixVolume n) := isFiniteMeasure_restrict.mpr
      (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
    let ψ := realAffineCutoffSchwartz (contDiff_expandingCutoff hχ k) (hasCompactSupport_expandingCutoff hχc k)
    obtain ⟨_, _, B, hB⟩ := @exists_memLp_affineLocalizedEnergyVelocity_coordinate_of_band C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) (K n) (hK n) ψ s hs 1 le_rfl
    obtain ⟨hRep, hLp, _⟩ := hB (A n) (u n) (hA n) (hu n) (hBand n) hD (hACap n) (huCap n)
    let z (t : ℝ) := B ((A n t).compLpL 2 vol (u n t))
    let hz : MemLp z 4 (prefixVolume n) := hLp
    refine ⟨hz.toLp z, ?_⟩
    filter_upwards [hRep, hz.coeFn_toLp] with t ht hz'
    rw [hz']
    exact ht
  choose coordinate hRep using hCoordinate
  let candidates (n : ℕ) : Finset (Lp Packet 4 (prefixVolume n)) :=
    (Finset.range (n + 1)).image (coordinate n)
  obtain ⟨stage, hMono, hBase, hWork⟩ :=
    exists_diagonal_rootRegistryEnergyWork_on_submeasures prefixVolume tail candidates base δ hδ hTail
  refine ⟨coordinate, stage, hMono, hBase, hRep, ?_⟩
  intro a b _ hb k ν work
  obtain ⟨N, hN⟩ := exists_nat_ge (-a)
  have hevent : ∀ᶠ n in atTop, (∀ᵐ t ∂ν, RepresentsFourierSobolev s (test n k t) (coordinate n k t)) ∧
      Integrable (work n) ν ∧ |∫ t, work n t ∂ν| ≤ δ n := by
    filter_upwards [eventually_ge_atTop (max N k)] with n hn
    have hna : -(n : ℝ) ≤ a := neg_le_of_neg_le
      (hN.trans (by exact_mod_cast (le_max_left N k).trans hn))
    have hnk : k ≤ n := (le_max_right N k).trans hn
    have hsub : Ioc a b ⊆ Ioc (-(n : ℝ)) 0 := fun r hr =>
      ⟨hna.trans_lt hr.1, hr.2.trans hb⟩
    have hν : ν ≤ prefixVolume n := Measure.restrict_mono hsub le_rfl
    exact ⟨ae_mono hν (hRep n k),
      hWork n (coordinate n k) (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) ν hν⟩
  refine ⟨hevent, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (hevent.mono fun n h => by simpa only [Real.norm_eq_abs] using h.2.2) hδlim

end NavierStokes
