import AffineAnnularEnergyTest
import RootRegistryEnergyWorkDiagonal

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1700000 in
/-- Each finite prefix supplies its own compact band for the localized
    metric tests. A registry stage is chosen after those candidate fields
    are fixed and controls the work for any subsequent candidate selection. -/
theorem exists_diagonal_rootRegistryLocalizedEnergyWork_of_band
    {μ : Measure ℝ} [IsFiniteMeasure μ] {ι : Type*}
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n)) (χ : 𝓢(V, ℂ))
    {s R D : ℝ} (hs : 0 ≤ s) (hR : 1 ≤ R) (hD : 0 ≤ D)
    (candidates : ℕ → Finset ι) (base : ℕ → ℕ) (δ E : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (tail : ℕ → ℕ → Lp Packet (4 / 3) μ) (hTail : ∀ n, Tendsto (tail n) atTop (𝓝 0))
    (A : ℕ → ι → ℝ → C³ →L[ℂ] C³) (u : ℕ → ι → ℝ → Packet)
    (hA : ∀ n i, i ∈ candidates n → AEStronglyMeasurable (A n i) μ)
    (hu : ∀ n i, i ∈ candidates n → AEStronglyMeasurable (u n i) μ)
    (hBand : ∀ n i, i ∈ candidates n → ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K n → (𝓕 (u n i t) : Packet) ξ = 0)
    (hACap : ∀ n i, i ∈ candidates n → ∀ᵐ t ∂μ, ‖A n i t‖ ≤ D)
    (huCap : ∀ n i, i ∈ candidates n → ∀ᵐ t ∂μ, ‖u n i t‖ ≤ E n) :
    let Index (n : ℕ) := {i : ι // i ∈ candidates n}
    let test (n : ℕ) (i : Index n) (t : ℝ) :=
      affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (A n i t) (u n i t)
    ∃ (coordinate : ∀ n, Index n → Lp Packet 4 μ) (stage : ℕ → ℕ),
      (∀ n i, ∀ᵐ t ∂μ, RepresentsFourierSobolev s (test n i t) (coordinate n i t)) ∧
      StrictMono stage ∧ (∀ n, base n ≤ stage n) ∧
      ∀ pick : ∀ n, Index n,
        let work (n : ℕ) (t : ℝ) := realSobolevResidualPairing (tail n (stage n) t) (coordinate n (pick n) t)
        (∀ n, Integrable (work n) μ) ∧ (∀ n, |∫ t, work n t ∂μ| ≤ δ n) ∧
        Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  classical
  intro Index test
  have hCoordinate (n : ℕ) (i : Index n) : ∃ φ : Lp Packet 4 μ,
      ∀ᵐ t ∂μ, RepresentsFourierSobolev s (test n i t) (φ t) := by
    obtain ⟨C, hC, B, hB⟩ := @exists_memLp_affineLocalizedEnergyVelocity_coordinate_of_band C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) (K n) (hK n) χ s hs R hR
    obtain ⟨hRep, hLp, _⟩ := hB (A n i) (u n i) (hA n i i.property) (hu n i i.property)
      (hBand n i i.property) hD (hACap n i i.property) (huCap n i i.property)
    let z (t : ℝ) := B ((A n i t).compLpL 2 vol (u n i t))
    let hz : MemLp z 4 μ := hLp
    refine ⟨hz.toLp z, ?_⟩
    filter_upwards [hRep, hz.coeFn_toLp] with t ht hz'
    change RepresentsFourierSobolev s (test n i t) (hz.toLp z t)
    rw [hz']
    exact ht
  choose coordinate hRep using hCoordinate
  let tests (n : ℕ) : Finset (Lp Packet 4 μ) := (candidates n).attach.image (fun i => coordinate n i)
  have hmem (n : ℕ) (i : Index n) : coordinate n i ∈ tests n :=
    Finset.mem_image_of_mem _ (Finset.mem_attach _ i)
  obtain ⟨stage, hMono, hBase, hInt, hBound, hLim⟩ :=
    exists_diagonal_rootRegistryEnergyWork_on_candidates tail tests base δ hδ hδlim hTail
  refine ⟨coordinate, stage, hRep, hMono, hBase, ?_⟩
  intro pick work
  exact ⟨fun n => hInt n (coordinate n (pick n)) (hmem n (pick n)),
    fun n => hBound n (coordinate n (pick n)) (hmem n (pick n)),
    hLim (fun n => coordinate n (pick n)) (fun n => hmem n (pick n))⟩

end NavierStokes
