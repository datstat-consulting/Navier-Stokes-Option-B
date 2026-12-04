import RootSelectedSignedConvectionLimit
import RootSignedCoreBoundaryLimit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 2400000 in
/-- Choose one chronological terminal prefix for every root. On every
    fixed cylinder the exact boundary of the least active uninserted
    child then has one signed force with vanishing root norm. -/
theorem exists_diagonal_firstUninserted_rootSignedBoundary_time
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hpositive : ∀ n, 0 < scale n)
    (root stage : ℕ → ℕ) (active : ℕ → ℕ → Prop) (inserted : ℕ → ℕ → Finset ℕ)
    (hPrefix : ∀ k N j, root k ≤ j → j < N → active k j → j ∈ inserted k N)
    (hMissing : ∀ k N, root k ≤ N → ∃ j, root k ≤ j ∧ active k j ∧ j ∉ inserted k N)
    {s r : ℝ} (hs : 0 < s) (hr : 0 < r) {K : Set V} (hK : IsCompact K) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (a b : ℕ → ℝ) (M L : ℕ → ℝ) (hL : ∀ c, 0 ≤ L c) (origin : ℕ → ℕ → ℝ)
    (A : ℕ → ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ k j t, LinearMap.det (A k j t).toLinearEquiv.toLinearMap = 1)
    (hAc : ∀ k j, active k j → Continuous (fun t => (A k j t).toContinuousLinearMap))
    (offset : ℕ → ℕ → ℝ → V) (hoffset : ∀ k j, active k j → Continuous (offset k j))
    (D : ℕ → ℕ → ℝ → C³ →L[ℂ] C³) (hDc : ∀ k j, active k j → Continuous (D k j))
    (hA : ∀ c k j, active k j → ∀ t ∈ Icc (a c) (b c), ‖(A k j t).symm.toContinuousLinearMap‖ ≤ M c)
    (hD : ∀ c k j, active k j → ∀ t ∈ Icc (a c) (b c), ‖D k j t‖ ≤ L c)
    (force coord : Fin 13 → ℕ → ℕ → ℝ → Packet) (cap : ℕ → Fin 13 → ℝ)
    (hBand : ∀ i k j, active k j → ∀ t, force i k j t ∈ packetFourierBand K) :
    let q (k j : ℕ) := scale j / scale (root k)
    let σ (k j : ℕ) (t : ℝ) := q k j ^ 2 * (t - origin k j)
    let μ (c : ℕ) := (volume : Measure ℝ).restrict (Icc (a c) (b c))
    let ν (c k j : ℕ) := (volume : Measure ℝ).restrict (Icc (σ k j (a c)) (σ k j (b c)))
    let boundary (k j : ℕ) (t : ℝ) := rootSignedCoreResidual (fun i => force i k j t)
    (∀ c i k j, root k ≤ j → active k j →
      ∀ᵐ t ∂ν c k j, negativeBesselSnapshot 3 (by norm_num) (force i k j t) = coord i k j t) →
    (∀ c i k j, root k ≤ j → active k j → MemLp (force i k j) (4 / 3) (ν c k j)) →
    (∀ c i k j, root k ≤ j → active k j → (eLpNorm (force i k j) (4 / 3) (ν c k j)).toReal ≤ cap c i) →
    ∃ terminal child : ℕ → ℕ, StrictMono terminal ∧
      (∀ k, root k ≤ terminal k) ∧ (∀ k, stage k ≤ terminal k) ∧
      (∀ k, terminal k ≤ child k ∧ active k (child k) ∧ child k ∉ inserted k (terminal k)) ∧
      (∀ k (h : root k ≤ terminal k), child k = firstUninsertedRootChild (root k)
        (active k) (inserted k (terminal k)) (hMissing k (terminal k) h)) ∧
      Tendsto (fun k => q k (child k)) atTop atTop ∧
      ∀ c, (∀ k, ∀ᵐ t ∂ν c k (child k), negativeBesselSnapshot 3 (by norm_num) (boundary k (child k) t) =
        rootSignedCoreResidual (fun i => coord i k (child k) t)) ∧
      ∃ R : ℕ → Lp Packet (4 / 3) (μ c),
        (∀ k, (R k : ℝ → Packet) =ᵐ[μ c] fun t => negativeBesselSnapshot s hs.le
          (rootParabolicForcePacket (q k (child k)) (div_pos (hpositive (child k)) (hpositive (root k)))
            (A k (child k) t) (hdet k (child k) t) (offset k (child k) t) (D k (child k) t)
            (boundary k (child k) (σ k (child k) t)))) ∧
        (∀ k, ‖R k‖ ≤
          (L c * (max 1 (M c) ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * ∑ i, cap c i) *
            (q k (child k)) ^ (-s)) ∧ Tendsto R atTop (𝓝 0) := by
  classical
  intro q σ μ ν boundary hRead hMem hCap
  obtain ⟨terminal, child, hMono, hRoot, hStage, hChild, hRatio, hLimit⟩ :=
    exists_root_terminal_depths_and_first_uninserted_child hscale hpositive root stage active inserted hPrefix hMissing
  have hIndex (k : ℕ) : root k ≤ child k := (hRoot k).trans (hChild k).1
  have hActive (k : ℕ) : active k (child k) := (hChild k).2.1
  have hFind (k : ℕ) (h : root k ≤ terminal k) : child k = firstUninsertedRootChild (root k)
      (active k) (inserted k (terminal k)) (hMissing k (terminal k) h) := by
    have hFound := Nat.find_spec (hMissing k (terminal k) h)
    unfold firstUninsertedRootChild
    exact le_antisymm ((hChild k).2.2.2 _ hFound.1 hFound.2.1 hFound.2.2)
      (Nat.find_min' (hMissing k (terminal k) h) ⟨hIndex k, hActive k, (hChild k).2.2.1⟩)
  refine ⟨terminal, child, hMono, hRoot, hStage,
    fun k => ⟨(hChild k).1, hActive k, (hChild k).2.2.1⟩, hFind, hLimit, fun c => ?_⟩
  have hq (k : ℕ) : 1 ≤ q k (child k) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (hRatio k)
  exact exists_tendsto_rootSignedCoreBoundary_time hs hr (hL c) hK hFloor
    (fun k => q k (child k)) (fun k => origin k (child k)) hq hLimit (a c) (b c)
    (fun k => A k (child k)) (fun k => hdet k (child k)) (fun k => hAc k (child k) (hActive k))
    (fun k => offset k (child k)) (fun k => hoffset k (child k) (hActive k))
    (fun k => D k (child k)) (fun k => hDc k (child k) (hActive k))
    (fun k => hA c k (child k) (hActive k)) (fun k => hD c k (child k) (hActive k))
    (fun i k => force i k (child k)) (fun i k => coord i k (child k)) (cap c)
    (fun i k => hBand i k (child k) (hActive k))
    (fun i k => hRead c i k (child k) (hIndex k) (hActive k))
    (fun i k => hMem c i k (child k) (hIndex k) (hActive k))
    (fun i k => hCap c i k (child k) (hIndex k) (hActive k))

end NavierStokes
