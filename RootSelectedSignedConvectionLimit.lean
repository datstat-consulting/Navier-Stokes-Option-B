import RootTerminalChildScale
import RootMaskedStressBoundaryLimit

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- The first child of the original chain which is active and outside
    the inserted registry. -/
noncomputable def firstUninsertedRootChild
    (start : ℕ) (active : ℕ → Prop) (inserted : Finset ℕ)
    (hMissing : ∃ j, start ≤ j ∧ active j ∧ j ∉ inserted) : ℕ := by
  classical
  exact Nat.find hMissing

set_option maxHeartbeats 1400000 in
/-- Apply the signed self-convection decay to the actual least
    uninserted child of each terminal prefix. The child family supplies
    its physical common-collar realization and uniform child time cap.
    The conclusion identifies this one signed contribution on the
    root clock. -/
theorem exists_tendsto_rootFirstUninsertedSignedConvection
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hpositive : ∀ n, 0 < scale n)
    (root stage : ℕ → ℕ) (active : ℕ → ℕ → Prop) (inserted : ℕ → ℕ → Finset ℕ)
    (hPrefix : ∀ k N j, root k ≤ j → j < N → active k j → j ∈ inserted k N)
    (hMissing : ∀ k N, root k ≤ N → ∃ j, root k ≤ j ∧ active k j ∧ j ∉ inserted k N)
    {s r M L C : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {Kin Kout : Set V} (hKin : MeasurableSet Kin) (hKout : IsCompact Kout)
    (hFloor : ∀ ξ ∈ Kout, r ≤ ‖ξ‖)
    {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
    (hOuter : ∀ ξ ∉ Kout, pOuter ξ = 0)
    (a b : ℝ) (origin : ℕ → ℕ → ℝ)
    (A : ℕ → ℕ → ℝ → V ≃L[ℝ] V)
    (hdet : ∀ k j t, LinearMap.det (A k j t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ k j, active k j → Continuous (fun t => (A k j t).toContinuousLinearMap))
    (offset : ℕ → ℕ → ℝ → V) (hoffset : ∀ k j, active k j → Continuous (offset k j))
    (D : ℕ → ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ k j, active k j → Continuous (D k j))
    (hA : ∀ k j, active k j → ∀ t ∈ Icc a b, ‖(A k j t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ k j, active k j → ∀ t ∈ Icc a b, ‖D k j t‖ ≤ L)
    (Q : ℕ → ℕ → ℝ → Packet →+ Packet) (w : ℕ → ℕ → ℝ → Packet)
    (gInv : ℕ → ℕ → ℝ → C³ →L[ℂ] C³) (G : ℕ → ℕ → ℝ → C³ ≃L[ℂ] C³) :
    let q (k j : ℕ) := scale j / scale (root k)
    let σ (k j : ℕ) (t : ℝ) := q k j ^ 2 * (t - origin k j)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (k j : ℕ) := (volume : Measure ℝ).restrict (Icc (σ k j a) (σ k j b))
    let c := Kin.indicator (fun _ => (1 : ℝ))
    let hc : Measurable c := measurable_const.indicator hKin
    let hbC : ∀ ξ, |c ξ| ≤ 1 := fun ξ => by
      classical
      by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
    let conv (k j : ℕ) (t : ℝ) :=
      affineBesselConvectionL1 (G k j t) (gInv k j t) (w k j t) (w k j t)
    let F (k j : ℕ) (raw : ℝ → Packet) (t : ℝ) :=
      rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q k j t (raw t) - raw t)
    (∀ k j, root k ≤ j → active k j →
      ∃ raw : ℝ → Packet,
        (∀ t, raw t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw t) =
          rootVectorFrequencyMultiplier c hc hbC (conv k j t)) ∧
        MemLp (F k j raw) (4 / 3) (ν k j) ∧ (eLpNorm (F k j raw) (4 / 3) (ν k j)).toReal ≤ C) →
    ∃ (terminal child : ℕ → ℕ) (raw : ℕ → ℝ → Packet) (R : ℕ → Lp Packet (4 / 3) μ),
      StrictMono terminal ∧ (∀ k, root k ≤ terminal k) ∧ (∀ k, stage k ≤ terminal k) ∧
      (∀ k (h : root k ≤ terminal k),
        child k = firstUninsertedRootChild (root k) (active k) (inserted k (terminal k))
          (hMissing k (terminal k) h)) ∧
      (∀ k, terminal k ≤ child k ∧ active k (child k) ∧ child k ∉ inserted k (terminal k)) ∧
      (∀ k t, raw k t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw k t) =
        rootVectorFrequencyMultiplier c hc hbC (conv k (child k) t)) ∧
      (∀ k, (R k : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q k (child k))
          (div_pos (hpositive (child k)) (hpositive (root k))) (A k (child k) t) (hdet k (child k) t)
          (offset k (child k) t) (D k (child k) t) (F k (child k) (raw k) (σ k (child k) t)))) ∧
      (∀ k, ‖R k‖ ≤ (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * C) *
        (q k (child k)) ^ (-s)) ∧
      Tendsto R atTop (𝓝 0) := by
  classical
  intro q σ μ ν c hc hbC conv F hFamily
  obtain ⟨terminal, child, hMono, hRoot, hStage, hChild, hRatio, hLimit⟩ :=
    exists_root_terminal_depths_and_first_uninserted_child hscale hpositive
      root stage active inserted hPrefix hMissing
  have hIndex (k : ℕ) : root k ≤ child k := (hRoot k).trans (hChild k).1
  have hActive (k : ℕ) : active k (child k) := (hChild k).2.1
  have hFind (k : ℕ) (h : root k ≤ terminal k) :
      child k = firstUninsertedRootChild (root k) (active k) (inserted k (terminal k))
        (hMissing k (terminal k) h) := by
    have hFound := Nat.find_spec (hMissing k (terminal k) h)
    unfold firstUninsertedRootChild
    exact le_antisymm ((hChild k).2.2.2 _ hFound.1 hFound.2.1 hFound.2.2)
      (Nat.find_min' (hMissing k (terminal k) h) ⟨hIndex k, hActive k, (hChild k).2.2.1⟩)
  choose raw hRaw hForce hBound using fun k => hFamily k (child k) (hIndex k) (hActive k)
  let U (k : ℕ) := F k (child k) (raw k)
  have hBand (k : ℕ) (t : ℝ) : U k t ∈ packetFourierBand Kout :=
    rootFrequencyProjectedForce_mem_packetFourierBand hpOuter hbOuter hOuter _
  have hq (k : ℕ) : 1 ≤ q k (child k) :=
    (le_add_of_nonneg_left (Nat.cast_nonneg k)).trans (hRatio k)
  obtain ⟨R, hR, hDecay, hTendsto⟩ := exists_tendsto_rootAnnularRawForce_time hs hr hL hKout hFloor
    (fun k => q k (child k)) (fun k => origin k (child k)) hq hLimit a b
    (fun k => A k (child k)) (fun k => hdet k (child k)) (fun k => hAcont k (child k) (hActive k))
    (fun k => offset k (child k)) (fun k => hoffset k (child k) (hActive k))
    (fun k => D k (child k)) (fun k => hDcont k (child k) (hActive k)) U hBand
    (fun k => hA k (child k) (hActive k)) (fun k => hD k (child k) (hActive k)) hForce hBound
  exact ⟨terminal, child, raw, R, hMono, hRoot, hStage, hFind,
    fun k => ⟨(hChild k).1, hActive k, (hChild k).2.2.1⟩, hRaw, hR, hDecay, hTendsto⟩

end NavierStokes
