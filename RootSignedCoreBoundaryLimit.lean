import RootCoreResidualSigns
import RootAnnularRawForceLimit
import AffineBesselDirection

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

theorem negativeBesselSnapshot_rootSignedCoreResidual (s : ℝ) (hs : 0 ≤ s) (f : Fin 13 → Packet) :
    negativeBesselSnapshot s hs (rootSignedCoreResidual f) =
      rootSignedCoreResidual (fun i => negativeBesselSnapshot s hs (f i)) :=
  rootSignedCoreResidual_map
    (@negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs).toAddMonoidHom f

set_option maxHeartbeats 1600000 in
/-- One signed terminal force represents the thirteen core sectors after
    pullback. If the individual child forces have their signed equation
    readouts and compact-annulus caps, the whole boundary decays at the
    order of the root Bessel norm. -/
theorem exists_tendsto_rootSignedCoreBoundary_time
    {s r M L : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAc : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDc : ∀ n, Continuous (D n))
    (hA : ∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L)
    (child coord : Fin 13 → ℕ → ℝ → Packet) (cap : Fin 13 → ℝ)
    (hBand : ∀ i n t, child i n t ∈ packetFourierBand K) :
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n a) (σ n b))
    let boundary (n : ℕ) (t : ℝ) := rootSignedCoreResidual (fun i => child i n t)
    (∀ i n, ∀ᵐ t ∂ν n, negativeBesselSnapshot 3 (by norm_num) (child i n t) = coord i n t) →
    (∀ i n, MemLp (child i n) (4 / 3) (ν n)) →
    (∀ i n, (eLpNorm (child i n) (4 / 3) (ν n)).toReal ≤ cap i) →
    (∀ n, ∀ᵐ t ∂ν n, negativeBesselSnapshot 3 (by norm_num) (boundary n t) =
      rootSignedCoreResidual (fun i => coord i n t)) ∧
    ∃ R : ℕ → Lp Packet (4 / 3) μ,
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n)) (A n t) (hdet n t)
          (offset n t) (D n t) (boundary n (σ n t)))) ∧
      (∀ n, ‖R n‖ ≤ (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * ∑ i, cap i) *
        (q n) ^ (-s)) ∧ Tendsto R atTop (𝓝 0) := by
  classical
  intro σ μ ν boundary hRead hMem hCap
  constructor
  · intro n
    filter_upwards [ae_all_iff.mpr (fun i => hRead i n)] with t ht
    rw [show boundary n t = rootSignedCoreResidual (fun i => child i n t) from rfl,
      negativeBesselSnapshot_rootSignedCoreResidual]
    exact congrArg rootSignedCoreResidual (funext ht)
  let f (i : Fin 13) (n : ℕ) (t : ℝ) := rootCoreSignedTerm i (child i n t)
  have hSum (n : ℕ) : boundary n = ∑ i, f i n :=
    funext fun t => (Finset.sum_apply t Finset.univ (fun i => f i n)).symm
  have hFMem (i : Fin 13) (n : ℕ) : MemLp (f i n) (4 / 3) (ν n) := by
    by_cases hi : i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8
    · simpa only [f, rootCoreSignedTerm, if_pos hi] using hMem i n
    · simpa only [f, rootCoreSignedTerm, if_neg hi] using (hMem i n).neg
  have hFNorm (i : Fin 13) (n : ℕ) : eLpNorm (f i n) (4 / 3) (ν n) = eLpNorm (child i n) (4 / 3) (ν n) := by
    by_cases hi : i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8
    · simp only [f, rootCoreSignedTerm, if_pos hi]
    · change eLpNorm (fun t => rootCoreSignedTerm i (child i n t)) _ _ = _
      simp only [rootCoreSignedTerm, if_neg hi]
      change eLpNorm (-(child i n)) (4 / 3) (ν n) = _
      rw [eLpNorm_neg]
  have hTotalBand (n : ℕ) (t : ℝ) : boundary n t ∈ packetFourierBand K := by
    change (∑ i, f i n t) ∈ packetFourierBand K
    apply Submodule.sum_mem
    intro i _
    by_cases hi : i.val = 0 ∨ 5 ≤ i.val ∧ i.val ≤ 8
    · simpa only [f, rootCoreSignedTerm, if_pos hi] using hBand i n t
    · simpa only [f, rootCoreSignedTerm, if_neg hi] using (packetFourierBand K).neg_mem (hBand i n t)
  have hTotalMem (n : ℕ) : MemLp (boundary n) (4 / 3) (ν n) := by
    rw [hSum]
    exact memLp_finset_sum Finset.univ (fun i _ => hFMem i n)
  have hNonneg (i : Fin 13) : 0 ≤ cap i := ENNReal.toReal_nonneg.trans (hCap i 0)
  have hTotalCap (n : ℕ) : (eLpNorm (boundary n) (4 / 3) (ν n)).toReal ≤ ∑ i, cap i := by
    have hBound : eLpNorm (boundary n) (4 / 3) (ν n) ≤ ENNReal.ofReal (∑ i, cap i) := by
      rw [hSum, ENNReal.ofReal_sum_of_nonneg (fun i _ => hNonneg i)]
      refine (eLpNorm_sum_le (fun i _ => (hFMem i n).aestronglyMeasurable)
        ((inferInstance : Fact (1 ≤ (4 / 3 : ℝ≥0∞))).out)).trans ?_
      apply Finset.sum_le_sum
      intro i _
      rw [hFNorm, ← ENNReal.ofReal_toReal (hMem i n).eLpNorm_lt_top.ne]
      exact ENNReal.ofReal_le_ofReal (hCap i n)
    simpa only [ENNReal.toReal_ofReal (Finset.sum_nonneg (fun i _ => hNonneg i))] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hBound
  exact exists_tendsto_rootAnnularRawForce_time hs hr hL hK hFloor q origin hq hlim a b
    A hdet hAc offset hoffset D hDc boundary hTotalBand hA hD hTotalMem hTotalCap

end NavierStokes
