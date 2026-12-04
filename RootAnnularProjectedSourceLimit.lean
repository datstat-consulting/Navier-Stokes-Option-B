import RootAnnularForceTimeRealization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1900000 in
/-- The projected low, high, shell and pressure source coordinates on
    the child clock all have exact physical representatives on the same
    annulus. The bound uses their given negative-order time caps. -/
theorem exists_tendsto_rootAnnularProjectedSource_time
    {ι : Type*} [Fintype ι] {s r M L : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (p : 𝓢(V, ℂ)) (hOff : ∀ ξ ∉ K, p ξ = 0)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAc : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDc : ∀ n, Continuous (D n))
    (hA : ∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L)
    (source : ι → ℕ → ℝ → Packet) (cap : ι → ℝ) :
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n a) (σ n b))
    let z (i : ι) (n : ℕ) (t : ℝ) := schwartzCutoffL2 p (source i n t)
    (∀ i n, MemLp (z i n) (4 / 3) (ν n)) →
    (∀ i n, (eLpNorm (z i n) (4 / 3) (ν n)).toReal ≤ cap i) →
    ∃ (B : Packet →L[ℝ] Packet) (R : ι → ℕ → Lp Packet (4 / 3) μ),
      let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
      (∀ i n t, B (z i n t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs.le (B (z i n t)) = z i n t) ∧
      (∀ i n, (R i n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (B (z i n (σ n t))))) ∧
      (∀ i n, ‖R i n‖ ≤ (C * cap i) * (q n) ^ (-s)) ∧
      (∀ i, Tendsto (R i) atTop (𝓝 0)) ∧ Tendsto (fun n => ∑ i, R i n) atTop (𝓝 0) := by
  classical
  intro σ μ ν z hMem hCap
  let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hSupport (i : ι) (n : ℕ) (t : ℝ) : ∀ᵐ ξ ∂vol, ξ ∉ K → z i n t ξ = 0 := by
    filter_upwards [coeFn_schwartzCutoffL2 p (source i n t)] with ξ hξ hOutside
    rw [show z i n t ξ = p ξ • source i n t ξ from hξ, hOff ξ hOutside, zero_smul]
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs.le
  have hRaw (i : ι) (n : ℕ) (t : ℝ) := hB (z i n t) (hSupport i n t)
  have hOne (i : ι) (n : ℕ) : ∃ R : Lp Packet (4 / 3) μ,
      (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (B (z i n (σ n t))))) ∧
      ‖R‖ ≤ (C * cap i) * (q n) ^ (-s) := by
    have hqn : 0 < q n := zero_lt_one.trans_le (hq n)
    obtain ⟨Jinv, R, hChild, hR, hRbound⟩ := exists_rootAnnularForce_time_realization_and_decay
      hs.le hr hqn hL hK hFloor (origin n) a b (A n) (hdet n) (hAc n) (offset n) (hoffset n)
      (D n) (hDc n) (z i n) (hA n) (hD n) (Eventually.of_forall (hSupport i n)) (hMem i n)
    have hEq : ∀ᵐ t ∂ν n, Jinv (z i n t) = B (z i n t) := hChild.mono fun t h =>
      negativeBesselSnapshot_injective s hs.le (h.2.trans (hRaw i n t).2.symm)
    have hClock : ∀ᵐ t ∂μ, Jinv (z i n (σ n t)) = B (z i n (σ n t)) :=
      (quasiMeasurePreserving_parabolicTime_on_Icc hqn (origin n) a b).tendsto_ae.eventually hEq
    refine ⟨R, ?_, ?_⟩
    · filter_upwards [hR, hClock] with t hRt he
      rw [hRt, he]
    · have hNorm : ‖(hMem i n).toLp (z i n)‖ ≤ cap i := by simpa only [Lp.norm_toLp] using hCap i n
      refine hRbound.trans ((mul_le_mul_of_nonneg_left hNorm
        (mul_nonneg hC (Real.rpow_nonneg hqn.le _))).trans_eq ?_)
      ring
  choose R hR hBound using hOne
  have hTendsto (i : ι) : Tendsto (R i) atTop (𝓝 0) := by
    have hdec := ((tendsto_rpow_neg_atTop hs).comp hlim).const_mul (C * cap i)
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa only [mul_zero] using hdec) (fun n => norm_nonneg _) (hBound i))
  refine ⟨B, R, hRaw, hR, hBound, hTendsto, ?_⟩
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hTendsto i)

end NavierStokes
