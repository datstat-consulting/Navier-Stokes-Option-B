import RootActiveWindowMixedConvection
import RootAnnularRawForceLimit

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

set_option maxHeartbeats 1500000 in
/-- Root-clock decay of the three actual positive mixed convection
    terms. The child family supplies their fixed-collar realizations
    and child time caps. The same relative scales apply to each sector
    and to their sum. -/
theorem exists_tendsto_rootCoreMixedConvection_of_childFamily
    {s r M L : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {Kin Kout : Set V} (hKin : MeasurableSet Kin) (hKout : IsCompact Kout)
    (hFloor : ∀ ξ ∈ Kout, r ≤ ‖ξ‖)
    {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
    (hOuter : ∀ ξ ∉ Kout, pOuter ξ = 0)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n))
    (hA : ∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L)
    (Q : ℕ → ℝ → Packet →+ Packet) (v : ℕ → ℝ → Packet) (J : ℕ → Set ℝ)
    (gInv : ℕ → ℝ → C³ →L[ℂ] C³) (G : ℕ → ℝ → C³ ≃L[ℂ] C³) (C : Fin 3 → ℝ) :
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n a) (σ n b))
    let W (n : ℕ) := (J n).indicator (fun t => Q n t (v n t))
    let Z (n : ℕ) := (J n).indicator (fun t => v n t - Q n t (v n t))
    let pair (i : Fin 3) (n : ℕ) := rootMixedConvectionInputs (W n) (Z n) i
    let conv (i : Fin 3) (n : ℕ) (t : ℝ) :=
      affineBesselConvectionL1 (G n t) (gInv n t) ((pair i n).1 t) ((pair i n).2 t)
    let c := Kin.indicator (fun _ => (1 : ℝ))
    let hc : Measurable c := measurable_const.indicator hKin
    let hbC : ∀ ξ, |c ξ| ≤ 1 := fun ξ => by
      classical
      by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
    let F (n : ℕ) (raw : ℝ → Packet) (t : ℝ) :=
      rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q n t (raw t))
    (∀ i n, ∃ raw : ℝ → Packet,
      (∀ t, raw t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw t) =
        rootVectorFrequencyMultiplier c hc hbC (conv i n t)) ∧
      MemLp (F n raw) (4 / 3) (ν n) ∧ (eLpNorm (F n raw) (4 / 3) (ν n)).toReal ≤ C i) →
    ∃ (raw : Fin 3 → ℕ → ℝ → Packet) (R : Fin 3 → ℕ → Lp Packet (4 / 3) μ),
      let scale := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
      (∀ i n t, raw i n t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw i n t) =
        rootVectorFrequencyMultiplier c hc hbC (conv i n t)) ∧
      (∀ i n, (R i n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (F n (raw i n) (σ n t)))) ∧
      (∀ i n, ‖R i n‖ ≤ (scale * C i) * (q n) ^ (-s)) ∧
      (∀ i, Tendsto (R i) atTop (𝓝 0)) ∧
      (∀ n, ‖∑ i, R i n‖ ≤ (scale * ∑ i, C i) * (q n) ^ (-s)) ∧
      Tendsto (fun n => ∑ i, R i n) atTop (𝓝 0) := by
  classical
  intro σ μ ν W Z pair conv c hc hbC F hFamily
  choose raw hRaw hMem hNorm using hFamily
  let scale := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
  have hSector (i : Fin 3) : ∃ R : ℕ → Lp Packet (4 / 3) μ,
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (F n (raw i n) (σ n t)))) ∧
      (∀ n, ‖R n‖ ≤ (scale * C i) * (q n) ^ (-s)) ∧ Tendsto R atTop (𝓝 0) := by
    let u (n : ℕ) := F n (raw i n)
    have hBand (n : ℕ) (t : ℝ) : u n t ∈ packetFourierBand Kout :=
      rootFrequencyProjectedForce_mem_packetFourierBand hpOuter hbOuter hOuter _
    exact exists_tendsto_rootAnnularRawForce_time hs hr hL hKout hFloor q origin hq hlim a b
      A hdet hAcont offset hoffset D hDcont u hBand hA hD (hMem i) (hNorm i)
  choose R hR hDecay hTendsto using hSector
  refine ⟨raw, R, hRaw, hR, hDecay, hTendsto, ?_, ?_⟩
  · intro n
    calc
      _ ≤ ∑ i, ‖R i n‖ := norm_sum_le _ _
      _ ≤ ∑ i, (scale * C i) * (q n) ^ (-s) := Finset.sum_le_sum fun i _ => hDecay i n
      _ = _ := by simp only [← Finset.sum_mul, ← Finset.mul_sum, scale]
  · simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hTendsto i)

end NavierStokes
