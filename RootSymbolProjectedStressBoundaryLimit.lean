import RootProjectedStressBoundaryLimit
import RootSymbolProjectedStressTime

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

set_option maxHeartbeats 1000000 in
/-- Uniform bounds on the child stresses and selected symbol coordinates
    give strong convergence to zero on the fixed root interval. Each
    child path uses one inverse for its common compact Fourier support. -/
theorem exists_tendsto_rootSymbolProjectedStress_time_realization
    {s M L Gcap Sbound Zbound : ℝ} (hs : 1 ≤ s) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop)
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n)) (a b : ℝ)
    (p : ℕ → ℝ → V → ℝ) (hp : ∀ n, Measurable (Function.uncurry (p n)))
    (hb : ∀ n t ξ, |p n t ξ| ≤ 1) (hSupport : ∀ n t ξ, ξ ∉ K n → p n t ξ = 0)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n))
    (G : ℕ → ℝ → C³ ≃L[ℂ] C³)
    (S : ℕ → ℝ → Lp ComplexPressureStress 1 vol) (T : ℕ → ℝ → Lp ComplexPressureStress 2 vol) :
    let hpSlice (n : ℕ) (t : ℝ) : Measurable (p n t) :=
      (hp n).comp (measurable_const.prodMk measurable_id)
    let I := Icc a b
    let σ (n : ℕ) (t : ℝ) := (q n) ^ 2 * (t - origin n)
    let J (n : ℕ) := Icc (σ n a) (σ n b)
    let μ := (volume : Measure ℝ).restrict I
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (J n)
    let z (n : ℕ) (t : ℝ) := rootVectorFrequencyMultiplier (p n t) (hpSlice n t) (hb n t)
      (affineBesselStressDivergence (G n t) s hs (T n t))
    (∀ n t, t ∈ I → ‖(A n t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ n t, t ∈ I → ‖D n t‖ ≤ L) →
    (∀ n t, t ∈ J n → ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ n t, t ∈ J n → (S n t : V → ComplexPressureStress) =ᵐ[vol] (T n t : V → ComplexPressureStress)) →
    ∀ (hS : ∀ n, MemLp (S n) (4 / 3) (ν n)) (hz : ∀ n, MemLp (z n) (4 / 3) (ν n)),
      (∀ n, ‖(hS n).toLp (S n)‖ ≤ Sbound) → (∀ n, ‖(hz n).toLp (z n)‖ ≤ Zbound) →
      ∃ (B : ℕ → (Packet →L[ℝ] Packet)) (R : ℕ → Lp Packet (4 / 3) μ),
        let u (n : ℕ) (t : ℝ) := B n (z n t)
        (∀ n t, u n t ∈ packetFourierBand (K n) ∧
          negativeBesselSnapshot s (zero_le_one.trans hs) (u n t) = z n t) ∧
        (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s (zero_le_one.trans hs)
          (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
            (A n t) (hdet n t) (offset n t) (D n t) (u n (σ n t)))) ∧
        Tendsto R atTop (𝓝 0) := by
  classical
  intro hpSlice I σ J μ ν z hA hD hG hST hS hz hSbound hZbound
  let F := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
  let C := Gcap * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
  let P (n : ℕ) (B : Packet →L[ℝ] Packet) (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs)
    (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
      (A n t) (hdet n t) (offset n t) (D n t) (B (z n (σ n t))))
  have hseq (n : ℕ) : ∃ B : Packet →L[ℝ] Packet,
      (∀ t, B (z n t) ∈ packetFourierBand (K n) ∧
        negativeBesselSnapshot s (zero_le_one.trans hs) (B (z n t)) = z n t) ∧
      ∃ hR : MemLp (P n B) (4 / 3) μ,
        ‖hR.toLp (P n B)‖ ≤ (F * (q n) ^ (-(5 / 4) : ℝ) * C) * ‖(hS n).toLp (S n)‖ +
          (F * 2 ^ (s / 2 : ℝ) * (q n) ^ (-(s / 2))) * ‖(hz n).toLp (z n)‖ :=
    exists_rootSymbolProjectedStress_time_realization_and_decay hs (hq n) hL hGcap (hK n) (origin n) a b
      (p n) (hp n) (hb n) (hSupport n)
      (A n) (hdet n) (hAcont n) (offset n) (hoffset n) (D n) (hDcont n) (G n) (S n) (T n)
      (hA n) (hD n) (hG n) (hST n) (hS n) (hz n)
  choose B hB using hseq
  choose hR hbound using fun n => (hB n).2
  let R (n : ℕ) : Lp Packet (4 / 3) μ := (hR n).toLp (P n (B n))
  refine ⟨B, R, fun n => (hB n).1, fun n => (hR n).coeFn_toLp, ?_⟩
  let C₁ := F * C * Sbound
  let C₂ := F * 2 ^ (s / 2 : ℝ) * Zbound
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hupper (n : ℕ) : ‖R n‖ ≤ C₁ * (q n) ^ (-(5 / 4) : ℝ) + C₂ * (q n) ^ (-(s / 2)) := by
    have hq₀ : 0 ≤ q n := zero_le_one.trans (hq n)
    calc
      _ ≤ _ := hbound n
      _ ≤ (F * (q n) ^ (-(5 / 4) : ℝ) * C) * Sbound +
          (F * 2 ^ (s / 2 : ℝ) * (q n) ^ (-(s / 2))) * Zbound :=
        add_le_add (mul_le_mul_of_nonneg_left (hSbound n) (by positivity))
          (mul_le_mul_of_nonneg_left (hZbound n) (by positivity))
      _ = _ := by dsimp only [C₁, C₂]; ring
  exact tendsto_zero_of_parabolic_boundary_norm_le hq hlim (zero_lt_one.trans_le hs) hupper

end NavierStokes
