import RootAnnularForceTimeRealization
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1100000 in
/-- An actual child force in a fixed annulus has root decay at the
    full order of the negative Bessel coordinate. The realization on
    the root clock uses this physical child force. -/
theorem exists_tendsto_rootAnnularRawForce_time
    {s r M L E : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hfloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n))
    (u : ℕ → ℝ → Packet) (hBand : ∀ n t, u n t ∈ packetFourierBand K) :
    let σ (n : ℕ) (t : ℝ) := (q n) ^ 2 * (t - origin n)
    let J (n : ℕ) := Icc (σ n a) (σ n b)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (J n)
    (∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L) →
    (∀ n, MemLp (u n) (4 / 3) (ν n)) →
    (∀ n, (eLpNorm (u n) (4 / 3) (ν n)).toReal ≤ E) →
    ∃ R : ℕ → Lp Packet (4 / 3) μ,
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (u n (σ n t)))) ∧
      (∀ n, ‖R n‖ ≤
        (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * E) * (q n) ^ (-s)) ∧
      Tendsto R atTop (𝓝 0) := by
  classical
  intro σ J μ ν hA hD hu hEnergy
  let z (n : ℕ) (t : ℝ) := negativeBesselSnapshot s hs.le (u n t)
  have hNorm (n : ℕ) (t : ℝ) : ‖z n t‖ ≤ ‖u n t‖ := by
    rw [← Lp.norm_fourier_eq (u n t)]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [represents_negativeBesselSnapshot s hs.le (u n t)] with ξ hξ
    change ‖z n t ξ‖ ≤ ‖(𝓕 (u n t) : Packet) ξ‖
    have hw : annularSobolevWeight (-s) ξ ≤ 1 := by
      simpa only [annularSobolevWeight_zero] using annularSobolevWeight_mono (neg_nonpos.mpr hs.le) ξ
    rw [show z n t ξ = _ from hξ, norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos (-s) ξ).le]
    exact mul_le_of_le_one_left (norm_nonneg _) hw
  have hz (n : ℕ) : MemLp (z n) (4 / 3) (ν n) :=
    (hu n).of_le ((continuous_negativeBesselSnapshot s hs.le).comp_aestronglyMeasurable
      (hu n).aestronglyMeasurable) (Eventually.of_forall (hNorm n))
  have hZcap (n : ℕ) : ‖(hz n).toLp (z n)‖ ≤ E := by
    have hn : ∀ᵐ t ∂ν n, ‖z n t‖ ≤ ‖u n t‖ := Eventually.of_forall (hNorm n)
    rw [Lp.norm_toLp]
    exact (ENNReal.toReal_mono (hu n).eLpNorm_lt_top.ne (eLpNorm_mono_ae hn)).trans (hEnergy n)
  have hSupport (n : ℕ) : ∀ᵐ t ∂ν n, ∀ᵐ ξ ∂vol, ξ ∉ K → z n t ξ = 0 := by
    refine Eventually.of_forall fun t => ?_
    have hF : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (u n t) : Packet) ξ = 0 := hBand n t
    filter_upwards [represents_negativeBesselSnapshot s hs.le (u n t), hF] with ξ hξ hF hK
    rw [hξ, hF hK, smul_zero]
  let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hOne (n : ℕ) : ∃ R : Lp Packet (4 / 3) μ,
      (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (u n (σ n t)))) ∧
      ‖R‖ ≤ (C * E) * (q n) ^ (-s) := by
    have hqn : 0 < q n := zero_lt_one.trans_le (hq n)
    obtain ⟨Jinv, R, hChild, hR, hRbound⟩ := exists_rootAnnularForce_time_realization_and_decay
      hs.le hr hqn hL hK hfloor (origin n) a b (A n) (hdet n) (hAcont n)
      (offset n) (hoffset n) (D n) (hDcont n) (z n) (hA n) (hD n) (hSupport n) (hz n)
    have hEq : ∀ᵐ t ∂ν n, Jinv (z n t) = u n t :=
      hChild.mono fun _ ht => negativeBesselSnapshot_injective s hs.le ht.2
    have hClock : ∀ᵐ t ∂μ, Jinv (z n (σ n t)) = u n (σ n t) :=
      (quasiMeasurePreserving_parabolicTime_on_Icc hqn (origin n) a b).tendsto_ae.eventually hEq
    refine ⟨R, ?_, ?_⟩
    · filter_upwards [hR, hClock] with t hRt hEq
      rw [hRt, hEq]
    · refine hRbound.trans ((mul_le_mul_of_nonneg_left (hZcap n)
        (mul_nonneg hC (Real.rpow_nonneg hqn.le _))).trans_eq ?_)
      ring
  choose R hRe hRb using hOne
  refine ⟨R, hRe, hRb, ?_⟩
  have hdec := ((tendsto_rpow_neg_atTop hs).comp hlim).const_mul (C * E)
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hdec) (fun n => norm_nonneg _) hRb)

end NavierStokes
