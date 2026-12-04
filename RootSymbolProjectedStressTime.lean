import RootSymbolProjectedStressForce
import RootForcePacketMeasurability
import RootParabolicClockMeasurability
import RootParabolicTimeTwoTerms

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 900000 in
/-- A moving symbol with common compact support determines one raw force
    path through a fixed inverse weighting operator. Its transported
    coordinate satisfies the two boundary estimates on the root interval. -/
theorem exists_rootSymbolProjectedStress_time_realization_and_decay
    {s q M L Gcap : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (p : ℝ → V → ℝ) (hp : Measurable (Function.uncurry p))
    (hb : ∀ t ξ, |p t ξ| ≤ 1) (hSupport : ∀ t ξ, ξ ∉ K → p t ξ = 0)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (S : ℝ → Lp ComplexPressureStress 1 vol) (T : ℝ → Lp ComplexPressureStress 2 vol) :
    let hpSlice (t : ℝ) : Measurable (p t) := hp.comp (measurable_const.prodMk measurable_id)
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let z (t : ℝ) :=
      rootVectorFrequencyMultiplier (p t) (hpSlice t) (hb t) (affineBesselStressDivergence (G t) s hs (T t))
    let F := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
    let C := Gcap * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    (∀ t ∈ I, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ t ∈ I, ‖D t‖ ≤ L) →
    (∀ t ∈ J, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ t ∈ J, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) →
    ∀ (hS : MemLp S (4 / 3) ν) (hz : MemLp z (4 / 3) ν),
    ∃ B : Packet →L[ℝ] Packet,
      let u (t : ℝ) := B (z t)
      (∀ t, u t ∈ packetFourierBand K ∧ negativeBesselSnapshot s (zero_le_one.trans hs) (u t) = z t) ∧
      let R (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t) (u (σ t)))
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ (F * q ^ (-(5 / 4) : ℝ) * C) * ‖hS.toLp S‖ +
          (F * 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2))) * ‖hz.toLp z‖ := by
  intro hpSlice I σ J μ ν z F C hA hD hG hST hS hz
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hs' : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs'
  let u (t : ℝ) := B (z t)
  have hu (t : ℝ) : u t ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs' (u t) = z t := by
    refine hB (z t) ?_
    let w := affineBesselStressDivergence (G t) s hs (T t)
    have hξ := coeFn_rootVectorFrequencyMultiplier (hpSlice t) (hb t) w
    filter_upwards [hξ] with ξ hξ hOutside
    change rootVectorFrequencyMultiplier (p t) (hpSlice t) (hb t) w ξ = 0
    rw [hξ, hSupport t ξ hOutside, Complex.ofReal_zero, zero_smul]
  refine ⟨B, hu, ?_⟩
  intro R
  have hchild : AEStronglyMeasurable u ν := B.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hrootChild : AEStronglyMeasurable (u ∘ σ) μ :=
    aestronglyMeasurable_parabolicTime_on_Icc hq' origin a b hchild
  have hroot : AEStronglyMeasurable R μ :=
    aestronglyMeasurable_negativeBesselSnapshot_rootParabolicForcePacket hq' hs'
      A hdet hAcont offset hoffset D hDcont (u ∘ σ) hrootChild
  let F1 := F * q ^ (-(5 / 4) : ℝ) * C
  let F2 := F * 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2))
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF1 : 0 ≤ F1 := by dsimp only [F1]; positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2]; positivity
  have hpoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ q ^ (3 / 2 : ℝ) * (F1 * ‖S (σ t)‖ + F2 * ‖z (σ t)‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with t ht
    have hσt : σ t ∈ J :=
      ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 origin) (sq_nonneg q),
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 origin) (sq_nonneg q)⟩
    let C' := (‖(G (σ t)).symm.toContinuousLinearMap‖ * ‖(G (σ t)).toContinuousLinearMap‖) *
      (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    have hC' : C' ≤ C := mul_le_mul_of_nonneg_right (hG (σ t) hσt) (by positivity)
    have hdom : ∀ᵐ ξ ∂vol, ‖negativeBesselSnapshot s hs' (u (σ t)) ξ‖ ≤
        ‖affineBesselStressDivergence (G (σ t)) s hs (T (σ t)) ξ‖ := by
      rw [(hu (σ t)).2]
      exact ae_norm_rootVectorFrequencyMultiplier_le (hpSlice (σ t)) (hb (σ t)) _
    have hslice := norm_rootParabolicForcePacket_decay_of_dominated_projected_stress hs hq
      (A t) (hdet t) (offset t) (hA t ht) (D t) (G (σ t)) (S (σ t)) (T (σ t))
      (hST (σ t) hσt) (u (σ t)) hdom
    change ‖R t‖ ≤ (‖D t‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
      (q ^ (-(5 / 4) : ℝ) * (C' * ‖S (σ t)‖) +
        2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖negativeBesselSnapshot s hs' (u (σ t))‖) at hslice
    rw [(hu (σ t)).2] at hslice
    calc
      _ ≤ _ := hslice
      _ ≤ F * q ^ (3 / 2 : ℝ) *
          (q ^ (-(5 / 4) : ℝ) * (C * ‖S (σ t)‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z (σ t)‖) := by
        dsimp only [F]
        gcongr
        exact hD t ht
      _ = _ := by dsimp only [F1, F2]; ring
  exact exists_memLp_parabolic_timeNorm_two_terms_bound_on_Icc hq' hF1 hF2 origin a b S z R hS hz hroot hpoint

end NavierStokes
