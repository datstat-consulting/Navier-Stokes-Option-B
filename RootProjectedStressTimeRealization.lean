import RootProjectedStressTimeBoundary
import RootProjectedStressForce
import RootForcePacketMeasurability
import RootParabolicClockMeasurability

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- A compactly projected weak stress defines a physical force path on
    the child cylinder. Its transported root coordinate has the two
    boundary decay factors in the actual four-thirds time norm. -/
theorem exists_rootProjectedStress_time_realization_and_decay
    {s q M L Gcap : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (S : ℝ → Lp ComplexPressureStress 1 vol) (T : ℝ → Lp ComplexPressureStress 2 vol) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let z (t : ℝ) := cutoffL2 hK.isClosed.measurableSet (affineBesselStressDivergence (G t) s hs (T t))
    let F := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
    let C := Gcap * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    (∀ t ∈ I, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ t ∈ I, ‖D t‖ ≤ L) →
    (∀ t ∈ J, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ t ∈ J, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) →
    ∀ (hS : MemLp S (4 / 3) ν) (hz : MemLp z (4 / 3) ν),
    ∃ u : ℝ → Packet,
      (∀ t, u t ∈ packetFourierBand K ∧ negativeBesselSnapshot s (zero_le_one.trans hs) (u t) = z t) ∧
      let R (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs)
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t) (u (σ t)))
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ (F * q ^ (-(5 / 4) : ℝ) * C) * ‖hS.toLp S‖ +
          (F * 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2))) * ‖hz.toLp z‖ := by
  intro I σ J μ ν z F C hA hD hG hST hS hz
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hs' : 0 ≤ s := zero_le_one.trans hs
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs'
  let u (t : ℝ) := B (z t)
  have hu (t : ℝ) : u t ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs' (u t) = z t := by
    refine hB (z t) ?_
    change ∀ᵐ ξ ∂vol, ξ ∉ K → cutoffL2 hK.isClosed.measurableSet
      (affineBesselStressDivergence (G t) s hs (T t)) ξ = 0
    filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet (affineBesselStressDivergence (G t) s hs (T t))]
      with ξ hξ hξK
    rw [hξ, indicator_of_notMem hξK]
  refine ⟨u, hu, ?_⟩
  have huz : (fun t => negativeBesselSnapshot s hs' (u t)) = z := funext fun t => (hu t).2
  have hchild : AEStronglyMeasurable u ν := B.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable
  have hrootChild : AEStronglyMeasurable (u ∘ σ) μ :=
    aestronglyMeasurable_parabolicTime_on_Icc hq' origin a b hchild
  have hroot := aestronglyMeasurable_negativeBesselSnapshot_rootParabolicForcePacket hq' hs'
    A hdet hAcont offset hoffset D hDcont (u ∘ σ) hrootChild
  obtain ⟨hr, hb⟩ := exists_memLp_rootProjectedStressBoundary_time_decay hs hq hL hGcap hK origin a b
    A hdet offset D G S T u hA hD hG hST (fun t _ => (hu t).2) hS (huz.symm ▸ hz) hroot
  refine ⟨hr, ?_⟩
  simpa only [Lp.norm_toLp, huz, F, C] using hb

end NavierStokes
