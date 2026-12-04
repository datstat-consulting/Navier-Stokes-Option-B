import RootProjectedStressForce
import RootForcePacketMeasurability
import RootParabolicClockMeasurability
import RootParabolicTimeNorm

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem exists_rootBandedForce_time_realization_of_slice_bound
    {s q C : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (hC : 0 ≤ C)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D) (z : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    (∀ᵐ t ∂μ, ∀ u ∈ packetFourierBand K,
      ‖negativeBesselSnapshot s hs (rootParabolicForcePacket q hq (A t) (hdet t) (offset t) (D t) u)‖ ≤
        q ^ (3 / 2 : ℝ) * C * ‖negativeBesselSnapshot s hs u‖) →
    (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
    ∀ hz : MemLp z (4 / 3) ν,
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μ),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs
          (rootParabolicForcePacket q hq (A t) (hdet t) (offset t) (D t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖hz.toLp z‖ := by
  intro I σ J μ ν hslice hsupport hz
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs
  let R (t : ℝ) := negativeBesselSnapshot s hs
    (rootParabolicForcePacket q hq (A t) (hdet t) (offset t) (D t) (B (z (σ t))))
  have hchild : ∀ᵐ t ∂ν,
      B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t :=
    hsupport.mono fun t ht => hB (z t) ht
  have hu : AEStronglyMeasurable (fun t => B (z (σ t))) μ :=
    aestronglyMeasurable_parabolicTime_on_Icc hq origin a b
      (B.continuous.comp_aestronglyMeasurable hz.aestronglyMeasurable)
  have hR : AEStronglyMeasurable R μ :=
    aestronglyMeasurable_negativeBesselSnapshot_rootParabolicForcePacket hq hs A hdet hAcont
      offset hoffset D hDcont _ hu
  have hpoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ q ^ (3 / 2 : ℝ) * C * ‖z (σ t)‖ := by
    have hshift := (quasiMeasurePreserving_parabolicTime_on_Icc hq origin a b).tendsto_ae.eventually hchild
    filter_upwards [hshift, hslice] with t ht htSlice
    have hcoord : negativeBesselSnapshot s hs (B (z (σ t))) = z (σ t) := ht.2
    have hbound := htSlice (B (z (σ t))) ht.1
    rw [hcoord] at hbound
    exact hbound
  have hzi := hz.integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
    (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤)
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat] at hzi
  obtain ⟨hz', hRLp, hnorm⟩ := exists_memLp_parabolic_timeNorm_bound_on_Icc
    hq hC origin a b z R hz.aestronglyMeasurable hR hzi hpoint
  exact ⟨B, hRLp.toLp R, hchild, hRLp.coeFn_toLp, by simpa only [Lp.norm_toLp] using hnorm⟩

/-- A weak residual coordinate supported in a compact annulus gives a
    physical force through a single bounded inverse weighting operator.
    The exact force on the root clock decays by the annular scaling factor. -/
theorem exists_rootAnnularForce_time_realization_and_decay_ae
    {s r q M L : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 0 < q) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hfloor : ∀ ξ ∈ K, r ≤ ‖ξ‖) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D) (z : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * q ^ (-s)
    (∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂μ, ‖D t‖ ≤ L) →
    (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
    ∀ hz : MemLp z (4 / 3) ν,
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μ),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs
          (rootParabolicForcePacket q hq (A t) (hdet t) (offset t) (D t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖hz.toLp z‖ := by
  intro I σ J μ ν C hA hD hsupport hz
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine exists_rootBandedForce_time_realization_of_slice_bound hs hq hC hK origin a b
    A hdet hAcont offset hoffset D hDcont z ?_ hsupport hz
  filter_upwards [hA, hD] with t hAt hDt
  intro u hu
  have hband : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 u : Packet) ξ = 0 := by
    have hk : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0 := hu
    exact hk.mono fun ξ hξ hsmall => hξ fun hmem => (hfloor ξ hmem).not_gt hsmall
  have hb := norm_negativeBesselSnapshot_rootParabolicForcePacket hs hr hq
    (A t) (hdet t) (offset t) hAt (D t) u hband
  calc
    _ ≤ q ^ (3 / 2 - s : ℝ) * L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) *
        (1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖negativeBesselSnapshot s hs u‖ := by
      exact hb.trans (by gcongr)
    _ = _ := by rw [sub_eq_add_neg, Real.rpow_add hq]; dsimp only [C]; ring

/-- The parabolic decay for an annular row with pointwise bounded chart
    coefficients. -/
theorem exists_rootAnnularForce_time_realization_and_decay
    {s r q M L : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 0 < q) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hfloor : ∀ ξ ∈ K, r ≤ ‖ξ‖) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D) (z : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * q ^ (-s)
    (∀ t ∈ I, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ t ∈ I, ‖D t‖ ≤ L) →
    (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
    ∀ hz : MemLp z (4 / 3) ν,
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μ),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs
          (rootParabolicForcePacket q hq (A t) (hdet t) (offset t) (D t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖hz.toLp z‖ := by
  intro I σ J μ ν C hA hD hSupport hz
  have hI : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem measurableSet_Icc
  exact exists_rootAnnularForce_time_realization_and_decay_ae hs hr hq hL hK hfloor origin a b
    A hdet hAcont offset hoffset D hDcont z (hI.mono hA) (hI.mono hD) hSupport hz

/-- On a future-minimum root, a compactly supported residual coordinate
    can be transported in the four-thirds norm with no lower frequency
    cutoff. Coefficient bounds are taken on the actual owned time measure. -/
theorem exists_rootBandedForce_time_realization_and_bound_ae
    {s q M L : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D) (z : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
    (∀ᵐ t ∂μ, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂μ, ‖D t‖ ≤ L) →
    (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
    ∀ hz : MemLp z (4 / 3) ν,
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μ),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs
          (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖hz.toLp z‖ := by
  intro I σ J μ ν C hA hD hsupport hz
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine exists_rootBandedForce_time_realization_of_slice_bound hs (zero_lt_one.trans_le hq) hC hK
    origin a b A hdet hAcont offset hoffset D hDcont z ?_ hsupport hz
  filter_upwards [hA, hD] with t hAt hDt
  intro u _
  have hb := norm_negativeBesselSnapshot_rootParabolicForcePacket_contraction hs hq
    (A t) (hdet t) (offset t) hAt (D t) u
  calc
    _ ≤ q ^ (3 / 2 : ℝ) * L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * ‖negativeBesselSnapshot s hs u‖ := by
      exact hb.trans (by gcongr)
    _ = _ := by dsimp only [C]; ring

/-- The uniform parabolic coordinate bound for pointwise bounded frames
    and coefficients. -/
theorem exists_rootBandedForce_time_realization_and_bound
    {s q M L : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hAcont : Continuous (fun t => (A t).toContinuousLinearMap))
    (offset : ℝ → V) (hoffset : Continuous offset)
    (D : ℝ → C³ →L[ℂ] C³) (hDcont : Continuous D) (z : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let C := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
    (∀ t ∈ I, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ t ∈ I, ‖D t‖ ≤ L) →
    (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
    ∀ hz : MemLp z (4 / 3) ν,
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μ),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ negativeBesselSnapshot s hs (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μ] (fun t => negativeBesselSnapshot s hs
          (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖hz.toLp z‖ := by
  intro I σ J μ ν C hA hD hSupport hz
  have hI : ∀ᵐ t ∂μ, t ∈ I := ae_restrict_mem measurableSet_Icc
  exact exists_rootBandedForce_time_realization_and_bound_ae hs hq hL hK origin a b
    A hdet hAcont offset hoffset D hDcont z
    (hI.mono hA) (hI.mono hD) hSupport hz

#print axioms exists_rootBandedForce_time_realization_and_bound_ae
#print axioms exists_rootAnnularForce_time_realization_and_decay_ae

end NavierStokes
