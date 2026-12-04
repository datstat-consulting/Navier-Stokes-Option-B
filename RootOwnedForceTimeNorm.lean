import RootOwnedCutoffEnergyLimit
import RootAnnularForceTimeRealization

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1900000 in
private theorem memLp_ownedForce_negativeBessel_of_transport
    {K : Set V} {s T L q E C : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) (hC : 0 ≤ C)
    (row : RootOwnedForceEnergyRow K hs T L q E)
    {a b : ℝ} {window : Set ℝ} (hWindow : MeasurableSet window) (hInside : window ⊆ Icc row.left row.right)
    (actual : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let neg := negativeBesselSnapshot (F := C³) s hs
    let σ (t : ℝ) := q ^ 2 * (t - row.origin)
    let μI := (volume : Measure ℝ).restrict (Icc row.left row.right)
    let ν := (volume : Measure ℝ).restrict (Icc (σ row.left) (σ row.right))
    let z (t : ℝ) := neg (row.child t)
    ((∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0) →
      ∃ (B : Packet →L[ℝ] Packet) (R : Lp Packet (4 / 3) μI),
        (∀ᵐ t ∂ν, B (z t) ∈ packetFourierBand K ∧ neg (B (z t)) = z t) ∧
        (R : ℝ → Packet) =ᵐ[μI] (fun t => neg
          (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (row.frame t) (row.det_frame t)
            (row.offset t) (row.coefficient t) (B (z (σ t))))) ∧
        ‖R‖ ≤ C * ‖row.coordinate_memLp.toLp z‖) →
    (∀ᵐ t ∂(μ.restrict window), neg (actual t) = neg (row.pullback (zero_lt_one.trans_le hq) t)) →
    let force (t : ℝ) := neg (window.indicator actual t)
    MemLp force (4 / 3) μ ∧ (eLpNorm force (4 / 3) μ).toReal ≤ C * E := by
  intro μ neg σ μI ν z hTransport hActual force
  let I := Icc row.left row.right
  have hSupport : ∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0 := by
    filter_upwards [row.child_band] with t ht
    have hOff : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (row.child t) : Packet) ξ = 0 := ht
    filter_upwards [represents_negativeBesselSnapshot s hs (row.child t), hOff] with ξ hξ hZero hOut
    change z t ξ = annularSobolevWeight (-s) ξ • (𝓕 (row.child t) : Packet) ξ at hξ
    rw [hξ, hZero hOut]
    exact smul_zero _
  obtain ⟨B, R, hB, hR, hRnorm⟩ := hTransport hSupport
  have hSameChild : ∀ᵐ t ∂ν, B (z t) = row.child t := hB.mono fun t ht =>
    negativeBesselSnapshot_injective s hs ht.2
  have hSameTime : ∀ᵐ t ∂μI, B (z (σ t)) = row.child (σ t) :=
    (quasiMeasurePreserving_parabolicTime_on_Icc (zero_lt_one.trans_le hq)
      row.origin row.left row.right).tendsto_ae.eventually hSameChild
  have hSame : (fun t => R t) =ᵐ[μI] fun t => neg (row.pullback (zero_lt_one.trans_le hq) t) := by
    filter_upwards [hR, hSameTime] with t ht hChild
    exact ht.trans (congrArg (fun x => neg (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (row.frame t)
      (row.det_frame t) (row.offset t) (row.coefficient t) x)) hChild)
  have hμ : μ.restrict window ≤ μI := by
    change ((volume : Measure ℝ).restrict (Ioc a b)).restrict window ≤ (volume : Measure ℝ).restrict I
    rw [Measure.restrict_restrict hWindow]
    exact Measure.restrict_mono (inter_subset_left.trans hInside) le_rfl
  have hActual' : (fun t => neg (actual t)) =ᵐ[μ.restrict window]
      fun t => neg (row.pullback (zero_lt_one.trans_le hq) t) := hActual
  have hMatch : (fun t => R t) =ᵐ[μ.restrict window] fun t => neg (actual t) :=
    (hSame.filter_mono (ae_mono hμ)).trans hActual'.symm
  have hMem : MemLp (fun t => neg (actual t)) (4 / 3) (μ.restrict window) :=
    ((Lp.memLp R).mono_measure hμ).ae_eq hMatch
  have hForce : force = window.indicator (fun t => neg (actual t)) := by
    funext t
    by_cases ht : t ∈ window
    · simp only [force, indicator_of_mem ht]
    · simp only [force, indicator_of_notMem ht, neg]
      exact map_zero (@negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs)
  have hMemForce : MemLp force (4 / 3) μ := by
    rw [hForce]
    exact (memLp_indicator_iff_restrict hWindow).mpr hMem
  refine ⟨hMemForce, ?_⟩
  rw [hForce, eLpNorm_indicator_eq_eLpNorm_restrict hWindow, ← eLpNorm_congr_ae hMatch]
  have hNorm : (eLpNorm (fun t => R t) (4 / 3) (μ.restrict window)).toReal ≤ ‖R‖ := by
    rw [Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp R).eLpNorm_lt_top.ne (eLpNorm_mono_measure _ hμ)
  exact hNorm.trans (hRnorm.trans (mul_le_mul_of_nonneg_left
    (by simpa only [Lp.norm_toLp] using row.coordinate_le) hC))

/-- The owned part of the actual root force has the four-thirds time
    bound of its child row. Its chart, window, and force are those used in
    the signed cutoff energy ledger. -/
theorem memLp_ownedForce_negativeBessel_of_row
    {K : Set V} (hK : IsCompact K) {s T L q E M : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L)
    (row : RootOwnedForceEnergyRow K hs T L q E)
    (hFrame : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc row.left row.right)),
      ‖(row.frame t).symm.toContinuousLinearMap‖ ≤ M)
    {a b : ℝ} {window : Set ℝ} (hWindow : MeasurableSet window) (hInside : window ⊆ Icc row.left row.right)
    (actual : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let neg := negativeBesselSnapshot (F := C³) s hs
    (∀ᵐ t ∂(μ.restrict window), neg (actual t) = neg (row.pullback (zero_lt_one.trans_le hq) t)) →
    let force (t : ℝ) := neg (window.indicator actual t)
    MemLp force (4 / 3) μ ∧ (eLpNorm force (4 / 3) μ).toReal ≤ L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * E := by
  intro μ neg hActual force
  refine memLp_ownedForce_negativeBessel_of_transport hs hq (by positivity : 0 ≤ L * (max 1 M ^ (2 : ℕ)) ^ (s / 2))
    row hWindow hInside actual ?_ hActual
  intro hSupport
  exact exists_rootBandedForce_time_realization_and_bound_ae hs hq hL hK
    row.origin row.left row.right row.frame row.det_frame row.continuous_frame row.offset
    row.continuous_offset row.coefficient row.continuous_coefficient (fun t => neg (row.child t))
    hFrame row.coefficient_le hSupport row.coordinate_memLp

/-- A child force supported in the fixed detecting annulus keeps the full
    parabolic decay on its exact owned root window. -/
theorem memLp_ownedForce_negativeBessel_decay_of_annular_row
    {K : Set V} (hK : IsCompact K) {s r T L q E M : ℝ} (hs : 0 ≤ s) (hr : 0 < r)
    (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖) (hq : 1 ≤ q) (hL : 0 ≤ L)
    (row : RootOwnedForceEnergyRow K hs T L q E)
    (hFrame : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc row.left row.right)),
      ‖(row.frame t).symm.toContinuousLinearMap‖ ≤ M)
    {a b : ℝ} {window : Set ℝ} (hWindow : MeasurableSet window) (hInside : window ⊆ Icc row.left row.right)
    (actual : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let neg := negativeBesselSnapshot (F := C³) s hs
    (∀ᵐ t ∂(μ.restrict window), neg (actual t) = neg (row.pullback (zero_lt_one.trans_le hq) t)) →
    let force (t : ℝ) := neg (window.indicator actual t)
    MemLp force (4 / 3) μ ∧ (eLpNorm force (4 / 3) μ).toReal ≤
      (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * q ^ (-s)) * E := by
  intro μ neg hActual force
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hC : 0 ≤ L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * q ^ (-s) := by positivity
  refine memLp_ownedForce_negativeBessel_of_transport hs hq hC row hWindow hInside actual ?_ hActual
  intro hSupport
  exact exists_rootAnnularForce_time_realization_and_decay_ae hs hr hq₀ hL hK hFloor
    row.origin row.left row.right row.frame row.det_frame row.continuous_frame row.offset
    row.continuous_offset row.coefficient row.continuous_coefficient (fun t => neg (row.child t))
    hFrame row.coefficient_le hSupport row.coordinate_memLp

#print axioms memLp_ownedForce_negativeBessel_of_row
#print axioms memLp_ownedForce_negativeBessel_decay_of_annular_row

end NavierStokes
