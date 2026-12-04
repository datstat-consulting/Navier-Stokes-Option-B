import PeriodicRecurrentMaskEndpoints
import PeriodicUnmarkedRegistry

/-!
# Source crossings forced by a recurrent mask

The same static mask appears in the reset bound, terminal retention, and
periodic energy balance. If their normalized error and tolerance budget is
smaller than the endpoint gap, a cell of the actual transition registry
crosses its threshold and supplies an earlier physical input cluster.
-/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "CellLabel" => Bool × (WaveVector × WaveVector × WaveVector)

private theorem zero_notMem_registrySection (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (N : ℕ) :
    (0 : WaveVector) ∉ E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ)) := by
  intro hz
  rcases Finset.mem_union.mp hz with hz | hz
  · exact hE₀ hz
  · obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hz
    exact periodicDyadicBandModes_zero_notMem (k : ℤ) hk

private theorem pairedMask_endpoint_gap_le_of_balance {ν r s work error : ℝ} (hν : 0 ≤ ν) (hrs : r ≤ s)
    (a : Phase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1)
    (E : Finset WaveVector) (F : Fin 3 → ℝ → PeriodicSignalL2) :
    let Q := periodicDyadicAmbientAntiWick a ha ha₁
    let D := periodicSpectralDerivative E
    let e (t : ℝ) := ∑ i : Fin 3, (⟪Q (F i t), F i t⟫_ℂ).re
    ((∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 +
      ν / 2 * (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re))) + work ≤ error) →
    (e s - e r) / 2 + work ≤ error := by
  intro Q D e hbalance
  let diss (i : Fin 3) := ν / 2 *
    (∫ t in r..s, ∑ j : Fin 3, (⟪Q (D j (F i t)), D j (F i t)⟫_ℂ).re)
  have hdiss (i : Fin 3) : 0 ≤ diss i := by
    apply mul_nonneg (div_nonneg hν (by norm_num))
    apply intervalIntegral.integral_nonneg_of_forall hrs
    intro t
    exact Finset.sum_nonneg fun j _ =>
      periodicDyadicAmbientAntiWick_derivative_quadratic_nonneg a ha ha₁ ha₀ E j (F i t)
  have hsplit :
      (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 + diss i)) =
        (e s - e r) / 2 + ∑ i : Fin 3, diss i := by
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div]
    dsimp only [e]
    ring
  change (∑ i : Fin 3, ((⟪Q (F i s), F i s⟫_ℂ).re / 2 - (⟪Q (F i r), F i r⟫_ℂ).re / 2 + diss i)) +
    work ≤ error at hbalance
  rw [hsplit] at hbalance
  linarith only [hbalance, Finset.sum_nonneg (fun i _ => hdiss i) (s := Finset.univ)]

/-- The width and the common cell tolerance can be fixed before the hull
    is chosen. Increasing the amplitude past the retention threshold then
    makes the remaining terms fit the normalized budget. -/
theorem exists_pairedSoftUnion_registry_budget {m : ℕ} (hm : 0 < m)
    {length energy B Cdiff Cᵢ Cₒ Cₗ cIn cOut absorb scale gap ε : ℝ}
    (hLength : 0 ≤ length) (hEnergy : 0 ≤ energy) (hB : 0 ≤ B) (hCₗ : 0 ≤ Cₗ)
    (hcOut : 0 < cOut) (hscale : 0 < scale) (hε : scale * ε < gap) :
    ∃ L ≥ (1 : ℝ), absorb ≤ L ∧
      ∀ N : ℕ, ∃ τ > (0 : ℝ),
        ∃ A₀ ≥ (0 : ℝ), ∀ A' ≥ A₀,
        scale * (((108 * B * Cdiff ^ 2) / L ^ m) * (energy / 2) +
          length * (Cᵢ * Real.exp (-(A' * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A')) + Cₗ / L ^ m) +
          ε + ∑ _ ∈ periodicTransitionLabels L N, τ) < gap := by
  let δ := (gap / scale - ε) / 4
  have hδ : 0 < δ := div_pos (sub_pos.mpr ((lt_div_iff₀ hscale).mpr (by simpa only [mul_comm ε] using hε)))
    (by norm_num)
  let D := (108 * B * Cdiff ^ 2) * (energy / 2) + length * Cₗ
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let L := max 1 (max absorb (D / δ + 1))
  have hL : 1 ≤ L := le_max_left _ _
  have hLpos := zero_lt_one.trans_le hL
  have hlarge : D / δ < L := (lt_add_one _).trans_le ((le_max_right _ _).trans (le_max_right _ _))
  have hpoly : D / L ^ m < δ := by
    have hp : L ≤ L ^ m := by
      simpa only [pow_one] using pow_le_pow_right₀ hL (Nat.succ_le_iff.mpr hm)
    calc
      _ ≤ D / L := div_le_div_of_nonneg_left hD hLpos hp
      _ < δ := (div_lt_iff₀ hLpos).mpr (by
        rw [mul_comm δ L]
        exact (div_lt_iff₀ hδ).mp hlarge)
  have hdecay (slope coefficient : ℝ) (hslope : 0 < slope) :
      Tendsto (fun a : ℝ => coefficient * Real.exp (-(a * slope))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun a : ℝ => a * slope) atTop atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [eventually_ge_atTop (b / slope)] with a ha
      exact (div_le_iff₀ hslope).mp ha
    simpa only [Function.comp_apply, mul_zero] using (Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin).const_mul coefficient
  have hinner := (tendsto_order.mp (hdecay (Real.exp (-cIn)) (length * Cᵢ) (Real.exp_pos _))).2 δ hδ
  have houter := (tendsto_order.mp (hdecay cOut (length * Cₒ) hcOut)).2 δ hδ
  refine ⟨L, hL, (le_max_left _ _).trans (le_max_right _ _), fun N => ?_⟩
  let J := periodicTransitionLabels L N
  let τ₀ := δ / ((J.card : ℝ) + 1)
  have hτ₀ : 0 < τ₀ := div_pos hδ (by positivity)
  have hτ : (∑ _ ∈ J, τ₀) ≤ δ := by
    rw [Finset.sum_const, nsmul_eq_mul]
    calc
      _ ≤ ((J.card : ℝ) + 1) * τ₀ :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hτ₀.le
      _ = _ := by dsimp only [τ₀]; field_simp
  obtain ⟨A₀, hA₀⟩ := eventually_atTop.mp (hinner.and houter)
  refine ⟨τ₀, hτ₀, max 0 A₀, le_max_left _ _, fun A' hAA => ?_⟩
  obtain ⟨hi, ho⟩ := hA₀ A' ((le_max_right 0 A₀).trans hAA)
  rw [mul_comm scale]
  refine (lt_div_iff₀ hscale).mp ?_
  change ((108 * B * Cdiff ^ 2) / L ^ m) * (energy / 2) +
      length * (Cᵢ * Real.exp (-(A' * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A')) + Cₗ / L ^ m) +
      ε + ∑ _ ∈ J, τ₀ < gap / scale
  rw [show ((108 * B * Cdiff ^ 2) / L ^ m) * (energy / 2) +
      length * (Cᵢ * Real.exp (-(A' * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A')) + Cₗ / L ^ m) =
      D / L ^ m + (length * Cᵢ) * Real.exp (-(A' * Real.exp (-cIn))) +
        (length * Cₒ) * Real.exp (-(A' * cOut)) by
    rw [mul_comm A' cOut]
    dsimp only [D]
    ring]
  change D / L ^ m + (length * Cᵢ) * Real.exp (-(A' * Real.exp (-cIn))) +
    (length * Cₒ) * Real.exp (-(A' * cOut)) + ε + ∑ _ ∈ J, τ₀ < gap / scale
  linarith only [hpoly, hi, ho, hτ, show 4 * δ = gap / scale - ε by dsimp only [δ]; ring]

set_option maxHeartbeats 1200000 in
/-- A positive endpoint gap determines the width, tolerance, and finite
    input-crossing records before the hull is chosen. Every extension meeting
    the geometric bounds produces an interior crossing. Its input cluster
    consists of unmarked labels whenever the marked inputs meet the
    prescribed deficit bound. -/
theorem FourierFrontierInterval.exists_pairedSoftUnion_first_registry_parent
    {ι : Type*} {T ν : ℝ} {u : Velocity} {base : Space}
    (w : FourierFrontierInterval (T := T) (ν := ν) u base)
    {u₀ : Space → Space} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hu₀ : SmoothPeriodicSolenoidal u₀) (hmean : spatialMean u₀ = 0)
    {r M R scale reset : ℝ} (hr : r ∈ Ico 0 T) (hrs : r < w.paid.right)
    (hR : 0 < R) (hscale : 0 < scale) (hband : w.paid.scale ≤ R * scale)
    (hfloor : 4 * M ≤ w.parameter ^ 3)
    (hreset : scale * highVelocityEnergy (fun x => u (x, r)) M ≤ reset)
    (hgap : reset < fourierFrontierEnergy ν / R / 4) (m : ℕ) (hm : 0 < m) :
    let s := w.paid.right
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ w.output, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      ∃ N : ℕ,
      ∀ {B J cIn cOut : ℝ}, 0 ≤ B → 0 ≤ J → 0 < cOut →
      ∃ L ≥ (1 : ℝ), ∃ τ > (0 : ℝ), ∃ deficit > (0 : ℝ), ∃ frontier > (0 : ℝ),
      ∃ packets : Finset OwnershipSpatialSourceIndex,
      let U := ownershipRegistryInputLabels packets
      ∃ records : Finset (Finset OwnershipInputPacketIndex × ℝ), records.card ≤ 2 ^ U.card ∧
      (∀ x ∈ records, x.1 ⊆ U ∧ x.2 ∈ Ioc r s ∧ hu.ownershipInputClusterPower x.1 x.2 = frontier ∧
        ∀ t ∈ Ico r x.2, hu.ownershipInputClusterPower x.1 t < frontier) ∧
      ∀ (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ),
      (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
      ∃ A₀ : ℝ, ∃ hA₀ : 0 ≤ A₀, ∀ (A' : ℝ) (hA' : A₀ ≤ A'),
      ∀ (K' : Finset ℤ), K ⊆ K' → (∀ k ∈ K', M ≤ periodicDyadicScale k) →
      ∀ (H' : ℤ → Finset ι), (∀ k ∈ K, H k ⊆ H' k) →
      ∀ (E : Finset WaveVector), w.output ⊆ E → ∀ hE₀ : (0 : WaveVector) ∉ E,
      (∀ n, -n ∈ E ↔ n ∈ E) → (∀ k ∈ K', periodicDyadicBandModes k ⊆ E) →
      (∀ k ∈ K', ∀ h ∈ H' k, ∀ q : WaveVector, ContDiff ℝ ∞ (fun x : Space => ρ k h (torusPoint x, q))) →
      (∀ k ∈ K', ∀ h ∈ H' k, ∀ (j : Fin 3) (q : WaveVector) (x : Space),
        |fderiv ℝ (fun y : Space => ρ k h (torusPoint y, q)) x (basis j)| ≤ B * periodicDyadicScale k) →
      (∀ k ∈ K', ∀ z w, periodicPacketDistance (periodicDyadicScale k) z w < L →
        ∀ h ∈ H' k, ρ k h w - ρ k h z ≤ J * L) →
      ∀ {count : ℕ}, (∀ k ∈ K', ((H' k).product (Finset.univ : Finset Bool)).card ≤ count) →
      ∀ (hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j)) (core exterior : Set Phase)
      (hcore : MeasurableSet core) (hexterior : MeasurableSet exterior),
      (∀ z ∈ core, ∀ y : Phase, z.1 ≤ y.1 + 1 → y.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z y < L → y.1 ∈ K' ∧ ∃ i ∈ H' y.1, ∃ b : Bool,
          ρ y.1 i (y.2.1, if b then -y.2.2 else y.2.2) ≤ cIn * L) →
      (∀ z ∈ exterior, ∀ y : Phase, z.1 ≤ y.1 + 1 → y.1 ≤ z.1 + 1 →
        periodicDyadicPhaseDistance z y < L → y.1 ∈ K' → ∀ i ∈ H' y.1, ∀ b : Bool,
          cOut * A' + Real.log (2 + A' * (count : ℝ)) ≤ ρ y.1 i (y.2.1, if b then -y.2.2 else y.2.2) / L) →
      let a := periodicPairedSoftUnionMask K' H' ρ A' L
      let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
      let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA₀.trans hA')
      let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let Ereg := E ∪ (Finset.range N).biUnion (fun k => periodicDyadicBandModes (k : ℤ))
      let Ereg₀ := zero_notMem_registrySection E hE₀ N
      let f (t : ℝ) := periodicSolenoidalSectionSignal Ereg Ereg₀ (c t)
      let v (t : ℝ) := periodicLerayLocalizedSectionSignal Ereg Ereg₀ a ha ha₁ (c t)
      let cap := 1 + ∑ n ∈ Ereg, frequencyMagnitude n
      ∃ S ⊆ Finset.range N,
        let run := periodicTransitionCellRun r L S f v core exterior hcore hexterior
        ∃ i ∈ periodicTransitionLabels L N, ∃ q ∈ Ioo r s, |run i q| = τ ∧
          (∀ j ∈ periodicTransitionLabels L N, ∀ t ∈ Ico r q, |run j t| < τ) ∧
          PeriodicRegistryInputParent hu Ereg cap r q τ ∧
          ∀ (marked : Finset OwnershipInputPacketIndex),
          (∀ j ∈ marked, j ∈ U →
            let f := periodicSolenoidalSectionSignal Ereg Ereg₀
              (ownershipInverseGradientPacket (retainedRegistryInputModes N Ereg) j)
            16 * (∑ i : Fin 3, ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (f i) z‖ ^ 2
              ∂periodicMultiscaleMeasure) ≤ deficit ^ 2) →
          ∃ P ⊆ U, P.Nonempty ∧
            (∀ z ∈ P, z ∉ marked ∧ (ownershipInputPacketModes z ∩ retainedRegistryInputModes N Ereg).Nonempty) ∧
            (frontier ≤ hu.ownershipInputClusterPower P r ∨ ∃ t ∈ Ioo r q, (P, t) ∈ records) := by
  intro s
  have hs : s < T := w.paid.rightLtTerminal
  obtain ⟨K, hK, hcover, hmask⟩ := w.exists_pairedSoftUnion_endpoint_bounds hu hν hr hR hscale hband hfloor hreset
  obtain ⟨A₀, _, Cdiff, _, Cᵢ, _, Cₒ, _, Cₗ, hCₗ, henergy⟩ :=
    hu.integral_pairedSoftUnion_energy_le_registry (ι := ι) hν hu₀ hmean hr.1 hrs.le hs m
  let gap := (fourierFrontierEnergy ν / R / 4 - reset) / 2
  let ε := gap / (2 * scale)
  have hgap₀ : 0 < gap := div_pos (sub_pos.mpr hgap) (by norm_num)
  have hε : 0 < ε := div_pos hgap₀ (by positivity)
  have hεgap : scale * ε < gap := by
    rw [show scale * ε = gap / 2 by dsimp only [ε]; field_simp [hscale.ne']]
    exact half_lt_self hgap₀
  obtain ⟨N, henergy⟩ := henergy ε hε
  refine ⟨K, hK, hcover, N, ?_⟩
  intro B J cIn cOut hB hJ hcOut
  let absorb := 6 * B * (36 * (Real.sqrt (Real.exp J) * A₀) ^ 2 + 1)
  obtain ⟨L, hL, habsorb, hbudget⟩ := exists_pairedSoftUnion_registry_budget hm
    (length := s - r) (energy := cellEnergy base u₀) (B := B) (Cdiff := Cdiff)
    (Cᵢ := Cᵢ) (Cₒ := Cₒ) (Cₗ := Cₗ) (cIn := cIn) (absorb := absorb)
    (sub_nonneg.mpr hrs.le) (cellEnergy_nonneg base u₀) hB hCₗ hcOut hscale hεgap
  obtain ⟨τ, hτ, Aenergy, _, hbudget⟩ := hbudget N
  obtain ⟨deficit, hdeficit, frontier, hfrontier, packets, records, hcard, hrecs, hrecord⟩ :=
    hu.exists_lowMixedRegistry_energy_excess_unmarked_crossing_registry hν.le hr.1 hrs hs hτ N
  refine ⟨L, hL, τ, hτ, deficit, hdeficit, frontier, hfrontier, packets, records, hcard, hrecs, ?_⟩
  intro H ρ hρ hH
  obtain ⟨A, hA, hmask⟩ := hmask H ρ L hρ hH
  refine ⟨max A Aenergy, hA.trans (le_max_left _ _), ?_⟩
  intro A' hA' K' hKK hK'M H' hHH E hSE hE₀ hER hEK hsmooth hgrad hvar
    count hcount hρ' core exterior hcore hexterior hinner houter a ha ha₁ c Ereg Ereg₀ f v cap
  have hA₀' := (hA.trans (le_max_left A Aenergy)).trans hA'
  obtain ⟨S, hS, hbalance⟩ :=
    henergy hA₀' hL hB hJ habsorb K' E hE₀ hER hEK H' ρ hsmooth hgrad hvar hcount hρ'
      core exterior hcore hexterior hinner houter base Ereg₀
  obtain ⟨hresetQ, hterminalQ⟩ := hmask K' hKK hK'M H' hHH hρ' A' ((le_max_left _ _).trans hA') E hSE hE₀
  let F (i : Fin 3) (t : ℝ) := periodicModeSynthesis E (fun n => c t n i)
  let Q := periodicDyadicAmbientAntiWick a ha ha₁
  let e (t : ℝ) := ∑ i : Fin 3, (⟪Q (F i t), F i t⟫_ℂ).re
  let work := ∫ t in r..s, periodicMixedTransitionSum (L := L) S (f t) (v t) core exterior hcore hexterior
  let error := ((108 * B * Cdiff ^ 2) / L ^ m) * (cellEnergy base u₀ / 2) +
    (s - r) * (Cᵢ * Real.exp (-(A' * Real.exp (-cIn))) + Cₒ * Real.exp (-(cOut * A')) + Cₗ / L ^ m) + ε
  have ha₀ (z : Phase) : 0 ≤ a z := (periodicPairedSoftUnionMask_bounds K' H' ρ (L := L) hA₀' z).1
  have hgap : (e s - e r) / 2 + work ≤ error :=
    pairedMask_endpoint_gap_le_of_balance hν.le hrs.le a ha ha₀ ha₁ E F hbalance
  have hreset' : scale * e r ≤ reset := hresetQ
  have hterm' : fourierFrontierEnergy ν / R / 4 ≤ scale * e s := hterminalQ
  have hcap : 0 < cap := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun n _ => frequencyMagnitude_nonneg n)
  have hRband (n : WaveVector) (hn : n ∈ Ereg) : frequencyMagnitude n ≤ cap :=
    (Finset.single_le_sum (fun j _ => frequencyMagnitude_nonneg j) hn).trans (le_add_of_nonneg_left zero_le_one)
  have hexcess : error + (∑ _ ∈ periodicTransitionLabels L N, τ) < (e s - e r) / 2 := by
    apply (mul_lt_mul_iff_of_pos_left hscale).mp
    refine (hbudget A' ((le_max_right _ _).trans hA')).trans_le ?_
    dsimp only [gap]
    linarith only [hreset', hterm']
  refine ⟨S, hS, ?_⟩
  have hKE (k : ℤ) (hk : k ∈ K') : periodicDyadicBandModes k ⊆ Ereg := fun n hn =>
    Finset.mem_union_left _ (hEK k hk hn)
  have hNS (k : ℕ) (hk : k ∈ S) : k < N := Finset.mem_range.mp (hS hk)
  have hSEreg (k : ℕ) (hk : k ∈ S) : periodicDyadicBandModes (k : ℤ) ⊆ Ereg := fun n hn =>
    Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, hS hk, hn⟩)
  have haK (k : ℤ) (hk : k ∉ K') (z : PacketPoint) : a (k, z) = 0 := by
    simp only [a, periodicPairedSoftUnionMask, periodicSoftUnionMask, if_neg hk]
  obtain ⟨i, hi, q, hq, hhit, hfirst, hinput⟩ := hrecord K' S hNS Ereg Ereg₀ hKE hSEreg a ha ha₁ haK
    (zero_le_one.trans hL) core exterior hcore hexterior (fun _ => τ) (fun _ _ => le_rfl) hgap hexcess
  refine ⟨i, hi, q, hq, hhit, hfirst, ?_, hinput⟩
  let cell := periodicTransitionCell L core exterior hcore hexterior i
  exact hu.mixedRegistry_charge_earlier_velocity_parent hr.1 hq.1 (hq.2.trans hs) hcap hτ S Ereg Ereg₀
    hRband a ha ha₁ i.1 (fun k l m => (cell k l m).indicator (fun _ => 1))
    (fun k l m => measurable_const.indicator (measurableSet_periodicTransitionCell L core exterior hcore hexterior i k l m))
    (fun k l m z => by
      classical
      change ‖(cell k l m).indicator (fun _ => (1 : ℂ)) z‖ ≤ 1
      rw [Set.indicator_apply]
      split <;> simp) hhit.ge

end NavierStokes
