import RootChannelVelocity

/-!
# Fourier tightness of finite root-chart masks

The outer shell projections restrict which tubes can contribute to a
Fourier tail. Bounded relative shell occupation gives a geometric upper
tail, and the common lower collar excludes low frequencies.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

set_option maxHeartbeats 780000 in
/-- Restricting Fourier energy to a measurable region costs only the
    masses of tubes in shells whose outer symbols meet the region. -/
theorem fourier_mass_finiteRootVelocity_le_selected_tubes {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (J : Finset κ) (shell : κ → ι) (T : κ → Set (V × V))
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hS : ∀ i ∈ J, shell i ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂phaseVolume,
      a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z)
    (u : AffinePacketVectorL2) {A : Set V} (hA : MeasurableSet A)
    (selected : ι → Prop) [DecidablePred selected]
    (hs : ∀ j ∈ S, ∀ ξ ∈ A, p j ξ ≠ 0 → selected j) :
    let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
    (∫ ξ in A, ‖(𝓕 W) ξ‖ ^ 2) ≤ ∑ i ∈ J.filter (fun i => selected (shell i)),
      ∫ η in T i, ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i)) (ψ (shell i))
        (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume := by
  classical
  let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
  let b := A.indicator (fun _ => (1 : ℝ))
  let d (j : ι) : ℝ := if selected j then 1 else 0
  have hb₀ (ξ : V) : 0 ≤ b ξ := by by_cases h : ξ ∈ A <;> simp [b, h]
  have hd (j : ι) : 0 ≤ d j := by by_cases h : selected j <;> simp [d, h]
  have hsupp (j : ι) (hj : j ∈ S) (ξ : V) (hpξ : p j ξ ≠ 0) : b ξ ≤ d j := by
    by_cases hξ : ξ ∈ A
    · simp [b, d, hξ, hs j hj ξ hξ hpξ]
    · simpa only [b, indicator_of_notMem hξ] using hd j
  obtain ⟨_, hbound⟩ := weighted_fourier_finiteRootVelocity_le_tubes S J shell T hT hS p hp hb hpartition
    ψ hψ a ha hab ha₀ hcover u b (measurable_const.indicator hA) hb₀ d (fun j _ => hd j) hsupp
  have hInt : (∫ ξ, ‖(b ξ : ℂ) • (𝓕 W) ξ‖ ^ 2) = ∫ ξ in A, ‖(𝓕 W) ξ‖ ^ 2 := by
    rw [← integral_indicator hA]
    apply integral_congr_ae
    refine Eventually.of_forall fun ξ => ?_
    by_cases hξ : ξ ∈ A <;> simp [b, hξ]
  change (∫ ξ in A, ‖(𝓕 W) ξ‖ ^ 2) ≤ _
  rw [← hInt]
  refine hbound.trans_eq ?_
  rw [Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ => by by_cases hi : selected (shell i) <;> simp [d, hi]

set_option maxHeartbeats 950000 in
/-- The finite saturated velocity has a geometric upper Fourier tail and
    vanishes below the common lower collar. The bounds are uniform in the
    number of active vertices. -/
theorem fourier_tails_finiteRootVelocity_of_shellOccupation {ι : Type*} [DecidableEq ι]
    {scale : ℕ → ℝ} {R U L E : ℝ} {n M C K : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hn : FutureMinimum scale n) (hM : ∀ k, shellOccupation scale R n k ≤ M)
    (hU : 0 < U) (hL : 0 ≤ L) (hE : 0 ≤ E)
    (S : Finset ι) (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j)
    (shell : ℕ × Fin C → ι) (T : ℕ × Fin C → Set (V × V))
    (hT : ∀ i ∈ J ×ˢ Finset.univ, MeasurableSet (T i)) (hS : ∀ i ∈ J ×ˢ Finset.univ, shell i ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (lower upper : ι → ℝ) (hsupp : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → lower j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ upper j)
    (hUpper : ∀ i ∈ J ×ˢ Finset.univ, upper (shell i) ≤ U * (scale i.1 / scale n))
    (hLower : ∀ i ∈ J ×ˢ Finset.univ, L * (scale i.1 / scale n) ≤ lower (shell i))
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂phaseVolume,
      a j z ≤ ∑ i ∈ (J ×ˢ Finset.univ).filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z)
    (u : AffinePacketVectorL2)
    (hbudget : ∀ i ∈ J ×ˢ Finset.univ,
      (∫ η in T i, ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i)) (ψ (shell i))
        (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume) ≤ E * (scale n / scale i.1)) :
    let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
    (∫ ξ in {ξ : V | U * R ^ K < ‖ξ‖}, ‖(𝓕 W) ξ‖ ^ 2) ≤
      (C : ℝ) * E * ((M : ℝ) / (1 - R⁻¹)) * (R⁻¹) ^ K ∧
    (∫ ξ in {ξ : V | ‖ξ‖ < L}, ‖(𝓕 W) ξ‖ ^ 2) = 0 := by
  classical
  let cap := U * R ^ K
  let collars := J ×ˢ (Finset.univ : Finset (Fin C))
  let mass (i : ℕ × Fin C) := ∫ η in T i,
    ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i)) (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume
  let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
  have hi : MeasurableSet {ξ : V | cap < ‖ξ‖} := measurableSet_lt measurable_const continuous_norm.measurable
  have hlo : MeasurableSet {ξ : V | ‖ξ‖ < L} := measurableSet_lt continuous_norm.measurable measurable_const
  refine ⟨?_, ?_⟩
  · have hm := fourier_mass_finiteRootVelocity_le_selected_tubes S collars shell T hT hS p hp hb hpartition
      ψ hψ a ha hab ha₀ hcover u hi (fun j => cap < upper j)
      (fun j hj ξ hξ hpξ => hξ.trans_le (hsupp j hj ξ hpξ).2)
    change (∫ ξ in {ξ : V | cap < ‖ξ‖}, ‖(𝓕 W) ξ‖ ^ 2) ≤ ∑ i ∈ collars.filter (fun i => cap < upper (shell i)), mass i at hm
    let Jhigh := J.filter (fun j => R ^ K * scale n ≤ scale j)
    let high := Jhigh ×ˢ (Finset.univ : Finset (Fin C))
    have hsubset : collars.filter (fun i => cap < upper (shell i)) ⊆ high := by
      intro i hi'
      obtain ⟨hic, hiu⟩ := Finset.mem_filter.mp hi'
      have hlt : R ^ K < scale i.1 / scale n := lt_of_mul_lt_mul_left (hiu.trans_le (hUpper i hic)) hU.le
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨(Finset.mem_product.mp hic).1, ((lt_div_iff₀ (hpos n)).mp hlt).le⟩, Finset.mem_univ _⟩
    refine hm.trans ((Finset.sum_le_sum_of_subset_of_nonneg hsubset (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)).trans ?_)
    rw [mul_assoc ((C : ℝ) * E)]
    exact root_collar_mass_le_of_shellOccupation hscale hR hpos hn hM hE Jhigh
      (fun j hj => hJ j (Finset.mem_filter.mp hj).1) (fun j hj => (Finset.mem_filter.mp hj).2) mass
      (fun i hi' => hbudget i (Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hi').1).1, Finset.mem_univ _⟩))
  · have hm := fourier_mass_finiteRootVelocity_le_selected_tubes S collars shell T hT hS p hp hb hpartition
      ψ hψ a ha hab ha₀ hcover u hlo (fun j => lower j < L)
      (fun j hj ξ hξ hpξ => (hsupp j hj ξ hpξ).1.trans_lt hξ)
    have hempty : collars.filter (fun i => lower (shell i) < L) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi'
      have hq : 1 ≤ scale i.1 / scale n := (le_div_iff₀ (hpos n)).mpr
        (by simpa only [one_mul] using hn i.1 (hJ i.1 (Finset.mem_product.mp hi').1))
      exact not_lt_of_ge ((le_mul_of_one_le_right hL hq).trans (hLower i hi'))
    have hm' : (∫ ξ in {ξ : V | ‖ξ‖ < L}, ‖(𝓕 W) ξ‖ ^ 2) ≤ 0 := by
      simpa only [hempty, Finset.sum_empty] using hm
    exact le_antisymm hm' (integral_nonneg fun _ => sq_nonneg _)

/-- The geometric tail estimate gives the compact Fourier-tail input
    for phase-space compactness. -/
theorem fourier_tight_of_geometric_root_tail {A : Set AffinePacketVectorL2} {R U B : ℝ} (hR : 1 < R)
    (hTail : ∀ K : ℕ, ∀ u ∈ A, (∫ ξ in {ξ : V | U * R ^ K < ‖ξ‖}, ‖(𝓕 u) ξ‖ ^ 2) ≤ B * (R⁻¹) ^ K) :
    ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ u ∈ A, (∫ ξ in Kᶜ, ‖(𝓕 u) ξ‖ ^ 2) ≤ ε ^ 2 := by
  intro ε hε
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hlim : Tendsto (fun k : ℕ => B * (R⁻¹) ^ k) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hRpos.le)
      ((inv_lt_one₀ hRpos).mpr hR)).const_mul B
  obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_nhds (sq_pos_of_pos hε))).exists
  refine ⟨Metric.closedBall 0 (U * R ^ k), isCompact_closedBall _ _, fun u hu => ?_⟩
  have he : (Metric.closedBall (0 : V) (U * R ^ k))ᶜ = {ξ : V | U * R ^ k < ‖ξ‖} := by
    ext ξ
    simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le, mem_setOf_eq]
  rw [he]
  exact (hTail k u hu).trans hk.le

end NavierStokes
