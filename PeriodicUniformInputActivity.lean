import PeriodicAffineUniformMovingCharge
import OwnershipPacketParents

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- All input packets mentioned by a finite spatial source registry. -/
noncomputable def ownershipInputUniverse (J : Finset OwnershipSpatialSourceIndex) : Finset OwnershipInputPacketIndex := by
  classical
  exact (J.image Prod.fst) ∪ (J.image Prod.snd)

set_option maxHeartbeats 3000000 in
/-- A fixed spatial list and a uniform time horizon give a single positive
    activity level for every charged packet bundle drawn from that list. -/
theorem SolvesOn.uniform_ownership_input_activity
    {T ν r horizon d E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hh : horizon < T) (hd : 0 < d) (hE : 0 < E)
    (J : Finset OwnershipSpatialSourceIndex)
    (hcap : ∀ t ∈ Icc r horizon, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) :
    let P := ownershipInputUniverse J
    let level := d / (4 * Real.sqrt (max 1 (horizon - r)))
    0 < level ∧
      ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ horizon →
      ∀ K : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ K, z.2 ∈ J) →
      d ^ 2 ≤ ∑ z ∈ K, ‖∫ t in Ioc a q,
        ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 →
      ∃ t ∈ Ioo a q, level ≤ hu.ownershipInputClusterPower P t := by
  classical
  intro P level
  have hD : 0 < max 1 (horizon - r) := zero_lt_one.trans_le (le_max_left _ _)
  have hsqrt : 0 < Real.sqrt (max 1 (horizon - r)) := Real.sqrt_pos.2 hD
  have hlevel : 0 < level := div_pos hd (mul_pos (by norm_num) hsqrt)
  refine ⟨hlevel, ?_⟩
  intro a q hra haq hqh K hK hmass
  have hS (z : OwnershipInteractionPacketIndex) (hz : z ∈ K) : z.2.1 ∈ P ∧ z.2.2 ∈ P :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hK z hz)),
      Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hK z hz))⟩
  have hcap' (t : ℝ) (ht : t ∈ Icc a q) : cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E :=
    hcap t ⟨hra.trans ht.1, ht.2.trans hqh⟩
  obtain ⟨t, ht, hactivity⟩ := hu.exists_earlier_ownership_input_cluster (hr.trans hra) haq
    (hqh.trans_lt hh) hd hE K P hS hcap' hmass
  have hgap : 0 < d ^ 2 / (4 * E ^ 2) := by positivity
  have htq : t < q := ht.2.trans_lt (sub_lt_self q hgap)
  have hlen : q - a ≤ max 1 (horizon - r) :=
    (by linarith : q - a ≤ horizon - r).trans (le_max_right _ _)
  have hsqrt' : Real.sqrt (q - a) ≤ Real.sqrt (max 1 (horizon - r)) := Real.sqrt_le_sqrt hlen
  have hsqrtpos : 0 < Real.sqrt (q - a) := Real.sqrt_pos.2 (sub_pos.2 haq)
  have hcompare : level ≤ d / (4 * Real.sqrt (q - a)) := by
    change d / (4 * Real.sqrt (max 1 (horizon - r))) ≤ _
    exact div_le_div_of_nonneg_left hd.le (mul_pos (by norm_num) hsqrtpos) (mul_le_mul_of_nonneg_left hsqrt' (by norm_num))
  exact ⟨t, ⟨ht.1, htq⟩, hcompare.trans hactivity⟩

end NavierStokes
