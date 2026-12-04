import CompactSupportL2Continuity

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

/-- Joint continuity and a common compact support construct a continuous
    spatial `L²` packet path with the prescribed slices. -/
theorem exists_continuous_packet_of_joint_continuous_compactSupport
    {a b : ℝ} (χ : V → ℝ) (hc : HasCompactSupport χ)
    (field : ℝ × V → C³) (hfield : ContinuousOn field (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ x ∉ tsupport χ, field (t, x) = 0) :
    ∃ v : ℝ → Packet, ContinuousOn v (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ᵐ x ∂vol, v t x = field (t, x) := by
  classical
  have hslice (t : ℝ) (ht : t ∈ Icc a b) : Continuous (fun x => field (t, x)) := by
    apply continuousOn_univ.mp
    exact hfield.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨ht, mem_univ _⟩)
  have hsupport (t : ℝ) (ht : t ∈ Icc a b) : HasCompactSupport (fun x => field (t, x)) := by
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport χ)
    intro x hx
    by_contra hnot
    exact hx (hzero t ht x hnot)
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : MemLp (fun x => field (t, x)) 2 vol :=
    (hslice t ht).memLp_of_hasCompactSupport (hsupport t ht)
  let v (t : ℝ) : Packet := if ht : t ∈ Icc a b then (hmem t ht).toLp (fun x => field (t, x)) else 0
  have hrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ x ∂vol, v t x = field (t, x) := by
    simpa only [v, dif_pos ht] using (hmem t ht).coeFn_toLp
  exact ⟨v, continuousOn_packet_of_joint_continuous_compactSupport χ hc field v hfield hzero hrep, hrep⟩

end NavierStokes
