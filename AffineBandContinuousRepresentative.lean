import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

/-- A continuous representative of a compact-band packet is the smooth
    representative at every point. -/
theorem continuous_representative_of_compact_packetBand_smooth
    {K : Set V} (hK : IsCompact K) {u : Packet} (hu : u ∈ packetFourierBand K)
    {F : V → C³} (hF : Continuous F) (hrep : F =ᵐ[vol] (u : V → C³)) :
    ContDiff ℝ ∞ F := by
  obtain ⟨G, hG, hGrep⟩ := packetFourierBand_compact_exists_smoothRepresentative hK hu
  have heq : F = G := (hF.ae_eq_iff_eq vol hG.continuous).mp (hrep.trans hGrep.symm)
  rw [heq]
  exact hG

/-- A jointly continuous compact-band trajectory has smooth spatial
    slices, including its endpoint slices. -/
theorem continuous_compactBand_trajectory_spatial_smooth
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (u : ℝ → Packet) (F : V × ℝ → C³)
    (hF : ContinuousOn F (univ ×ˢ Icc a b))
    (hu : ∀ t ∈ Icc a b, u t ∈ packetFourierBand K)
    (hrep : ∀ t ∈ Icc a b, (fun y => F (y, t)) =ᵐ[vol] (u t : V → C³)) :
    ∀ t ∈ Icc a b, ContDiff ℝ ∞ (fun y => F (y, t)) := by
  intro t ht
  have hslice : Continuous (fun y => F (y, t)) := by
    apply continuousOn_univ.mp
    exact hF.comp (continuous_id.prodMk continuous_const).continuousOn (fun y hy => ⟨mem_univ _, ht⟩)
  exact continuous_representative_of_compact_packetBand_smooth hK (hu t ht) hslice (hrep t ht)

end NavierStokes
