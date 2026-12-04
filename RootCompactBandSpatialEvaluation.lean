import AffineBandContinuumTest
import AffineBandContinuousRepresentative
import AffinePacketRepresentativeDerivative

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

/-- Physical point evaluation of a packet through its compact Fourier band. -/
noncomputable def bandSpatialValue (K : Set V) (hK : IsCompact K) (u : Packet) (x : V) : C³ :=
  bandReconstruction K hK x (𝓕 u)

/-- The physical evaluation of a band packet is smooth in space. -/
theorem contDiff_bandSpatialValue {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) : ContDiff ℝ ∞ (bandSpatialValue K hK u) :=
  continuous_representative_of_compact_packetBand_smooth hK hu
    (continuous_bandReconstruction hK (𝓕 u)) (ae_bandReconstruction_fourier_eq hK u hu)

/-- The spatial derivative of a compact-band packet is jointly continuous
    in the packet and the spatial evaluation point. -/
theorem continuousOn_bandSpatialDerivative {K : Set V} (hK : IsCompact K) :
    ContinuousOn (fun q : Packet × V => fderiv ℝ (bandSpatialValue K hK q.1) q.2)
      ((packetFourierBand K : Set Packet) ×ˢ univ) := by
  obtain ⟨r₀, hBall₀⟩ := (Metric.isBounded_iff_subset_closedBall (0 : V)).mp hK.isBounded
  let r := max r₀ 0
  have hr : 0 ≤ r := le_max_right _ _
  have hBall : K ⊆ Metric.closedBall (0 : V) r :=
    hBall₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let C : ℝ≥0 := ⟨(2 * Real.pi) * r * Real.sqrt (vol (Metric.closedBall 0 r)).toReal, by positivity⟩
  let D (q : Packet × V) := fderiv ℝ (bandSpatialValue K hK q.1) q.2
  refine continuousOn_prod_of_continuousOn_lipschitzOnWith D C ?_ ?_
  · intro u hu
    exact ((contDiff_bandSpatialValue hK hu).continuous_fderiv (by simp)).continuousOn
  · intro x _
    refine LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_
    have hdiff : bandSpatialValue K hK (u - v) =
        fun y => bandSpatialValue K hK u y - bandSpatialValue K hK v y := by
      funext y
      unfold bandSpatialValue
      rw [show (𝓕 (u - v) : Packet) = (𝓕 u : Packet) - 𝓕 v from
        map_sub (Lp.fourierTransformₗᵢ V C³) u v, map_sub]
    have hfd := fderiv_fun_sub ((contDiff_bandSpatialValue hK hu).differentiable (by simp) x)
      ((contDiff_bandSpatialValue hK hv).differentiable (by simp) x)
    have huv := (packetFourierBand K).sub_mem hu hv
    change dist (D (u, x)) (D (v, x)) ≤ (C : ℝ) * dist u v
    rw [dist_eq_norm, dist_eq_norm]
    change ‖fderiv ℝ (bandSpatialValue K hK u) x - fderiv ℝ (bandSpatialValue K hK v) x‖ ≤ _
    rw [← hfd, ← hdiff]
    exact norm_fderiv_continuous_packetRepresentative_le hr hBall huv
      (continuous_bandReconstruction hK (𝓕 (u - v))) (ae_bandReconstruction_fourier_eq hK (u - v) huv) x

end NavierStokes
