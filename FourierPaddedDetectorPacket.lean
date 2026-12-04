import FourierUnionChargedPacket

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Membership in both Fourier bands is membership in their intersection. -/
theorem packetFourierBand_inter_mem {A B : Set V} {u : Packet}
    (huA : u ∈ packetFourierBand A) (huB : u ∈ packetFourierBand B) :
    u ∈ packetFourierBand (A ∩ B) := by
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ A → (𝓕 u : Packet) ξ = 0 at huA
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ B → (𝓕 u : Packet) ξ = 0 at huB
  change ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ A ∩ B → (𝓕 u : Packet) ξ = 0
  filter_upwards [huA, huB] with ξ hA hB hout
  by_cases hξ : ξ ∈ A
  · exact hB (fun hξB => hout ⟨hξ, hξB⟩)
  · exact hA hξ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- A charged off-band detector with a sufficiently accurate padded-band
    approximation yields a charged unit packet in the padded band outside
    the original band. -/
theorem exists_boundedBand_offBand_charged_packet
    {K J : Set V} (hK : IsCompact K) (hJ : MeasurableSet J) (hKJ : K ⊆ J)
    (u d d₀ : Packet) {η E D ε : ℝ} (hη : 0 < η) (hE : 0 ≤ E)
    (hD : 0 < D) (hd₀ : d₀ ∈ packetFourierBand J)
    (hdnorm : ‖d₀‖ ≤ D) (happrox : ‖d - d₀‖ ≤ ε) :
    letI : CompleteSpace (packetFourierBand K) :=
      (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
    let P := (packetFourierBand K).starProjection
    ‖u - P u‖ ≤ E → E * ε ≤ η / 2 →
    η ≤ |⟪u - P u, d⟫_ℝ| →
      ∃ ψ : Packet, ‖ψ‖ = 1 ∧ ψ ∈ packetFourierBand (J ∩ Kᶜ) ∧
        η / (4 * D) ≤ |⟪u, ψ⟫_ℝ| := by
  letI : CompleteSpace (packetFourierBand K) :=
    (isClosed_packetFourierBand hK.isClosed.measurableSet).completeSpace_coe
  letI : CompleteSpace (packetFourierBand (J ∩ Kᶜ)) :=
    (isClosed_packetFourierBand (hJ.inter hK.isClosed.measurableSet.compl)).completeSpace_coe
  intro P hu hsmall hcharge
  let v := d₀ - P d₀
  have hPv : P d₀ ∈ packetFourierBand J :=
    packetFourierBand_mono hKJ ((packetFourierBand K).starProjection_apply_mem d₀)
  have hvJ : v ∈ packetFourierBand J := (packetFourierBand J).sub_mem hd₀ hPv
  have hvK : v ∈ packetFourierBand Kᶜ := packetFourierBand_projection_complement_support_measurable hK.isClosed.measurableSet d₀
  have hv : v ∈ packetFourierBand (J ∩ Kᶜ) := packetFourierBand_inter_mem hvJ hvK
  have hvnorm : ‖v‖ ≤ 2 * D := by
    have hproj : ‖P d₀‖ ≤ D := ((packetFourierBand K).norm_starProjection_apply_le d₀).trans hdnorm
    exact (norm_sub_le d₀ (P d₀)).trans (by linarith)
  have herror : |⟪u - P u, d - d₀⟫_ℝ| ≤ η / 2 := by
    calc
      _ ≤ ‖u - P u‖ * ‖d - d₀‖ := abs_real_inner_le_norm _ _
      _ ≤ E * ε := mul_le_mul hu happrox (norm_nonneg _) hE
      _ ≤ η / 2 := hsmall
  have hself : P.adjoint = P := (packetFourierBand K).starProjection_isSymmetric.clm_adjoint_eq
  have hpair : ⟪u - P u, d₀⟫_ℝ = ⟪u, v⟫_ℝ := by
    have hadj := ContinuousLinearMap.adjoint_inner_right P u d₀
    rw [hself] at hadj
    dsimp only [v]
    rw [inner_sub_left, inner_sub_right]
    linarith only [hadj]
  have hres : η / 2 ≤ |⟪u, v⟫_ℝ| := by
    have heq : ⟪u - P u, d⟫_ℝ = ⟪u, v⟫_ℝ + ⟪u - P u, d - d₀⟫_ℝ := by
      rw [← hpair, ← inner_add_right]
      congr 1
      abel
    rw [heq] at hcharge
    have htri := abs_add_le ⟪u, v⟫_ℝ ⟪u - P u, d - d₀⟫_ℝ
    linarith
  have hvfixed : (packetFourierBand (J ∩ Kᶜ)).starProjection v = v :=
    (Submodule.starProjection_eq_self_iff).2 hv
  obtain ⟨ψ, hψ, hψfixed, hψcharge⟩ := exists_fixed_unit_packet_of_charged_pairing
    (by positivity : 0 < η / 2) (by positivity : 0 < 2 * D)
    (packetFourierBand (J ∩ Kᶜ)).starProjection u v hvfixed hvnorm hres
  refine ⟨ψ, hψ, (Submodule.starProjection_eq_self_iff).1 hψfixed, ?_⟩
  convert hψcharge using 1; ring

end NavierStokes
