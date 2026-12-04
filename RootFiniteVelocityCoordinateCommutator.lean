import RootChannelMaskBand
import RootChannelMovingMaskMeasurability
import RootFiniteMaskContraction
import RootPressureFreeStressActiveWindow
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1550000 in
/-- The outer shell bands give a common coordinate lift for the masked
velocity. The input coordinate is supplied separately for the other
order of composition in the commutator. -/
theorem exists_memLp_finiteRootVelocityCoordinateCommutator_of_activeWindow {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ))
    (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    {F : Set V} (hF : IsCompact F) (hOff : ∀ j ∈ S, ∀ ξ ∉ F, p j ξ = 0) (s : ℝ) :
    ∃ C ≥ (0 : ℝ), ∃ L : Packet →L[ℝ] Packet,
      ‖L‖ ≤ C ∧ (∀ v ∈ packetFourierBand F, RepresentsFourierSobolev s v (L v)) ∧
      ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (_ : MeasurableSet J)
        (P : Packet →L[ℝ] Packet)
        (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
        (_ : ∀ j ∈ S, Measurable (fun z : ℝ × (V × V) => a z.1 j z.2))
        {E Eₛ M : ℝ} (_ : 0 ≤ E) (_ : 0 ≤ Eₛ) (_ : 0 ≤ M)
        (G : ℝ → Packet →L[ℝ] Packet) (_ : AEStronglyMeasurable G (μ.restrict J))
        (_ : ∀ᵐ t ∂μ.restrict J, ‖G t‖ ≤ M)
        (u z : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J))
        (_ : AEStronglyMeasurable z (μ.restrict J))
        (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖z t‖ ≤ Eₛ),
        let Q (t : ℝ) := finiteRootVelocity S p hp hb ψ hψ (a t) (ha t) (hab t)
        let R := J.indicator (fun t => P (G t (L (Q t (u t))) - Q t (G t (z t))))
        (∀ t, RepresentsFourierSobolev s (Q t (u t)) (L (Q t (u t)))) ∧
        MemLp R (4 / 3) μ ∧
        (eLpNorm R (4 / 3) μ).toReal ≤ (‖P‖ * (M * (C * E + Eₛ))) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  obtain ⟨C, hC, L, hL, hLrep⟩ := exists_packetFourierBand_sobolevOperator hF s
  refine ⟨C, hC, L, hL, hLrep, ?_⟩
  intro μ _ J hJ P a ha hab hJoint E Eₛ M hE hEₛ hM G hG hGb u z hu hz hU hZ Q R
  let W (t : ℝ) := Q t (u t)
  let T (t : ℝ) := G t (L (W t))
  let Z (t : ℝ) := G t (z t)
  let R₀ (t : ℝ) := P (T t - Q t (Z t))
  let cap := ‖P‖ * (M * (C * E + Eₛ))
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hW : AEStronglyMeasurable W (μ.restrict J) :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask S p hp hb ψ hψ a hJoint ha hab hu
  have hT : AEStronglyMeasurable T (μ.restrict J) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (hG.prodMk (L.continuous.comp_aestronglyMeasurable hW))
  have hZmeas : AEStronglyMeasurable Z (μ.restrict J) :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable (hG.prodMk hz)
  have hQZ : AEStronglyMeasurable (fun t => Q t (Z t)) (μ.restrict J) :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask S p hp hb ψ hψ a hJoint ha hab hZmeas
  have hR₀ : AEStronglyMeasurable R₀ (μ.restrict J) :=
    P.continuous.comp_aestronglyMeasurable (hT.sub hQZ)
  have hR : AEStronglyMeasurable R μ := (aestronglyMeasurable_indicator_iff hJ).2 hR₀
  have hQnorm (t : ℝ) (v : Packet) : ‖Q t v‖ ≤ ‖v‖ :=
    norm_finiteRootVelocity_signed_le S p hp hb hpartition ψ hψ (a t) (ha t) (hab t) v
  have hR₀cap : ∀ᵐ t ∂μ.restrict J, ‖R₀ t‖ ≤ cap := by
    filter_upwards [hGb, hU, hZ] with t htG htU htZ
    have hTcap : ‖T t‖ ≤ M * (C * E) := ((G t).le_of_opNorm_le htG (L (W t))).trans
      (mul_le_mul_of_nonneg_left ((L.le_of_opNorm_le hL (W t)).trans
        (mul_le_mul_of_nonneg_left ((hQnorm t (u t)).trans htU) hC)) hM)
    have hZcap : ‖Q t (Z t)‖ ≤ M * Eₛ := (hQnorm t (Z t)).trans
      (((G t).le_of_opNorm_le htG (z t)).trans (mul_le_mul_of_nonneg_left htZ hM))
    calc
      ‖R₀ t‖ ≤ ‖P‖ * (‖T t‖ + ‖Q t (Z t)‖) := (P.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg P))
      _ ≤ ‖P‖ * (M * (C * E) + M * Eₛ) := mul_le_mul_of_nonneg_left
        (add_le_add hTcap hZcap) (norm_nonneg P)
      _ = cap := by dsimp [cap]; ring
  have hPoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ J.indicator (fun _ => cap) t := by
    filter_upwards [(ae_restrict_iff' hJ).mp hR₀cap] with t ht
    change ‖J.indicator R₀ t‖ ≤ J.indicator (fun _ => cap) t
    by_cases htJ : t ∈ J
    · simpa only [indicator_of_mem htJ] using ht htJ
    · rw [indicator_of_notMem htJ, indicator_of_notMem htJ, norm_zero]
  have hLp : MemLp R (4 / 3) μ := MemLp.of_bound hR cap <| hPoint.mono fun t ht => by
    by_cases htJ : t ∈ J
    · simpa only [indicator_of_mem htJ] using ht
    · exact (ht.trans_eq (indicator_of_notMem htJ _)).trans hcap
  have hRep (t : ℝ) : RepresentsFourierSobolev s (W t) (L (W t)) := hLrep _
    (finiteRootVelocity_mem_packetFourierBand S p hp hb ψ hψ (a t) (ha t) (hab t) hOff (u t))
  exact ⟨hRep, hLp, by simpa only [Lp.norm_toLp, cap] using
    norm_toLp_fourThirds_le_of_supportedCap hJ hLp hcap hPoint⟩

end NavierStokes
