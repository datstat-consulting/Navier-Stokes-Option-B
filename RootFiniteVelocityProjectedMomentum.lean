import RootFiniteVelocityMaterialCommutator
import RootFiniteVelocityCoordinateCommutator
import RootAnnularCollarDrift
import AffineBandGeneratorBounds
import AffineProjectedBesselDiffusion

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol
local notation "Field" => 𝓢(V, C³)
private noncomputable abbrev phaseVolume := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVolume

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

theorem continuous_affinePhysicalMetricDiffusion {T : Type*} [TopologicalSpace T]
    {A : T → V ≃L[ℝ] V} (hA : Continuous fun t => (A t).symm.toContinuousLinearMap) :
    Continuous (fun t => affinePhysicalMetricDiffusion (A t)) := by
  let P := @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  change Continuous (fun t => P.comp (affineBesselMetricDiffusion 1 le_rfl (A t)))
  exact continuous_const.clm_comp (continuous_affineBesselMetricDiffusion le_rfl hA)

theorem norm_affinePhysicalMetricDiffusion_le (A : V ≃L[ℝ] V) :
    ‖affinePhysicalMetricDiffusion A‖ ≤ (2 * Real.pi) ^ 2 * (3 * ‖A.symm.toContinuousLinearMap‖ ^ 2) := by
  let P := @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  let D := affineBesselMetricDiffusion 1 le_rfl A
  have hP : ‖P‖ ≤ 1 :=
    @norm_physicalFourierSobolevCLM_le_one C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  change ‖P.comp D‖ ≤ _
  exact (P.opNorm_comp_le D).trans
    ((mul_le_of_le_one_left (norm_nonneg D) hP).trans (norm_affineBesselMetricDiffusion_le le_rfl A))

/-- The signed ledger's negative-order readout can follow a fixed projection
without increasing its operator bound. -/
theorem norm_negativeBesselSnapshotCLM_comp_projected_le
    (s : ℝ) (hs : 0 ≤ s) (P : Packet →L[ℝ] Packet) :
    ‖((@negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs).comp P)‖ ≤ ‖P‖ := by
  let J := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  have hJ : ‖J‖ ≤ 1 :=
    @norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  exact (J.opNorm_comp_le P).trans (mul_le_of_le_one_left (norm_nonneg P) hJ)

private theorem finiteRootVelocityAddHom_real_smul {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (r : ℝ) (u : Packet) :
    finiteRootVelocityAddHom S p hp hb ψ hψ a ha hab (r • u) =
      r • finiteRootVelocityAddHom S p hp hb ψ hψ a ha hab u := by
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let Q := finiteRootChannel S p hp hb ψ hψ a ha hab
  change C.symm (WithLp.toLp 2 (fun i => Q (C ((r : ℂ) • u) i))) =
    (r : ℂ) • C.symm (WithLp.toLp 2 (fun i => Q (C u i)))
  rw [← C.symm.map_smul, C.map_smul]
  apply congrArg C.symm
  apply PiLp.ext
  intro i
  change Q ((r : ℂ) • C u i) = (r : ℂ) • Q (C u i)
  simp only [Q, finiteRootChannel, map_smul, Finset.smul_sum]

private theorem projectedMomentum_commutator_sum
    (P : Packet →L[ℝ] Packet) (Q : Packet →+ Packet) (ν : ℝ)
    (dw du Tw Tu Nw Nu Dw Du : Packet) (hQ : Q (ν • Du) = ν • Q Du) :
    P (dw + Tw - Q (du + Tu)) + P (Nw - Q Nu) - ν • P (Dw - Q Du) =
      P (dw + Tw + Nw - ν • Dw - Q (du + Tu + Nu - ν • Du)) := by
  simp only [map_add, map_sub, map_smul, hQ, smul_sub]
  abel

set_option maxHeartbeats 3600000 in
set_option maxRecDepth 2600 in
/-- The signed linear part of the projected root momentum commutator
combines material transport with cutoff drift and metric diffusion. The
masked field takes its order-one and order-two coordinates from the compact
band. The unmasked input uses the supplied coordinates at those orders. -/
theorem exists_memLp_finiteRootVelocityProjectedMomentumCommutator_of_activeWindow {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1) (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j))
    {F : Set V} (hF : IsCompact F) (hOff : ∀ j ∈ S, ∀ ξ ∉ F, p j ξ = 0) :
    let hm (j : ι) := (hp j).continuous.measurable
    ∃ C ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ),
      ∃ L₁ L₂ : Packet →L[ℝ] Packet,
      (∀ v ∈ packetFourierBand F, RepresentsFourierSobolev 1 v (L₁ v)) ∧
      (∀ v ∈ packetFourierBand F, RepresentsFourierSobolev 2 v (L₂ v)) ∧
      ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (_ : MeasurableSet J)
        (P : Packet →L[ℝ] Packet)
        (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
        (_ : ∀ j ∈ S, Measurable (fun z : ℝ × (V × V) => a z.1 j z.2))
        (_ : ∀ᵐ t ∂μ.restrict J, ∀ j ∈ S, ∀ᵐ z ∂phaseVolume, z ∉ K j → a t j z = 0)
        (d : ℝ → ι → V × V → ℝ) (_ : ∀ t j, Measurable (d t j))
        (_ : ∀ j ∈ S, Measurable (fun z : ℝ × (V × V) => d z.1 j z.2))
        {k E Bcap E₁ E₂ M I ν : ℝ} (_ : 0 < k) (_ : ∀ t j z, |d t j z| ≤ k)
        (_ : 0 ≤ E) (_ : 0 ≤ Bcap) (_ : 0 ≤ E₁) (_ : 0 ≤ E₂) (_ : 0 ≤ M) (_ : 0 ≤ I) (_ : 0 ≤ ν)
        (B : ℝ → V →L[ℝ] V)
        (_ : AEStronglyMeasurable B (μ.restrict J)) (_ : ∀ᵐ t ∂μ.restrict J, ‖B t‖ ≤ Bcap)
        (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (_ : AEStronglyMeasurable ρ (μ.restrict J))
        (_ : ∀ᵐ t ∂μ.restrict J, ∀ i x, |ρ t i x| ≤ M)
        (A : ℝ → V ≃L[ℝ] V) (_ : Continuous fun t => (A t).symm.toContinuousLinearMap)
        (_ : ∀ᵐ t ∂μ.restrict J, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
        (u z₁ z₂ : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J))
        (_ : AEStronglyMeasurable z₁ (μ.restrict J)) (_ : AEStronglyMeasurable z₂ (μ.restrict J))
        (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖z₁ t‖ ≤ E₁)
        (_ : ∀ᵐ t ∂μ.restrict J, ‖z₂ t‖ ≤ E₂),
        let Q (t : ℝ) := finiteRootVelocityAddHom S p hm hb ψ hψ (a t) (ha t) (hab t)
        let W (t : ℝ) := Q t (u t)
        let driftCap := 9 * (2 * Real.pi) * M
        let diffCap := (2 * Real.pi) ^ 2 * (3 * I ^ 2)
        let cap := ‖P‖ * ((k + C * Bcap) * E + driftCap * (C₁ * E + E₁) + ν * (diffCap * (C₂ * E + E₂)))
        ∃ R : ℝ → Packet, MemLp R (4 / 3) μ ∧
          (eLpNorm R (4 / 3) μ).toReal ≤ cap * (μ J).toReal ^ (3 / 4 : ℝ) ∧
          (∀ {F₀ : Set V}, (∀ v, P v ∈ packetFourierBand F₀) → ∀ t, R t ∈ packetFourierBand F₀) ∧
          ∀ (u' : ℝ → Packet) (f : ℝ → Field),
            (∀ᵐ t ∂μ.restrict J, HasDerivAt u (u' t) t) →
            (∀ᵐ t ∂μ.restrict J, (f t).toLp 2 vol = u t) →
            (∀ᵐ t ∂μ.restrict J, RepresentsFourierSobolev 1 (u t) (z₁ t)) →
            (∀ᵐ t ∂μ.restrict J, RepresentsFourierSobolev 2 (u t) (z₂ t)) →
            (∀ᵐ t ∂μ.restrict J, ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 t,
              ∀ z, |a r j z - a t j z - (r - t) * d t j z| ≤ ε * |r - t|) →
            ∀ᵐ t ∂μ.restrict J, ∃ w : Field, w.toLp 2 vol = W t ∧
              R t = P (deriv W t + (schwartzAffineLinearTransport (B t) w).toLp 2 vol +
                (schwartzDriftTransport (ρ t) w).toLp 2 vol - ν • (affineSchwartzDiffusion (A t) w).toLp 2 vol -
                Q t (u' t + (schwartzAffineLinearTransport (B t) (f t)).toLp 2 vol +
                  (schwartzDriftTransport (ρ t) (f t)).toLp 2 vol - ν • (affineSchwartzDiffusion (A t) (f t)).toLp 2 vol)) := by
  intro hm
  obtain ⟨C, hC, D, hMat⟩ := exists_memLp_finiteRootVelocityMaterialCommutator_of_activeWindow S p hp hpc hb
    hpartition ψ hψ K hK
  obtain ⟨C₁, hC₁, L₁, _, hL₁, hDrift⟩ := exists_memLp_finiteRootVelocityCoordinateCommutator_of_activeWindow
    S p hm hb hpartition ψ hψ hF hOff 1
  obtain ⟨C₂, hC₂, L₂, _, hL₂, hDiff⟩ := exists_memLp_finiteRootVelocityCoordinateCommutator_of_activeWindow
    S p hm hb hpartition ψ hψ hF hOff 2
  refine ⟨C, hC, C₁, hC₁, C₂, hC₂, L₁, L₂, hL₁, hL₂, ?_⟩
  intro μ _ J hJ P a ha hab haJoint haK d hd hdJoint k E Bcap E₁ E₂ M I ν hk hD hE hBcap hE₁ hE₂ hM hI hν
    B hB hBnorm ρ hρ hρnorm A hA hAnorm u z₁ z₂ hu hz₁ hz₂ hU hZ₁ hZ₂ Q W driftCap diffCap cap
  let N (t : ℝ) := physicalBesselSchwartzDrift 1 le_rfl (ρ t)
  let Δ (t : ℝ) := affinePhysicalMetricDiffusion (A t)
  have hN : AEStronglyMeasurable N (μ.restrict J) :=
    continuous_physicalBesselSchwartzDrift_orderOne.comp_aestronglyMeasurable hρ
  have hΔ : AEStronglyMeasurable Δ (μ.restrict J) :=
    (continuous_affinePhysicalMetricDiffusion hA).comp_aestronglyMeasurable continuous_id.aestronglyMeasurable
  have hDriftCap : 0 ≤ driftCap := by dsimp [driftCap]; positivity
  have hDiffCap : 0 ≤ diffCap := by dsimp [diffCap]; positivity
  have hNnorm : ∀ᵐ t ∂μ.restrict J, ‖N t‖ ≤ driftCap := by
    filter_upwards [hρnorm] with t ht
    exact (N t).opNorm_le_bound hDriftCap (norm_physicalBesselSchwartzDrift_le_of_bound (ρ t) hM ht)
  have hΔnorm : ∀ᵐ t ∂μ.restrict J, ‖Δ t‖ ≤ diffCap := by
    filter_upwards [hAnorm] with t ht
    apply (norm_affinePhysicalMetricDiffusion_le (A t)).trans
    dsimp [diffCap]
    gcongr
  obtain ⟨hmLp, hmNorm, hmBand, hmEq⟩ := hMat hJ P a ha hab haJoint haK d hd hdJoint hk hD hE hBcap B hB hBnorm u hu hU
  obtain ⟨h₁rep, h₁Lp, h₁Norm⟩ := hDrift hJ P a ha hab haJoint hE hE₁ hDriftCap N hN hNnorm u z₁ hu hz₁ hU hZ₁
  obtain ⟨h₂rep, h₂Lp, h₂Norm⟩ := hDiff hJ P a ha hab haJoint hE hE₂ hDiffCap Δ hΔ hΔnorm u z₂ hu hz₂ hU hZ₂
  let analysis (j : ι) := rootBandedChannelAnalysis (p j) (hm j) (hb j) (ψ j) (hψ j)
  let R₀ (t : ℝ) := P (finiteRootVelocityActivation S p hm hb ψ hψ (d t) (hd t) hk (hD t) (J.indicator u t) +
    finiteRootVelocityAffineCommutator S analysis D (fun j => realL2Multiplier (a t j) (ha t j) (hab t j))
      (J.indicator B t) (J.indicator u t))
  change MemLp R₀ (4 / 3) μ at hmLp
  let R₁ := J.indicator (fun t => P (N t (L₁ (W t)) - Q t (N t (z₁ t))))
  let R₂ := J.indicator (fun t => P (Δ t (L₂ (W t)) - Q t (Δ t (z₂ t))))
  let R := (R₀ + R₁) - ν • R₂
  change MemLp R₁ (4 / 3) μ at h₁Lp
  change MemLp R₂ (4 / 3) μ at h₂Lp
  have hSumLp : MemLp (R₀ + R₁) (4 / 3) μ := hmLp.add h₁Lp
  have hScaledLp : MemLp (ν • R₂) (4 / 3) μ := h₂Lp.const_smul ν
  have hR : MemLp R (4 / 3) μ := hSumLp.sub hScaledLp
  have hLpNorm : ‖hR.toLp R‖ ≤ cap * (μ J).toReal ^ (3 / 4 : ℝ) := by
    change ‖(hSumLp.sub hScaledLp).toLp ((R₀ + R₁) - ν • R₂)‖ ≤ _
    rw [MemLp.toLp_sub hSumLp hScaledLp, MemLp.toLp_add hmLp h₁Lp, MemLp.toLp_const_smul ν h₂Lp]
    have hbound := (norm_sub_le (hmLp.toLp R₀ + h₁Lp.toLp R₁) (ν • h₂Lp.toLp R₂)).trans
      (add_le_add (norm_add_le _ _) le_rfl)
    rw [norm_smul, Real.norm_of_nonneg hν] at hbound
    have hMatBound : ‖hmLp.toLp R₀‖ ≤ (‖P‖ * ((k + C * Bcap) * E)) * (μ J).toReal ^ (3 / 4 : ℝ) := by
      simpa only [Lp.norm_toLp] using hmNorm
    have hDriftBound : ‖h₁Lp.toLp R₁‖ ≤ (‖P‖ * (driftCap * (C₁ * E + E₁))) * (μ J).toReal ^ (3 / 4 : ℝ) := by
      simpa only [Lp.norm_toLp] using h₁Norm
    have hDiffBound : ‖h₂Lp.toLp R₂‖ ≤ (‖P‖ * (diffCap * (C₂ * E + E₂))) * (μ J).toReal ^ (3 / 4 : ℝ) := by
      simpa only [Lp.norm_toLp] using h₂Norm
    exact hbound.trans ((add_le_add (add_le_add hMatBound hDriftBound)
      (mul_le_mul_of_nonneg_left hDiffBound hν)).trans_eq (by dsimp [cap]; ring))
  refine ⟨R, hR, by simpa only [Lp.norm_toLp] using hLpNorm, ?_, ?_⟩
  · intro F₀ hP t
    have hBand (f : ℝ → Packet) : J.indicator (fun r => P (f r)) t ∈ packetFourierBand F₀ := by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht]; exact hP _
      · rw [indicator_of_notMem ht]; exact (packetFourierBand F₀).zero_mem
    exact (packetFourierBand F₀).sub_mem ((packetFourierBand F₀).add_mem (hmBand hP t) (hBand _))
      ((packetFourierBand F₀).smul_mem ν (hBand _))
  · intro u' f hu' hf hz₁rep hz₂rep hTaylor
    have htJ : ∀ᵐ t ∂μ.restrict J, t ∈ J := ae_restrict_mem hJ
    filter_upwards [hmEq u' f hu' hf hTaylor, hf, hz₁rep, hz₂rep, htJ] with t htMat htF ht₁ ht₂ ht
    obtain ⟨w, hw, hMatEq⟩ := htMat
    have hw₁ : RepresentsFourierSobolev 1 (w.toLp 2 vol) (L₁ (W t)) := by
      rw [hw]; exact h₁rep t
    have hw₂ : RepresentsFourierSobolev 2 (w.toLp 2 vol) (L₂ (W t)) := by
      rw [hw]; exact h₂rep t
    have hf₁ : RepresentsFourierSobolev 1 ((f t).toLp 2 vol) (z₁ t) := by rw [htF]; exact ht₁
    have hf₂ : RepresentsFourierSobolev 2 ((f t).toLp 2 vol) (z₂ t) := by rw [htF]; exact ht₂
    have hNw := physicalBesselSchwartzDrift_apply_schwartz le_rfl (ρ t) w hw₁
    have hNu := physicalBesselSchwartzDrift_apply_schwartz le_rfl (ρ t) (f t) hf₁
    have hΔw := affinePhysicalMetricDiffusion_apply_schwartz (A t) w hw₂
    have hΔu := affinePhysicalMetricDiffusion_apply_schwartz (A t) (f t) hf₂
    refine ⟨w, hw, ?_⟩
    have hDriftEq : R₁ t = P ((schwartzDriftTransport (ρ t) w).toLp 2 vol -
        Q t ((schwartzDriftTransport (ρ t) (f t)).toLp 2 vol)) := by
      change J.indicator (fun t => P (N t (L₁ (W t)) - Q t (N t (z₁ t)))) t = _
      rw [indicator_of_mem ht]
      exact congrArg P (congrArg₂ (fun x y : Packet => x - Q t y) hNw hNu)
    have hDiffEq : R₂ t = P ((affineSchwartzDiffusion (A t) w).toLp 2 vol -
        Q t ((affineSchwartzDiffusion (A t) (f t)).toLp 2 vol)) := by
      change J.indicator (fun t => P (Δ t (L₂ (W t)) - Q t (Δ t (z₂ t)))) t = _
      rw [indicator_of_mem ht]
      exact congrArg P (congrArg₂ (fun x y : Packet => x - Q t y) hΔw hΔu)
    have hMaterialEq : R₀ t = P (deriv W t + (schwartzAffineLinearTransport (B t) w).toLp 2 vol -
        Q t (u' t + (schwartzAffineLinearTransport (B t) (f t)).toLp 2 vol)) := hMatEq
    change R₀ t + R₁ t - ν • R₂ t = _
    rw [hMaterialEq, hDriftEq, hDiffEq]
    apply projectedMomentum_commutator_sum
    exact finiteRootVelocityAddHom_real_smul S p hm hb ψ hψ (a t) (ha t) (hab t) ν _

end NavierStokes
