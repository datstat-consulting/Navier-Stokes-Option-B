import RootCollarInsertionOverlap
import RootChannelMaskBand
import RootOverlapStressDivergence
import RootChannelMovingMaskMeasurability

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1400000 in
/-- Compare the quadratic residual of the actual enlarged root mask with
    the residual obtained by adding the isolated child collar. The
    overlap uses the phase mass of the actual predecessor and the actual
    selected profile. The resulting estimate is in the strong root time
    norm, so the same bound serves every registry test of unit norm. -/
theorem exists_finiteRootCollarOverlapStressDivergence_time_bound
    {μ : Measure ℝ} {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : ℝ → κ → V × V → ℝ)
    (hjoint : ∀ j, Measurable (fun z : ℝ × (V × V) => profile z.1 j z.2))
    (hprofile : ∀ t j z, profile t j z ∈ Icc (0 : ℝ) 1)
    {F : Set V} (hF : IsCompact F) (hFcover : ∀ j ∈ I, ∀ ξ ∉ F, p j ξ = 0)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u μ)
    {A BW BZ M L s : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M) (hL : 0 ≤ L) (hs : 1 ≤ s)
    (gInv : ℝ → C³ →L[ℂ] C³) (hg : AEStronglyMeasurable gInv μ)
    (hmetric : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    (hframe : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L) :
    let mask (t : ℝ) (J : Finset κ) := rootShellCollarMask J shell (profile t)
    let hm (t : ℝ) (j : κ) : Measurable (profile t j) :=
      (hjoint j).comp (measurable_const.prodMk measurable_id)
    let hmask (t : ℝ) (J : Finset κ) := measurable_rootShellCollarMask J shell (profile t) (fun j _ => hm t j)
    let hb (t : ℝ) (J : Finset κ) (j : ι) (z : V × V) : |mask t J j z| ≤ 1 :=
      (abs_of_nonneg (rootShellCollarMask_bounds J shell (profile t) (fun k _ => hprofile t k) j z).1).trans_le
        (rootShellCollarMask_bounds J shell (profile t) (fun k _ => hprofile t k) j z).2
    let W (J : Finset κ) (t : ℝ) := finiteRootVelocity I p hp hp₁ ψ hψ (mask t J) (hmask t J) (hb t J) (u t)
    let added (t : ℝ) := W (insert i S) t
    let reference (t : ℝ) := W S t + W {i} t
    let Z (t : ℝ) := added t - reference t
    let C : ℝ := SNormLESNormFDerivOfEqConst C³ vol 2
    let Wcap := C * Real.sqrt (3 * BW)
    let Zcap := C * Real.sqrt (3 * BZ)
    (∀ᵐ t ∂μ, (∫ η, (profile t i η * mask t S (shell i) η) *
        ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
          (ψ (shell i)) (hψ (shell i)) (u t) η‖ ^ 2 ∂phaseVolume) ≤ A ^ 2) →
    Integrable (fun t => ∫ ξ, ‖radialFourierGradient (reference t) ξ‖ ^ 2) μ →
    Integrable (fun t => ∫ ξ, ‖radialFourierGradient (Z t) ξ‖ ^ 2) μ →
    (∫ t, (∫ ξ, ‖radialFourierGradient (reference t) ξ‖ ^ 2) ∂μ) ≤ BW →
    (∫ t, (∫ ξ, ‖radialFourierGradient (Z t) ξ‖ ^ 2) ∂μ) ≤ BZ →
    ∃ (Snew Sref : ℝ → Stress),
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (added t) ((gInv t).compLpL 2 vol (added t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Snew t : V → ComplexPressureStress)) ∧
      (∀ᵐ t ∂μ, (velocityPressureStressL1 (reference t) ((gInv t).compLpL 2 vol (reference t)) : V → ComplexPressureStress)
        =ᵐ[vol] (Sref t : V → ComplexPressureStress)) ∧
      let R (t : ℝ) := affineBesselStressDivergence (G t) s hs (Snew t - Sref t)
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ (L * (3 * (2 * Real.pi))) * (M * (Real.sqrt (A * Zcap) * (2 * Wcap + Zcap))) := by
  intro mask hm hmask hb W added reference Z C Wcap Zcap hoverlap hWi hZi hWB hZB
  have hW (J : Finset κ) : AEStronglyMeasurable (W J) μ := by
    apply aestronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hp₁ ψ hψ (fun t => mask t J)
      _ (fun t => hmask t J) (fun t => hb t J) hu
    intro j _
    let profiles (k : κ) (z : ℝ × (V × V)) := profile z.1 k z.2
    exact measurable_rootShellCollarMask J shell profiles (fun k _ => hjoint k) j
  have hband (J : Finset κ) (t : ℝ) : W J t ∈ packetFourierBand F :=
    finiteRootVelocity_mem_packetFourierBand I p hp hp₁ ψ hψ (mask t J) (hmask t J) (hb t J) hFcover (u t)
  have hWband : ∀ᵐ t ∂μ, reference t ∈ packetFourierBand F :=
    Eventually.of_forall fun t => (packetFourierBand F).add_mem (hband S t) (hband {i} t)
  have hZband : ∀ᵐ t ∂μ, Z t ∈ packetFourierBand F := by
    filter_upwards [hWband] with t ht
    exact (packetFourierBand F).sub_mem (hband (insert i S) t) ht
  have hsmall : ∀ᵐ t ∂μ, ‖Z t‖ ≤ A := by
    filter_upwards [hoverlap] with t ht
    have hsquare := (finiteRootVelocity_insert_eq_isolated_sub_overlap_and_bound I hi shell hk
      p hp hp₁ hpartition ψ hψ (profile t) (hm t) (hprofile t) (u t)).2
    have hdiff : Z t = (W (insert i S) t - W S t) - W {i} t := by
      dsimp only [Z, added, reference]
      abel
    rw [hdiff]
    exact (sq_le_sq₀ (norm_nonneg _) hA).mp (hsquare.trans ht)
  exact exists_rootOverlapStressDivergence_time_bound hF reference added
    ((hW S).add (hW {i})) (hW (insert i S)) hWband hZband hA hsmall hWi hZi hWB hZB gInv hg
    hM hL hs hmetric G hG hGi hframe

end NavierStokes
