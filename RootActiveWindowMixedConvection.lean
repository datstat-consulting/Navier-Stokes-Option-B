import RootActiveWindowMaskedConvection

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- In order, the velocity pairs for core residuals E³, E⁴ and E⁵. -/
def rootMixedConvectionInputs {X : Type*} (W Z : X) (i : Fin 3) : X × X :=
  (if i = 0 then W else Z, if i = 1 then W else Z)

@[simp]
theorem rootMixedConvectionInputs_zero {X : Type*} (W Z : X) :
    rootMixedConvectionInputs W Z 0 = (W, Z) := by simp [rootMixedConvectionInputs]

@[simp]
theorem rootMixedConvectionInputs_one {X : Type*} (W Z : X) :
    rootMixedConvectionInputs W Z 1 = (Z, W) := by simp [rootMixedConvectionInputs]

@[simp]
theorem rootMixedConvectionInputs_two {X : Type*} (W Z : X) :
    rootMixedConvectionInputs W Z 2 = (Z, Z) := by simp [rootMixedConvectionInputs]

set_option maxHeartbeats 1450000 in
/-- Apply the same collar inverse to the three mixed terms of the
    exact split W = QV and Z = V − W on the active window. All three
    terms use the actual positive outer operator P_A Q. -/
theorem exists_rootActiveWindowCoreMixedConvection {Kin : Set V} (hKin : IsCompact Kin) :
    ∃ B : Packet →L[ℝ] Packet,
      ∀ {ι : Type} {μ : Measure ℝ} [IsFiniteMeasure μ]
      {Kout : Set V} {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
      (_ : ∀ ξ ∉ Kout, pOuter ξ = 0)
      (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
      (_ : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
      (_ : ∀ j ∈ I, ∀ ξ ∉ Kin, p j ξ = 0)
      (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
      (m : ℝ → ι → V × V → ℝ) (_ : ∀ j ∈ I, Measurable (fun z : ℝ × (V × V) => m z.1 j z.2))
      (hm : ∀ t j, Measurable (m t j)) (hm₁ : ∀ t j z, |m t j z| ≤ 1)
      (_ : ∀ t j z, 0 ≤ m t j z)
      {J : Set ℝ} (_ : MeasurableSet J)
      (v : ℝ → Packet) (_ : AEStronglyMeasurable v (μ.restrict J))
      {E : ℝ} (_ : 0 ≤ E) (_ : ∀ᵐ t ∂μ.restrict J, ‖v t‖ ≤ E)
      (gInv : ℝ → C³ →L[ℂ] C³) (_ : AEStronglyMeasurable gInv μ)
      {M L : ℝ} (_ : 0 ≤ M) (_ : 0 ≤ L) (_ : ∀ᵐ t ∂μ, ‖gInv t‖ ≤ M)
      (G : ℝ → C³ ≃L[ℂ] C³)
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ L),
      let Q (t : ℝ) := finiteRootVelocity I p hp hb ψ hψ (m t) (hm t) (hm₁ t)
      let W := J.indicator (fun t => Q t (v t))
      let Z := J.indicator (fun t => v t - Q t (v t))
      let pair := rootMixedConvectionInputs W Z
      let cap := rootMixedConvectionInputs E (2 * E)
      let conv (i : Fin 3) (t : ℝ) := affineBesselConvectionL1 (G t) (gInv t) ((pair i).1 t) ((pair i).2 t)
      let c := Kin.indicator (fun _ => (1 : ℝ))
      let hc : Measurable c := measurable_const.indicator hKin.isClosed.measurableSet
      let hbC : ∀ ξ, |c ξ| ≤ 1 := fun ξ => by
        classical
        by_cases hξ : ξ ∈ Kin <;> simp [c, hξ]
      let z (i : Fin 3) (t : ℝ) := rootVectorFrequencyMultiplier c hc hbC (conv i t)
      let raw (i : Fin 3) (t : ℝ) := B (z i t)
      let child (i : Fin 3) (t : ℝ) := rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q t (raw i t))
      ∀ i : Fin 3,
        (∀ t, raw i t ∈ packetFourierBand Kin ∧ negativeBesselSnapshot 3 (by norm_num) (raw i t) = z i t) ∧
        (∀ t x, (∀ᵐ ξ ∂vol, ξ ∈ Kin → negativeBesselSnapshot 3 (by norm_num) x ξ = conv i t ξ) →
          rootFrequencyProjectedForce pOuter hpOuter hbOuter (Q t x) = child i t) ∧
        (∀ t, child i t ∈ packetFourierBand Kout) ∧
        MemLp (child i) (4 / 3) μ ∧
        (eLpNorm (child i) (4 / 3) μ).toReal ≤
          (‖B‖ * ((L * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M) *
            ((cap i).1 * (cap i).2)) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  classical
  obtain ⟨B, hB⟩ := exists_rootActiveWindowMaskedConvection hKin
  refine ⟨B, ?_⟩
  intro ι μ _ Kout pOuter hpOuter hbOuter hOuter I p hp hb hPart hCollar ψ hψ m hJoint hm hm₁ hm₀
    J hJ v hv E hE hEnergy gInv hInv M L hM hL hMetric G hG hGi hFrame
    Q W Z pair cap conv c hc hbC z raw child i
  let W₀ (t : ℝ) := Q t (v t)
  let Z₀ (t : ℝ) := v t - Q t (v t)
  have hWm : AEStronglyMeasurable W₀ (μ.restrict J) :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hb ψ hψ m hJoint hm hm₁ hv
  have hZm : AEStronglyMeasurable Z₀ (μ.restrict J) := hv.sub hWm
  have hWcap : ∀ᵐ t ∂μ.restrict J, ‖W₀ t‖ ≤ E := hEnergy.mono fun t ht =>
    (norm_finiteRootVelocity_le I p hp hb hPart ψ hψ (m t) (hm t) (hm₁ t) (hm₀ t) (v t)).trans ht
  have hZcap : ∀ᵐ t ∂μ.restrict J, ‖Z₀ t‖ ≤ 2 * E := by
    filter_upwards [hEnergy, hWcap] with t hV hW
    exact ((norm_sub_le (v t) (W₀ t)).trans (add_le_add hV hW)).trans_eq (two_mul E).symm
  have hTwoE : 0 ≤ 2 * E := mul_nonneg (by norm_num) hE
  have hApply (u₁ u₂ : ℝ → Packet) {E₁ E₂ : ℝ}
      (hu₁ : AEStronglyMeasurable u₁ (μ.restrict J)) (hu₂ : AEStronglyMeasurable u₂ (μ.restrict J))
      (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
      (h₁ : ∀ᵐ t ∂μ.restrict J, ‖u₁ t‖ ≤ E₁) (h₂ : ∀ᵐ t ∂μ.restrict J, ‖u₂ t‖ ≤ E₂) :=
    hB hpOuter hbOuter hOuter I p hp hb hPart hCollar ψ hψ m hJoint hm hm₁ hm₀ hJ
      u₁ u₂ hu₁ hu₂ hE₁ hE₂ h₁ h₂ gInv hInv hM hL hMetric G hG hGi hFrame
  fin_cases i
  · simpa only [child, raw, z, conv, pair, W, Z, cap, rootMixedConvectionInputs_zero] using
      hApply W₀ Z₀ hWm hZm hE hTwoE hWcap hZcap
  · simpa only [child, raw, z, conv, pair, W, Z, cap, rootMixedConvectionInputs_one] using
      hApply Z₀ W₀ hZm hWm hTwoE hE hZcap hWcap
  · simpa only [child, raw, z, conv, pair, W, Z, cap, rootMixedConvectionInputs_two] using
      hApply Z₀ Z₀ hZm hZm hTwoE hTwoE hZcap hZcap

end NavierStokes
