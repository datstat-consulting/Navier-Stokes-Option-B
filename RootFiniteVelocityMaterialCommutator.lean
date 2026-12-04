import RootFiniteAffineChannelCommutator
import RootFiniteVelocityActivation
import AffineAnnularPacketDensity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol
local notation "Field" => 𝓢(V, C³)
private noncomputable abbrev phaseVolume := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVolume

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- A fixed annular multiplier has packet support in the support of its symbol. -/
theorem affineAnnularVelocityRealCLM_mem_packetFourierBand {F : Set V}
    (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ F, p ξ = 0) (u : Packet) :
    affineAnnularVelocityRealCLM p u ∈ packetFourierBand F := by
  rw [affineAnnularVelocityRealCLM_apply]
  let A := Lp.fourierTransformₗᵢ V C³
  have h : (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (A u) := A.apply_symm_apply _
  change ∀ᵐ ξ ∂vol, ξ ∉ F → (𝓕 (affineAnnularVelocity p u) : Packet) ξ = 0
  rw [h]
  filter_upwards [coeFn_schwartzCutoffL2 p (A u)] with ξ hξ hOut
  rw [hξ, hp ξ hOut, zero_smul]

/-- The vector affine commutator applies the same bounded scalar operation
to the three velocity coordinates. -/
noncomputable def finiteRootVelocityAffineCommutator {ι : Type*} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (R : ι → PhasePacket →L[ℂ] PhasePacket) (B : V →L[ℝ] V) (u : Packet) : Packet :=
  affinePacketVectorEquiv fun i => finiteRootChannelAffineCommutator S A D R B (vectorL2Coordinates vol u i)

theorem vectorL2Coordinates_finiteRootVelocityAffineCommutator {ι : Type*} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (R : ι → PhasePacket →L[ℂ] PhasePacket) (B : V →L[ℝ] V) (u : Packet) (i : Fin 3) :
    vectorL2Coordinates vol (finiteRootVelocityAffineCommutator S A D R B u) i =
      finiteRootChannelAffineCommutator S A D R B (vectorL2Coordinates vol u i) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  change C (C.symm (WithLp.toLp 2 (fun j => finiteRootChannelAffineCommutator S A D R B (C u j)))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

theorem norm_finiteRootVelocityAffineCommutator_le {ι : Type*} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (R : ι → PhasePacket →L[ℂ] PhasePacket) (B : V →L[ℝ] V)
    {C : ℝ} (hC : 0 ≤ C)
    (hOp : ∀ u, ‖finiteRootChannelAffineCommutator S A D R B u‖ ≤ C * ‖u‖) (u : Packet) :
    ‖finiteRootVelocityAffineCommutator S A D R B u‖ ≤ C * ‖u‖ := by
  let coord := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let L := finiteRootChannelAffineCommutator S A D R B
  change ‖affinePacketVectorEquiv (fun i => L (coord u i))‖ ≤ C * ‖u‖
  rw [norm_affinePacketVectorEquiv]
  calc
    _ ≤ Real.sqrt (∑ i, (C * ‖coord u i‖) ^ 2) := Real.sqrt_le_sqrt
      (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hOp (coord u i)) 2)
    _ = _ := by
      simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC,
        ← PiLp.norm_eq_of_L2, coord.norm_map]

set_option maxHeartbeats 1000000 in
theorem aestronglyMeasurable_finiteRootVelocityAffineCommutator_of_joint_mask
    {T ι : Type*} [MeasurableSpace T] {μ : Measure T} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (a : T → ι → V × V → ℝ) (hJoint : ∀ j ∈ S, Measurable (fun z : T × (V × V) => a z.1 j z.2))
    (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    {B : T → V →L[ℝ] V} (hB : AEStronglyMeasurable B μ)
    {u : T → Packet} (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => finiteRootVelocityAffineCommutator S A D
      (fun j => realL2Multiplier (a t j) (ha t j) (hab t j)) (B t) (u t)) μ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let G := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  let f (i : Fin 3) (t : T) := finiteRootChannelAffineCommutator S A D
    (fun j => realL2Multiplier (a t j) (ha t j) (hab t j)) (B t) (C (u t) i)
  have hc (i : Fin 3) : AEStronglyMeasurable (fun t => C (u t) i) μ :=
    (((continuous_apply i).comp G.continuous).comp C.continuous).comp_aestronglyMeasurable hu
  have hf (i : Fin 3) : AEStronglyMeasurable (f i) μ :=
    aestronglyMeasurable_finiteRootChannelAffineCommutator_of_joint_mask S A D a hJoint ha hab hB (hc i)
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI : SecondCountableTopology Signal := Lp.SecondCountableTopology
  letI : MeasurableSpace Signal := borel Signal
  letI : BorelSpace Signal := ⟨rfl⟩
  let g (t : T) (i : Fin 3) := (hf i).mk (f i) t
  have hm : Measurable g := measurable_pi_lambda _ fun i => (hf i).stronglyMeasurable_mk.measurable
  refine (affinePacketVectorEquiv.continuous.comp_stronglyMeasurable hm.stronglyMeasurable).aestronglyMeasurable.congr ?_
  filter_upwards [ae_all_iff.mpr fun i => (hf i).ae_eq_mk.symm] with t ht
  change affinePacketVectorEquiv (g t) = affinePacketVectorEquiv (fun i => f i t)
  exact congrArg affinePacketVectorEquiv (funext ht)

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 2400 in
/-- The projected material commutator of the moving root velocity mask
is the sum of its activation and affine spatial commutator on the same window. -/
theorem exists_memLp_finiteRootVelocityMaterialCommutator_of_activeWindow {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1) (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j)) :
    let hm (j : ι) := (hp j).continuous.measurable
    let A (j : ι) := rootBandedChannelAnalysis (p j) (hm j) (hb j) (ψ j) (hψ j)
    ∃ C ≥ (0 : ℝ), ∃ D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal,
      ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (_ : MeasurableSet J)
        (P : Packet →L[ℝ] Packet)
        (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
        (_ : ∀ j ∈ S, Measurable (fun z : ℝ × (V × V) => a z.1 j z.2))
        (_ : ∀ᵐ t ∂μ.restrict J, ∀ j ∈ S, ∀ᵐ z ∂phaseVolume, z ∉ K j → a t j z = 0)
        (d : ℝ → ι → V × V → ℝ) (hd : ∀ t j, Measurable (d t j))
        (_ : ∀ j ∈ S, Measurable (fun z : ℝ × (V × V) => d z.1 j z.2))
        {k E Bcap : ℝ} (hk : 0 < k) (hD : ∀ t j z, |d t j z| ≤ k)
        (_ : 0 ≤ E) (_ : 0 ≤ Bcap) (B : ℝ → V →L[ℝ] V)
        (_ : AEStronglyMeasurable B (μ.restrict J)) (_ : ∀ᵐ t ∂μ.restrict J, ‖B t‖ ≤ Bcap)
        (u : ℝ → Packet) (_ : AEStronglyMeasurable u (μ.restrict J)) (_ : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E),
        let H := J.indicator u
        let B₀ := J.indicator B
        let Q (t : ℝ) := finiteRootVelocityAddHom S p hm hb ψ hψ (a t) (ha t) (hab t)
        let W (t : ℝ) := Q t (u t)
        let activation (t : ℝ) := finiteRootVelocityActivation S p hm hb ψ hψ (d t) (hd t) hk (hD t) (H t)
        let transport (t : ℝ) := finiteRootVelocityAffineCommutator S A D
          (fun j => realL2Multiplier (a t j) (ha t j) (hab t j)) (B₀ t) (H t)
        let R (t : ℝ) := P (activation t + transport t)
        MemLp R (4 / 3) μ ∧
        (eLpNorm R (4 / 3) μ).toReal ≤ (‖P‖ * ((k + C * Bcap) * E)) * (μ J).toReal ^ (3 / 4 : ℝ) ∧
        (∀ {F : Set V}, (∀ v, P v ∈ packetFourierBand F) → ∀ t, R t ∈ packetFourierBand F) ∧
        ∀ (u' : ℝ → Packet) (f : ℝ → Field),
          (∀ᵐ t ∂μ.restrict J, HasDerivAt u (u' t) t) →
          (∀ᵐ t ∂μ.restrict J, (f t).toLp 2 vol = u t) →
          (∀ᵐ t ∂μ.restrict J, ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ r in 𝓝 t,
            ∀ z, |a r j z - a t j z - (r - t) * d t j z| ≤ ε * |r - t|) →
          ∀ᵐ t ∂μ.restrict J, ∃ w : Field, w.toLp 2 vol = W t ∧
            R t = P (deriv W t + (schwartzAffineLinearTransport (B t) w).toLp 2 vol -
              Q t (u' t + (schwartzAffineLinearTransport (B t) (f t)).toLp 2 vol)) := by
  intro hm A
  obtain ⟨C, hC, D, hAffine⟩ := exists_finiteRootVelocityAffineCommutator_coordinates S p hp hpc hb ψ hψ K hK
  refine ⟨C, hC, D, ?_⟩
  intro μ _ J hJ P a ha hab haJoint haK d hd hdJoint k E Bcap hk hD hE hBcap B hB hBnorm u hu hEnergy
    H B₀ Q W activation transport R
  have hH : AEStronglyMeasurable H μ := (aestronglyMeasurable_indicator_iff hJ).2 hu
  have hB₀ : AEStronglyMeasurable B₀ μ := (aestronglyMeasurable_indicator_iff hJ).2 hB
  have hAct : MemLp activation (4 / 3) μ :=
    (memLp_finiteRootVelocityActivation_of_activeWindow hJ S p hm hb hpartition ψ hψ
      (F := univ) (by simp) d hd hdJoint hk hD hE u hu hEnergy).2.1
  have hTrans : AEStronglyMeasurable transport μ :=
    aestronglyMeasurable_finiteRootVelocityAffineCommutator_of_joint_mask S A D a haJoint ha hab hB₀ hH
  have hMeas : AEStronglyMeasurable R μ := P.continuous.comp_aestronglyMeasurable (hAct.aestronglyMeasurable.add hTrans)
  let cap := ‖P‖ * ((k + C * Bcap) * E)
  have hcap : 0 ≤ cap := by dsimp [cap]; positivity
  have hPoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ J.indicator (fun _ => cap) t := by
    filter_upwards [(ae_restrict_iff' hJ).mp hEnergy, (ae_restrict_iff' hJ).mp hBnorm,
      (ae_restrict_iff' hJ).mp haK] with t htU htB htA
    have hActt : ‖activation t‖ ≤ k * ‖H t‖ :=
      norm_finiteRootVelocityActivation_le S p hm hb hpartition ψ hψ (d t) (hd t) hk (hD t) (H t)
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hHt : H t = u t := indicator_of_mem ht _
      have hBt : B₀ t = B t := indicator_of_mem ht _
      have hTransNorm : ‖transport t‖ ≤ (C * ‖B₀ t‖) * ‖H t‖ :=
        norm_finiteRootVelocityAffineCommutator_le S A D _ (B₀ t) (mul_nonneg hC (norm_nonneg _))
          (hAffine (a t) (ha t) (hab t) (htA ht) (B₀ t)).1 (H t)
      have hTcap : ‖transport t‖ ≤ (C * Bcap) * E := by
        rw [hHt, hBt] at hTransNorm
        exact hTransNorm.trans (mul_le_mul (mul_le_mul_of_nonneg_left (htB ht) hC) (htU ht)
          (norm_nonneg _) (mul_nonneg hC hBcap))
      have hHcap : ‖H t‖ ≤ E := by rw [hHt]; exact htU ht
      have hAcap : ‖activation t‖ ≤ k * E := hActt.trans (mul_le_mul_of_nonneg_left hHcap hk.le)
      calc
        ‖R t‖ ≤ ‖P‖ * (‖activation t‖ + ‖transport t‖) := (P.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg P))
        _ ≤ ‖P‖ * (k * E + (C * Bcap) * E) := mul_le_mul_of_nonneg_left
          (add_le_add hAcap hTcap) (norm_nonneg P)
        _ = cap := by dsimp [cap]; ring
    · rw [indicator_of_notMem ht]
      have hHt : H t = 0 := indicator_of_notMem ht _
      have hAct0 : activation t = 0 := by
        rw [hHt, norm_zero, mul_zero] at hActt
        exact norm_eq_zero.mp (le_antisymm hActt (norm_nonneg _))
      have hTrans0 : transport t = 0 := by
        dsimp only [transport, finiteRootVelocityAffineCommutator]
        rw [hHt]
        simp only [map_zero, WithLp.ofLp_zero, Pi.zero_apply]
        exact affinePacketVectorEquiv.map_zero
      change ‖P (activation t + transport t)‖ ≤ 0
      rw [hAct0, hTrans0, add_zero, map_zero, norm_zero]
  have hR : MemLp R (4 / 3) μ := MemLp.of_bound hMeas cap <| hPoint.mono fun t ht => by
    by_cases h : t ∈ J
    · simpa only [indicator_of_mem h] using ht
    · exact (ht.trans_eq (indicator_of_notMem h _)).trans hcap
  have hRNorm := norm_toLp_fourThirds_le_of_supportedCap hJ hR hcap hPoint
  refine ⟨hR, by simpa only [Lp.norm_toLp, cap] using hRNorm, ?_, ?_⟩
  · intro F hP t
    exact hP _
  intro u' f hu' hf hTaylor
  have htJ : ∀ᵐ t ∂μ.restrict J, t ∈ J := ae_restrict_mem hJ
  filter_upwards [haK, hu', hf, hTaylor, htJ] with t htA htDeriv htF htTaylor ht
  have hHt : H t = u t := indicator_of_mem ht _
  have hBt : B₀ t = B t := indicator_of_mem ht _
  obtain ⟨w, hw, hAffCoord⟩ := (hAffine (a t) (ha t) (hab t) htA (B t)).2 (f t)
  let L (g : Field) := (schwartzAffineLinearTransport (B t) g).toLp 2 vol
  have hW : w.toLp 2 vol = W t := by exact hw.trans (congrArg (Q t) htF)
  have hTransEq : transport t = L w - Q t (L (f t)) := by
    let coord := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    apply coord.injective
    apply PiLp.ext
    intro i
    change coord (transport t) i = coord (L w - Q t (L (f t))) i
    rw [map_sub]
    dsimp only [transport]
    rw [vectorL2Coordinates_finiteRootVelocityAffineCommutator, hHt, hBt, ← htF]
    exact hAffCoord i
  have hActEq : deriv W t = Q t (u' t) + activation t := by
    have h := (hasDerivAt_finiteRootVelocity_of_activation S p hm hb ψ hψ hk a ha hab (d t) (hd t)
      (hD t) htTaylor htDeriv).deriv
    simpa only [activation, hHt] using h
  refine ⟨w, hW, ?_⟩
  change P (activation t + transport t) = P (deriv W t + L w - Q t (u' t + L (f t)))
  rw [hTransEq, hActEq, (Q t).map_add (u' t) (L (f t))]
  apply congrArg P
  abel

end NavierStokes
