import RootSmoothAnnularCollarIdentity
import RootAnnularCollarDrift
import RootPressureFreeStressActiveWindow

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- The signs in the projected equation are positive for E¹ and E⁶–E⁹,
    and negative for E²–E⁵. The index zero is E¹. -/
def annularCoreSignedResidual {E : Type*} [Neg E] (residual : Fin 9 → E) (i : Fin 9) : E :=
  if 1 ≤ i.val ∧ i.val ≤ 4 then -residual i else residual i

/-- The right-hand side of the projected core equation. -/
def annularProjectedCoreEquationRhs {E : Type*} [AddCommGroup E] (core : E) (residual : Fin 9 → E) : E :=
  -core + ∑ i, annularCoreSignedResidual residual i

theorem annularProjectedCoreEquationRhs_eq {E : Type*} [AddCommGroup E] (core : E) (residual : Fin 9 → E) :
    annularProjectedCoreEquationRhs core residual =
      residual 0 - core - residual 1 - residual 2 - residual 3 - residual 4 +
        residual 5 + residual 6 + residual 7 + residual 8 := by
  simp [annularProjectedCoreEquationRhs, annularCoreSignedResidual, Fin.sum_univ_succ]
  abel

/-- The physical E¹⁰ readout, with the transition in the projected
    equation retained as a separate term. -/
noncomputable def rootSmoothAnnularCollarForce
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) (ρ : Fin 3 → 𝓢(V, ℝ))
    (w z₁ projected : Packet) : Packet :=
  rootProjectedAffineAnnularComm p B w + rootProjectedNonaffineAnnularComm p ρ z₁ +
    (projected - affineAnnularVelocity p projected)

private theorem affineAnnularVelocity_mem_packetFourierBand
    {K : Set V} (p : 𝓢(V, ℂ)) (hP : ∀ ξ ∉ K, p ξ = 0) (u : Packet) :
    affineAnnularVelocity p u ∈ packetFourierBand K := by
  let F := Lp.fourierTransformₗᵢ V C³
  have hF : (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (F u) :=
    F.apply_symm_apply _
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (affineAnnularVelocity p u) : Packet) ξ = 0
  rw [hF]
  filter_upwards [coeFn_schwartzCutoffL2 p (F u)] with ξ hξ hOutside
  rw [hξ, hP ξ hOutside, zero_smul]

/-- The commutators inherit the cutoff support and the transition
    retains the supplied support of the projected equation. -/
theorem rootSmoothAnnularCollarForce_mem_packetFourierBand
    {K Ktransition : Set V} (p : 𝓢(V, ℂ)) (hP : ∀ ξ ∉ K, p ξ = 0)
    (B : V →L[ℝ] V) (ρ : Fin 3 → 𝓢(V, ℝ)) (w z₁ projected : Packet)
    (hTransition : projected ∈ packetFourierBand Ktransition) :
    rootSmoothAnnularCollarForce p B ρ w z₁ projected ∈ packetFourierBand (K ∪ Ktransition) := by
  have hLeft : ∀ {x : Packet}, x ∈ packetFourierBand K → x ∈ packetFourierBand (K ∪ Ktransition) :=
    fun {x} hx =>
      (show ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 x : Packet) ξ = 0 from hx).mono
        fun _ hξ hOutside => hξ (fun hK => hOutside (Or.inl hK))
  have hRight : ∀ {x : Packet}, x ∈ packetFourierBand Ktransition → x ∈ packetFourierBand (K ∪ Ktransition) :=
    fun {x} hx =>
      (show ∀ᵐ ξ ∂vol, ξ ∉ Ktransition → (𝓕 x : Packet) ξ = 0 from hx).mono
        fun _ hξ hOutside => hξ (fun hK => hOutside (Or.inr hK))
  refine (packetFourierBand _).add_mem ((packetFourierBand _).add_mem ?_ ?_)
    ((packetFourierBand _).sub_mem (hRight hTransition)
      (hLeft (affineAnnularVelocity_mem_packetFourierBand p hP projected)))
  · exact hLeft (affineAnnularVelocity_mem_packetFourierBand p hP _)
  · exact hLeft (affineAnnularVelocity_mem_packetFourierBand p hP _)

set_option maxHeartbeats 1800000 in
/-- On an active child window the two physical commutators and the
    signed transition equation give the E¹⁰ time bound. The transition
    path has its own stated Fourier support. -/
theorem memLp_rootSmoothAnnularCollarForce_of_signed_projected
    {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    {K Ktransition : Set V} (p : 𝓢(V, ℂ)) (hP : ∀ ξ ∉ K, p ξ = 0)
    (B : ℝ → V →L[ℝ] V) (hB : AEStronglyMeasurable B μ)
    (ρ : ℝ → Fin 3 → 𝓢(V, ℝ)) (hρ : AEStronglyMeasurable ρ μ)
    {Bcap ρcap Ew E₁ : ℝ} (hBcap : 0 ≤ Bcap) (hρcap : 0 ≤ ρcap)
    (hEw : 0 ≤ Ew) (hE₁ : 0 ≤ E₁)
    (hBnorm : ∀ᵐ t ∂μ, ‖B t‖ ≤ Bcap)
    (hρnorm : ∀ᵐ t ∂μ, ∀ i x, |ρ t i x| ≤ ρcap)
    (w z₁ : ℝ → Packet) (hw : AEStronglyMeasurable w (μ.restrict J))
    (hz₁ : AEStronglyMeasurable z₁ (μ.restrict J))
    (hWnorm : ∀ᵐ t ∂μ.restrict J, ‖w t‖ ≤ Ew)
    (hZnorm : ∀ᵐ t ∂μ.restrict J, ‖z₁ t‖ ≤ E₁)
    (projected core : ℝ → Packet) (residual : Fin 9 → ℝ → Packet)
    (hTransition : ∀ t, projected t ∈ packetFourierBand Ktransition)
    (hCore : MemLp core (4 / 3) μ) (hResidual : ∀ i, MemLp (residual i) (4 / 3) μ)
    (hEq : projected =ᵐ[μ] fun t => annularProjectedCoreEquationRhs (core t) (fun i => residual i t)) :
    let P := affineAnnularVelocityRealCLM p
    let W := J.indicator w
    let Z₁ := J.indicator z₁
    let C := SchwartzMap.seminorm ℂ 0 0 p
    let cap := (C * SchwartzMap.seminorm ℂ 1 1 p) * Bcap * Ew +
      (2 * C ^ 2 * (9 * (2 * Real.pi) * ρcap)) * E₁
    let U (t : ℝ) := rootSmoothAnnularCollarForce p (B t) (ρ t) (W t) (Z₁ t) (projected t)
    (∀ t, U t ∈ packetFourierBand (K ∪ Ktransition)) ∧
    MemLp U (4 / 3) μ ∧
    eLpNorm U (4 / 3) μ ≤ ENNReal.ofReal (cap * (μ J).toReal ^ (3 / 4 : ℝ)) +
      ENNReal.ofReal (1 + ‖P‖) * (eLpNorm core (4 / 3) μ + ∑ i, eLpNorm (residual i) (4 / 3) μ) := by
  classical
  intro P W Z₁ C cap U
  let Acomm (t : ℝ) := rootProjectedAffineAnnularComm p (B t) (W t)
  let Ncomm (t : ℝ) := rootProjectedNonaffineAnnularComm p (ρ t) (Z₁ t)
  let comm (t : ℝ) := Acomm t + Ncomm t
  have hW : AEStronglyMeasurable W μ := (aestronglyMeasurable_indicator_iff hJ).2 hw
  have hZ : AEStronglyMeasurable Z₁ μ := (aestronglyMeasurable_indicator_iff hJ).2 hz₁
  have hAff : AEStronglyMeasurable Acomm μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((continuous_rootProjectedAffineAnnularComm p).comp_aestronglyMeasurable hB).prodMk hW)
  have hNon : AEStronglyMeasurable Ncomm μ :=
    (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (((continuous_rootProjectedNonaffineAnnularComm p).comp_aestronglyMeasurable hρ).prodMk hZ)
  have hcap : 0 ≤ cap := by dsimp only [cap, C]; positivity
  have hpoint : ∀ᵐ t ∂μ, ‖comm t‖ ≤ J.indicator (fun _ => cap) t := by
    filter_upwards [hBnorm, hρnorm, (ae_restrict_iff' hJ).mp hWnorm, (ae_restrict_iff' hJ).mp hZnorm]
      with t hBt hρt hWt hZt
    by_cases ht : t ∈ J
    · rw [indicator_of_mem ht]
      have hW' : ‖W t‖ ≤ Ew := by rw [show W t = w t from indicator_of_mem ht _]; exact hWt ht
      have hZ' : ‖Z₁ t‖ ≤ E₁ := by rw [show Z₁ t = z₁ t from indicator_of_mem ht _]; exact hZt ht
      have hAop : ‖rootProjectedAffineAnnularComm p (B t)‖ ≤
          (C * SchwartzMap.seminorm ℂ 1 1 p) * Bcap :=
        (norm_rootProjectedAffineAnnularComm_le p (B t)).trans
          (mul_le_mul_of_nonneg_left hBt (by positivity))
      have hNop : ‖rootProjectedNonaffineAnnularComm p (ρ t)‖ ≤ 2 * C ^ 2 * (9 * (2 * Real.pi) * ρcap) :=
        norm_rootProjectedNonaffineAnnularComm_le p (ρ t) hρcap hρt
      exact (norm_add_le _ _).trans (add_le_add
        (((rootProjectedAffineAnnularComm p (B t)).le_of_opNorm_le hAop (W t)).trans
          (mul_le_mul_of_nonneg_left hW' (by dsimp only [C]; positivity)))
        (((rootProjectedNonaffineAnnularComm p (ρ t)).le_of_opNorm_le hNop (Z₁ t)).trans
          (mul_le_mul_of_nonneg_left hZ' (by dsimp only [C]; positivity))))
    · rw [indicator_of_notMem ht]
      dsimp only [comm, Acomm, Ncomm]
      rw [show W t = 0 from indicator_of_notMem ht _, show Z₁ t = 0 from indicator_of_notMem ht _,
        map_zero, map_zero, add_zero, norm_zero]
  have hComm : MemLp comm (4 / 3) μ := MemLp.of_bound (hAff.add hNon) cap (hpoint.mono fun t ht => by
    by_cases h : t ∈ J
    · simpa only [indicator_of_mem h] using ht
    · exact (ht.trans_eq (indicator_of_notMem h _)).trans hcap)
  have hCommNorm := norm_toLp_fourThirds_le_of_supportedCap hJ hComm hcap hpoint
  have hCommENN : eLpNorm comm (4 / 3) μ ≤ ENNReal.ofReal (cap * (μ J).toReal ^ (3 / 4 : ℝ)) := by
    rw [← ENNReal.ofReal_toReal hComm.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by simpa only [Lp.norm_toLp] using hCommNorm)
  let signed (i : Fin 9) := annularCoreSignedResidual residual i
  have hSigned (i : Fin 9) : MemLp (signed i) (4 / 3) μ := by
    unfold signed annularCoreSignedResidual
    split
    · exact (hResidual i).neg
    · exact hResidual i
  have hSignedNorm (i : Fin 9) : eLpNorm (signed i) (4 / 3) μ = eLpNorm (residual i) (4 / 3) μ := by
    unfold signed annularCoreSignedResidual
    split
    · exact eLpNorm_neg (residual i) _ _
    · rfl
  have hProjected : projected =ᵐ[μ] -core + ∑ i ∈ Finset.univ, signed i := by
    filter_upwards [hEq] with t ht
    rw [ht]
    simp only [annularProjectedCoreEquationRhs, Pi.add_apply, Pi.neg_apply, Finset.sum_apply, signed]
    congr 1
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := (inferInstance : Fact (1 ≤ (4 / 3 : ℝ≥0∞))).out
  obtain ⟨hMem, hNorm⟩ := memLp_eLpNorm_annularTransition_of_projected_equation hp P Finset.univ
    signed hComm hCore.neg (fun i _ => hSigned i) hProjected
  have hBand (t : ℝ) : U t ∈ packetFourierBand (K ∪ Ktransition) := by
    exact rootSmoothAnnularCollarForce_mem_packetFourierBand p hP (B t) (ρ t) (W t) (Z₁ t)
      (projected t) (hTransition t)
  refine ⟨hBand, hMem, hNorm.trans ?_⟩
  rw [eLpNorm_neg]
  simp only [hSignedNorm]
  exact add_le_add hCommENN le_rfl

end NavierStokes
