import RootChannelAffineCommutator
import RootChannelMaskBand
import RootFiniteMaskContraction
import RootMovingMaskContinuity
import AffineBandContinuumTest
import PeriodicAffineComplexPressureTest
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Signal" => Lp ℂ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : NormedSpace ℝ Packet := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem inner_finiteRootChannel_swap {ι : Type*}
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (u v : Signal) :
    ⟪finiteRootChannel I p hp hb ψ hψ a ha ha₁ u, v⟫_ℂ =
      ⟪u, finiteRootChannel I p hp hb ψ hψ a ha ha₁ v⟫_ℂ := by
  let P (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  let A (j : ι) := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (ha₁ j)
  change ⟪∑ j ∈ I, P j (A j (P j u)), v⟫_ℂ = ⟪u, ∑ j ∈ I, P j (A j (P j v))⟫_ℂ
  rw [sum_inner, inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  let L := (P j).comp ((A j).comp (P j))
  have hP : (P j).adjoint = P j := rootFourierBand_adjoint (p j) (hp j) (hb j)
  have hA : (A j).adjoint = A j := by
    unfold A shortTimeAntiWick antiWick
    simp only [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      realL2Multiplier_adjoint_eq, ContinuousLinearMap.comp_assoc]
  have hL : L.adjoint = L := by
    simp only [L, ContinuousLinearMap.adjoint_comp, hP, hA, ContinuousLinearMap.comp_assoc]
  have h := L.adjoint_inner_right u v
  rw [hL] at h
  exact h.symm

private theorem inner_finiteRootVelocity_swap {ι : Type*}
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (u v : Packet) :
    ⟪finiteRootVelocity I p hp hb ψ hψ a ha ha₁ u, v⟫_ℝ =
      ⟪u, finiteRootVelocity I p hp hb ψ hψ a ha ha₁ v⟫_ℝ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let Q := finiteRootVelocity I p hp hb ψ hψ a ha ha₁
  let W := finiteRootChannel I p hp hb ψ hψ a ha ha₁
  have hCoordinate (w : Packet) : C (Q w) = WithLp.toLp 2 (fun i => W (C w i)) :=
    C.apply_symm_apply _
  have h : ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := by
    rw [← C.inner_map_map (Q u) v, ← C.inner_map_map u (Q v), hCoordinate u, hCoordinate v]
    simp only [PiLp.inner_apply]
    apply Finset.sum_congr rfl
    intro i _
    exact inner_finiteRootChannel_swap I p hp hb ψ hψ a ha ha₁ (C u i) (C v i)
  exact congrArg Complex.re h

set_option maxHeartbeats 900000 in
private theorem exists_rootResidualTest_joint_representative
    {X : Type*} [TopologicalSpace X] {K : Set V} (hK : IsCompact K)
    (z : X → Packet) (hz : Continuous z) (hBand : ∀ t, z t ∈ packetFourierBand K) :
    ∃ Ψ : V × X → C³, Continuous Ψ ∧
      ∀ t, (fun y => Ψ (y, t)) =ᵐ[vol] (z t : V → C³) := by
  let F : Packet ≃ₗᵢ[ℂ] Packet := Lp.fourierTransformₗᵢ V C³
  let Ψ (w : V × X) := bandReconstruction K hK w.1 (F (z w.2))
  have hFreq : Continuous (fun t : X => F (z t)) := F.continuous.comp hz
  have hInput : Continuous (fun w : V × X => (F (z w.2), w.1)) :=
    (hFreq.comp continuous_snd).prodMk continuous_fst
  have hReconstruction := @continuous_bandReconstruction_joint K hK
  have hJoint := hReconstruction.comp hInput
  refine ⟨Ψ, hJoint, ?_⟩
  intro t
  exact ae_bandReconstruction_fourier_eq hK (z t) (hBand t)

private theorem rootResidualTest_inner_eq_physical_integral
    (u z : Packet) (f : V → Space) (g : V → C³)
    (hu : ∀ᵐ y ∂vol, u y = complexAffineVelocity (f y))
    (hz : g =ᵐ[vol] (z : V → C³)) :
    ⟪u, z⟫_ℝ = ∫ y : V, dotVelocity (complexPacketRealVelocity (g y)) (f y) := by
  calc
    _ = (∫ y : V, ⟪u y, z y⟫_ℂ).re := congrArg Complex.re (L2.inner_def u z)
    _ = ∫ y : V, (⟪u y, z y⟫_ℂ).re :=
      (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) u z)).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hu, hz] with y hy hz'
      rw [hy, ← hz', re_inner_complexAffineVelocity_left] <;> rfl

private theorem inner_rootResidualTest_output_transpose
    (J T : Packet →L[ℝ] Packet) (u φ : Packet) :
    ⟪J (T u), φ⟫_ℝ = ⟪u, T.adjoint (J.adjoint φ)⟫_ℝ :=
  (J.adjoint_inner_right (T u) φ).symm.trans
    (T.adjoint_inner_right u (J.adjoint φ)).symm

private theorem norm_rootResidualTest_adjoint_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (J T : H →L[ℝ] H) (hJ : ‖J‖ ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (hT : ∀ u, ‖T u‖ ≤ B * ‖u‖) (φ : H) :
    ‖T.adjoint (J.adjoint φ)‖ ≤ B * ‖φ‖ := by
  have hJ' : ‖J.adjoint‖ ≤ 1 := by
    simpa only [ContinuousLinearMap.adjoint.norm_map] using hJ
  have hT' : ‖T.adjoint‖ ≤ B := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact ContinuousLinearMap.opNorm_le_bound T hB hT
  have hφ : ‖J.adjoint φ‖ ≤ ‖φ‖ :=
    (J.adjoint.le_opNorm φ).trans (mul_le_of_le_one_left (norm_nonneg _) hJ')
  exact ((T.adjoint).le_of_opNorm_le hT' (J.adjoint φ)).trans
    (mul_le_mul_of_nonneg_left hφ hB)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2800000 in
/-- Transpose the actual finite root mask and its negative Bessel readout
    to a continuous bandlimited physical test. This applies to the linear
    mask on the high source in the signed fixed-collar momentum equation. -/
theorem exists_finiteRootMask_residual_physical_test
    {X ι : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1) (hPartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : X → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j))
    (ha₁ : ∀ t j z, |a t j z| ≤ 1) (hMask : ∀ j ∈ I, ∀ z, Continuous (fun t => a t j z))
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (s : ℝ) (hs : 0 ≤ s)
    (T : X → Packet →L[ℝ] Packet) (hT : Continuous T) (B : X → ℝ) (hB : ∀ t, 0 ≤ B t)
    (hBound : ∀ t u, ‖T t u‖ ≤ B t * ‖u‖) (φ : X → Packet) (hφ : Continuous φ) :
    let Q (t : X) := finiteRootVelocity I p hp hb ψ hψ (a t) (ha t) (ha₁ t)
    ∃ z : X → Packet, ∃ Ψ : V × X → C³,
      Continuous z ∧ (∀ t, z t ∈ packetFourierBand K) ∧
      (∀ t, ‖z t‖ ≤ B t * ‖φ t‖) ∧ Continuous Ψ ∧
      (∀ t, (fun y => Ψ (y, t)) =ᵐ[vol] (z t : V → C³)) ∧
      (∀ t u, ⟪negativeBesselSnapshot s hs (T t (Q t u)), φ t⟫_ℝ = ⟪u, z t⟫_ℝ) ∧
      ∀ t (u : Packet) (f : V → Space),
        (∀ᵐ y ∂vol, u y = complexAffineVelocity (f y)) →
        ⟪negativeBesselSnapshot s hs (T t (Q t u)), φ t⟫_ℝ =
          ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (f y) := by
  intro Q
  let J : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  let test (t : X) := (T t).adjoint (J.adjoint (φ t))
  let z (t : X) := Q t (test t)
  have hAdjoint : Continuous (fun A : Packet →L[ℝ] Packet => A.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have htest : Continuous test :=
    (hAdjoint.comp hT).clm_apply (J.adjoint.continuous.comp hφ)
  have hz : Continuous z :=
    continuous_finiteRootVelocity_of_pointwise_continuous I p hp hb ψ hψ a ha ha₁ hMask htest
  have hBand (t : X) : z t ∈ packetFourierBand K :=
    finiteRootVelocity_mem_packetFourierBand I p hp hb ψ hψ (a t) (ha t) (ha₁ t) hOff (test t)
  have hJ := @norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) s hs
  have hnorm (t : X) : ‖z t‖ ≤ B t * ‖φ t‖ :=
    (norm_finiteRootVelocity_signed_le I p hp hb hPartition ψ hψ (a t) (ha t) (ha₁ t) (test t)).trans
      (norm_rootResidualTest_adjoint_le J (T t) hJ (hB t) (hBound t) (φ t))
  obtain ⟨Ψ, hΨ, hRep⟩ := @exists_rootResidualTest_joint_representative X _ K hK z hz hBand
  have hPair (t : X) (u : Packet) :
      ⟪negativeBesselSnapshot s hs (T t (Q t u)), φ t⟫_ℝ = ⟪u, z t⟫_ℝ :=
    (inner_rootResidualTest_output_transpose J (T t) (Q t u) (φ t)).trans
      (inner_finiteRootVelocity_swap I p hp hb ψ hψ (a t) (ha t) (ha₁ t) u (test t))
  exact ⟨z, Ψ, hz, hBand, hnorm, hΨ, hRep, hPair, fun t u f hu =>
    (hPair t u).trans (rootResidualTest_inner_eq_physical_integral u (z t) f (fun y => Ψ (y, t)) hu (hRep t))⟩

#print axioms exists_finiteRootMask_residual_physical_test

end NavierStokes
