import RootChannelMaskLinear
import RootProjectedStressForce
import RootForceFourierRestriction

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

private theorem rootFourierBand_coordinate_eq_zero_of_zero_on_band
    {K : Set V} {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hOff : ∀ ξ ∉ K, p ξ = 0) {u : Packet}
    (hU : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 u : Packet) ξ = 0) (i : Fin 3) :
    rootFourierBand p hp hb ((vectorL2Coordinates vol) u i) = 0 := by
  let v := (vectorL2Coordinates vol) u i
  let F := Lp.fourierTransformₗᵢ V ℂ
  apply F.injective
  rw [map_zero]
  apply Lp.ext
  filter_upwards [ae_fourier_rootFourierBand hp hb v, ae_fourier_vectorL2Coordinates u i, hU,
    Lp.coeFn_zero (μ := vol) (p := 2) (E := ℂ)] with ξ hP hV hu hZero
  change (𝓕 (rootFourierBand p hp hb v) : Signal) ξ = (0 : Signal) ξ
  change (0 : Signal) ξ = (0 : ℂ) at hZero
  rw [hZero, hP, hV]
  by_cases hξ : ξ ∈ K
  · rw [hu hξ, PiLp.zero_apply, mul_zero]
  · rw [hOff ξ hξ, Complex.ofReal_zero, zero_mul]

private theorem finiteRootVelocity_eq_zero_of_zero_on_band
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0) {u : Packet}
    (hU : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 u : Packet) ξ = 0) :
    finiteRootVelocity I p hp hb ψ hψ a ha hab u = 0 := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  have hCoordinate (i : Fin 3) : finiteRootChannel I p hp hb ψ hψ a ha hab (C u i) = 0 := by
    unfold finiteRootChannel
    apply Finset.sum_eq_zero
    intro j hj
    rw [rootFourierBand_coordinate_eq_zero_of_zero_on_band (hp j) (hb j) (hOff j hj) hU i, map_zero, map_zero]
  change C.symm (WithLp.toLp 2 (fun i => finiteRootChannel I p hp hb ψ hψ a ha hab (C u i))) = 0
  simp only [hCoordinate, ← Pi.zero_def, WithLp.toLp_zero, map_zero]

/-- The finite mask uses only frequencies in the union of its input bands. -/
theorem finiteRootVelocity_fourier_restriction_eq
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hK : MeasurableSet K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0) (u : Packet) :
    finiteRootVelocity I p hp hb ψ hψ a ha hab (𝓕⁻ (cutoffL2 hK (𝓕 u : Packet)) : Packet) =
      finiteRootVelocity I p hp hb ψ hψ a ha hab u := by
  let Q := finiteRootVelocityAddHom I p hp hb ψ hψ a ha hab
  let F := Lp.fourierTransformₗᵢ V C³
  let c := cutoffL2 hK (F u)
  let v := F.symm c
  have hFourier : F (u - v) = F u - c := by rw [map_sub, F.apply_symm_apply]
  have hBand : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 (u - v) : Packet) ξ = 0 := by
    change ∀ᵐ ξ ∂vol, ξ ∈ K → F (u - v) ξ = 0
    rw [hFourier]
    filter_upwards [Lp.coeFn_sub (F u) c, ae_cutoffL2_eq hK (F u)] with ξ hξ hc hMem
    change c ξ = K.indicator (F u : V → C³) ξ at hc
    rw [hξ, Pi.sub_apply, hc, indicator_of_mem hMem, sub_self]
  have hZero : Q (u - v) = 0 :=
    finiteRootVelocity_eq_zero_of_zero_on_band I p hp hb ψ hψ a ha hab hOff hBand
  rw [map_sub, sub_eq_zero] at hZero
  exact hZero.symm

private noncomputable def rootCoordinateCutoff {K : Set V} (hK : MeasurableSet K) : Packet →+ Packet where
  toFun := cutoffL2 hK
  map_zero' := by
    apply Lp.ext
    filter_upwards [ae_cutoffL2_eq hK (0 : Packet), Lp.coeFn_zero (μ := vol) (p := 2) (E := C³)] with ξ hξ h0
    rw [hξ, h0]
    by_cases h : ξ ∈ K <;> simp [h]
  map_add' := by
    intro f g
    apply Lp.ext
    filter_upwards [ae_cutoffL2_eq hK (f + g), ae_cutoffL2_eq hK f, ae_cutoffL2_eq hK g,
      Lp.coeFn_add f g, Lp.coeFn_add (cutoffL2 hK f) (cutoffL2 hK g)] with ξ hfg hf hg hAdd hSum
    rw [hfg, hSum, Pi.add_apply, hf, hg]
    by_cases h : ξ ∈ K <;> simp only [indicator_of_mem, indicator_of_notMem, h,
      not_false_eq_true, hAdd, Pi.add_apply, add_zero]

/-- The Fourier cutoff in the weak mask is additive on packet coordinates. -/
noncomputable def rootCoordinateCutoffAddHom {K : Set V} (hK : MeasurableSet K) : Packet →+ Packet :=
  rootCoordinateCutoff hK

@[simp] theorem rootCoordinateCutoffAddHom_apply {K : Set V} (hK : MeasurableSet K) (z : Packet) :
    rootCoordinateCutoffAddHom hK z = cutoffL2 hK z := rfl

set_option maxHeartbeats 1200000 in
/-- The exact finite shell mask, with an optional velocity readout, has an
    additive action on negative Bessel coordinates. It first restricts the
    input to the frequencies used by the same shell analysis. -/
theorem exists_negativeBessel_finiteRootVelocity_mask_with_bound
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (s : ℝ) (hs : 0 ≤ s) (T : Packet →+ Packet) :
    let J := negativeBesselSnapshot s hs
    let W (u : Packet) := T (finiteRootVelocity I p hp hb ψ hψ a ha hab u)
    ∃ Q : Packet →+ Packet, (∀ u, Q (J u) = J (W u)) ∧
      ∀ C ≥ (0 : ℝ), (∀ u, ‖J (W u)‖ ≤ C * ‖J u‖) → ∀ z, ‖Q z‖ ≤ C * ‖z‖ := by
  intro J W
  let C := rootCoordinateCutoff hK.isClosed.measurableSet
  let N := @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ _) s hs
  let Q := finiteRootVelocityAddHom I p hp hb ψ hψ a ha hab
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs
  have hc (z : Packet) : ∀ᵐ ξ ∂vol, ξ ∉ K → C z ξ = 0 := by
    filter_upwards [ae_cutoffL2_eq hK.isClosed.measurableSet z] with ξ hξ hOut
    change cutoffL2 hK.isClosed.measurableSet z ξ = 0
    rw [hξ, indicator_of_notMem hOut]
  have hCoord (z : Packet) : J (B (C z)) = C z := (hB (C z) (hc z)).2
  refine ⟨N.toAddMonoidHom.comp (T.comp (Q.comp (B.toAddMonoidHom.comp C))), ?_, ?_⟩
  · intro u
    have hBz : B (C (J u)) = (𝓕⁻ (cutoffL2 hK.isClosed.measurableSet (𝓕 u : Packet)) : Packet) := by
      apply negativeBesselSnapshot_injective s hs
      change J (B (C (J u))) = negativeBesselSnapshot s hs _
      rw [hCoord, negativeBesselSnapshot_fourier_restriction]
      rfl
    change N (T (Q (B (C (J u))))) = N (T (Q u))
    rw [hBz]
    exact congrArg (fun w => N (T w)) (finiteRootVelocity_fourier_restriction_eq I p hp hb ψ hψ a ha hab
      hK.isClosed.measurableSet hOff u)
  · intro M hM hBound z
    change ‖J (W (B (C z)))‖ ≤ M * ‖z‖
    refine (hBound (B (C z))).trans ?_
    rw [hCoord]
    exact mul_le_mul_of_nonneg_left (norm_cutoffL2_le hK.isClosed.measurableSet z) hM

/-- The weak-coordinate action agrees with applying the finite mask to a
    physical packet and then taking its negative Bessel coordinate. -/
theorem exists_negativeBessel_finiteRootVelocity_mask
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hK : IsCompact K) (hOff : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    (s : ℝ) (hs : 0 ≤ s) (T : Packet →+ Packet) :
    ∃ Q : Packet →+ Packet, ∀ u,
      Q (negativeBesselSnapshot s hs u) =
        negativeBesselSnapshot s hs (T (finiteRootVelocity I p hp hb ψ hψ a ha hab u)) := by
  obtain ⟨Q, hQ, _⟩ := exists_negativeBessel_finiteRootVelocity_mask_with_bound I p hp hb ψ hψ a ha hab
    hK hOff s hs T
  exact ⟨Q, hQ⟩

end NavierStokes
