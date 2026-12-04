import RootRetainedCollarDetector
import RootVectorMaskTransport
import AffineBesselLeray

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

theorem finiteRootVelocity_compLpL {ι : Type*} (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    finiteRootVelocity I p hp hb ψ hψ a ha hab (D.compLpL 2 vol u) =
      D.compLpL 2 vol (finiteRootVelocity I p hp hb ψ hψ a ha hab u) := by
  let U := ContinuousLinearMap.id ℂ Signal
  have hId (v : Packet) : rootVectorSignalTransport U v = v := by
    let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    apply C.injective
    apply PiLp.ext
    intro i
    change C (rootVectorSignalTransport U v) i = C v i
    rw [vectorL2Coordinates_rootVectorSignalTransport]
    rfl
  simpa only [hId] using finiteRootVelocity_transport_of_matched_channels
    I p p hp hb hp hb ψ ψ hψ hψ a a ha hab ha hab U D (fun _ _ _ => rfl) u

set_option maxHeartbeats 1600000 in
/-- The affine Leray projection preserves the metric pairing against any
    packet already solenoidal in the same affine frame. -/
theorem inner_affinePhysicalLeray_metric_eq_of_solenoidal
    (D : C³ ≃L[ℂ] C³) (w u : Packet) (hu : affinePhysicalLeray D u = u) :
    let L := D.toContinuousLinearMap.compLpL 2 vol
    ⟪L (affinePhysicalLeray D w), L u⟫_ℂ = ⟪L w, L u⟫_ℂ := by
  intro L
  let F := Lp.fourierTransformₗᵢ V C³
  let y : Packet := 𝓕 u
  let x : Packet := 𝓕 w
  let P := affineBesselLerayCoordinate D
  have hy : P y = y := by
    have h := congrArg (fun v : Packet => (𝓕 v : Packet)) hu
    change (𝓕 (affinePhysicalLeray D u) : Packet) = 𝓕 u at h
    rw [fourier_affinePhysicalLeray] at h
    exact h
  have hsol : ∀ᵐ ξ ∂vol, ⟪D (affineFrequencyCovector ξ), D (y ξ)⟫_ℂ = 0 := by
    have hpoint := coeFn_affineBesselLerayCoordinate D y
    rw [show affineBesselLerayCoordinate D y = y from hy] at hpoint
    filter_upwards [hpoint] with ξ hξ
    rw [hξ, affineBesselLeraySymbol_solenoidal]
  have hL (z : Packet) : (𝓕 (L z) : Packet) = L (𝓕 z) :=
    fourier_compLpL D.toContinuousLinearMap z
  rw [← F.inner_map_map (L (affinePhysicalLeray D w)) (L u), ← F.inner_map_map (L w) (L u)]
  change ⟪(𝓕 (L (affinePhysicalLeray D w)) : Packet), (𝓕 (L u) : Packet)⟫_ℂ =
    ⟪(𝓕 (L w) : Packet), (𝓕 (L u) : Packet)⟫_ℂ
  rw [hL, hL, hL, fourier_affinePhysicalLeray]
  change ⟪L (P x), L y⟫_ℂ = ⟪L x, L y⟫_ℂ
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := vol) (P x),
    D.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := vol) x,
    D.toContinuousLinearMap.coeFn_compLpL (p := 2) (μ := vol) y,
    coeFn_affineBesselLerayCoordinate D x, hsol] with ξ hw hx hy' hp hξ
  change (L (P x)) ξ = D ((P x) ξ) at hw
  change (L x) ξ = D (x ξ) at hx
  change (L y) ξ = D (y ξ) at hy'
  change ⟪(L (P x)) ξ, (L y) ξ⟫_ℂ = ⟪(L x) ξ, (L y) ξ⟫_ℂ
  rw [hw, hx, hy', hp, affineBesselLeraySymbol_apply, map_sub, map_smul,
    inner_sub_left, inner_smul_left, hξ, mul_zero, sub_zero]

/-- After affine Leray, the actual collar retains exactly the detector
    mass of the input expressed in the affine metric. -/
theorem re_inner_affineLeray_finiteRootVelocity_eq_sum_maskMass {ι : Type*}
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (D : C³ ≃L[ℂ] C³) (u : Packet) (hu : affinePhysicalLeray D u = u) :
    let L := D.toContinuousLinearMap.compLpL 2 vol
    let W := affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u)
    (⟪L W, L u⟫_ℂ).re =
      ∑ j ∈ I, ∫ z, a j z * ‖rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) (L u) z‖ ^ 2
        ∂phaseVolume := by
  intro L W
  have hmetric := inner_affinePhysicalLeray_metric_eq_of_solenoidal D
    (finiteRootVelocity I p hp hb ψ hψ a ha hab u) u hu
  change ⟪L W, L u⟫_ℂ = ⟪L (finiteRootVelocity I p hp hb ψ hψ a ha hab u), L u⟫_ℂ at hmetric
  rw [hmetric, ← finiteRootVelocity_compLpL I p hp hb ψ hψ a ha hab D.toContinuousLinearMap u]
  exact re_inner_finiteRootVelocity_eq_sum_maskMass I p hp hb ψ hψ a ha hab (L u)

set_option maxHeartbeats 950000 in
/-- A marked collar plateau gives an ordinary (L^2) lower bound after
    affine Leray, with the detector evaluated on the metric input. -/
theorem rootCollarPlateauMass_le_norm_affineLeray_finiteRootVelocity
    {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (J : Finset κ) (shell : κ → ι) {i : κ}
    (hi : i ∈ J) (hshell : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → V × V → ℝ) (hm : ∀ j ∈ J, Measurable (profile j))
    (hprofile : ∀ j ∈ J, ∀ z, profile j z ∈ Icc (0 : ℝ) 1)
    {B : Set (V × V)} (hB : MeasurableSet B) (hplateau : ∀ z ∈ B, profile i z = 1)
    (D : C³ ≃L[ℂ] C³) (u : Packet) (hu : affinePhysicalLeray D u = u) :
    let L := D.toContinuousLinearMap.compLpL 2 vol
    let a := rootShellCollarMask J shell profile
    let ha := measurable_rootShellCollarMask J shell profile hm
    let hab (j : ι) (z : V × V) : |a j z| ≤ 1 := by
      have h := rootShellCollarMask_bounds J shell profile hprofile j z
      exact (abs_of_nonneg h.1).trans_le h.2
    let W := affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u)
    (∫ z in B, ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i))
      (ψ (shell i)) (hψ (shell i)) (L u) z‖ ^ 2 ∂phaseVolume) ≤
      (‖D.toContinuousLinearMap‖ * ‖L u‖) * ‖W‖ := by
  intro L a ha hab W
  have hmetric := inner_affinePhysicalLeray_metric_eq_of_solenoidal D
    (finiteRootVelocity I p hp hb ψ hψ a ha hab u) u hu
  change ⟪L W, L u⟫_ℂ = ⟪L (finiteRootVelocity I p hp hb ψ hψ a ha hab u), L u⟫_ℂ at hmetric
  have hmass := rootCollarPlateauMass_le_re_inner_finiteRootVelocity
    I J shell hi hshell p hp hb ψ hψ profile hm hprofile hB hplateau (L u)
  change _ ≤ (⟪finiteRootVelocity I p hp hb ψ hψ a ha hab (L u), L u⟫_ℂ).re at hmass
  rw [finiteRootVelocity_compLpL I p hp hb ψ hψ a ha hab D.toContinuousLinearMap u, ← hmetric] at hmass
  have hNorm : ‖L W‖ ≤ ‖D.toContinuousLinearMap‖ * ‖W‖ :=
    L.le_of_opNorm_le (ContinuousLinearMap.norm_compLpL_le _) W
  calc
    _ ≤ (⟪L W, L u⟫_ℂ).re := hmass
    _ ≤ ‖L W‖ * ‖L u‖ := (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
    _ ≤ (‖D.toContinuousLinearMap‖ * ‖W‖) * ‖L u‖ :=
      mul_le_mul_of_nonneg_right hNorm (norm_nonneg _)
    _ = _ := by ring

end NavierStokes
