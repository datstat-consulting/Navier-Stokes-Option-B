import RootShellCollarMask
import RootChannelAffineCommutator

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

private theorem integrable_rootDetector_weightedMass {E : Type*} [NormedAddCommGroup E]
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1)
    (v : Lp E 2 phaseVolume) : Integrable (fun z => a z * ‖v z‖ ^ 2) phaseVolume := by
  have hm := Lp.aestronglyMeasurable v
  have hi := (memLp_two_iff_integrable_sq_norm hm).mp (Lp.memLp v)
  refine hi.mono' (ha.aestronglyMeasurable.mul (hm.norm.pow 2)) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg ‖v z‖)]
  exact mul_le_of_le_one_left (sq_nonneg _) (hb z)

set_option maxHeartbeats 1450000 in
/-- The quadratic form of the finite root velocity mask is the sum of
    the weighted vector phase masses of its shells. -/
theorem re_inner_finiteRootVelocity_eq_sum_maskMass {ι : Type*}
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : Packet) :
    (⟪finiteRootVelocity I p hp hb ψ hψ a ha hab u, u⟫_ℂ).re =
      ∑ j ∈ I, ∫ z, a j z * ‖rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) u z‖ ^ 2
        ∂phaseVolume := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let D := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  let T (j : ι) := shortTimeFourierIsometry (ψ j) (hψ j)
  let v (j : ι) (i : Fin 3) := T j (P j (C u i))
  let W := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  have hComponent (i : Fin 3) :
      C W i = ∑ j ∈ I, P j (shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (P j (C u i))) := by
    change C (C.symm (WithLp.toLp 2 (fun i => finiteRootChannel I p hp hb ψ hψ a ha hab (C u i)))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hInner (i : Fin 3) :
      (⟪C W i, C u i⟫_ℂ).re = ∑ j ∈ I, ∫ z, a j z * ‖v j i z‖ ^ 2 ∂phaseVolume := by
    rw [hComponent, sum_inner, Complex.re_sum]
    apply Finset.sum_congr rfl
    intro j _
    let g := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (P j (C u i))
    have hP : (P j).adjoint = P j := rootFourierBand_adjoint (p j) (hp j) (hb j)
    calc
      (⟪P j g, C u i⟫_ℂ).re = (⟪(P j).adjoint g, C u i⟫_ℂ).re := by rw [hP]
      _ = (⟪g, P j (C u i)⟫_ℂ).re := by rw [ContinuousLinearMap.adjoint_inner_left]
      _ = _ := antiWick_quadratic (T j) (ha j) (hab j) _
  have hMass (j : ι) :
      (∑ i, ∫ z, a j z * ‖v j i z‖ ^ 2 ∂phaseVolume) =
        ∫ z, a j z * ‖rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) u z‖ ^ 2 ∂phaseVolume := by
    rw [← integral_finset_sum Finset.univ (fun i _ => integrable_rootDetector_weightedMass (a j) (ha j) (hab j) (v j i))]
    apply integral_congr_ae
    filter_upwards [ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 (v j))] with z hz
    change (∑ i, a j z * ‖v j i z‖ ^ 2) = a j z * ‖D.symm (WithLp.toLp 2 (v j)) z‖ ^ 2
    rw [show D.symm (WithLp.toLp 2 (v j)) z = WithLp.toLp 2 (fun i => v j i z) from hz,
      EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  calc
    (⟪W, u⟫_ℂ).re = ∑ i : Fin 3, (⟪C W i, C u i⟫_ℂ).re := by
      rw [← C.inner_map_map W u, PiLp.inner_apply, Complex.re_sum]
    _ = ∑ i : Fin 3, ∑ j ∈ I, ∫ z, a j z * ‖v j i z‖ ^ 2 ∂phaseVolume :=
      Finset.sum_congr rfl (fun i _ => hInner i)
    _ = _ := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl (fun j _ => hMass j)

set_option maxHeartbeats 900000 in
/-- A first-hit phase mass on a collar plateau is retained by the actual
    finite union mask, including when other collars share its shell. -/
theorem rootCollarPlateauMass_le_re_inner_finiteRootVelocity
    {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (J : Finset κ) (shell : κ → ι) {i : κ}
    (hi : i ∈ J) (hshell : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → V × V → ℝ) (hm : ∀ j ∈ J, Measurable (profile j))
    (hprofile : ∀ j ∈ J, ∀ z, profile j z ∈ Icc (0 : ℝ) 1)
    {B : Set (V × V)} (hB : MeasurableSet B) (hplateau : ∀ z ∈ B, profile i z = 1)
    (u : Packet) :
    let a := rootShellCollarMask J shell profile
    let ha := measurable_rootShellCollarMask J shell profile hm
    let hab (j : ι) (z : V × V) : |a j z| ≤ 1 := by
      have h := rootShellCollarMask_bounds J shell profile hprofile j z
      exact (abs_of_nonneg h.1).trans_le h.2
    (∫ z in B, ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i))
      (ψ (shell i)) (hψ (shell i)) u z‖ ^ 2 ∂phaseVolume) ≤
      (⟪finiteRootVelocity I p hp hb ψ hψ a ha hab u, u⟫_ℂ).re := by
  intro a ha hab
  let v (j : ι) := rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) u
  let mass (j : ι) (z : V × V) := a j z * ‖v j z‖ ^ 2
  have hnonneg (j : ι) (z : V × V) : 0 ≤ mass j z :=
    mul_nonneg (rootShellCollarMask_bounds J shell profile hprofile j z).1 (sq_nonneg _)
  have hMassInt (j : ι) : Integrable (mass j) phaseVolume :=
    integrable_rootDetector_weightedMass (a j) (ha j) (hab j) (v j)
  have hIntegrable : Integrable (fun z => ‖v (shell i) z‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v (shell i)))).mp (Lp.memLp (v (shell i)))
  rw [re_inner_finiteRootVelocity_eq_sum_maskMass]
  calc
    _ = ∫ z, B.indicator (fun z => ‖v (shell i) z‖ ^ 2) z ∂phaseVolume := (integral_indicator hB).symm
    _ ≤ ∫ z, mass (shell i) z ∂phaseVolume := by
      refine integral_mono (hIntegrable.indicator hB) (hMassInt (shell i)) (fun z => ?_)
      by_cases hz : z ∈ B
      · rw [Set.indicator_of_mem hz]
        have hOne : a (shell i) z = 1 :=
          rootShellCollarMask_eq_one_of_plateau shell profile hi (hplateau z hz)
        simp only [mass, hOne, one_mul, le_refl]
      · rw [Set.indicator_of_notMem hz]
        exact hnonneg _ _
    _ ≤ _ := by
      change (∫ z, mass (shell i) z ∂phaseVolume) ≤ ∑ j ∈ I, ∫ z, mass j z ∂phaseVolume
      exact Finset.single_le_sum (f := fun j => ∫ z, mass j z ∂phaseVolume)
        (fun j _ => integral_nonneg (hnonneg j)) hshell

end NavierStokes
