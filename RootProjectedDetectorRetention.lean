import RootPointDetectorProjectedEnergy
import AffineLerayAdjointRange
import RootPacketRealProjection

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol
local notation "PhasePacket" => Lp C³ 2 phaseVolume
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private noncomputable def vectorPhaseMask (a : V × V → ℝ) (ha : Measurable a)
    (hb : ∀ z, |a z| ≤ 1) (f : PhasePacket) : PhasePacket :=
  (vectorL2Coordinates phaseVolume).symm (WithLp.toLp 2 fun i =>
    realL2Multiplier a ha hb (vectorL2Coordinates phaseVolume f i))

private theorem ae_vectorPhaseMask (a : V × V → ℝ) (ha : Measurable a)
    (hb : ∀ z, |a z| ≤ 1) (f : PhasePacket) :
    ∀ᵐ z ∂phaseVolume, vectorPhaseMask a ha hb f z = (a z : ℂ) • f z := by
  let D := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let g (i : Fin 3) := realL2Multiplier a ha hb (D f i)
  have hm (i : Fin 3) : ∀ᵐ z ∂phaseVolume, g i z = (a z : ℂ) * (D f i) z :=
    coeFn_realL2Multiplier ha hb (D f i)
  have hf (i : Fin 3) : ∀ᵐ z ∂phaseVolume, (D f i) z = f z i :=
    ae_vectorL2Coordinates phaseVolume f i
  filter_upwards [ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 g),
    ae_all_iff.mpr hm, ae_all_iff.mpr hf] with z hz hmz hfz
  change D.symm (WithLp.toLp 2 g) z = _
  rw [hz]
  exact PiLp.ext fun i => (hmz i).trans (congrArg ((a z : ℂ) * ·) (hfz i))

private theorem inner_vectorPhaseMask_swap (a : V × V → ℝ) (ha : Measurable a)
    (hb : ∀ z, |a z| ≤ 1) (f g : PhasePacket) :
    ⟪vectorPhaseMask a ha hb f, g⟫_ℂ = ⟪f, vectorPhaseMask a ha hb g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ae_vectorPhaseMask a ha hb f, ae_vectorPhaseMask a ha hb g] with z hf hg
  rw [hf, hg, inner_smul_left, inner_smul_right, Complex.conj_ofReal]

private theorem norm_vectorPhaseMask_sub_le_plateau_exterior
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ z, |a z| ≤ 1)
    (hRange : ∀ z, a z ∈ Icc (0 : ℝ) 1) {B : Set (V × V)} (hB : MeasurableSet B)
    (hPlateau : ∀ z ∈ B, a z = 1) (g : PhasePacket) :
    ‖vectorPhaseMask a ha hb g - g‖ ≤ ‖cutoffL2 hB.compl g‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [Lp.coeFn_sub (vectorPhaseMask a ha hb g) g,
    ae_vectorPhaseMask a ha hb g, ae_cutoffL2_eq hB.compl g] with z hSub hMask hCut
  have hDelta : (a z : ℂ) • g z - g z = ((a z : ℂ) - 1) • g z := by
    rw [sub_smul, one_smul]
  rw [hSub, Pi.sub_apply, hMask, hCut, hDelta, norm_smul]
  by_cases hz : z ∈ B
  · rw [hPlateau z hz, Complex.ofReal_one, sub_self, norm_zero, zero_mul]
    exact norm_nonneg _
  · have hz' : z ∈ Bᶜ := hz
    rw [indicator_of_mem hz', ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hAbs : |a z - 1| ≤ 1 := by
      rw [abs_of_nonpos (sub_nonpos.mpr (hRange z).2)]
      linarith only [(hRange z).1]
    exact mul_le_of_le_one_left (norm_nonneg _) hAbs

set_option maxHeartbeats 3000000 in
/-- The actual root synthesis paired with a detector equals the sum
    of the signed vector phase pairings in its shells. -/
theorem inner_finiteRootVelocity_eq_sum_phaseMask {ι : Type*}
    (I : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u v : Packet) :
    let A (j : ι) := rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j)
    ⟪finiteRootVelocity I p hp hb ψ hψ a ha hab u, v⟫_ℂ =
      ∑ j ∈ I, ⟪vectorPhaseMask (a j) (ha j) (hab j) (A j u), A j v⟫_ℂ := by
  intro A
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let D := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  let T (j : ι) := shortTimeFourierIsometry (ψ j) (hψ j)
  let Z (j : ι) (w : Packet) (i : Fin 3) := T j (P j (C w i))
  let M (j : ι) := realL2Multiplier (a j) (ha j) (hab j) (μ := phaseVolume)
  let W := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  have hComponent (i : Fin 3) :
      C W i = ∑ j ∈ I, P j (shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (P j (C u i))) := by
    change C (C.symm (WithLp.toLp 2 (fun i => finiteRootChannel I p hp hb ψ hψ a ha hab (C u i)))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
    rfl
  have hInner (i : Fin 3) : ⟪C W i, C v i⟫_ℂ = ∑ j ∈ I, ⟪M j (Z j u i), Z j v i⟫_ℂ := by
    rw [hComponent, sum_inner]
    refine Finset.sum_congr rfl fun j _ => ?_
    let g := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (P j (C u i))
    change ⟪P j g, C v i⟫_ℂ = _
    have hP : (P j).adjoint = P j := rootFourierBand_adjoint (p j) (hp j) (hb j)
    calc
      _ = ⟪(P j).adjoint g, C v i⟫_ℂ := by rw [hP]
      _ = ⟪g, P j (C v i)⟫_ℂ := ContinuousLinearMap.adjoint_inner_left _ _ _
      _ = _ := ?_
    change ⟪(T j).toContinuousLinearMap.adjoint (M j (Z j u i)), P j (C v i)⟫_ℂ = _
    exact ContinuousLinearMap.adjoint_inner_left _ _ _
  have hPhase (j : ι) :
      (∑ i : Fin 3, ⟪M j (Z j u i), Z j v i⟫_ℂ) =
        ⟪vectorPhaseMask (a j) (ha j) (hab j) (A j u), A j v⟫_ℂ := by
    rw [← D.inner_map_map, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ⟪M j (Z j u i), Z j v i⟫_ℂ =
      ⟪D (D.symm (WithLp.toLp 2 (fun i => M j (D (A j u) i)))) i, D (A j v) i⟫_ℂ
    have hD (w : Packet) : D (A j w) = WithLp.toLp 2 (Z j w) := D.apply_symm_apply _
    rw [D.apply_symm_apply, hD u, hD v]
  change ⟪W, v⟫_ℂ = _
  rw [← C.inner_map_map W v, PiLp.inner_apply]
  simp_rw [hInner]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => hPhase j

private theorem rootVelocityPacketAnalysis_zero_of_off_detector_band
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hOff : ∀ ξ ∈ K, p ξ = 0) (v : Packet) (hv : v ∈ packetFourierBand K) :
    rootVelocityPacketAnalysis p hp hb ψ hψ v = 0 := by
  have hAe : ∀ᵐ ξ ∂vol, ‖(p ξ : ℂ) • (𝓕 v : Packet) ξ‖ ^ 2 = 0 := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 v : Packet) ξ = 0 at hv
    filter_upwards [hv] with ξ hξ
    by_cases hm : ξ ∈ K
    · simp [hOff ξ hm]
    · simp [hξ hm]
  have h := norm_sq_rootVelocityPacketAnalysis_eq_fourier p hp hb ψ hψ v
  rw [integral_congr_ae hAe, integral_zero] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)

set_option maxHeartbeats 3800000 in
/-- A real transverse detector reads through the actual cutoff's
    finite collar mask and affine Leray projection. Only the projected
    input on the marked shell enters the error. -/
theorem norm_realAffineProjected_rootShellCollarVelocity_ge_of_detector
    {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (J : Finset κ) (shell : κ → ι) {i : κ}
    (hi : i ∈ J) (hshell : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : κ → V × V → ℝ) (hm : ∀ j ∈ J, Measurable (profile j))
    (hprofile : ∀ j ∈ J, ∀ z, profile j z ∈ Icc (0 : ℝ) 1)
    {B : Set (V × V)} (hB : MeasurableSet B) (hplateau : ∀ z ∈ B, profile i z = 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p (shell i) ξ = 1)
    (D : C³ ≃L[ℂ] C³) (u v : Packet) (hv : v ∈ annularEuclideanSolenoidalBand K)
    (vReal : V → Space) (hReal : ∀ᵐ y ∂vol, v y = complexAffineVelocity (vReal y))
    {M d : ℝ} (hM : 0 < M) (hd : 0 < d) (hvNorm : ‖v‖ ≤ 1)
    (hu : ‖rootFrequencyProjectedForce (p (shell i)) (hp (shell i)) (hb (shell i)) u‖ ≤ M)
    (hRead : d ≤ |(⟪u, v⟫_ℂ).re|) :
    let A (j : ι) := rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j)
    let a := rootShellCollarMask J shell profile
    let ha := measurable_rootShellCollarMask J shell profile hm
    let hab (j : ι) (z : V × V) := by
      have hz := rootShellCollarMask_bounds J shell profile hprofile j z
      exact (abs_of_nonneg hz.1).trans_le hz.2
    ‖cutoffL2 hB.compl (A (shell i) v)‖ ≤ d / (2 * M) →
    d / 2 ≤ ‖rootPacketRealProjection (affinePhysicalLeray D (finiteRootVelocity I p hp hb ψ hψ a ha hab u))‖ := by
  classical
  intro A a ha hab hTail
  let j₀ := shell i
  let W := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  let Wp := rootPacketRealProjection (affinePhysicalLeray D W)
  obtain ⟨hBand, hSol⟩ := mem_annularEuclideanSolenoidalBand.mp hv
  have hOff (j : ι) (hj : j ∈ I) (hne : j ≠ j₀) (ξ : V) (hξ : ξ ∈ K) : p j ξ = 0 := by
    have hMem : j ∈ I.erase j₀ := Finset.mem_erase.mpr ⟨hne, hj⟩
    have hPart := hpartition ξ
    rw [← Finset.sum_erase_add I (fun k => p k ξ ^ 2) hshell, hOne ξ hξ, one_pow] at hPart
    have hLe := Finset.single_le_sum (fun k (_ : k ∈ I.erase j₀) => sq_nonneg (p k ξ)) hMem
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith only [hLe, hPart]) (sq_nonneg _))
  have hSingle : ⟪W, v⟫_ℂ = ⟪vectorPhaseMask (a j₀) (ha j₀) (hab j₀) (A j₀ u), A j₀ v⟫_ℂ := by
    rw [show ⟪W, v⟫_ℂ = ∑ j ∈ I, ⟪vectorPhaseMask (a j) (ha j) (hab j) (A j u), A j v⟫_ℂ from
      inner_finiteRootVelocity_eq_sum_phaseMask I p hp hb ψ hψ a ha hab u v]
    apply Finset.sum_eq_single_of_mem j₀ hshell
    intro j hj hne
    have hZero : A j v = 0 := rootVelocityPacketAnalysis_zero_of_off_detector_band
      (p j) (hp j) (hb j) (ψ j) (hψ j) (fun ξ hξ => hOff j hj hne ξ hξ) v hBand
    rw [hZero, inner_zero_right]
  have hBase : (⟪A j₀ u, A j₀ v⟫_ℂ).re = (⟪u, v⟫_ℂ).re := by
    calc
      _ = (⟪A j₀ v, A j₀ u⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = (⟪v, u⟫_ℂ).re := congrArg Complex.re
        (inner_rootDetectorAnalysis_eq_of_supported (p j₀) (hp j₀) (hb j₀) (ψ j₀) (hψ j₀) hOne hBand u)
      _ = _ := inner_re_symm (𝕜 := ℂ) _ _
  have hCap : ‖A j₀ u‖ ≤ M := by
    change ‖rootVelocityPacketAnalysis (p j₀) (hp j₀) (hb j₀) (ψ j₀) (hψ j₀) u‖ ≤ M
    rw [rootVelocityPacketAnalysis_eq_unweighted_projected]
    exact (norm_rootDetectorAnalysis_le _ _ _ _ _ _).trans hu
  have hMaskError := norm_vectorPhaseMask_sub_le_plateau_exterior (a j₀) (ha j₀) (hab j₀)
    (rootShellCollarMask_bounds J shell profile hprofile j₀) hB
    (fun z hz => rootShellCollarMask_eq_one_of_plateau shell profile hi (hplateau z hz)) (A j₀ v)
  have hDifference : |(⟪W, v⟫_ℂ).re - (⟪u, v⟫_ℂ).re| ≤ d / 2 := by
    rw [hSingle, ← hBase, inner_vectorPhaseMask_swap, ← Complex.sub_re, ← inner_sub_right]
    calc
      _ ≤ ‖A j₀ u‖ * ‖vectorPhaseMask (a j₀) (ha j₀) (hab j₀) (A j₀ v) - A j₀ v‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ M * (d / (2 * M)) := mul_le_mul hCap (hMaskError.trans hTail) (norm_nonneg _) hM.le
      _ = _ := by field_simp [hM.ne']
  have hLeray : ⟪affinePhysicalLeray D W, v⟫_ℝ = ⟪W, v⟫_ℝ := by
    have h := ContinuousLinearMap.adjoint_inner_right (affinePhysicalLeray D) W v
    change ⟪W, (affinePhysicalLeray D).adjoint v⟫_ℝ = ⟪affinePhysicalLeray D W, v⟫_ℝ at h
    rw [affinePhysicalLeray_adjoint_eq_self_of_euclidean D v hSol] at h
    exact h.symm
  have hProjected : (⟪Wp, v⟫_ℂ).re = (⟪W, v⟫_ℂ).re := by
    calc
      _ = (⟪v, Wp⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = (⟪v, affinePhysicalLeray D W⟫_ℂ).re := re_inner_rootPacketRealProjection_of_real_input v _ vReal hReal
      _ = (⟪affinePhysicalLeray D W, v⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = _ := hLeray
  have hLower : d / 2 ≤ |(⟪W, v⟫_ℂ).re| := by
    have h := (abs_abs_sub_abs_le_abs_sub (⟪u, v⟫_ℂ).re (⟪W, v⟫_ℂ).re)
    rw [abs_sub_comm (⟪u, v⟫_ℂ).re] at h
    linarith only [hRead, hDifference, (le_abs_self _).trans h]
  exact (hLower.trans_eq (congrArg abs hProjected.symm)).trans
    ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_of_le_one_right (norm_nonneg _) hvNorm)))

/-- A fixed finite family of unit-bounded detectors admits one plateau
    radius before the root fields or their finite collars are selected. -/
theorem exists_rootDetectorPhaseTail_cutoff_le_for_finiteDetectors {ι : Type*} [Fintype ι]
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K)
    (hNorm : ∀ j, ‖v j‖ ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, let B := Metric.closedBall (0 : V × V) (n + 1 : ℝ)
      let hB : MeasurableSet B := measurableSet_closedBall
      ∀ j, ‖cutoffL2 hB.compl (rootVelocityPacketAnalysis p hp hb ψ hψ (v j))‖ ≤ ε := by
  classical
  let g (y : V) := ∑ j, ‖v j y‖ ^ 2
  have hg : Integrable g vol := integrable_finset_sum _ fun j _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v j))).mp (Lp.memLp (v j))
  have hDom (j : ι) : ∀ᵐ y ∂vol, ‖v j y‖ ^ 2 ≤ g y :=
    Eventually.of_forall fun y => Finset.single_le_sum (fun k _ => sq_nonneg ‖v k y‖) (Finset.mem_univ j)
  obtain ⟨n, hn⟩ := exists_rootDetectorPhaseTail_ball p hp hb ψ hψ hK v hv hNorm g hg hDom hε
  refine ⟨n, ?_⟩
  intro B hB₀ j
  have hB : MeasurableSet Bᶜ := hB₀.compl
  let w := rootVelocityPacketAnalysis p hp hb ψ hψ (v j)
  change ‖cutoffL2 hB w‖ ≤ ε
  apply (sq_le_sq₀ (norm_nonneg _) hε.le).mp
  have hEq : ‖cutoffL2 hB w‖ ^ 2 = ∫ z in Bᶜ, ‖w z‖ ^ 2 ∂phaseVolume := by
    rw [← integral_sq_norm_lp_eq, ← integral_indicator hB]
    apply integral_congr_ae
    filter_upwards [ae_cutoffL2_eq hB w] with z hz
    rw [hz]
    by_cases hm : z ∈ Bᶜ <;> simp [hm]
  exact hEq.trans_le (hn j)

#print axioms inner_finiteRootVelocity_eq_sum_phaseMask
#print axioms norm_realAffineProjected_rootShellCollarVelocity_ge_of_detector
#print axioms exists_rootDetectorPhaseTail_cutoff_le_for_finiteDetectors

end NavierStokes
