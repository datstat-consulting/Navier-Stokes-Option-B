import AffineCoreQuadraticResidual
import AffineDriftTimeResidual

/-!
# The internal quadratic mask error

The projected masks converge to Leray on compact families. Projected
convection lies in its range and is continuous even when the stress
is formed in `L¹`. This gives uniform decay of the internal quadratic
residual before and after the outer annular cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)

theorem movingProjectedNegativeBesselAntiWick_eq_transported
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (m : ℕ) :
    movingProjectedNegativeBesselAntiWick ψ hψ s hs A hdet D m =
      affineProjectedNegativeBesselAntiWick D (affineAntiWickWindow A ψ)
        (affineAntiWickWindow_normalized A hdet ψ hψ) s hs (affineExpandingAntiWickMask A m)
        (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m) := by
  unfold movingProjectedNegativeBesselAntiWick affineProjectedNegativeBesselAntiWick
  rw [movingVectorNegativeBesselAntiWick_eq_transported]
  rfl

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2200 in
private theorem norm_physicalProjectedAntiWick_sub_leray_le
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (u : Packet) :
    let J := negativeBesselSnapshot (F := C³) 0 le_rfl
    ‖affinePhysicalLeray G u - transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ u‖ ≤
      ‖movingProjectedNegativeBesselAntiWick ψ hψ 0 le_rfl A hdet G m (J u) -
        affineBesselLerayCoordinate G (J u)‖ := by
  intro J
  let R := @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  let Q := transportedAffineProjectedShortTimeAntiWick A hdet G m ψ hψ
  let P := affinePhysicalLeray G
  let T := movingProjectedNegativeBesselAntiWick ψ hψ 0 le_rfl A hdet G m
  have hRJ (v : Packet) : R (J v) = v := by
    have hv : RepresentsFourierSobolev 0 v (J v) := by
      simpa only [neg_zero] using represents_negativeBesselSnapshot 0 le_rfl v
    exact (hv.eq_physical le_rfl).symm
  have hR : ‖R‖ ≤ 1 :=
    @norm_physicalFourierSobolevCLM_le_one C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 0 le_rfl
  have hT : T (J u) = J (Q u) :=
    (congrArg (fun M : Packet →L[ℝ] Packet => M (J u))
      (movingProjectedNegativeBesselAntiWick_eq_transported ψ hψ 0 le_rfl A hdet G m)).trans
      (affineProjectedNegativeBesselAntiWick_snapshot G _ _ 0 le_rfl _ _ _ u)
  have hP : affineBesselLerayCoordinate G (J u) = J (P u) :=
    affineBesselLerayCoordinate_negativeBesselSnapshot G 0 le_rfl u
  have heq : R (T (J u) - affineBesselLerayCoordinate G (J u)) = Q u - P u := by
    simp only [hT, hP, map_sub, hRJ]
  change ‖P u - Q u‖ ≤ ‖T (J u) - affineBesselLerayCoordinate G (J u)‖
  rw [norm_sub_rev (P u) (Q u), ← heq]
  exact (R.le_of_opNorm_le hR _).trans_eq (one_mul _)

/-- The order-three coordinate of the internal mask error, followed
    by the outer annular operator at the desired Sobolev order. -/
noncomputable def affineCoreInternalConvectionError
    (U : Packet →L[ℝ] Packet) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ) (w : Packet) : Packet :=
  let z := affineBesselConvectionL1 G gInv w w
  U (movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet G m z - z)

section Families

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous fun x => (A x).toContinuousLinearMap)
  (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
  {G : Y → C³ ≃L[ℂ] C³}
  (hG : Continuous fun y => (G y).toContinuousLinearMap)
  (hGi : Continuous fun y => (G y).symm.toContinuousLinearMap)
  {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
  (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
  {K : Set Packet} (hK : IsCompact K)

set_option maxHeartbeats 350000 in
set_option maxRecDepth 2300 in
include hA hAi hG hGi hK in
/-- Expanding masks converge uniformly to the physical Leray projection
    on compact families of snapshots and frames. -/
theorem eventually_uniform_transportProjectedAntiWick_sub_leray :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ u ∈ K,
      ‖affinePhysicalLeray (G y) u -
        transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (G y) m ψ hψ u‖ < ε := by
  let J : Packet → Packet := negativeBesselSnapshot (F := C³) 0 le_rfl
  have hKJ : IsCompact (J '' K) := hK.image (continuous_negativeBesselSnapshot (F := C³) 0 le_rfl)
  intro ε hε
  refine (eventually_uniform_movingProjectedNegativeBesselAntiWick_sub_leray ψ hψ
    (s := 0) le_rfl hdet hA hAi hG hGi (K := J '' K) hKJ ε hε).mono ?_
  intro m hm x y u hu
  let Q : Packet →L[ℝ] Packet :=
    transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (G y) m ψ hψ
  let P : Packet →L[ℝ] Packet := affinePhysicalLeray (G y)
  have hJmem : J u ∈ J '' K := ⟨u, hu, rfl⟩
  have hcoord : ‖movingProjectedNegativeBesselAntiWick ψ hψ 0 le_rfl (A x) (hdet x) (G y) m (J u) -
      affineBesselLerayCoordinate (G y) (J u)‖ < ε := hm x y (J u) hJmem
  have hphys : ‖P u - Q u‖ ≤
      ‖movingProjectedNegativeBesselAntiWick ψ hψ 0 le_rfl (A x) (hdet x) (G y) m (J u) -
        affineBesselLerayCoordinate (G y) (J u)‖ :=
    norm_physicalProjectedAntiWick_sub_leray_le ψ hψ (A x) (hdet x) (G y) m u
  exact hphys.trans_lt hcoord

include hA hAi hG hGi hK in
/-- The physical discarded field is bounded by the Leray defect and
    the uniformly decaying mask error on a compact family. -/
theorem eventually_uniform_discardedVelocity_le_lerayDefect_add :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ u ∈ K,
      ‖u - transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (G y) m ψ hψ u‖ ≤
        ‖u - affinePhysicalLeray (G y) u‖ + ε := by
  intro ε hε
  refine (eventually_uniform_transportProjectedAntiWick_sub_leray hdet hA hAi hG hGi ψ hψ
    hK ε hε).mono ?_
  intro m hm x y u hu
  let Q : Packet →L[ℝ] Packet :=
    transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (G y) m ψ hψ
  let P : Packet →L[ℝ] Packet := affinePhysicalLeray (G y)
  change ‖u - Q u‖ ≤ ‖u - P u‖ + ε
  have htriangle : ‖u - Q u‖ ≤ ‖u - P u‖ + ‖P u - Q u‖ := by
    simpa only [dist_eq_norm] using dist_triangle u (P u) (Q u)
  have herr : ‖P u - Q u‖ ≤ ε := (hm x y u hu).le
  exact htriangle.trans (add_le_add (le_refl ‖u - P u‖) herr)

include hA hAi hG hGi hgInv hK in
/-- The internal quadratic residual tends uniformly to zero on a
    compact velocity family under the expanding projected masks. -/
theorem eventually_uniform_affineCoreInternalConvectionError {P : ℝ} (hP : 0 ≤ P) :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ w ∈ K,
      ∀ U : Packet →L[ℝ] Packet, ‖U‖ ≤ P →
      ‖affineCoreInternalConvectionError U ψ hψ (A x) (hdet x) (G y) (gInv y) m w‖ < ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f (b : Y × K) := affineBesselConvectionL1 (G b.1) (gInv b.1) b.2.val b.2.val
  have hf : Continuous f := continuous_affineBesselConvectionL1 (hG.comp continuous_fst) (hGi.comp continuous_fst)
    (hgInv.comp continuous_fst) (continuous_subtype_val.comp continuous_snd) (continuous_subtype_val.comp continuous_snd)
  intro ε hε
  let δ := ε / (P + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall := eventually_uniform_movingProjectedNegativeBesselAntiWick_sub_leray ψ hψ
    (show (0 : ℝ) ≤ 3 by norm_num) hdet hA hAi hG hGi (isCompact_range hf) δ hδ
  filter_upwards [hsmall] with m hm x y w hw U hU
  let z := affineBesselConvectionL1 (G y) (gInv y) w w
  let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) (A x) (hdet x) (G y) m
  have hz : z ∈ range f := ⟨(y, ⟨w, hw⟩), rfl⟩
  have hPz : affineBesselLerayCoordinate (G y) z = z :=
    affineBesselLerayCoordinate_stressDivergenceL1 (G y) _
  have herr : ‖Q z - z‖ < δ := by simpa only [hPz] using hm x y z hz
  change ‖U (Q z - z)‖ < ε
  calc
    _ ≤ (P + 1) * ‖Q z - z‖ := U.le_of_opNorm_le (hU.trans (le_add_of_nonneg_right zero_le_one)) _
    _ < (P + 1) * δ := mul_lt_mul_of_pos_left herr (by positivity)
    _ = ε := by dsimp [δ]; field_simp [show P + 1 ≠ 0 by positivity]

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 2500 in
include hA hAi hG hGi hgInv hK in
/-- The internal convection error vanishes in `L^(4/3)` on a finite
    strip with compact snapshot and frame families. The outer operator
    may vary with the index under a uniform bound. -/
theorem memLp_and_tendsto_eLpNorm_affineCoreInternalConvectionError_zero
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {x : ℕ → S → X} (hx : ∀ n, AEStronglyMeasurable (x n) μ)
    {y : ℕ → S → Y} (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    {w : ℕ → S → Packet} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hwK : ∀ n, ∀ᵐ t ∂μ, w n t ∈ K)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {U : ℕ → Packet →L[ℝ] Packet} {P : ℝ} (hP : 0 ≤ P) (hU : ∀ n, ‖U n‖ ≤ P) :
    let err (n : ℕ) (t : S) := affineCoreInternalConvectionError (U n) ψ hψ
      (A (x n t)) (hdet (x n t)) (G (y n t)) (gInv (y n t)) (m n) (w n t)
    (∀ n, MemLp (err n) (4 / 3) μ) ∧ Tendsto (fun n => (eLpNorm (err n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro err
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨I, hI⟩ := isCompact_univ.exists_bound_of_continuousOn hAi.continuousOn
  let p : ℝ≥0∞ := 4 / 3
  let f (n : ℕ) (b : (X × Y) × Packet) := affineCoreInternalConvectionError (U n) ψ hψ
    (A b.1.1) (hdet b.1.1) (G b.1.2) (gInv b.1.2) (m n) b.2
  have hf (n : ℕ) : Continuous (f n) := by
    have hx' : Continuous (fun b : (X × Y) × Packet => b.1.1) := continuous_fst.comp continuous_fst
    have hy' : Continuous (fun b : (X × Y) × Packet => b.1.2) := continuous_snd.comp continuous_fst
    have hz := continuous_affineBesselConvectionL1 (hG.comp hy') (hGi.comp hy')
      (hgInv.comp hy') continuous_snd continuous_snd
    exact (U n).continuous.comp ((continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ
      (by norm_num : (0 : ℝ) ≤ 3) (fun b : (X × Y) × Packet => hdet b.1.1)
      (hA.comp hx') (hAi.comp hx') (fun b => hL b.1.1 (mem_univ _)) (fun b => hI b.1.1 (mem_univ _))
      (hG.comp hy') (hGi.comp hy') (m n) hz).sub hz)
  have hErr (n : ℕ) : MemLp (err n) p μ := by
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let g (b : (X × Y) × K) := f n (b.1, b.2.val)
    have hg : Continuous g := (hf n).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    obtain ⟨M, hM⟩ := (isCompact_range hg).exists_bound_of_continuousOn continuous_id.continuousOn
    have hpair : AEStronglyMeasurable (fun t : S => ((x n t, y n t), w n t)) μ :=
      ((hx n).prodMk (hy n)).prodMk (hw n)
    have he : AEStronglyMeasurable (err n) μ := by
      change AEStronglyMeasurable (f n ∘ fun t => ((x n t, y n t), w n t)) μ
      exact (hf n).comp_aestronglyMeasurable hpair
    exact MemLp.of_bound he M ((hwK n).mono fun t ht =>
      hM (g ((x n t, y n t), ⟨w n t, ht⟩)) ⟨((x n t, y n t), ⟨w n t, ht⟩), rfl⟩)
  refine ⟨hErr, tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le ENNReal.toReal_nonneg, ?_⟩⟩
  intro ε hε
  let b : S → ℝ := fun _ => 1
  have hb : MemLp b p μ := memLp_const _
  let B := (eLpNorm b p μ).toReal
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  let δ := ε / (B + 1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  have hsmall := eventually_uniform_affineCoreInternalConvectionError hdet hA hAi hG hGi hgInv ψ hψ hK hP δ hδ
  filter_upwards [hm.eventually hsmall] with n hn
  have hbound : ∀ᵐ t ∂μ, ‖err n t‖ ≤ ‖(δ • b) t‖ := (hwK n).mono fun t ht => by
    change ‖err n t‖ ≤ ‖δ * 1‖
    rw [mul_one, Real.norm_of_nonneg hδ.le]
    exact (hn (x n t) (y n t) (w n t) ht (U n) (hU n)).le
  have h := ENNReal.toReal_mono (hb.const_smul δ).eLpNorm_lt_top.ne (eLpNorm_mono_ae (p := p) hbound)
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hδ.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hδ.le] at h
  apply h.trans_lt
  change δ * B < ε
  calc
    _ < δ * (B + 1) := mul_lt_mul_of_pos_left (by linarith) hδ
    _ = ε := by dsimp [δ]; field_simp [show B + 1 ≠ 0 by positivity]

include hA hAi hG hGi hgInv hK in
/-- The internal quadratic term of the core equation vanishes in its
    target Sobolev order after the outer annular projection. -/
theorem exists_annularCoreInternalConvectionError_zero
    {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {x : ℕ → S → X} (hx : ∀ n, AEStronglyMeasurable (x n) μ)
    {y : ℕ → S → Y} (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    {w : ℕ → S → Packet} (hw : ∀ n, AEStronglyMeasurable (w n) μ)
    (hwK : ∀ n, ∀ᵐ t ∂μ, w n t ∈ K)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    {B : Set V} (hB : IsCompact B) (σ : ℝ)
    (p₂ : ℕ → 𝓢(V, ℂ)) (hp₂ : ∀ n ξ, ξ ∉ B → p₂ n ξ = 0)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hp₂bound : ∀ n, SchwartzMap.seminorm ℂ 0 0 (p₂ n) ≤ C₀) :
    ∃ U : ℕ → Packet →L[ℝ] Packet,
      (∀ n (z : Packet), (U n z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p₂ n ξ) • z ξ) ∧
      let err (n : ℕ) (t : S) := affineCoreInternalConvectionError (U n) ψ hψ
        (A (x n t)) (hdet (x n t)) (G (y n t)) (gInv (y n t)) (m n) (w n t)
      (∀ n, MemLp (err n) (4 / 3) μ) ∧ Tendsto (fun n => (eLpNorm (err n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨C, hC, hU⟩ := @exists_annularSobolevReweightOperator C³ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) B hB (3 - σ)
  choose U hUnorm hUrep using fun n => hU (p₂ n) (hp₂ n)
  exact ⟨U, hUrep, memLp_and_tendsto_eLpNorm_affineCoreInternalConvectionError_zero
    hdet hA hAi hG hGi hgInv ψ hψ hK hx hy hw hwK hm (mul_nonneg hC hC₀)
    (fun n => (hUnorm n).trans (mul_le_mul_of_nonneg_left (hp₂bound n) hC))⟩

end Families

end NavierStokes
