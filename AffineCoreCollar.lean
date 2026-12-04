import AffineCoreInternalConvection

/-!
# The collar discarded by the outer annular multiplier

The expanding mask approaches Leray in physical coordinates. Leray
commutes with the scalar annular multiplier, so the remaining collar
is bounded by the pseudolocal tail of the spatial cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem fourier_affineAnnularVelocity (p : 𝓢(V, ℂ)) (u : Packet) :
    (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (𝓕 u) :=
  (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _

private theorem affineAnnularVelocity_sub (p : 𝓢(V, ℂ)) (u v : Packet) :
    affineAnnularVelocity p (u - v) = affineAnnularVelocity p u - affineAnnularVelocity p v := by
  let F := Lp.fourierTransformₗᵢ V C³
  let P : Packet →L[ℂ] Packet := schwartzCutoffL2CLM p
  change F.symm (P (F (u - v))) = F.symm (P (F u)) - F.symm (P (F v))
  rw [map_sub, map_sub, map_sub]

/-- A scalar annular multiplier commutes with the affine Leray projection. -/
theorem affineAnnularVelocity_affinePhysicalLeray (p : 𝓢(V, ℂ))
    (D : C³ ≃L[ℂ] C³) (u : Packet) :
    affineAnnularVelocity p (affinePhysicalLeray D u) =
      affinePhysicalLeray D (affineAnnularVelocity p u) := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affineAnnularVelocity p (affinePhysicalLeray D u)) : Packet) =
    𝓕 (affinePhysicalLeray D (affineAnnularVelocity p u))
  rw [fourier_affineAnnularVelocity, fourier_affinePhysicalLeray, fourier_affinePhysicalLeray,
    fourier_affineAnnularVelocity]
  apply Lp.ext
  let v : Packet := 𝓕 u
  filter_upwards [coeFn_schwartzCutoffL2 p (affineBesselLerayCoordinate D v),
    coeFn_affineBesselLerayCoordinate D v,
    coeFn_affineBesselLerayCoordinate D (schwartzCutoffL2 p v),
    coeFn_schwartzCutoffL2 p v] with ξ h₁ h₂ h₃ h₄
  change schwartzCutoffL2 p (affineBesselLerayCoordinate D v) ξ =
    affineBesselLerayCoordinate D (schwartzCutoffL2 p v) ξ
  rw [h₁, h₂, h₃, h₄, map_smul]

private theorem ae_fourier_sub_affineAnnularVelocity (p : 𝓢(V, ℂ)) (u : Packet) :
    (fun ξ => (𝓕 (u - affineAnnularVelocity p u) : Packet) ξ) =ᵐ[vol]
      fun ξ => (1 - p ξ) • (𝓕 u : Packet) ξ := by
  let v : Packet := 𝓕 u
  have h : (𝓕 (u - affineAnnularVelocity p u) : Packet) = v - schwartzCutoffL2 p v :=
    ((Lp.fourierTransformₗᵢ V C³).map_sub _ _).trans
      (congrArg (fun z : Packet => v - z) (fourier_affineAnnularVelocity p u))
  rw [h]
  filter_upwards [Lp.coeFn_sub v (schwartzCutoffL2 p v), coeFn_schwartzCutoffL2 p v] with ξ hsub hp
  change (v - schwartzCutoffL2 p v) ξ = v ξ - schwartzCutoffL2 p v ξ at hsub
  rw [hsub, hp, sub_smul, one_smul]

/-- Before the moving mask, the physical annular collar is the cutoff
    Fourier tail at Sobolev order zero. -/
theorem exists_norm_spatialCutoff_annularCollar_le
    (χ p : 𝓢(V, ℂ)) {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hp : EqOn p (fun _ => 1) U) (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (v : Packet),
      (∀ᵐ η ∂vol, η ∉ K → v η = 0) →
      let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ v)
      ‖u - affineAnnularVelocity p u‖ ≤ C * R⁻¹ ^ N * ‖v‖ := by
  obtain ⟨δ, hδ, hgap⟩ := exists_annularCutoff_fourier_gap hK hU hKU hp
  let B := 1 + SchwartzMap.seminorm ℂ 0 0 p
  have hB : 0 ≤ B := add_nonneg zero_le_one (apply_nonneg _ _)
  have hout (ξ : V) : ‖1 - p ξ‖ ≤ B := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖p ξ‖ := norm_sub_le _ _
      _ ≤ B := by rw [norm_one]; exact add_le_add le_rfl (SchwartzMap.norm_le_seminorm ℂ p ξ)
  obtain ⟨C, hC, htail⟩ :=
    annularCutoff_fourier_tail (F := C³) hK χ p.continuous hB hδ hout hgap N 0
  refine ⟨C, hC, fun R hR v hv => ?_⟩
  intro u
  let c := u - affineAnnularVelocity p u
  have hnorm : ‖c‖ = (eLpNorm (fun ξ => (1 - p ξ) • (𝓕 u : Packet) ξ) 2 vol).toReal := by
    rw [← Lp.norm_fourier_eq c, Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (ae_fourier_sub_affineAnnularVelocity p u))
  have h := (htail R hR v hv).2
  simp only [annularSobolevWeight, zero_div, Real.rpow_zero, Complex.ofReal_one, one_mul] at h
  exact hnorm.trans_le h

private theorem norm_sub_affineAnnularVelocity_le (p : 𝓢(V, ℂ)) (v : Packet) :
    ‖v - affineAnnularVelocity p v‖ ≤ (1 + SchwartzMap.seminorm ℂ 0 0 p) * ‖v‖ := by
  rw [add_mul, one_mul]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_affineAnnularVelocity_le p v))

private theorem norm_annularCollar_of_mask_limit_le (p : 𝓢(V, ℂ)) (D : C³ ≃L[ℂ] C³) (u w : Packet) :
    ‖w - affineAnnularVelocity p w‖ ≤
      (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) * ‖u - affineAnnularVelocity p u‖ +
      (1 + SchwartzMap.seminorm ℂ 0 0 p) * ‖w - affinePhysicalLeray D u‖ := by
  let w₀ := affinePhysicalLeray D u
  let P := affineAnnularVelocity (F := C³) p
  have hsplit : w - P w = (w₀ - P w₀) + ((w - w₀) - P (w - w₀)) := by
    change _ = (w₀ - P w₀) + ((w - w₀) - affineAnnularVelocity p (w - w₀))
    rw [affineAnnularVelocity_sub]
    change _ = (w₀ - P w₀) + ((w - w₀) - (P w - P w₀))
    abel
  have hcomm : w₀ - P w₀ = affinePhysicalLeray D (u - P u) := by
    rw [map_sub]
    exact congrArg (fun z : Packet => w₀ - z) (affineAnnularVelocity_affinePhysicalLeray p D u)
  change ‖w - P w‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add ?_ (norm_sub_affineAnnularVelocity_le p (w - w₀)))
  rw [hcomm]
  exact (affinePhysicalLeray D).le_of_opNorm_le (norm_affinePhysicalLeray_le D) _

/-- The sum of the three quadratic terms containing the outer collar. -/
noncomputable def affineCoreCollarConvectionError (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (w : Packet) : Packet :=
  let y := affineAnnularVelocity p w
  let c := w - y
  let B := affineBesselConvectionL1 D gInv
  U (B y c + B c y + B c c)

/-- The quadratic collar terms retain one factor of the collar norm. -/
theorem norm_affineCoreCollarConvectionError_le (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (w : Packet) :
    ‖affineCoreCollarConvectionError U p D gInv w‖ ≤
      ‖U‖ * affineBesselConvectionL1Bound D gInv * (1 + 3 * SchwartzMap.seminorm ℂ 0 0 p) *
        ‖w‖ * ‖w - affineAnnularVelocity p w‖ := by
  let y := affineAnnularVelocity p w
  let c := w - y
  let P := SchwartzMap.seminorm ℂ 0 0 p
  let B := affineBesselConvectionL1Bound D gInv
  let I := ContinuousLinearMap.id ℝ Packet
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hB : 0 ≤ B := affineBesselConvectionL1Bound_nonneg D gInv
  have hy : ‖y‖ ≤ P * ‖w‖ := norm_affineAnnularVelocity_le p w
  have hc : ‖c‖ ≤ (1 + P) * ‖w‖ := norm_sub_affineAnnularVelocity_le p w
  have hwc : 2 * ‖y‖ + ‖c‖ ≤ (1 + 3 * P) * ‖w‖ := by
    calc
      _ ≤ 2 * (P * ‖w‖) + (1 + P) * ‖w‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hy (by norm_num)) hc
      _ = _ := by ring
  have hcoeff : ‖U‖ * ‖I‖ * B ≤ ‖U‖ * B := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hI (norm_nonneg U)) hB
  calc
    _ ≤ (‖U‖ * ‖I‖ * B) * ((2 * ‖y‖ + ‖c‖) * ‖c‖) :=
      norm_annularCoreMixedConvection_le D gInv U I y c
    _ ≤ (‖U‖ * B) * (((1 + 3 * P) * ‖w‖) * ‖c‖) :=
      mul_le_mul hcoeff (mul_le_mul_of_nonneg_right hwc (norm_nonneg _))
        (by positivity) (mul_nonneg (norm_nonneg U) hB)
    _ = _ := by change _ = ‖U‖ * B * (1 + 3 * P) * ‖w‖ * ‖c‖; ring

private theorem continuous_affineCoreCollarConvectionError_apply
    {T : Type*} [TopologicalSpace T] (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    {D : T → C³ ≃L[ℂ] C³} (hD : Continuous fun t => (D t).toContinuousLinearMap)
    (hDi : Continuous fun t => (D t).symm.toContinuousLinearMap)
    {gInv : T → C³ →L[ℂ] C³} (hgInv : Continuous gInv) {w : T → Packet} (hw : Continuous w) :
    Continuous fun t => affineCoreCollarConvectionError U p (D t) (gInv t) (w t) := by
  have hy := (continuous_affineAnnularVelocity (F := C³) p).comp hw
  have hc := hw.sub hy
  have h (a b : T → Packet) (ha : Continuous a) (hb : Continuous b) :
      Continuous fun t => affineBesselConvectionL1 (D t) (gInv t) (a t) (b t) :=
    continuous_affineBesselConvectionL1 hD hDi hgInv ha hb
  exact U.continuous.comp (((h _ _ hy hc).add (h _ _ hc hy)).add (h _ _ hc hc))

section Frames

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous fun x => (A x).toContinuousLinearMap)
  (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
  {D : Y → C³ ≃L[ℂ] C³} (hD : Continuous fun y => (D y).toContinuousLinearMap)
  (hDi : Continuous fun y => (D y).symm.toContinuousLinearMap)
  (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2300 in
include hA hAi hD hDi in
/-- A compactly supported spatial cutoff and expanding mask give the stated
    collar bound uniformly over bounded spectra in the inner band. -/
theorem exists_eventually_uniform_norm_affineCoreCollar_le
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    (p : 𝓢(V, ℂ)) {K U : Set V} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hp : EqOn p (fun _ => 1) U) (N : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ H ≥ (0 : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ (R : ℝ) (hR : 1 ≤ R) (ε : ℝ), 0 < ε → ∀ᶠ m in atTop,
        ∀ x : X, ∀ y : Y, ∀ v : Packet,
          ‖v‖ ≤ M → (∀ᵐ η ∂vol, η ∉ K → v η = 0) →
          let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ v)
          let w := transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ u
          ‖w‖ ≤ H * ‖v‖ ∧ ‖w - affineAnnularVelocity p w‖ ≤ C * R⁻¹ ^ N * ‖v‖ + ε := by
  obtain ⟨C₀, hC₀, htail⟩ := exists_norm_spatialCutoff_annularCollar_le χ p hK hU hKU hp N
  let k (y : Y) := ‖(D y).symm.toContinuousLinearMap‖ * ‖(D y).toContinuousLinearMap‖
  have hk : Continuous k := hDi.norm.mul hD.norm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  let L := max 0 B
  have hL : 0 ≤ L := le_max_left _ _
  have hkL (y : Y) : k y ≤ L :=
    (le_abs_self _).trans ((hB y (mem_univ _)).trans (le_max_right _ _))
  have hk₀ (y : Y) : 0 ≤ k y := by dsimp [k]; positivity
  let S := 1 + SchwartzMap.seminorm ℂ 0 0 p
  have hS : 0 < S := add_pos_of_pos_of_nonneg zero_lt_one (apply_nonneg _ _)
  refine ⟨L ^ 2 * SchwartzMap.seminorm ℂ 0 0 χ, by positivity, L * C₀, mul_nonneg hL hC₀, ?_⟩
  intro R hR ε hε
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨Q, hQ, hinput⟩ := exists_compact_dilatedSpatialCutoffL2_of_band (F := C³)
    hK hJ χ hχ hR₀ hM
  let δ := ε / S
  have hδ : 0 < δ := div_pos hε hS
  refine (eventually_uniform_transportProjectedAntiWick_sub_leray hdet hA hAi hD hDi ψ hψ
    hQ δ hδ).mono ?_
  intro m hm x y v hv hvK u w
  have hu : u ∈ Q := hinput v hv hvK
  have h₀ : ‖u‖ ≤ SchwartzMap.seminorm ℂ 0 0 χ * ‖v‖ := by
    have h := norm_dilatedSpatialCutoffL2_le χ R hR₀.ne' (𝓕⁻ v)
    rw [show ‖(𝓕⁻ v : Packet)‖ = ‖v‖ from (Lp.fourierTransformₗᵢ V C³).symm.norm_map _] at h
    exact h
  let P := transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ
  have hP : ‖P‖ ≤ L ^ 2 :=
    (norm_affineProjectedShortTimeAntiWick_le (D y) _ _ _ _ _).trans
      (pow_le_pow_left₀ (hk₀ y) (hkL y) 2)
  have hW : ‖w‖ ≤ (L ^ 2 * SchwartzMap.seminorm ℂ 0 0 χ) * ‖v‖ := by
    calc
      _ ≤ L ^ 2 * ‖u‖ := P.le_of_opNorm_le hP u
      _ ≤ L ^ 2 * (SchwartzMap.seminorm ℂ 0 0 χ * ‖v‖) :=
        mul_le_mul_of_nonneg_left h₀ (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  refine ⟨hW, ?_⟩
  have herr : ‖w - affinePhysicalLeray (D y) u‖ ≤ δ := by
    rw [norm_sub_rev w]
    exact (hm x y u hu).le
  have htail₀ : ‖u - affineAnnularVelocity p u‖ ≤ C₀ * R⁻¹ ^ N * ‖v‖ := htail R hR v hvK
  have hprod : k y * ‖u - affineAnnularVelocity p u‖ ≤ (L * C₀) * R⁻¹ ^ N * ‖v‖ := by
    calc
      _ ≤ L * (C₀ * R⁻¹ ^ N * ‖v‖) := mul_le_mul (hkL y) htail₀ (norm_nonneg _) hL
      _ = _ := by ring
  have hsmall : S * ‖w - affinePhysicalLeray (D y) u‖ ≤ ε := by
    refine (mul_le_mul_of_nonneg_left herr hS.le).trans_eq ?_
    dsimp only [δ]
    rw [mul_comm, div_mul_cancel₀ _ hS.ne']
  exact (norm_annularCollar_of_mask_limit_le p (D y) u w).trans (add_le_add hprod hsmall)

set_option maxHeartbeats 1100000 in
set_option maxRecDepth 2500 in
include hA hAi hD hDi in
/-- The quadratic outer-collar residual is arbitrarily small on finite time
    strips when the spatial radius is chosen before the expanding mask. -/
theorem exists_annularCoreCollarConvectionError_small
    {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    {K O B : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : IsCompact B)
    (p : 𝓢(V, ℂ)) (hp : EqOn p (fun _ => 1) O) (hpB : ∀ ξ ∉ B, p ξ = 0) (σ : ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {x : T → X} {y : T → Y} {v : T → Packet}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) (hv : AEStronglyMeasurable v μ)
    (hvNorm : ∀ᵐ t ∂μ, ‖v t‖ ≤ M) (hvBand : ∀ᵐ t ∂μ, ∀ᵐ η ∂vol, η ∉ K → v t η = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℝ) (hR : 1 ≤ R) (U : Packet →L[ℝ] Packet),
      (∀ z : Packet, (U z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • z ξ) ∧
      ∀ᶠ m in atTop,
        let u (t : T) := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ (v t))
        let w (t : T) := transportedAffineProjectedShortTimeAntiWick (A (x t)) (hdet (x t)) (D (y t)) m ψ hψ (u t)
        let e (t : T) := affineCoreCollarConvectionError U p (D (y t)) (gInv (y t)) (w t)
        MemLp e (4 / 3) μ ∧ (eLpNorm e (4 / 3) μ).toReal < δ := by
  obtain ⟨_, _, hU⟩ := @exists_annularSobolevReweightOperator C³ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) B hB (3 - σ)
  obtain ⟨U, _, hUrep⟩ := hU p hpB
  obtain ⟨H, hH, C, hC, hcollar⟩ :=
    exists_eventually_uniform_norm_affineCoreCollar_le hdet hA hAi hD hDi ψ hψ
      χ hJ hχ p hK hO hKO hp 1 hM
  let q (j : Y) := affineBesselConvectionL1Bound (D j) (gInv j)
  have hq : Continuous q := ((hDi.norm.mul hD.norm).mul continuous_const).mul hgInv.norm
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  let L₀ := max 0 L
  have hL₀ : 0 ≤ L₀ := le_max_left _ _
  have hqL (j : Y) : q j ≤ L₀ :=
    (le_abs_self _).trans ((hL j (mem_univ _)).trans (le_max_right _ _))
  let P := 1 + 3 * SchwartzMap.seminorm ℂ 0 0 p
  have hP : 0 ≤ P := add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _))
  let D₀ := ‖U‖ * L₀ * P * (H * M) * max 1 (C * M)
  have hD₀ : 0 ≤ D₀ := by dsimp only [D₀]; positivity
  let b : T → ℝ := fun _ => 1
  have hb : MemLp b (4 / 3) μ := memLp_const _
  let Γ := D₀ * (eLpNorm b (4 / 3) μ).toReal
  have hΓ : 0 ≤ Γ := mul_nonneg hD₀ ENNReal.toReal_nonneg
  let R := 1 + 2 * (Γ + 1) / δ
  have hR : 1 ≤ R := by dsimp only [R]; exact le_add_of_nonneg_right (by positivity)
  have hR₀ := zero_lt_one.trans_le hR
  have hsize : Γ * (R⁻¹ + R⁻¹) < δ := by
    have hden : 2 * (Γ + 1) ≤ R * δ := by
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hδ.ne']
      linarith
    calc
      _ = 2 * Γ / R := by ring
      _ < (2 * (Γ + 1)) / R := div_lt_div_of_pos_right (by linarith) hR₀
      _ ≤ δ := (div_le_iff₀ hR₀).mpr (by rw [mul_comm δ]; exact hden)
  refine ⟨R, hR, U, hUrep, (hcollar R hR R⁻¹ (inv_pos.mpr hR₀)).mono ?_⟩
  intro m hm u w e
  let F := Lp.fourierTransformₗᵢ V C³
  let Lχ : Packet →L[ℂ] Packet := schwartzCutoffL2CLM (dilatedSpatialCutoff χ R hR₀.ne')
  have hu : AEStronglyMeasurable u μ :=
    (Lχ.continuous.comp F.symm.continuous).comp_aestronglyMeasurable hv
  have he : AEStronglyMeasurable e μ := by
    let T₀ := (X × Y) × Packet
    let a (t : T₀) := t.1.1
    let j (t : T₀) := t.1.2
    let W (t : T₀) := transportedAffineProjectedShortTimeAntiWick
      (A (a t)) (hdet (a t)) (D (j t)) m ψ hψ t.2
    have ha : Continuous a := continuous_fst.comp continuous_fst
    have hj : Continuous j := continuous_snd.comp continuous_fst
    obtain ⟨L₁, hL₁⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
    obtain ⟨L₂, hL₂⟩ := isCompact_univ.exists_bound_of_continuousOn hAi.continuousOn
    have hW : Continuous W := continuous_transportedAffineProjectedShortTimeAntiWick
      (fun t => hdet (a t)) (hA.comp ha) (hAi.comp ha)
      (fun t => hL₁ (a t) (mem_univ _)) (fun t => hL₂ (a t) (mem_univ _))
      m ψ hψ (hD.comp hj) (hDi.comp hj) continuous_snd
    let f (t : T₀) := affineCoreCollarConvectionError U p (D (j t)) (gInv (j t)) (W t)
    have hf : Continuous f :=
      continuous_affineCoreCollarConvectionError_apply U p (hD.comp hj) (hDi.comp hj) (hgInv.comp hj) hW
    let a₀ (t : T) : T₀ := ((x t, y t), u t)
    have ha₀ : AEStronglyMeasurable a₀ μ := (hx.prodMk hy).prodMk hu
    let g : T → T₀ := ha₀.mk a₀
    have hg : StronglyMeasurable g := ha₀.stronglyMeasurable_mk
    have hfg : StronglyMeasurable (fun t => f (g t)) :=
      @Continuous.comp_stronglyMeasurable T T₀ Packet _ _ _ f g hf hg
    have heq : a₀ =ᵐ[μ] g := ha₀.ae_eq_mk
    refine ⟨fun t => f (g t), hfg, ?_⟩
    filter_upwards [heq] with t ht
    simpa only [a₀, f, a, j, W, e, w] using congrArg f ht
  let dtime := D₀ * (R⁻¹ + R⁻¹)
  have hdtime : 0 ≤ dtime := by dsimp only [dtime]; positivity
  have hle : ∀ᵐ t ∂μ, ‖e t‖ ≤ ‖(dtime • b) t‖ := by
    filter_upwards [hvNorm, hvBand] with t ht hk
    let c := w t - affineAnnularVelocity p (w t)
    have hc := hm (x t) (y t) (v t) ht hk
    have hw₁ : ‖w t‖ ≤ H * M := hc.1.trans (mul_le_mul_of_nonneg_left ht hH)
    have hc₁ : ‖c‖ ≤ C * R⁻¹ ^ (1 : ℕ) * ‖v t‖ + R⁻¹ := hc.2
    have hc₂ : ‖c‖ ≤ max 1 (C * M) * (R⁻¹ + R⁻¹) := by
      calc
        _ ≤ C * R⁻¹ ^ (1 : ℕ) * M + R⁻¹ := hc₁.trans
          (add_le_add (mul_le_mul_of_nonneg_left ht (by positivity)) (le_refl _))
        _ = (C * M) * R⁻¹ + 1 * R⁻¹ := by rw [pow_one]; ring
        _ ≤ _ := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hR₀.le))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hR₀.le))
    have hcoef : ‖U‖ * q (y t) * P ≤ ‖U‖ * L₀ * P :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqL (y t)) (norm_nonneg U)) hP
    change ‖e t‖ ≤ ‖dtime * 1‖
    rw [mul_one, Real.norm_of_nonneg hdtime]
    calc
      _ ≤ ‖U‖ * q (y t) * P * ‖w t‖ * ‖c‖ :=
        norm_affineCoreCollarConvectionError_le U p (D (y t)) (gInv (y t)) (w t)
      _ ≤ (‖U‖ * L₀ * P) * (H * M) * (max 1 (C * M) * (R⁻¹ + R⁻¹)) :=
        mul_le_mul (mul_le_mul hcoef hw₁ (norm_nonneg _) (by positivity)) hc₂
          (norm_nonneg _) (by positivity)
      _ = dtime := by dsimp only [D₀, dtime]; ring
  have hnorm := eLpNorm_mono_ae (p := (4 / 3 : ℝ≥0∞)) hle
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hdtime] at hnorm
  refine ⟨(hb.const_smul dtime).of_le he hle, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hdtime] at hreal
  refine hreal.trans_lt ?_
  calc
    _ = Γ * (R⁻¹ + R⁻¹) := by dsimp only [Γ, dtime]; ring
    _ < δ := hsize

end Frames

end NavierStokes
