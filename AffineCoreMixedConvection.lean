import AffineAnnularLerayCutoff

/-!
# Mixed convection on the localized core

The three terms involving the discarded velocity have one common bound.
The physical mask controls the retained velocity, and its negative
Bessel realization acts on the integrable quadratic stresses.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- The sum of the three core terms with at least one discarded factor. -/
noncomputable def affineCoreMixedConvectionError
    (U : Packet →L[ℝ] Packet) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ) (u : Packet) : Packet :=
  let w := transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u
  let z := u - w
  let B := affineBesselConvectionL1 D gInv
  U (movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
    (B w z + B z w + B z z))

section Frames

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous fun x => (A x).toContinuousLinearMap)
  (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
  {D : Y → C³ ≃L[ℂ] C³} (hD : Continuous fun y => (D y).toContinuousLinearMap)
  (hDi : Continuous fun y => (D y).symm.toContinuousLinearMap)
  {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
  (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)

set_option maxHeartbeats 500000 in
set_option maxRecDepth 2000 in
include hA hAi hD hDi hgInv in
omit [CompactSpace Y] in
private theorem continuous_affineCoreMixedConvectionError (U : Packet →L[ℝ] Packet) (m : ℕ) :
    Continuous (fun b : (X × Y) × Packet => affineCoreMixedConvectionError U ψ hψ
      (A b.1.1) (hdet b.1.1) (D b.1.2) (gInv b.1.2) m b.2) := by
  let T := (X × Y) × Packet
  let x (b : T) := b.1.1
  let y (b : T) := b.1.2
  let u (b : T) := b.2
  let W (b : T) := transportedAffineProjectedShortTimeAntiWick
    (A (x b)) (hdet (x b)) (D (y b)) m ψ hψ (u b)
  let Z (b : T) := u b - W b
  have hx : Continuous x := continuous_fst.comp continuous_fst
  have hy : Continuous y := continuous_snd.comp continuous_fst
  have hu : Continuous u := continuous_snd
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨I, hI⟩ := isCompact_univ.exists_bound_of_continuousOn hAi.continuousOn
  have hL' (b : T) := hL (x b) (mem_univ _)
  have hI' (b : T) := hI (x b) (mem_univ _)
  have hW : Continuous W :=
    continuous_transportedAffineProjectedShortTimeAntiWick (fun b => hdet (x b))
      (hA.comp hx) (hAi.comp hx) hL' hI' m ψ hψ (hD.comp hy) (hDi.comp hy) hu
  have hZ : Continuous Z := hu.sub hW
  have hB {f g : T → Packet} (hf : Continuous f) (hg : Continuous g) :
      Continuous (fun b => affineBesselConvectionL1 (D (y b)) (gInv (y b)) (f b) (g b)) :=
    continuous_affineBesselConvectionL1 (hD.comp hy) (hDi.comp hy) (hgInv.comp hy) hf hg
  exact U.continuous.comp (continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ
    (by norm_num : (0 : ℝ) ≤ 3) (fun b => hdet (x b)) (hA.comp hx) (hAi.comp hx) hL' hI'
    (hD.comp hy) (hDi.comp hy) m (((hB hW hZ).add (hB hZ hW)).add (hB hZ hZ)))

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2200 in
include hA hAi hD hDi hgInv in
/-- A uniform mixed convection bound retains one factor of the discarded
    velocity. Its constant is independent of the cutoff and mask index. -/
theorem exists_uniform_norm_affineCoreMixedConvectionError_le :
    ∃ C ≥ (0 : ℝ), ∀ (U : Packet →L[ℝ] Packet) (m : ℕ) (x : X) (y : Y) (u : Packet),
      let w := transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ u
      ‖affineCoreMixedConvectionError U ψ hψ (A x) (hdet x) (D y) (gInv y) m u‖ ≤
        C * ‖U‖ * ‖u‖ * ‖u - w‖ := by
  let k (y : Y) := ‖(D y).symm.toContinuousLinearMap‖ * ‖(D y).toContinuousLinearMap‖
  have hk : Continuous k := hDi.norm.mul hD.norm
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  let c (y : Y) := affineBesselConvectionL1Bound (D y) (gInv y)
  have hc : Continuous c := (hk.mul continuous_const).mul hgInv.norm
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  let s : ℝ := 3
  have hs : 0 ≤ s := by norm_num [s]
  obtain ⟨J, hJ⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ s hs
  let p (x : X) := affineBesselPullbackBound s (A x) * ((J : ℝ) * affineBesselPullbackBound s (A x).symm)
  have hp₁ : Continuous (fun x => affineBesselPullbackBound s (A x)) :=
    ((continuous_const.max hAi.norm).pow 2).rpow_const fun x => Or.inl (by positivity)
  have hp₂ : Continuous (fun x => affineBesselPullbackBound s (A x).symm) := by
    unfold affineBesselPullbackBound
    simp only [ContinuousLinearEquiv.symm_symm]
    exact ((continuous_const.max hA.norm).pow 2).rpow_const fun x => Or.inl (by positivity)
  obtain ⟨P, hP⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hp₁.mul (continuous_const.mul hp₂)).continuousOn
  let N := K ^ 2 * max 0 P
  let C := N * max 0 B * (1 + 3 * K ^ 2)
  refine ⟨C, by dsimp [C, N]; positivity, ?_⟩
  intro U m x y u w
  let Q₀ := transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ
  let Q := movingProjectedNegativeBesselAntiWick ψ hψ s hs (A x) (hdet x) (D y) m
  let z := u - w
  have hky : k y ≤ K := (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hK y (mem_univ y))
  have hk0 : 0 ≤ k y := by dsimp [k]; positivity
  have hk2 : k y ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hk0 hky 2
  have h₀ : ‖Q₀‖ ≤ K ^ 2 :=
    (norm_affineProjectedShortTimeAntiWick_le (D y) _ _ _ _ _).trans hk2
  have hw : ‖w‖ ≤ K ^ 2 * ‖u‖ := Q₀.le_of_opNorm_le h₀ u
  have hz : ‖z‖ ≤ (1 + K ^ 2) * ‖u‖ := by
    calc
      _ ≤ ‖u‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ ‖u‖ + K ^ 2 * ‖u‖ := add_le_add le_rfl hw
      _ = _ := by ring
  have hmix : 2 * ‖w‖ + ‖z‖ ≤ (1 + 3 * K ^ 2) * ‖u‖ := by
    calc
      _ ≤ 2 * (K ^ 2 * ‖u‖) + (1 + K ^ 2) * ‖u‖ := by
        exact add_le_add (mul_le_mul_of_nonneg_left hw (by norm_num)) hz
      _ = _ := by ring
  have hV : ‖movingVectorNegativeBesselAntiWick ψ hψ s hs (A x) (hdet x) m‖ ≤ max 0 P := by
    have hpb (E : V ≃L[ℝ] V) : 0 ≤ affineBesselPullbackBound s E := by
      unfold affineBesselPullbackBound
      positivity
    refine (norm_movingVectorNegativeBesselAntiWick_le ψ hψ s hs (A x) (hdet x) m).trans ?_
    calc
      _ ≤ p x := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hJ m) (hpb (A x).symm)) (hpb (A x))
      _ ≤ ‖p x‖ := le_abs_self _
      _ ≤ max 0 P := (hP x (mem_univ x)).trans (le_max_right _ _)
  have hQ : ‖Q‖ ≤ N :=
    (norm_movingProjectedNegativeBesselAntiWick_le ψ hψ s hs (A x) (hdet x) (D y) m).trans
      (mul_le_mul hk2 hV (norm_nonneg _) (sq_nonneg _))
  have hcy : c y ≤ max 0 B :=
    (le_abs_self _).trans ((hB y (mem_univ y)).trans (le_max_right _ _))
  have hc0 : 0 ≤ c y := affineBesselConvectionL1Bound_nonneg _ _
  calc
    _ ≤ (‖U‖ * ‖Q‖ * c y) * ((2 * ‖w‖ + ‖z‖) * ‖z‖) :=
      norm_annularCoreMixedConvection_le (D y) (gInv y) U Q w z
    _ ≤ (‖U‖ * N * max 0 B) * (((1 + 3 * K ^ 2) * ‖u‖) * ‖z‖) := by
      gcongr
    _ = C * ‖U‖ * ‖u‖ * ‖z‖ := by dsimp only [C]; ring

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 2500 in
include hA hAi hD hDi hgInv in
/-- The mixed terms on a finite strip have an inverse-radius bound plus
    an arbitrarily small mask error. The cutoff snapshots at each chosen
    radius belong to a compact family. -/
theorem exists_memLp_eLpNorm_affineCoreMixedConvectionError_le
    (χ : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 < r)
    (hband : ∀ η ∈ K, r ≤ ‖η‖) {M : ℝ} (hM : 0 ≤ M)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ] :
    ∃ C ≥ (0 : ℝ), ∀ {R : ℝ} (hR : 0 < R) {S : Set Packet}, IsCompact S →
      ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ (U : Packet →L[ℝ] Packet)
        (x : T → X) (y : T → Y) (v : T → Packet),
        AEStronglyMeasurable x μ → AEStronglyMeasurable y μ → AEStronglyMeasurable v μ →
        (∀ᵐ t ∂μ, ‖v t‖ ≤ M) →
        (∀ᵐ t ∂μ, ∀ᵐ η ∂vol, η ∉ K → v t η = 0) →
        (∀ᵐ t ∂μ, affineBesselLerayCoordinate (D (y t)) (v t) = v t) →
        let u (t : T) := schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ (v t))
        (∀ᵐ t ∂μ, u t ∈ S) →
        let e (t : T) := affineCoreMixedConvectionError U ψ hψ
          (A (x t)) (hdet (x t)) (D (y t)) (gInv (y t)) m (u t)
        MemLp e (4 / 3) μ ∧ eLpNorm e (4 / 3) μ ≤
          ENNReal.ofReal (C * ‖U‖ * (R⁻¹ + ε)) * eLpNorm (fun _ : T => (1 : ℝ)) (4 / 3) μ := by
  obtain ⟨C₀, hC₀, hbound⟩ := exists_uniform_norm_affineCoreMixedConvectionError_le
    hdet hA hAi hD hDi hgInv ψ hψ
  let k (y : Y) := ‖(D y).symm.toContinuousLinearMap‖ * ‖(D y).toContinuousLinearMap‖
  have hk : Continuous k := hDi.norm.mul hD.norm
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  let F := Lp.fourierTransformₗᵢ V C³
  let q := ∫ z : V, ‖z‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖
  have hq : 0 ≤ q := integral_nonneg fun _ => by positivity
  let B := 4 * L ^ 2 / r * q * M
  let H := SchwartzMap.seminorm ℂ 0 0 χ * M
  have hH : 0 ≤ H := mul_nonneg (apply_nonneg _ _) hM
  let C := C₀ * H * max 1 B
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro R hR S hS ε hε
  refine (eventually_uniform_annularDiscardedVelocity_le hdet hA hAi hD hDi ψ hψ χ hK hr hR hband
    hS ε hε).mono ?_
  intro m hm U x y v hx hy hv hvNorm hvBand hvSol u huS e
  have hu : AEStronglyMeasurable u μ := by
    let L : Packet →L[ℂ] Packet := schwartzCutoffL2CLM (dilatedSpatialCutoff χ R hR.ne')
    have h : AEStronglyMeasurable (fun t => L (F.symm (v t))) μ :=
      (L.continuous.comp F.symm.continuous).comp_aestronglyMeasurable hv
    exact h
  have he : AEStronglyMeasurable e μ := by
    let args : T → (X × Y) × Packet := fun t => ((x t, y t), u t)
    have hargs : AEStronglyMeasurable args μ := (hx.prodMk hy).prodMk hu
    let f (b : (X × Y) × Packet) := affineCoreMixedConvectionError U ψ hψ
      (A b.1.1) (hdet b.1.1) (D b.1.2) (gInv b.1.2) m b.2
    have hf : Continuous f := continuous_affineCoreMixedConvectionError hdet hA hAi hD hDi hgInv ψ hψ U m
    let g : T → (X × Y) × Packet := hargs.mk args
    have hg : StronglyMeasurable g := hargs.stronglyMeasurable_mk
    have hfg : StronglyMeasurable (fun t => f (g t)) :=
      @Continuous.comp_stronglyMeasurable T ((X × Y) × Packet) Packet _ _ _ f g hf hg
    have heq : args =ᵐ[μ] g := hargs.ae_eq_mk
    refine ⟨fun t => f (g t), hfg, ?_⟩
    filter_upwards [heq] with t ht
    simpa only [args, f, e] using congrArg f ht
  let C' := C * ‖U‖ * (R⁻¹ + ε)
  have hC' : 0 ≤ C' := by
    dsimp [C', C]
    positivity
  let b : T → ℝ := fun _ => 1
  have hb : MemLp b (4 / 3) μ := memLp_const _
  have hle : ∀ᵐ t ∂μ, ‖e t‖ ≤ ‖(C' • b) t‖ := by
    filter_upwards [hvNorm, hvBand, hvSol, huS] with t hV hVK hsol hs
    let w := transportedAffineProjectedShortTimeAntiWick (A (x t)) (hdet (x t)) (D (y t)) m ψ hψ (u t)
    have hU : ‖u t‖ ≤ H := by
      refine (norm_dilatedSpatialCutoffL2_le χ R hR.ne' (𝓕⁻ (v t))).trans ?_
      change SchwartzMap.seminorm ℂ 0 0 χ * ‖F.symm (v t)‖ ≤ H
      rw [F.symm.norm_map]
      exact mul_le_mul_of_nonneg_left hV (apply_nonneg _ _)
    have hkL : k (y t) ≤ L :=
      (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hL (y t) (mem_univ _))
    have hk0 : 0 ≤ k (y t) := by dsimp [k]; positivity
    have hZ₁ : ‖u t - w‖ ≤ (4 * k (y t) ^ 2 / r) * (R⁻¹ * q) * ‖v t‖ + ε :=
      hm (x t) (y t) (v t) hVK hsol hs
    have hZ : ‖u t - w‖ ≤ max 1 B * (R⁻¹ + ε) := by
      have hk2 : 4 * k (y t) ^ 2 / r ≤ 4 * L ^ 2 / r :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hk0 hkL 2)
          (by norm_num)) hr.le
      have hfirst : (4 * k (y t) ^ 2 / r) * (R⁻¹ * q) * ‖v t‖ ≤
          (4 * L ^ 2 / r) * (R⁻¹ * q) * M :=
        mul_le_mul (mul_le_mul_of_nonneg_right hk2 (by positivity)) hV (norm_nonneg _) (by positivity)
      calc
        _ ≤ (4 * L ^ 2 / r) * (R⁻¹ * q) * M + ε := hZ₁.trans (add_le_add hfirst (le_refl ε))
        _ = B * R⁻¹ + 1 * ε := by dsimp [B]; ring
        _ ≤ max 1 B * (R⁻¹ + ε) := by
          rw [mul_add]
          exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr hR.le))
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hε.le)
    change ‖e t‖ ≤ ‖C' * 1‖
    rw [mul_one, Real.norm_of_nonneg hC']
    calc
      _ ≤ C₀ * ‖U‖ * ‖u t‖ * ‖u t - w‖ := hbound U m (x t) (y t) (u t)
      _ ≤ C₀ * ‖U‖ * H * (max 1 B * (R⁻¹ + ε)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hU (by positivity)) hZ (norm_nonneg _) (by positivity)
      _ = C' := by dsimp only [C', C]; ring
  have hnorm := eLpNorm_mono_ae (p := (4 / 3 : ℝ≥0∞)) hle
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC'] at hnorm
  constructor
  · exact (hb.const_smul C').of_le he hle
  · exact hnorm

set_option maxHeartbeats 700000 in
set_option maxRecDepth 2300 in
include hA hAi hD hDi hgInv in
/-- After the outer annular cutoff, the three mixed core terms can be made
    arbitrarily small by choosing the spatial radius before the mask. -/
theorem exists_annularCoreMixedConvectionError_small
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) (hband : ∀ η ∈ K, r ≤ ‖η‖)
    {M : ℝ} (hM : 0 ≤ M)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {x : T → X} {y : T → Y} {v : T → Packet}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) (hv : AEStronglyMeasurable v μ)
    (hvNorm : ∀ᵐ t ∂μ, ‖v t‖ ≤ M) (hvBand : ∀ᵐ t ∂μ, ∀ᵐ η ∂vol, η ∉ K → v t η = 0)
    (hvSol : ∀ᵐ t ∂μ, affineBesselLerayCoordinate (D (y t)) (v t) = v t)
    {B : Set V} (hB : IsCompact B) (σ : ℝ) (p₂ : 𝓢(V, ℂ)) (hp₂ : ∀ ξ ∉ B, p₂ ξ = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℝ) (hR : 0 < R) (U : Packet →L[ℝ] Packet),
      (∀ z : Packet, (U z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p₂ ξ) • z ξ) ∧
      ∀ᶠ m in atTop,
        let u (t : T) := schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ (v t))
        let e (t : T) := affineCoreMixedConvectionError U ψ hψ
          (A (x t)) (hdet (x t)) (D (y t)) (gInv (y t)) m (u t)
        MemLp e (4 / 3) μ ∧ (eLpNorm e (4 / 3) μ).toReal < δ := by
  obtain ⟨_, _, hU⟩ := @exists_annularSobolevReweightOperator C³ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) B hB (3 - σ)
  obtain ⟨U, _, hUrep⟩ := hU p₂ hp₂
  obtain ⟨C, hC, htime⟩ := exists_memLp_eLpNorm_affineCoreMixedConvectionError_le
    hdet hA hAi hD hDi hgInv ψ hψ χ hK hr hband hM (μ := μ)
  let b : T → ℝ := fun _ => 1
  have hb : MemLp b (4 / 3) μ := memLp_const _
  let Γ := C * ‖U‖ * (eLpNorm b (4 / 3) μ).toReal
  have hΓ : 0 ≤ Γ := mul_nonneg (mul_nonneg hC (norm_nonneg _)) ENNReal.toReal_nonneg
  let R := 2 * (Γ + 1) / δ
  have hR : 0 < R := by dsimp [R]; positivity
  obtain ⟨S, hS, hcut⟩ := exists_compact_dilatedSpatialCutoffL2_of_band (F := C³)
    hK hJ χ hχ hR hM
  have hu : ∀ᵐ t ∂μ, schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ (v t)) ∈ S := by
    filter_upwards [hvNorm, hvBand] with t ht hk
    exact hcut (v t) ht hk
  refine ⟨R, hR, U, hUrep, (htime hR hS R⁻¹ (inv_pos.mpr hR)).mono ?_⟩
  intro m hm
  let u (t : T) := schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ (v t))
  let e (t : T) := affineCoreMixedConvectionError U ψ hψ
    (A (x t)) (hdet (x t)) (D (y t)) (gInv (y t)) m (u t)
  have h : MemLp e (4 / 3) μ ∧ eLpNorm e (4 / 3) μ ≤
      ENNReal.ofReal (C * ‖U‖ * (R⁻¹ + R⁻¹)) * eLpNorm b (4 / 3) μ :=
    hm U x y v hx hy hv hvNorm hvBand hvSol hu
  change MemLp e (4 / 3) μ ∧ (eLpNorm e (4 / 3) μ).toReal < δ
  refine ⟨h.1, ?_⟩
  have hcoeff : 0 ≤ C * ‖U‖ * (R⁻¹ + R⁻¹) := by positivity
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne) h.2
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoeff] at hreal
  refine hreal.trans_lt ?_
  calc
    _ = Γ * (R⁻¹ + R⁻¹) := by dsimp only [Γ]; ring
    _ = (Γ / (Γ + 1)) * δ := by
      have hΓ₁ : Γ + 1 ≠ 0 := by positivity
      dsimp only [R]
      field_simp [hΓ₁, hδ.ne']
      ring
    _ < δ := by
      have hfrac : Γ / (Γ + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      simpa only [one_mul] using mul_lt_mul_of_pos_right hfrac hδ

end Frames

end NavierStokes
