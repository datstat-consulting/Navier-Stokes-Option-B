import AffineCoreMixedConvection
import AffineCoreCollar

/-!
# A common cutoff stage for the quadratic core residuals

Uniform mask recovery makes the retained snapshots a compact family.
The internal mask error, discarded-velocity terms, and outer-collar
terms can then use the same spatial radius, annular multiplier, and mask.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

set_option maxHeartbeats 420000 in
set_option maxRecDepth 2300 in
/-- The quadratic groups in the core equation add to the difference
    between the masked input convection and convection of the annular core. -/
theorem affineCoreQuadraticResidual_eq
    (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ) (u : Packet) :
    let w := transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u
    let y := affineAnnularVelocity p w
    affineCoreInternalConvectionError U ψ hψ A hdet D gInv m w +
      affineCoreMixedConvectionError U ψ hψ A hdet D gInv m u +
      affineCoreCollarConvectionError U p D gInv w =
      U (movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
        (affineBesselConvectionL1 D gInv u u) - affineBesselConvectionL1 D gInv y y) := by
  intro w y
  let z := u - w
  let c := w - y
  let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
  let B := affineBesselConvectionL1 D gInv
  have hs (a b : Packet) : B (a + b) (a + b) =
      B a a + (B a b + B b a + B b b) := by
    simp only [B, affineBesselConvectionL1_add_left, affineBesselConvectionL1_add_right]
    abel
  have hu : w + z = u := by dsimp only [z]; abel
  have hw : y + c = w := by dsimp only [c]; abel
  have hBu : B u u = B w w + (B w z + B z w + B z z) := hu ▸ hs w z
  have hBw : B w w = B y y + (B y c + B c y + B c c) := hw ▸ hs y c
  simp only [affineCoreInternalConvectionError, affineCoreMixedConvectionError,
    affineCoreCollarConvectionError]
  change U (Q (B w w) - B w w) + U (Q (B w z + B z w + B z z)) +
    U (B y c + B c y + B c c) = U (Q (B u u) - B y y)
  rw [← map_add U, ← map_add U]
  apply congrArg U
  rw [hBu, hBw]
  simp only [map_add Q]
  abel

set_option maxHeartbeats 450000 in
set_option maxRecDepth 2400 in
/-- Project the localized momentum equation with all signs retained. The
    derivatives are given in the same negative Bessel coordinate as the
    convection and forcing. -/
theorem affineCoreEquation_of_maskedLocalizedMomentum
    (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ)
    (u du dw dy dc low high shell pressure : Packet)
    (hmomentum :
      let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
      Q (du + affineBesselConvectionL1 D gInv u u) = Q (low + high + shell + pressure))
    (hlinear : dw = dy + dc) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
    let w := transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u
    let y := affineAnnularVelocity p w
    U (dy + affineBesselConvectionL1 D gInv y y) =
      U (dw - Q du) + (U (Q low) + U (Q high) + U (Q shell) + U (Q pressure)) -
        U dc - (affineCoreInternalConvectionError U ψ hψ A hdet D gInv m w +
          affineCoreMixedConvectionError U ψ hψ A hdet D gInv m u +
          affineCoreCollarConvectionError U p D gInv w) := by
  intro Q w y
  change Q (du + affineBesselConvectionL1 D gInv u u) = Q (low + high + shell + pressure) at hmomentum
  have hsource : U (Q low) + U (Q high) + U (Q shell) + U (Q pressure) =
      U (Q du) + U (Q (affineBesselConvectionL1 D gInv u u)) := by
    have h := congrArg U hmomentum.symm
    simpa only [map_add Q, map_add U] using h
  have hquad : affineCoreInternalConvectionError U ψ hψ A hdet D gInv m w +
      affineCoreMixedConvectionError U ψ hψ A hdet D gInv m u +
      affineCoreCollarConvectionError U p D gInv w =
      U (Q (affineBesselConvectionL1 D gInv u u) - affineBesselConvectionL1 D gInv y y) :=
    affineCoreQuadraticResidual_eq U p ψ hψ A hdet D gInv m u
  rw [hquad, hsource, hlinear]
  simp only [map_sub U, map_add U]
  abel

set_option maxHeartbeats 450000 in
set_option maxRecDepth 2400 in
/-- An equality before applying the moving mask also gives the core equation. -/
theorem affineCoreEquation_of_localizedMomentum
    (U : Packet →L[ℝ] Packet) (p : 𝓢(V, ℂ))
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (D : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (m : ℕ)
    (u du dw dy dc low high shell pressure : Packet)
    (hmomentum : du + affineBesselConvectionL1 D gInv u u = low + high + shell + pressure)
    (hlinear : dw = dy + dc) :
    let Q := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num) A hdet D m
    let w := transportedAffineProjectedShortTimeAntiWick A hdet D m ψ hψ u
    let y := affineAnnularVelocity p w
    U (dy + affineBesselConvectionL1 D gInv y y) =
      U (dw - Q du) + (U (Q low) + U (Q high) + U (Q shell) + U (Q pressure)) -
        U dc - (affineCoreInternalConvectionError U ψ hψ A hdet D gInv m w +
          affineCoreMixedConvectionError U ψ hψ A hdet D gInv m u +
          affineCoreCollarConvectionError U p D gInv w) :=
  affineCoreEquation_of_maskedLocalizedMomentum U p ψ hψ A hdet D gInv m
    u du dw dy dc low high shell pressure (congrArg _ hmomentum) hlinear

section Frames

variable {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
  (hA : Continuous fun x => (A x).toContinuousLinearMap)
  (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
  {D : Y → C³ ≃L[ℂ] C³} (hD : Continuous fun y => (D y).toContinuousLinearMap)
  (hDi : Continuous fun y => (D y).symm.toContinuousLinearMap)
  (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)

set_option maxHeartbeats 700000 in
set_option maxRecDepth 2300 in
include hA hAi hD hDi in
/-- A single compact set contains the retained physical snapshots for
    every mask index when the inputs belong to a compact family. -/
theorem exists_compact_transportProjectedVelocityFamily {S : Set Packet} (hS : IsCompact S) :
    ∃ K : Set Packet, IsCompact K ∧ ∀ m x y, ∀ u ∈ S,
      transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ u ∈ K := by
  letI : CompactSpace S := isCompact_iff_compactSpace.mp hS
  let T := (X × Y) × S
  let x (t : T) := t.1.1
  let y (t : T) := t.1.2
  let u (t : T) := t.2.val
  have hx : Continuous x := continuous_fst.comp continuous_fst
  have hy : Continuous y := continuous_snd.comp continuous_fst
  have hu : Continuous u := continuous_subtype_val.comp continuous_snd
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
  obtain ⟨I, hI⟩ := isCompact_univ.exists_bound_of_continuousOn hAi.continuousOn
  let w (m : ℕ) (t : T) := transportedAffineProjectedShortTimeAntiWick (A (x t))
    (hdet (x t)) (D (y t)) m ψ hψ (u t)
  have hw (m : ℕ) : Continuous (w m) := continuous_transportedAffineProjectedShortTimeAntiWick
    (fun t => hdet (x t)) (hA.comp hx) (hAi.comp hx)
    (fun t => hL (x t) (mem_univ _)) (fun t => hI (x t) (mem_univ _))
    m ψ hψ (hD.comp hy) (hDi.comp hy) hu
  let z (t : T) := affinePhysicalLeray (D (y t)) (u t)
  have hz : Continuous z := by
    let F := Lp.fourierTransformₗᵢ V C³
    have hLeray := continuous_affineBesselLerayCoordinate (hD.comp hy) (hDi.comp hy)
    exact F.symm.continuous.comp (hLeray.clm_apply (F.continuous.comp hu))
  let f (m : ℕ) : BoundedContinuousFunction T Packet :=
    BoundedContinuousFunction.mkOfCompact ⟨w m, hw m⟩
  let g : BoundedContinuousFunction T Packet := BoundedContinuousFunction.mkOfCompact ⟨z, hz⟩
  have hlim : Tendsto f atTop (𝓝 g) := by
    apply Metric.tendsto_atTop.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      (eventually_uniform_transportProjectedAntiWick_sub_leray hdet hA hAi hD hDi ψ hψ
        hS (ε / 2) (half_pos hε))
    refine ⟨N, fun m hm => ?_⟩
    have hdist : dist (f m) g ≤ ε / 2 := (BoundedContinuousFunction.dist_le (half_pos hε).le).mpr
      fun t => by
        change dist (w m t) (z t) ≤ ε / 2
        rw [dist_comm, dist_eq_norm]
        exact (hN m hm (x t) (y t) (u t) t.2.property).le
    exact hdist.trans_lt (half_lt_self hε)
  let C := insert g (range f)
  have hC : IsCompact C := hlim.isCompact_insert_range
  let eval (b : BoundedContinuousFunction T Packet × T) := b.1 b.2
  have heval : Continuous eval := ContinuousEval.continuous_eval
  refine ⟨eval '' (C ×ˢ univ), (hC.prod isCompact_univ).image heval, ?_⟩
  intro m x₀ y₀ u₀ hu₀
  exact ⟨(f m, ((x₀, y₀), ⟨u₀, hu₀⟩)),
    ⟨mem_insert_of_mem _ (mem_range_self m), mem_univ _⟩, rfl⟩

private theorem inverseRadius_add_le {d t v M : ℝ} (hd : 0 ≤ d) (ht : 0 ≤ t) (h : v ≤ M) :
    d * t * v + t ≤ max 1 (d * M) * (t + t) := by
  calc
    _ ≤ d * t * M + t := add_le_add (mul_le_mul_of_nonneg_left h (mul_nonneg hd ht)) le_rfl
    _ = (d * M) * t + 1 * t := by ring
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) ht)
        (mul_le_mul_of_nonneg_right (le_max_left _ _) ht)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2600 in
include hA hAi hD hDi in
/-- One localization stage makes the internal, discarded-velocity, and
    collar groups of quadratic residuals small simultaneously. The spatial
    radius can exceed any prescribed lower bound. -/
theorem exists_annularCoreQuadraticStage_small
    {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    {K O B : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : IsCompact B)
    {r : ℝ} (hr : 0 < r) (hband : ∀ η ∈ K, r ≤ ‖η‖)
    (p : 𝓢(V, ℂ)) (hp : EqOn p (fun _ => 1) O) (hpB : ∀ ξ ∉ B, p ξ = 0) (σ : ℝ)
    {M R₀ δ : ℝ} (hM : 0 ≤ M) (hR₀ : 1 ≤ R₀) (hδ : 0 < δ) :
    ∃ (R : ℝ) (hR : 1 ≤ R) (U : Packet →L[ℝ] Packet), R₀ ≤ R ∧
      (∀ z : Packet, (U z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • z ξ) ∧
      ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ v : Packet,
        ‖v‖ ≤ M → (∀ᵐ η ∂vol, η ∉ K → v η = 0) → affineBesselLerayCoordinate (D y) v = v →
        let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ v)
        let w := transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ u
        ‖affineCoreInternalConvectionError U ψ hψ (A x) (hdet x) (D y) (gInv y) m w‖ +
          ‖affineCoreMixedConvectionError U ψ hψ (A x) (hdet x) (D y) (gInv y) m u‖ +
          ‖affineCoreCollarConvectionError U p (D y) (gInv y) w‖ < δ := by
  obtain ⟨_, _, hU⟩ := @exists_annularSobolevReweightOperator C³ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) B hB (3 - σ)
  obtain ⟨U, _, hUrep⟩ := hU p hpB
  obtain ⟨C₀, hC₀, hmix⟩ := exists_uniform_norm_affineCoreMixedConvectionError_le
    hdet hA hAi hD hDi hgInv ψ hψ
  obtain ⟨H, hH, C₁, hC₁, hcollar⟩ :=
    exists_eventually_uniform_norm_affineCoreCollar_le hdet hA hAi hD hDi ψ hψ
      χ hJ hχ p hK hO hKO hp 1 hM
  let k (y : Y) := ‖(D y).symm.toContinuousLinearMap‖ * ‖(D y).toContinuousLinearMap‖
  have hk : Continuous k := hDi.norm.mul hD.norm
  obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hk.continuousOn
  let L₀ := max 0 L
  have hkL (y : Y) : k y ≤ L₀ :=
    (le_abs_self _).trans ((hL y (mem_univ _)).trans (le_max_right _ _))
  let q (y : Y) := affineBesselConvectionL1Bound (D y) (gInv y)
  have hq : Continuous q := (hk.mul continuous_const).mul hgInv.norm
  obtain ⟨Q, hQ⟩ := isCompact_univ.exists_bound_of_continuousOn hq.continuousOn
  let Q₀ := max 0 Q
  have hqQ (y : Y) : q y ≤ Q₀ :=
    (le_abs_self _).trans ((hQ y (mem_univ _)).trans (le_max_right _ _))
  let moment := ∫ ξ : V, ‖ξ‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) ξ‖
  have hmom : 0 ≤ moment := integral_nonneg fun _ => by positivity
  let Sχ := SchwartzMap.seminorm ℂ 0 0 χ
  have hSχ : 0 ≤ Sχ := apply_nonneg _ _
  let P := 1 + 3 * SchwartzMap.seminorm ℂ 0 0 p
  have hP : 0 ≤ P := add_nonneg zero_le_one (mul_nonneg (by norm_num) (apply_nonneg _ _))
  let Z := 4 * L₀ ^ 2 / r * moment
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  let Cmix := C₀ * ‖U‖ * (Sχ * M)
  have hCmix : 0 ≤ Cmix := by dsimp only [Cmix]; positivity
  let Ccol := ‖U‖ * Q₀ * P * (H * M)
  have hCcol : 0 ≤ Ccol := by dsimp [Ccol, Q₀]; positivity
  let J₀ := Cmix * max 1 (Z * M) + Ccol * max 1 (C₁ * M)
  have hJ₀ : 0 ≤ J₀ := by dsimp only [J₀]; positivity
  let R := R₀ + 4 * (J₀ + 1) / δ
  have hRmin : R₀ ≤ R := by dsimp only [R]; exact le_add_of_nonneg_right (by positivity)
  have hR : 1 ≤ R := hR₀.trans hRmin
  have hRpos := zero_lt_one.trans_le hR
  have hsize : J₀ * (R⁻¹ + R⁻¹) < δ / 2 := by
    have hden : 4 * (J₀ + 1) ≤ R * δ := by
      dsimp only [R]
      rw [add_mul, div_mul_cancel₀ _ hδ.ne']
      linarith [mul_nonneg (zero_le_one.trans hR₀) hδ.le]
    calc
      _ = 2 * J₀ / R := by ring
      _ < 2 * (J₀ + 1) / R := div_lt_div_of_pos_right (by linarith) hRpos
      _ ≤ δ / 2 := (div_le_iff₀ hRpos).mpr (by nlinarith only [hden])
  obtain ⟨S, hS, hSinput⟩ := exists_compact_dilatedSpatialCutoffL2_of_band (F := C³)
    hK hJ χ hχ hRpos hM
  obtain ⟨W, hW, hWinput⟩ := exists_compact_transportProjectedVelocityFamily
    hdet hA hAi hD hDi ψ hψ hS
  have hE₂ := eventually_uniform_affineCoreInternalConvectionError hdet hA hAi hD hDi hgInv
    ψ hψ hW (norm_nonneg U) (δ / 2) (half_pos hδ)
  have hE₃ := eventually_uniform_annularDiscardedVelocity_le hdet hA hAi hD hDi ψ hψ
    χ hK hr hRpos hband hS R⁻¹ (inv_pos.mpr hRpos)
  have hE₁₁ := hcollar R hR R⁻¹ (inv_pos.mpr hRpos)
  refine ⟨R, hR, U, hRmin, hUrep, (hE₂.and (hE₃.and hE₁₁)).mono ?_⟩
  intro m hm x y v hv hvK hvL u w
  have huS : u ∈ S := hSinput v hv hvK
  have hwW : w ∈ W := hWinput m x y u huS
  have h₂ : ‖affineCoreInternalConvectionError U ψ hψ (A x) (hdet x) (D y) (gInv y) m w‖ <
      δ / 2 := hm.1 x y w hwW U le_rfl
  have hUcap : ‖u‖ ≤ Sχ * M := by
    have hz := norm_dilatedSpatialCutoffL2_le χ R hRpos.ne' (𝓕⁻ v)
    rw [show ‖(𝓕⁻ v : Packet)‖ = ‖v‖ from (Lp.fourierTransformₗᵢ V C³).symm.norm_map _] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left hv hSχ)
  have hk₂ : 4 * k y ^ 2 / r ≤ 4 * L₀ ^ 2 / r := by
    apply div_le_div_of_nonneg_right _ hr.le
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [k]; positivity) (hkL y) 2) (by norm_num)
  have hZ₀ : ‖u - w‖ ≤ (4 * k y ^ 2 / r) * (R⁻¹ * moment) * ‖v‖ + R⁻¹ :=
    hm.2.1 x y v hvK hvL huS
  have hZ₁ : ‖u - w‖ ≤ max 1 (Z * M) * (R⁻¹ + R⁻¹) := by
    calc
      _ ≤ (4 * L₀ ^ 2 / r) * (R⁻¹ * moment) * ‖v‖ + R⁻¹ :=
        hZ₀.trans (add_le_add (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hk₂ (by positivity)) (norm_nonneg _)) le_rfl)
      _ = Z * R⁻¹ * ‖v‖ + R⁻¹ := by dsimp only [Z]; ring
      _ ≤ _ := inverseRadius_add_le hZ (inv_nonneg.mpr hRpos.le) hv
  have h₃ : ‖affineCoreMixedConvectionError U ψ hψ (A x) (hdet x) (D y) (gInv y) m u‖ ≤
      (Cmix * max 1 (Z * M)) * (R⁻¹ + R⁻¹) := by
    calc
      _ ≤ C₀ * ‖U‖ * ‖u‖ * ‖u - w‖ := hmix U m x y u
      _ ≤ Cmix * (max 1 (Z * M) * (R⁻¹ + R⁻¹)) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hUcap (by positivity)) hZ₁ (norm_nonneg _) hCmix
      _ = _ := (mul_assoc _ _ _).symm
  have hc := hm.2.2 x y v hv hvK
  have hWcap : ‖w‖ ≤ H * M := hc.1.trans (mul_le_mul_of_nonneg_left hv hH)
  have hC₀tail : ‖w - affineAnnularVelocity p w‖ ≤ C₁ * R⁻¹ * ‖v‖ + R⁻¹ := by
    simpa only [pow_one] using hc.2
  have hC₁tail := hC₀tail.trans (inverseRadius_add_le hC₁ (inv_nonneg.mpr hRpos.le) hv)
  have hcoef : ‖U‖ * q y * P ≤ ‖U‖ * Q₀ * P :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hqQ y) (norm_nonneg U)) hP
  have h₁₁ : ‖affineCoreCollarConvectionError U p (D y) (gInv y) w‖ ≤
      (Ccol * max 1 (C₁ * M)) * (R⁻¹ + R⁻¹) := by
    calc
      _ ≤ ‖U‖ * q y * P * ‖w‖ * ‖w - affineAnnularVelocity p w‖ :=
        norm_affineCoreCollarConvectionError_le U p (D y) (gInv y) w
      _ ≤ Ccol * (max 1 (C₁ * M) * (R⁻¹ + R⁻¹)) :=
        mul_le_mul (mul_le_mul hcoef hWcap (norm_nonneg _) (by dsimp [Q₀]; positivity))
          hC₁tail (norm_nonneg _) hCcol
      _ = _ := (mul_assoc _ _ _).symm
  have hsum := add_le_add h₃ h₁₁
  rw [← add_mul] at hsum
  change _ ≤ J₀ * (R⁻¹ + R⁻¹) at hsum
  rw [add_assoc]
  exact (add_lt_add h₂ (hsum.trans_lt hsize)).trans_eq (by ring)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 2600 in
include hA hAi hD hDi in
/-- The nonlinear difference in the projected core equation is small in
    the finite-strip time norm at the common localization stage. -/
theorem exists_annularCoreQuadraticResidual_time_small
    {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    {K O B : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : IsCompact B)
    {r : ℝ} (hr : 0 < r) (hband : ∀ η ∈ K, r ≤ ‖η‖)
    (p : 𝓢(V, ℂ)) (hp : EqOn p (fun _ => 1) O) (hpB : ∀ ξ ∉ B, p ξ = 0) (σ : ℝ)
    {M R₀ : ℝ} (hM : 0 ≤ M) (hR₀ : 1 ≤ R₀)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {x : T → X} {y : T → Y} {v : T → Packet}
    (hx : AEStronglyMeasurable x μ) (hy : AEStronglyMeasurable y μ) (hv : AEStronglyMeasurable v μ)
    (hvNorm : ∀ᵐ t ∂μ, ‖v t‖ ≤ M) (hvBand : ∀ᵐ t ∂μ, ∀ᵐ η ∂vol, η ∉ K → v t η = 0)
    (hvSol : ∀ᵐ t ∂μ, affineBesselLerayCoordinate (D (y t)) (v t) = v t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (R : ℝ) (hR : 1 ≤ R) (U : Packet →L[ℝ] Packet), R₀ ≤ R ∧
      (∀ z : Packet, (U z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • z ξ) ∧
      ∀ᶠ m in atTop,
        let u (t : T) := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') (𝓕⁻ (v t))
        let w (t : T) := transportedAffineProjectedShortTimeAntiWick (A (x t)) (hdet (x t)) (D (y t)) m ψ hψ (u t)
        let Yc (t : T) := affineAnnularVelocity p (w t)
        let e (t : T) := U (movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num)
          (A (x t)) (hdet (x t)) (D (y t)) m
          (affineBesselConvectionL1 (D (y t)) (gInv (y t)) (u t) (u t)) -
          affineBesselConvectionL1 (D (y t)) (gInv (y t)) (Yc t) (Yc t))
        MemLp e (4 / 3) μ ∧ (eLpNorm e (4 / 3) μ).toReal < δ := by
  let b : T → ℝ := fun _ => 1
  have hb : MemLp b (4 / 3) μ := memLp_const _
  let S := (eLpNorm b (4 / 3) μ).toReal
  have hS : 0 ≤ S := ENNReal.toReal_nonneg
  let η := δ / (S + 1)
  have hη : 0 < η := div_pos hδ (by positivity)
  obtain ⟨R, hR, U, hRmin, hUrep, hstage⟩ :=
    exists_annularCoreQuadraticStage_small hdet hA hAi hD hDi ψ hψ hgInv
      χ hJ hχ hK hO hKO hB hr hband p hp hpB σ hM hR₀ hη
  refine ⟨R, hR, U, hRmin, hUrep, hstage.mono ?_⟩
  intro m hm u w Yc e
  let F := Lp.fourierTransformₗᵢ V C³
  let Lχ : Packet →L[ℂ] Packet := schwartzCutoffL2CLM (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')
  have hu : AEStronglyMeasurable u μ :=
    (Lχ.continuous.comp F.symm.continuous).comp_aestronglyMeasurable hv
  have he : AEStronglyMeasurable e μ := by
    let T₀ := (X × Y) × Packet
    let a (t : T₀) := t.1.1
    let j (t : T₀) := t.1.2
    let V₀ (t : T₀) := t.2
    have ha : Continuous a := continuous_fst.comp continuous_fst
    have hj : Continuous j := continuous_snd.comp continuous_fst
    have hV₀ : Continuous V₀ := continuous_snd
    obtain ⟨L, hL⟩ := isCompact_univ.exists_bound_of_continuousOn hA.continuousOn
    obtain ⟨I, hI⟩ := isCompact_univ.exists_bound_of_continuousOn hAi.continuousOn
    let W (t : T₀) := transportedAffineProjectedShortTimeAntiWick
      (A (a t)) (hdet (a t)) (D (j t)) m ψ hψ (V₀ t)
    have hW : Continuous W := continuous_transportedAffineProjectedShortTimeAntiWick
      (fun t => hdet (a t)) (hA.comp ha) (hAi.comp ha)
      (fun t => hL (a t) (mem_univ _)) (fun t => hI (a t) (mem_univ _))
      m ψ hψ (hD.comp hj) (hDi.comp hj) hV₀
    let Y₀ (t : T₀) := affineAnnularVelocity p (W t)
    have hY₀ : Continuous Y₀ := (continuous_affineAnnularVelocity (F := C³) p).comp hW
    let B₀ (t : T₀) (s z : Packet) := affineBesselConvectionL1 (D (j t)) (gInv (j t)) s z
    have hB₀ {z : T₀ → Packet} (hz : Continuous z) :
        Continuous (fun t => B₀ t (z t) (z t)) :=
      continuous_affineBesselConvectionL1 (hD.comp hj) (hDi.comp hj) (hgInv.comp hj) hz hz
    let Q (t : T₀) := movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num)
      (A (a t)) (hdet (a t)) (D (j t)) m
    have hQB : Continuous (fun t => Q t (B₀ t (V₀ t) (V₀ t))) :=
      continuous_movingProjectedNegativeBesselAntiWick_apply ψ hψ (by norm_num : (0 : ℝ) ≤ 3)
        (fun t => hdet (a t)) (hA.comp ha) (hAi.comp ha)
        (fun t => hL (a t) (mem_univ _)) (fun t => hI (a t) (mem_univ _))
        (hD.comp hj) (hDi.comp hj) m (hB₀ hV₀)
    let f (t : T₀) := U (Q t (B₀ t (V₀ t) (V₀ t)) - B₀ t (Y₀ t) (Y₀ t))
    have hf : Continuous f := U.continuous.comp (hQB.sub (hB₀ hY₀))
    let a₀ (t : T) : T₀ := ((x t, y t), u t)
    have ha₀ : AEStronglyMeasurable a₀ μ := (hx.prodMk hy).prodMk hu
    let g : T → T₀ := ha₀.mk a₀
    have hg : StronglyMeasurable g := ha₀.stronglyMeasurable_mk
    have hfg : StronglyMeasurable (fun t => f (g t)) :=
      @Continuous.comp_stronglyMeasurable T T₀ Packet _ _ _ f g hf hg
    have heq : a₀ =ᵐ[μ] g := ha₀.ae_eq_mk
    refine ⟨fun t => f (g t), hfg, ?_⟩
    filter_upwards [heq] with t ht
    simpa only [f, a₀, a, j, Q, B₀, V₀, Y₀, W, e, Yc, w] using congrArg f ht
  have hle : ∀ᵐ t ∂μ, ‖e t‖ ≤ ‖(η • b) t‖ := by
    filter_upwards [hvNorm, hvBand, hvSol] with t ht hb₀ hs
    have hsmall := hm (x t) (y t) (v t) ht hb₀ hs
    let e₂ := affineCoreInternalConvectionError U ψ hψ (A (x t)) (hdet (x t))
      (D (y t)) (gInv (y t)) m (w t)
    let e₃ := affineCoreMixedConvectionError U ψ hψ (A (x t)) (hdet (x t))
      (D (y t)) (gInv (y t)) m (u t)
    let e₁₁ := affineCoreCollarConvectionError U p (D (y t)) (gInv (y t)) (w t)
    have heq : e₂ + e₃ + e₁₁ = e t :=
      affineCoreQuadraticResidual_eq U p ψ hψ (A (x t)) (hdet (x t)) (D (y t)) (gInv (y t)) m (u t)
    change ‖e t‖ ≤ ‖η * 1‖
    rw [← heq, mul_one, Real.norm_of_nonneg hη.le]
    exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans hsmall.le
  have hnorm := eLpNorm_mono_ae (p := (4 / 3 : ℝ≥0∞)) hle
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hη.le] at hnorm
  refine ⟨(hb.const_smul η).of_le he hle, ?_⟩
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.eLpNorm_lt_top.ne) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hη.le] at hreal
  refine hreal.trans_lt ?_
  change η * S < δ
  calc
    _ < η * (S + 1) := mul_lt_mul_of_pos_left (by linarith) hη
    _ = δ := by dsimp only [η]; field_simp [show S + 1 ≠ 0 by positivity]

set_option maxHeartbeats 850000 in
set_option maxRecDepth 2500 in
include hA hAi hD hDi in
/-- A common sequence of localization stages sends the grouped quadratic
    difference to zero on a finite strip, including against bounded
    families of dual Sobolev test coordinates. -/
theorem exists_annularCoreQuadraticResidual_sequence
    {gInv : Y → C³ →L[ℂ] C³} (hgInv : Continuous gInv)
    (χ : 𝓢(V, ℂ)) {J : Set V} (hJ : IsCompact J) (hχ : ∀ x ∉ J, χ x = 0)
    {K O B : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (hB : IsCompact B)
    {r : ℝ} (hr : 0 < r) (hband : ∀ η ∈ K, r ≤ ‖η‖)
    (p : 𝓢(V, ℂ)) (hp : EqOn p (fun _ => 1) O) (hpB : ∀ ξ ∉ B, p ξ = 0) (σ : ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [IsFiniteMeasure μ]
    {x : ℕ → T → X} {y : ℕ → T → Y} {v : ℕ → T → Packet}
    (hx : ∀ n, AEStronglyMeasurable (x n) μ) (hy : ∀ n, AEStronglyMeasurable (y n) μ)
    (hv : ∀ n, AEStronglyMeasurable (v n) μ)
    (hvNorm : ∀ n, ∀ᵐ t ∂μ, ‖v n t‖ ≤ M)
    (hvBand : ∀ n, ∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, ξ ∉ K → v n t ξ = 0)
    (hvSol : ∀ n, ∀ᵐ t ∂μ, affineBesselLerayCoordinate (D (y n t)) (v n t) = v n t) :
    ∃ (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n) (m : ℕ → ℕ) (U : Packet →L[ℝ] Packet),
      Tendsto R atTop atTop ∧ Tendsto m atTop atTop ∧
      (∀ z : Packet, (U z : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • z ξ) ∧
      let u (n : ℕ) (t : T) :=
        schwartzCutoffL2 (dilatedSpatialCutoff χ (R n) (zero_lt_one.trans_le (hR n)).ne') (𝓕⁻ (v n t))
      let w (n : ℕ) (t : T) := transportedAffineProjectedShortTimeAntiWick (A (x n t))
        (hdet (x n t)) (D (y n t)) (m n) ψ hψ (u n t)
      let Yc (n : ℕ) (t : T) := affineAnnularVelocity p (w n t)
      let e (n : ℕ) (t : T) := U (movingProjectedNegativeBesselAntiWick ψ hψ 3 (by norm_num)
        (A (x n t)) (hdet (x n t)) (D (y n t)) (m n)
        (affineBesselConvectionL1 (D (y n t)) (gInv (y n t)) (u n t) (u n t)) -
        affineBesselConvectionL1 (D (y n t)) (gInv (y n t)) (Yc n t) (Yc n t))
      (∀ n, MemLp (e n) (4 / 3) μ) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) ∧
        ∀ (test : ℕ → T → Packet) (C : ℝ), (∀ n, MemLp (test n) 4 μ) →
          (∀ᶠ n in atTop, (eLpNorm (test n) 4 μ).toReal ≤ C) →
          Tendsto (fun n => ∫ t, realSobolevResidualPairing (e n t) (test n t) ∂μ) atTop (𝓝 0) := by
  let ρ (n : ℕ) : ℝ := ((n + 1 : ℕ) : ℝ)
  have hρ (n : ℕ) : 1 ≤ ρ n := by
    dsimp only [ρ]
    exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
  have hρlim : Tendsto ρ atTop atTop := tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  let η (n : ℕ) := (ρ n)⁻¹
  have hη (n : ℕ) : 0 < η n := inv_pos.mpr (zero_lt_one.trans_le (hρ n))
  have hηlim : Tendsto η atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hρlim
  choose R hR U hRmin hU hstage using fun n =>
    exists_annularCoreQuadraticResidual_time_small hdet hA hAi hD hDi ψ hψ hgInv
      χ hJ hχ hK hO hKO hB hr hband p hp hpB σ hM (hρ n)
      (hx n) (hy n) (hv n) (hvNorm n) (hvBand n) (hvSol n) (hη n)
  choose N hN using fun n => eventually_atTop.mp (hstage n)
  let m (n : ℕ) := max n (N n)
  have hm : Tendsto m atTop atTop := tendsto_atTop.2 fun a =>
    (eventually_ge_atTop a).mono fun n hn => hn.trans (le_max_left _ _)
  have hRlim : Tendsto R atTop atTop := tendsto_atTop.2 fun a =>
    (tendsto_atTop.1 hρlim a).mono fun n hn => hn.trans (hRmin n)
  have hsame (n : ℕ) : U n = U 0 := by
    apply ContinuousLinearMap.ext
    intro z
    exact Lp.ext ((hU n z).trans (hU 0 z).symm)
  refine ⟨R, hR, m, U 0, hRlim, hm, hU 0, ?_⟩
  intro u w Yc e
  have h (n : ℕ) : MemLp (e n) (4 / 3) μ ∧ (eLpNorm (e n) (4 / 3) μ).toReal < η n := by
    have hn := hN n (m n) (le_max_right _ _)
    rw [hsame n] at hn
    exact hn
  have hem (n : ℕ) : MemLp (e n) (4 / 3) μ := (h n).1
  have hel : Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
      (Eventually.of_forall fun n => (h n).2.le) hηlim
  refine ⟨hem, hel, ?_⟩
  intro test C htest htestBound
  simpa only [realSobolevResidualPairing_apply] using
    tendsto_integral_realSobolevResidualPairing_zero hem hel htest htestBound

end Frames

end NavierStokes
