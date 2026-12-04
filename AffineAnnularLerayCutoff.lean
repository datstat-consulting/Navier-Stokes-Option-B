import AffineBesselLeray
import AffineCoreInternalConvection
import AnnularCutoffTail

/-!
# Leray projection after spatial cutoff

The cutoff convolves the spectrum. A solenoidal input lets the Leray
defect be written with a difference of the symbols at the two
frequencies. Its Schur bound uses the first Fourier moment of the cutoff.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

private theorem enorm_fourierPacket_eq_moment (v : Packet) :
    ‖v‖ₑ = (∫⁻ ξ, ‖v ξ‖ₑ ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by
  rw [Lp.enorm_def, eLpNorm_two_cutoff_eq]

set_option maxHeartbeats 800000 in
set_option maxRecDepth 2000 in
/-- A compactly band-limited solenoidal velocity acquires at most the
    first-moment error after multiplication by a Schwartz cutoff. -/
theorem norm_schwartzCutoffLerayDefect_le (D : C³ ≃L[ℂ] C³) (χ : 𝓢(V, ℂ))
    {K : Set V} (hK : IsCompact K) {r : ℝ} (hr : 0 < r) (hband : ∀ η ∈ K, r ≤ ‖η‖)
    (v : Packet) (hsupp : ∀ᵐ η ∂(volume : Measure V), η ∉ K → v η = 0)
    (hsol : affineBesselLerayCoordinate D v = v) :
    let u := schwartzCutoffL2 χ (𝓕⁻ v)
    ‖u - affinePhysicalLeray D u‖ ≤
      (4 * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 / r) *
        (∫ z : V, ‖z‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖) * ‖v‖ := by
  intro u
  let P := affineBesselLeraySymbol D
  let F := Lp.fourierTransformₗᵢ V C³
  let φ := (𝓕 χ : 𝓢(V, ℂ))
  let C := 4 * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 / r
  let k (z : V) := C * (‖z‖ * ‖φ z‖)
  let v₀ := K.indicator ((Lp.aestronglyMeasurable v).mk (v : V → C³))
  have hv₀ : Measurable v₀ :=
    (Lp.aestronglyMeasurable v).stronglyMeasurable_mk.measurable.indicator hK.isClosed.measurableSet
  have hvrep : (v : V → C³) =ᵐ[volume] v₀ := by
    filter_upwards [(Lp.aestronglyMeasurable v).ae_eq_mk, hsupp] with η hη hzero
    by_cases h : η ∈ K
    · simpa only [v₀, indicator_of_mem h] using hη
    · exact (hzero h).trans (indicator_of_notMem h _).symm
  have hpoint : ∀ᵐ η ∂(volume : Measure V), P η (v η) = v η := by
    have h := coeFn_affineBesselLerayCoordinate D v
    rw [hsol] at h
    exact h.mono fun _ he => he.symm
  have hvint := integrable_of_compact_spectrum hK v hsupp
  let b (ξ η : V) := φ (ξ - η) • v η
  have hb (ξ : V) : Integrable (b ξ) volume := by
    refine (hvint.norm.const_mul (SchwartzMap.seminorm ℂ 0 0 φ)).mono' ?_ ?_
    · exact ((φ.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable).smul
        (Lp.aestronglyMeasurable v)
    · exact Eventually.of_forall fun η => by
        change ‖φ (ξ - η) • v η‖ ≤ SchwartzMap.seminorm ℂ 0 0 φ * ‖v η‖
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (SchwartzMap.norm_le_seminorm ℂ φ _) (norm_nonneg _)
  let g (ξ η : V) := φ (ξ - η) • ((P η - P ξ) (v₀ η))
  let w := F (u - affinePhysicalLeray D u)
  have hw : (w : V → C³) =ᵐ[volume] fun ξ => ∫ η, g ξ η := by
    have heq : w = F u - affineBesselLerayCoordinate D (F u) :=
      (F.map_sub _ _).trans (congrArg (F u - ·) (fourier_affinePhysicalLeray D u))
    rw [heq]
    filter_upwards [Lp.coeFn_sub (F u) (affineBesselLerayCoordinate D (F u)),
      coeFn_affineBesselLerayCoordinate D (F u),
      ae_fourier_schwartzCutoffL2_fourierInv χ v hvint] with ξ hsub hp hconv
    change (F u - affineBesselLerayCoordinate D (F u)) ξ =
      F u ξ - affineBesselLerayCoordinate D (F u) ξ at hsub
    change F u ξ = ∫ η, b ξ η at hconv
    change affineBesselLerayCoordinate D (F u) ξ = P ξ (F u ξ) at hp
    rw [hsub, hp, hconv, ← (P ξ).integral_comp_comm (hb ξ), ← integral_sub (hb ξ) ((P ξ).integrable_comp (hb ξ))]
    refine integral_congr_ae ?_
    filter_upwards [hpoint, hvrep] with η hη hrep
    simp only [g, b, ← hrep, ContinuousLinearMap.sub_apply, hη, map_smul, smul_sub]
  have hk : Measurable k := (continuous_const.mul (continuous_norm.mul φ.continuous.norm)).measurable
  have hki : Integrable k volume := by
    simpa only [k, pow_one] using (φ.integrable_pow_mul (volume : Measure V) 1).const_mul C
  have hk0 (z : V) : 0 ≤ k z := by dsimp [k, C]; positivity
  have hg (ξ η : V) : ‖g ξ η‖ ≤ k (ξ - η) * ‖v₀ η‖ := by
    by_cases hη : η ∈ K
    · have hP := norm_affineBesselLeraySymbol_frequency_sub_le D hr (hband η hη) ξ
      change ‖P ξ - P η‖ ≤ C * ‖ξ - η‖ at hP
      rw [← norm_sub_rev (P η) (P ξ)] at hP
      calc
        _ ≤ ‖φ (ξ - η)‖ * ((C * ‖ξ - η‖) * ‖v₀ η‖) := by
          rw [show g ξ η = φ (ξ - η) • ((P η - P ξ) (v₀ η)) from rfl, norm_smul]
          exact mul_le_mul_of_nonneg_left ((P η - P ξ).le_of_opNorm_le hP _) (norm_nonneg _)
        _ = _ := by dsimp [k]; ring
    · simp [g, v₀, hη]
  let M := ∫ z : V, k z
  have hM : 0 ≤ M := integral_nonneg hk0
  have henergy : (∫⁻ ξ, ‖w ξ‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal M ^ (2 : ℕ) * ∫⁻ η, ‖v η‖ₑ ^ (2 : ℕ) := by
    calc
      _ = ∫⁻ ξ, ‖∫ η, g ξ η‖ₑ ^ (2 : ℕ) :=
        lintegral_congr_ae (hw.mono fun _ h => congrArg (fun a : C³ => ‖a‖ₑ ^ (2 : ℕ)) h)
      _ ≤ ENNReal.ofReal M ^ (2 : ℕ) * ∫⁻ η, ‖v₀ η‖ₑ ^ (2 : ℕ) :=
        lintegral_norm_difference_kernel_le volume hk hki hk0 hv₀ hg
      _ = _ := by
        congr 1
        exact lintegral_congr_ae (hvrep.symm.mono fun _ h => congrArg (fun a : C³ => ‖a‖ₑ ^ (2 : ℕ)) h)
  have hpow (t : ℝ≥0∞) : (t ^ (2 : ℕ)) ^ (1 / 2 : ℝ) = t := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hnorm : ‖w‖ₑ ≤ ENNReal.ofReal M * ‖v‖ₑ := by
    rw [enorm_fourierPacket_eq_moment w]
    refine (ENNReal.rpow_le_rpow henergy (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), hpow, ← enorm_fourierPacket_eq_moment]
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top enorm_ne_top) hnorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM, toReal_enorm, toReal_enorm] at hreal
  change ‖F (u - affinePhysicalLeray D u)‖ ≤ M * ‖v‖ at hreal
  rw [F.norm_map, show M = C * ∫ z : V, ‖z‖ * ‖φ z‖ from integral_const_mul _ _] at hreal
  exact hreal

/-- The Leray defect of a dilated cutoff is proportional to the inverse radius. -/
theorem norm_dilatedSpatialCutoffLerayDefect_le (D : C³ ≃L[ℂ] C³) (χ : 𝓢(V, ℂ))
    {K : Set V} (hK : IsCompact K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hband : ∀ η ∈ K, r ≤ ‖η‖)
    (v : Packet) (hsupp : ∀ᵐ η ∂(volume : Measure V), η ∉ K → v η = 0)
    (hsol : affineBesselLerayCoordinate D v = v) :
    let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ v)
    ‖u - affinePhysicalLeray D u‖ ≤
      (4 * (‖D.symm.toContinuousLinearMap‖ * ‖D.toContinuousLinearMap‖) ^ 2 / r) *
        (R⁻¹ * ∫ z : V, ‖z‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖) * ‖v‖ := by
  intro u
  have h := norm_schwartzCutoffLerayDefect_le D (dilatedSpatialCutoff χ R hR.ne') hK hr hband v hsupp hsol
  dsimp only at h
  rwa [integral_fourier_dilatedSpatialCutoff_first_moment χ hR] at h

set_option maxHeartbeats 400000 in
set_option maxRecDepth 2000 in
/-- At a fixed cutoff radius, expanding the projected mask leaves at most
    the spatial cutoff error and an arbitrarily small mask error. -/
theorem eventually_uniform_annularDiscardedVelocity_le
    {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
    {A : X → V ≃L[ℝ] V} (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (hAi : Continuous fun x => (A x).symm.toContinuousLinearMap)
    {D : Y → C³ ≃L[ℂ] C³} (hD : Continuous fun y => (D y).toContinuousLinearMap)
    (hDi : Continuous fun y => (D y).symm.toContinuousLinearMap)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : 𝓢(V, ℂ)) {K : Set V} (hK : IsCompact K) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hband : ∀ η ∈ K, r ≤ ‖η‖) {S : Set Packet} (hS : IsCompact S) :
    ∀ ε > (0 : ℝ), ∀ᶠ m in atTop, ∀ x : X, ∀ y : Y, ∀ v : Packet,
      (∀ᵐ η ∂(volume : Measure V), η ∉ K → v η = 0) →
      affineBesselLerayCoordinate (D y) v = v →
      let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R hR.ne') (𝓕⁻ v)
      u ∈ S →
      ‖u - transportedAffineProjectedShortTimeAntiWick (A x) (hdet x) (D y) m ψ hψ u‖ ≤
        (4 * (‖(D y).symm.toContinuousLinearMap‖ * ‖(D y).toContinuousLinearMap‖) ^ 2 / r) *
          (R⁻¹ * ∫ z : V, ‖z‖ * ‖(𝓕 χ : 𝓢(V, ℂ)) z‖) * ‖v‖ + ε := by
  intro ε hε
  refine (eventually_uniform_discardedVelocity_le_lerayDefect_add hdet hA hAi hD hDi ψ hψ hS ε hε).mono ?_
  intro m hm x y v hv hsol u hu
  have hcut := norm_dilatedSpatialCutoffLerayDefect_le (D y) χ hK hr hR hband v hv hsol
  exact (hm x y u hu).trans (add_le_add hcut (le_refl ε))

end NavierStokes
