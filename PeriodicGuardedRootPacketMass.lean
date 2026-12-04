import PeriodicGuardedAnnularFrequencyGap
import RootPeriodicAffineExpandingCutoff
import RootChannelVelocity
import AffineCutoffGradientProduct
import PeriodicAffineCutoffMovingCoreCell

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "ax" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem hasCompactSupport_dilatedSchwartz (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ))
    (radius : ℝ) (hRadius : radius ≠ 0) :
    HasCompactSupport (dilatedSpatialCutoff χ radius hRadius : V → ℂ) :=
  hχ.comp_homeomorph ((Units.mk0 radius hRadius)⁻¹ • ContinuousLinearEquiv.refl ℝ V).toHomeomorph

/-- The growing cutoff is still supported inside one moving physical cell
    at every sufficiently large root scale. -/
theorem exists_rootSqrtCutoff_fits_centered_cell
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) {E : ℝ} (hE : 0 ≤ E) :
    ∃ Λ ≥ (1 : ℝ), ∀ a ≥ Λ, ∀ (e : Space ≃L[ℝ] Space) (center : Space),
      ‖e.toContinuousLinearMap‖ ≤ E →
      tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / Real.sqrt a) center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (center i - 1 / 2) (center i - 1 / 2 + 1)} := by
  obtain ⟨R, hR⟩ := hχ.exists_bound_of_continuousOn continuous_id.continuousOn
  let radius := max 0 R
  let C := 2 * (E * ‖chart.toContinuousLinearMap‖ * radius)
  let Λ := max 1 ((C + 1) ^ 2)
  have hC : 0 ≤ C := by dsimp only [C, radius]; positivity
  refine ⟨Λ, le_max_left _ _, fun a ha e center hFrame => ?_⟩
  have ha₁ : 1 ≤ a := (le_max_left _ _).trans ha
  have ha' : 0 < a := zero_lt_one.trans_le ha₁
  have hr : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha'
  have haRoot : a / Real.sqrt a = Real.sqrt a := by
    apply (div_eq_iff hr.ne').mpr
    exact (Real.mul_self_sqrt ha'.le).symm
  have hLarge : C < a / Real.sqrt a := by
    rw [haRoot]
    exact (lt_add_one C).trans_le ((Real.le_sqrt (by positivity) ha'.le).mpr ((le_max_right _ _).trans ha))
  let χNorm (y : V) := ‖χ y‖
  have hNormSupport : tsupport χNorm = tsupport (χ : V → ℂ) := by
    unfold tsupport
    congr 1
    ext y
    simp only [Function.mem_support, χNorm, norm_ne_zero_iff]
  have hSupport : tsupport χNorm ⊆ Metric.closedBall (0 : V) radius := by
    rw [hNormSupport]
    intro y hy
    exact Metric.mem_closedBall.mpr (by simpa only [dist_zero_right] using (hR y hy).trans (le_max_right 0 R))
  have hFit := cutoff_support_fits_moving_centered_cells (J := ({0} : Set ℝ))
    (div_pos ha' hr) hE (le_max_left 0 R) hLarge (fun _ => e) (fun _ => center)
    (fun _ _ => hFrame) χNorm hSupport 0 (mem_singleton 0)
  have hSupportEq : tsupport (fun y : Space => χNorm (chart.symm y)) =
      tsupport (fun y : Space => χ (chart.symm y)) := by
    unfold tsupport
    congr 1
    ext y
    simp only [Function.mem_support, χNorm, norm_ne_zero_iff]
  exact hSupportEq ▸ hFit

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7200000 in
/-- The full periodic root cutoff has a phase mass bound from the exact
    guarded section and the Fourier leakage outside that section. -/
theorem rootPacket_tubeMass_and_exterior_le_of_annular_energy_cap
    {a childScale A radius d C : ℝ} {f : Space → Space} (hf : SmoothPeriodicSolenoidal f)
    (O : Finset WaveVector) (hSym : ∀ k, -k ∈ O ↔ k ∈ O) (hChildScale : 0 < childScale)
    (hEnergy : childScale * ∑ k ∈ O, velocityModeEnergy f k ≤ A)
    (ha : 0 < a) (hRadius : 0 < radius) (hd : 0 < d)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (hFrame : ‖spatialTranspose e.toContinuousLinearMap‖ ≤ C)
    (center corner : Space) (χ : 𝓢(V, ℂ)) (hc : HasCompactSupport (χ : V → ℂ))
    (hχreal : ∀ y, χ y = (χ y).re) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / radius) center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (N : ℕ) {K : Set V} (hK : IsCompact K)
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (hpK : ∀ ξ ∉ K, p ξ = 0)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (tube : Set (V × V)) (U UO : Packet) :
    let L := periodicAffineEuclideanLinearPart a e
    let φ := dilatedSpatialCutoff χ radius hRadius.ne'
    let fO := periodicTerminalAnnularVelocity O f
    let D := complexAffineOperator (spatialTranspose e.toContinuousLinearMap)
    let field (v : Space → Space) (y : V) := complexAffineVelocity ((φ y).re •
      (a⁻¹ • spatialTranspose e.toContinuousLinearMap (v (affinePosition a center e (chart y)))))
    (∀ ξ ∈ K, ∀ k ∉ O, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    (∀ᵐ y ∂vol, U y = field f y) → (∀ᵐ y ∂vol, UO y = field fO y) →
    let slope := ((2 * Real.pi) * (radius * d / 3)) ^ N
    let exterior := (vol K).toReal * (cellEnergy corner f * ((a * radius ^ 3 *
      ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (ax j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / slope ^ 2))
    (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2) ≤ ‖D‖ ^ 2 * (3 * exterior) ∧
    (∫ z in tube, ‖rootVelocityPacketAnalysis p hp hb ψ hψ U z‖ ^ 2 ∂(Measure.prod vol vol)) ≤
      2 * (3 * C ^ 2 * ((a / childScale) * A) + ‖D‖ ^ 2 * (3 * exterior)) := by
  intro L φ fO D field hGap hU hUO slope exterior
  let pos (y : V) := affinePosition a center e (chart y)
  let raw (y : V) := (((a⁻¹ : ℝ) : ℂ) * φ y) • complexAffineVelocityCLM (f (pos y) - fO (pos y))
  have hPos (y : V) : center + chart (L y) = pos y := by
    change center + chart (chart.symm ((a⁻¹ • e.toContinuousLinearMap) (chart y))) =
      (a⁻¹ • e.toContinuousLinearMap) (chart y) + center
    rw [chart.apply_symm_apply, add_comm]
  have hPosC : Continuous pos := by
    change Continuous (fun y : V => (a⁻¹ • e.toContinuousLinearMap) (chart y) + center)
    exact ((a⁻¹ • e.toContinuousLinearMap).continuous.comp chart.continuous).add continuous_const
  have hRawC : Continuous raw :=
    (continuous_const.mul φ.continuous).smul (complexAffineVelocityCLM.continuous.comp
      ((hf.1.continuous.comp hPosC).sub ((smooth_periodicTerminalAnnularVelocity O f).continuous.comp hPosC)))
  have hcφ : HasCompactSupport (φ : V → ℂ) := hasCompactSupport_dilatedSchwartz χ hc radius hRadius.ne'
  have hcRaw : HasCompactSupport raw := by
    apply hcφ.mono'
    intro y hy
    by_contra hn
    exact hy (by simp only [raw, image_eq_zero_of_notMem_tsupport hn, mul_zero, zero_smul])
  have hMem : MemLp raw 2 vol := hRawC.memLp_of_hasCompactSupport hcRaw
  let X : Packet := hMem.toLp raw
  have hX : ∀ᵐ y ∂vol, X y = raw y := hMem.coeFn_toLp
  have hφreal (y : V) : φ y = (φ y).re := by
    change dilatedSpatialCutoff χ radius hRadius.ne' y = _
    simp only [dilatedSpatialCutoff_apply]
    exact hχreal _
  have hφabs (y : V) : |(φ y).re| ≤ 1 := by
    change |(dilatedSpatialCutoff χ radius hRadius.ne' y).re| ≤ 1
    simp only [dilatedSpatialCutoff_apply]
    exact hχabs _
  have hCellReal : tsupport (fun y : Space => (φ (chart.symm y)).re) ⊆
      affinePosition a center e ⁻¹' {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := by
    have hIncluded : tsupport (fun y : Space => (φ (chart.symm y)).re) ⊆
        (fun y : Space => radius⁻¹ • y) ⁻¹' tsupport (fun y : Space => χ (chart.symm y)) := by
      refine closure_minimal ?_ (isClosed_tsupport _ |>.preimage (continuous_const.smul continuous_id))
      intro y hy
      by_contra hn
      apply hy
      change radius⁻¹ • y ∉ tsupport (fun y : Space => χ (chart.symm y)) at hn
      have hz := image_eq_zero_of_notMem_tsupport (f := fun x : Space => χ (chart.symm x)) hn
      change χ (chart.symm (radius⁻¹ • y)) = 0 at hz
      change (dilatedSpatialCutoff χ radius hRadius.ne' (chart.symm y)).re = 0
      rw [dilatedSpatialCutoff_apply, ← map_smul, hz, Complex.zero_re]
    intro y hy
    have hyCell := hCell (hIncluded hy)
    have hPosition : affinePosition (a / radius) center e (radius⁻¹ • y) = affinePosition a center e y := by
      unfold affinePosition
      simp only [map_smul, smul_smul]
      rw [show (a / radius)⁻¹ * radius⁻¹ = a⁻¹ by field_simp [ha.ne', hRadius.ne']]
    simpa only [mem_preimage, hPosition] using hyCell
  have hRetained : ‖UO‖ ^ 2 ≤ 3 * C ^ 2 * ((a / childScale) * A) := by
    have hEnergy' : childScale * cellEnergy corner fO ≤ A := by
      change childScale * cellEnergy corner (periodicTerminalAnnularVelocity O f) ≤ A
      rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hf corner O hSym]
      exact hEnergy
    have hRescaled : a * cellEnergy corner fO ≤ (a / childScale) * A := by
      calc
        _ = (a / childScale) * (childScale * cellEnergy corner fO) := by
          rw [← mul_assoc, div_mul_cancel₀ _ hChildScale.ne']
        _ ≤ _ := mul_le_mul_of_nonneg_left hEnergy' (div_nonneg ha.le hChildScale.le)
    exact (norm_sq_recordedAffine_cutoffSlice_le_cellEnergy ha center corner e hdet hFrame fO
      (smooth_periodicTerminalAnnularVelocity O f).continuous (fun y => (φ y).re)
      (Complex.continuous_re.comp φ.continuous) hφabs hCellReal UO hUO).trans
      (mul_le_mul_of_nonneg_left hRescaled (by positivity))
  have hDifference : U - UO = D.compLpL 2 vol X := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub U UO, hU, hUO, hX, D.coeFn_compLpL X] with y hy hU₁ hUO₁ hX₁ hD
    rw [hy, hD]
    change U y - UO y = D (X y)
    rw [hU₁, hUO₁, hX₁]
    have hScalar : ((a⁻¹ : ℝ) : ℂ) * φ y = ((a⁻¹ * (φ y).re : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← hφreal y]
    change field f y - field fO y = D ((((a⁻¹ : ℝ) : ℂ) * φ y) •
      complexAffineVelocity (f (pos y) - fO (pos y)))
    dsimp only [D]
    rw [map_smul, hScalar, complexAffineOperator_apply_real]
    let S := spatialTranspose e.toContinuousLinearMap
    apply PiLp.ext
    intro i
    change (((φ y).re * (a⁻¹ * S (f (pos y)) i) : ℝ) : ℂ) -
        (((φ y).re * (a⁻¹ * S (fO (pos y)) i) : ℝ) : ℂ) =
      ((a⁻¹ * (φ y).re : ℝ) : ℂ) * ((S (f (pos y) - fO (pos y)) i : ℝ) : ℂ)
    rw [map_sub, Pi.sub_apply, ← Complex.ofReal_sub, ← Complex.ofReal_mul]
    exact congrArg Complex.ofReal (by ring)
  let coords := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  have hScalarBand (i : Fin 3) : ‖rootFourierBand p hp hb (coords X i)‖ ^ 2 ≤ exterior := by
    apply norm_sq_rootFourierBand_expandingCutoff_affine_annularExterior_le_of_guard
      ha hRadius hd e hdet center corner χ hc hCell hf O hSym
      i N hK p hp hb hpK (coords X i) hGap
    have hCoord := (EuclideanSpace.proj i : C³ →L[ℂ] ℂ).coeFn_compLpL X
    filter_upwards [hX, hCoord] with y hy hcoord
    change coords X i y = (X y).ofLp i at hcoord
    rw [hcoord, hy]
    change ((a⁻¹ : ℝ) : ℂ) * φ y * ((f (pos y) i - fO (pos y) i : ℝ) : ℂ) = _
    rw [Complex.ofReal_sub, hPos]
    ring
  have hBandError : (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2) ≤ ‖D‖ ^ 2 * (3 * exterior) := by
    rw [hDifference]
    refine (integral_sq_norm_rootFourierMultiplier_compLpL_le p hp hb D X).trans ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact (Finset.sum_le_sum (fun i _ => hScalarBand i)).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  exact ⟨hBandError, (rootVelocityPacketAnalysis_tube_le_of_fourier_difference p hp hb ψ hψ U UO tube).trans
    (mul_le_mul_of_nonneg_left (add_le_add hRetained hBandError) (by norm_num))⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7200000 in
/-- The same root cutoff and the same fixed analyser measure every child
    on its paid prefix. The preprojected child cap is supplemented by the
    actual discarded periodic frequencies after the cutoff. -/
theorem GuardedAnnularFirstHit.rootPacket_tubeMass_le
    {T ν ρ R a radius d C : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R)
    (hu : SolvesOn (before T) ν u₀ u π) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right)
    (ha : 0 < a) (hRadius : 0 < radius) (hd : 0 < d)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (hFrame : ‖spatialTranspose e.toContinuousLinearMap‖ ≤ C)
    (center corner : Space) (χ : 𝓢(V, ℂ)) (hc : HasCompactSupport (χ : V → ℂ))
    (hχreal : ∀ y, χ y = (χ y).re) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / radius) center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (N : ℕ) {K : Set V} (hK : IsCompact K)
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (hpK : ∀ ξ ∉ K, p ξ = 0)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (tube : Set (V × V)) (U UO : Packet) :
    let O := guardedAnnularModes ρ R w.band
    let L := periodicAffineEuclideanLinearPart a e
    let φ := dilatedSpatialCutoff χ radius hRadius.ne'
    let f (x : Space) := u (x, t)
    let fO := periodicTerminalAnnularVelocity O f
    let D := complexAffineOperator (spatialTranspose e.toContinuousLinearMap)
    let field (v : Space → Space) (y : V) := complexAffineVelocity ((φ y).re •
      (a⁻¹ • spatialTranspose e.toContinuousLinearMap (v (affinePosition a center e (chart y)))))
    (∀ ξ ∈ K, ∀ k ∉ O, d ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    (∀ᵐ y ∂vol, U y = field f y) → (∀ᵐ y ∂vol, UO y = field fO y) →
    let slope := ((2 * Real.pi) * (radius * d / 3)) ^ N
    let exterior := (vol K).toReal * (cellEnergy corner f * ((a * radius ^ 3 *
      ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (ax j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[N] χ) y‖ ^ 2) / slope ^ 2))
    (∫ z in tube, ‖rootVelocityPacketAnalysis p hp hb ψ hψ U z‖ ^ 2 ∂(Measure.prod vol vol)) ≤
      2 * (3 * C ^ 2 * ((a / w.paid.scale) * (annularFourierFrontier ν) ^ 2) + ‖D‖ ^ 2 * (3 * exterior)) := by
  intro O L φ f fO D field hGap hU hUO slope exterior
  have hreg : t ∈ Ico 0 T := ⟨w.resetNonneg.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩
  exact (rootPacket_tubeMass_and_exterior_le_of_annular_energy_cap (a := a) (childScale := w.paid.scale)
    (A := (annularFourierFrontier ν) ^ 2) (hu.smoothPeriodicSolenoidal_slice hreg)
    O (neg_mem_guardedAnnularModes ρ R w.band) w.paid.scalePositive (w.energy_le_on_prefix ht)
    ha hRadius hd e hdet hFrame center corner χ hc hχreal hχabs hCell N hK p hp hb hpK ψ hψ tube U UO hGap hU hUO).2

private theorem cubic_cutoff_debit_le_inverse_ratio {a q g B E I U : ℝ}
    (ha : 1 ≤ a) (hq : 1 ≤ q) (hg : 0 < g) (hE : 0 ≤ E) (hI : 0 ≤ I)
    (hVolume : U ≤ B * q ^ 3) :
    U * (E * ((a * (Real.sqrt a) ^ 3 * I) /
      (((2 * Real.pi) * (Real.sqrt a * (g * q) / 3)) ^ 3) ^ 2)) ≤
      (B * E * I / ((2 * Real.pi) * (g / 3)) ^ 6) * ((Real.sqrt a)⁻¹ * q⁻¹ ^ 3) := by
  let r := Real.sqrt a
  let k := (2 * Real.pi) * (g / 3)
  have hr : 0 < r := Real.sqrt_pos.mpr (zero_lt_one.trans_le ha)
  have hk : 0 < k := mul_pos (by positivity) (div_pos hg (by norm_num))
  have hqpos : 0 < q := zero_lt_one.trans_le hq
  have har : a / r ^ 3 = r⁻¹ := by
    calc
      _ = r ^ 2 / r ^ 3 := congrArg (fun x : ℝ => x / r ^ 3) (Real.sq_sqrt (zero_le_one.trans ha)).symm
      _ = _ := by field_simp [hr.ne']
  calc
    _ ≤ (B * q ^ 3) * (E * ((a * r ^ 3 * I) / (((2 * Real.pi) * (r * (g * q) / 3)) ^ 3) ^ 2)) :=
      mul_le_mul_of_nonneg_right hVolume (by positivity)
    _ = (B * E * I / k ^ 6) * ((a / r ^ 3) * q⁻¹ ^ 3) := by
      have hh : (2 * Real.pi) * (r * (g * q) / 3) = r * q * k := by dsimp only [k]; ring
      rw [hh]
      field_simp [hk.ne', hr.ne', hqpos.ne']
    _ = _ := by rw [har]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- At the growing root cutoff radius, the exact exterior Fourier error
    and the packet mass both have an inverse-relative-scale bound. -/
theorem rootPacket_tubeBudget_and_exterior_sqrt_cutoff_of_annular_energy_cap
    {a childScale g C A E B : ℝ} {f : Space → Space} (hf : SmoothPeriodicSolenoidal f)
    (O : Finset WaveVector) (hSym : ∀ k, -k ∈ O ↔ k ∈ O) (hChildScale : 0 < childScale)
    (hEnergy : childScale * ∑ k ∈ O, velocityModeEnergy f k ≤ A)
    (ha : 1 ≤ a) (hg : 0 < g) (hB : 0 ≤ B)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (hFrame : ‖spatialTranspose e.toContinuousLinearMap‖ ≤ C)
    (center corner : Space) (χ : 𝓢(V, ℂ)) (hc : HasCompactSupport (χ : V → ℂ))
    (hχreal : ∀ y, χ y = (χ y).re) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    {K : Set V} (hK : IsCompact K) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpK : ∀ ξ ∉ K, p ξ = 0) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (tube : Set (V × V)) (U : Packet) :
    let q := childScale / a
    let r := Real.sqrt a
    let hr : 0 < r := Real.sqrt_pos.mpr (zero_lt_one.trans_le ha)
    let L := periodicAffineEuclideanLinearPart a e
    let φ := dilatedSpatialCutoff χ r hr.ne'
    let field (v : Space → Space) (y : V) := complexAffineVelocity ((φ y).re •
      (a⁻¹ • spatialTranspose e.toContinuousLinearMap (v (affinePosition a center e (chart y)))))
    1 ≤ q → (∀ ξ ∈ K, ∀ k ∉ O, g * q ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    (vol K).toReal ≤ B * q ^ 3 → cellEnergy corner f ≤ E →
    (tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / r) center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) →
    (∀ᵐ y ∂vol, U y = field f y) →
    let I := ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (ax j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[3] χ) y‖ ^ 2
    let leakage := (‖complexAffineOperator‖ * C) ^ 2 * (3 * (B * E * I / ((2 * Real.pi) * (g / 3)) ^ 6))
    let budget := 2 * (3 * C ^ 2 * A + leakage)
    ∃ UO : Packet, (∀ᵐ y ∂vol, UO y = field (periodicTerminalAnnularVelocity O f) y) ∧
      (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2) ≤ leakage * (r⁻¹ * q⁻¹ ^ 3) ∧
      (∫ z in tube, ‖rootVelocityPacketAnalysis p hp hb ψ hψ U z‖ ^ 2 ∂(Measure.prod vol vol)) ≤ budget * q⁻¹ := by
  intro q r hr L φ field hq hGap hVolume hE hCell hU I leakage budget
  let fO := periodicTerminalAnnularVelocity O f
  have ha' : 0 < a := zero_lt_one.trans_le ha
  have hq' : 0 < q := zero_lt_one.trans_le hq
  let d := g * q
  let D := complexAffineOperator (spatialTranspose e.toContinuousLinearMap)
  let slope := ((2 * Real.pi) * (r * d / 3)) ^ (3 : ℕ)
  let exterior := (vol K).toReal * (cellEnergy corner f * ((a * r ^ 3 * I) / slope ^ 2))
  let K₀ := B * E * I / ((2 * Real.pi) * (g / 3)) ^ 6
  have hEI : 0 ≤ I := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hVolume₀ : 0 ≤ (vol K).toReal := ENNReal.toReal_nonneg
  have hE₀ : 0 ≤ E := (cellEnergy_nonneg corner f).trans hE
  have hExterior : exterior ≤ K₀ * (r⁻¹ * q⁻¹ ^ 3) := by
    change (vol K).toReal * (cellEnergy corner f * ((a * r ^ 3 * I) / slope ^ 2)) ≤ _
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hE (by positivity)) hVolume₀).trans ?_
    exact cubic_cutoff_debit_le_inverse_ratio ha hq hg hE₀ hEI hVolume
  have hPositive : 0 ≤ K₀ * (r⁻¹ * q⁻¹ ^ 3) := by dsimp only [K₀]; positivity
  have hD : ‖D‖ ≤ ‖complexAffineOperator‖ * C :=
    (complexAffineOperator.le_opNorm _).trans (mul_le_mul_of_nonneg_left hFrame (norm_nonneg _))
  have hRootRatio : a / childScale = q⁻¹ := by
    change a / childScale = (childScale / a)⁻¹
    exact (inv_div _ _).symm
  have hPosC : Continuous (fun y : V => affinePosition a center e (chart y)) := by
    change Continuous (fun y : V => a⁻¹ • e (chart y) + center)
    exact ((e.continuous.comp chart.continuous).const_smul _).add continuous_const
  have hField : Continuous (field fO) := complexAffineVelocityCLM.continuous.comp
    ((Complex.continuous_re.comp φ.continuous).smul
      (((spatialTranspose e.toContinuousLinearMap).continuous.comp
        ((smooth_periodicTerminalAnnularVelocity O f).continuous.comp hPosC)).const_smul _))
  have hcφ : HasCompactSupport (φ : V → ℂ) := hasCompactSupport_dilatedSchwartz χ hc r hr.ne'
  have hcField : HasCompactSupport (field fO) := by
    apply hcφ.mono'
    intro y hy
    by_contra hn
    apply hy
    change complexAffineVelocityCLM ((φ y).re •
      (a⁻¹ • spatialTranspose e.toContinuousLinearMap (fO (affinePosition a center e (chart y))))) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, Complex.zero_re, zero_smul, map_zero]
  have hMem : MemLp (field fO) 2 vol := hField.memLp_of_hasCompactSupport hcField
  let UO : Packet := hMem.toLp (field fO)
  have hUO : ∀ᵐ y ∂vol, UO y = field fO y := hMem.coeFn_toLp
  obtain ⟨hError, hMass⟩ := rootPacket_tubeMass_and_exterior_le_of_annular_energy_cap hf O hSym hChildScale hEnergy
    ha' hr (mul_pos hg hq') e hdet hFrame center corner χ hc hχreal hχabs hCell 3 hK p hp hb hpK ψ hψ tube U UO
    hGap hU hUO
  have hErrorBound : ‖D‖ ^ 2 * (3 * exterior) ≤ leakage * (r⁻¹ * q⁻¹ ^ 3) := by
    calc
      _ ≤ ‖D‖ ^ 2 * (3 * (K₀ * (r⁻¹ * q⁻¹ ^ 3))) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hExterior (by norm_num)) (sq_nonneg _)
      _ ≤ (‖complexAffineOperator‖ * C) ^ 2 * (3 * (K₀ * (r⁻¹ * q⁻¹ ^ 3))) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hD 2)
          (mul_nonneg (by norm_num) hPositive)
      _ = _ := by dsimp only [leakage, K₀]; ring
  have hRadius₁ : 1 ≤ r := (Real.le_sqrt zero_le_one (zero_le_one.trans ha)).mpr (by simpa using ha)
  have hqInverseCube : q⁻¹ ^ 3 ≤ q⁻¹ := by
    calc
      _ = q⁻¹ * (q⁻¹) ^ 2 := by ring
      _ ≤ q⁻¹ * 1 := mul_le_mul_of_nonneg_left
        (by simpa using pow_le_pow_left₀ (inv_nonneg.mpr hq'.le) (inv_le_one_of_one_le₀ hq) 2)
        (inv_nonneg.mpr hq'.le)
      _ = _ := mul_one _
  have hErrorCoarse : ‖D‖ ^ 2 * (3 * exterior) ≤ leakage * q⁻¹ := hErrorBound.trans
    (mul_le_mul_of_nonneg_left
      (((mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hRadius₁) (pow_nonneg (inv_nonneg.mpr hq'.le) _)).trans_eq
        (one_mul _)).trans hqInverseCube) (by dsimp only [leakage]; positivity))
  refine ⟨UO, hUO, hError.trans hErrorBound, ?_⟩
  calc
    _ ≤ 2 * (3 * C ^ 2 * ((a / childScale) * A) + ‖D‖ ^ 2 * (3 * exterior)) := hMass
    _ ≤ 2 * (3 * C ^ 2 * (q⁻¹ * A) + leakage * q⁻¹) := by
      rw [hRootRatio]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hErrorCoarse) (by norm_num)
    _ = _ := by dsimp only [budget]; ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- The growing root cutoff makes the complete, unprojected root field
    obey the inverse-relative-scale packet budget on the paid child prefix. -/
theorem GuardedAnnularFirstHit.rootPacket_tubeBudget_sqrt_cutoff
    {T ν ρ R a g C E B : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure} {base : Space}
    (w : GuardedAnnularFirstHit (T := T) (ν := ν) u base ρ R)
    (hu : SolvesOn (before T) ν u₀ u π) {t : ℝ} (ht : t ∈ Icc w.reset w.paid.right)
    (ha : 1 ≤ a) (hg : 0 < g) (hB : 0 ≤ B)
    (e : Space ≃L[ℝ] Space) (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (hFrame : ‖spatialTranspose e.toContinuousLinearMap‖ ≤ C)
    (center corner : Space) (χ : 𝓢(V, ℂ)) (hc : HasCompactSupport (χ : V → ℂ))
    (hχreal : ∀ y, χ y = (χ y).re) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    {K : Set V} (hK : IsCompact K) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpK : ∀ ξ ∉ K, p ξ = 0) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (tube : Set (V × V)) (U : Packet) :
    let q := w.paid.scale / a
    let r := Real.sqrt a
    let hr : 0 < r := Real.sqrt_pos.mpr (zero_lt_one.trans_le ha)
    let O := guardedAnnularModes ρ R w.band
    let L := periodicAffineEuclideanLinearPart a e
    let φ := dilatedSpatialCutoff χ r hr.ne'
    let f (x : Space) := u (x, t)
    let field (v : Space → Space) (y : V) := complexAffineVelocity ((φ y).re •
      (a⁻¹ • spatialTranspose e.toContinuousLinearMap (v (affinePosition a center e (chart y)))))
    1 ≤ q → (∀ ξ ∈ K, ∀ k ∉ O, g * q ≤ ‖ξ - L.adjoint (euclideanWaveVector k)‖) →
    (vol K).toReal ≤ B * q ^ 3 → cellEnergy corner f ≤ E →
    (tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / r) center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}) →
    (∀ᵐ y ∂vol, U y = field f y) →
    let I := ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (ax j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[3] χ) y‖ ^ 2
    let budget := 2 * (3 * C ^ 2 * (annularFourierFrontier ν) ^ 2 +
      (‖complexAffineOperator‖ * C) ^ 2 * (3 * (B * E * I / ((2 * Real.pi) * (g / 3)) ^ 6)))
    (∫ z in tube, ‖rootVelocityPacketAnalysis p hp hb ψ hψ U z‖ ^ 2 ∂(Measure.prod vol vol)) ≤ budget * q⁻¹ := by
  intro q r hr O L φ f field hq hGap hVolume hE hCell hU I budget
  have hreg : t ∈ Ico 0 T := ⟨w.resetNonneg.trans ht.1, ht.2.trans_lt w.paid.rightLtTerminal⟩
  obtain ⟨UO, _, _, hMass⟩ := rootPacket_tubeBudget_and_exterior_sqrt_cutoff_of_annular_energy_cap
    (a := a) (childScale := w.paid.scale) (A := (annularFourierFrontier ν) ^ 2) (g := g)
    (hu.smoothPeriodicSolenoidal_slice hreg) O (neg_mem_guardedAnnularModes ρ R w.band)
    w.paid.scalePositive (w.energy_le_on_prefix ht) ha hg hB e hdet hFrame center corner χ hc
    hχreal hχabs hK p hp hb hpK ψ hψ tube U hq hGap hVolume hE hCell hU
  exact hMass

#print axioms rootPacket_tubeMass_and_exterior_le_of_annular_energy_cap
#print axioms rootPacket_tubeBudget_and_exterior_sqrt_cutoff_of_annular_energy_cap
#print axioms GuardedAnnularFirstHit.rootPacket_tubeBudget_sqrt_cutoff

end NavierStokes
