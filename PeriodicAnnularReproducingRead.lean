import RootAnnularSolenoidalReproducer
import PeriodicRecordedAffineTerminalExterior
import PeriodicEuclideanConvolution

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Field" => 𝓢(V, C³)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem modeCharacter_centered_fourierPhase (a : ℝ) (k : WaveVector) (center : Space) (y : V) :
    star (modeCharacter k (center + a⁻¹ • chart y)) =
      star (modeCharacter k center) * (𝐞 (-⟪y, a⁻¹ • euclideanWaveVector k⟫_ℝ) : ℂ) := by
  have hAdd : modeCharacter k (center + a⁻¹ • chart y) =
      modeCharacter k center * modeCharacter k (a⁻¹ • chart y) := by
    simp only [modeCharacter, map_add, Complex.exp_add]
  rw [hAdd, star_mul']
  congr 1
  have hNeg (x : Space) : star (modeCharacter k x) = modeCharacter (-k) x := by
    simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]
    rfl
  rw [hNeg, ← map_smul chart, modeCharacter_neg_euclideanWaveVector, real_inner_smul_left, real_inner_smul_right]

private theorem integral_annularMode_reproducer (a : ℝ) (k : WaveVector) (center : Space)
    (z : C³) (φ : Field) :
    let ξ := a⁻¹ • euclideanWaveVector k
    let f (y : V) := ⟪modeCharacter k (center + a⁻¹ • chart y) • z, φ y⟫_ℂ
    Integrable f vol ∧
      (∫ y : V, f y ∂vol) = star (modeCharacter k center) * ⟪z, (𝓕 φ : Field) ξ⟫_ℂ := by
  intro ξ f
  let phase (y : V) : Circle := 𝐞 (-⟪y, ξ⟫_ℝ)
  let h (y : V) := (phase y : ℂ) • φ y
  have hc : Continuous (fun y : V => (phase y : ℂ)) := continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
  have hInt : Integrable h vol := φ.integrable.bdd_smul 1 hc.aestronglyMeasurable
    (Eventually.of_forall fun y => (Circle.norm_coe (phase y)).le)
  have hRep (y : V) : f y = star (modeCharacter k center) * (innerSL ℂ z) (h y) := by
    rw [show f y = _ from inner_smul_left _ _ _]
    change star (modeCharacter k (center + a⁻¹ • chart y)) * ⟪z, φ y⟫_ℂ =
      star (modeCharacter k center) * (innerSL ℂ z) ((phase y : ℂ) • φ y)
    rw [modeCharacter_centered_fourierPhase, map_smul]
    change (star (modeCharacter k center) * (phase y : ℂ)) * ⟪z, φ y⟫_ℂ = _
    exact mul_assoc _ _ _
  refine ⟨((innerSL ℂ z).integrable_comp hInt).const_mul _ |>.congr (Eventually.of_forall fun y => (hRep y).symm), ?_⟩
  simp_rw [hRep]
  calc
    _ = star (modeCharacter k center) * ∫ y : V, (innerSL ℂ z) (h y) ∂vol :=
      integral_const_mul (star (modeCharacter k center)) (fun y : V => (innerSL ℂ z) (h y))
    _ = _ := by
      rw [(innerSL ℂ z).integral_comp_comm hInt, SchwartzMap.fourier_coe, Real.fourier_eq]
      rfl

/-- A fixed Schwartz reproducer with the correct transverse reads on a
    finite physical section reads the exact wavelength-normalized point. -/
theorem integral_inner_periodicAnnularVelocity_eq_center_of_reproducer
    (a : ℝ) (center : Space) (S : Finset WaveVector) (hSym : ∀ k, -k ∈ S ↔ k ∈ S)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (φ : Field) (i : Fin 3)
    (hRead : ∀ k ∈ S,
      ⟪(𝓕 φ : Field) (a⁻¹ • euclideanWaveVector k), WithLp.toLp 2 (velocityFourierCoeff w k)⟫_ℂ =
        velocityFourierCoeff w k i) :
    let v (y : V) := complexAffineVelocity (a⁻¹ • periodicTerminalAnnularVelocity S w (center + a⁻¹ • chart y))
    (∫ y : V, ⟪v y, φ y⟫_ℂ ∂vol).re = a⁻¹ * periodicTerminalAnnularVelocity S w center i := by
  classical
  intro v
  let z (k : WaveVector) : C³ := WithLp.toLp 2 (velocityFourierCoeff w k)
  let c (k : WaveVector) := if k ∈ S then velocityFourierCoeff w k else 0
  have hSummable : Summable (fun k => ‖c k‖) := summable_of_ne_finset_zero (s := S) fun k hk => by simp [c, hk]
  have hHerm (k : WaveVector) : c (-k) = conjugateVelocity (c k) := by
    by_cases hk : k ∈ S
    · simp [c, hSym k, hk, velocityFourierCoeff_hermitian hw k]
    · simp [c, hSym k, hk]
  have hSeries (x : Space) (j : Fin 3) : velocityFourierSeries c x j =
      ∑ k ∈ S, velocityFourierCoeff w k j * modeCharacter k x := by
    change (∑' k, c k j * modeCharacter k x) = _
    rw [tsum_eq_sum (s := S) (fun k hk => by simp [c, hk])]
    exact Finset.sum_congr rfl fun k hk => by simp [c, hk]
  have hRec (x : Space) (j : Fin 3) : (periodicTerminalAnnularVelocity S w x j : ℂ) =
      (∑ k ∈ S, velocityFourierCoeff w k j * modeCharacter k x) := by
    rw [← hSeries x j]
    apply Complex.ext
    · rw [Complex.ofReal_re, hSeries x j]
      rfl
    · rw [Complex.ofReal_im, velocityFourierSeries_im_zero hSummable hHerm]
  have hv (y : V) : v y = (a⁻¹ : ℂ) •
      ∑ k ∈ S, modeCharacter k (center + a⁻¹ • chart y) • z k := by
    apply PiLp.ext
    intro j
    have hSum : (∑ k ∈ S, modeCharacter k (center + a⁻¹ • chart y) • z k) j =
        ∑ k ∈ S, velocityFourierCoeff w k j * modeCharacter k (center + a⁻¹ • chart y) := by
      change (EuclideanSpace.proj j : C³ →L[ℂ] ℂ) (∑ k ∈ S, modeCharacter k (center + a⁻¹ • chart y) • z k) = _
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    change ((a⁻¹ * periodicTerminalAnnularVelocity S w (center + a⁻¹ • chart y) j : ℝ) : ℂ) =
      (a⁻¹ : ℂ) * (∑ k ∈ S, modeCharacter k (center + a⁻¹ • chart y) • z k) j
    rw [Complex.ofReal_mul, Complex.ofReal_inv, hRec, hSum]
  have hInt (k : WaveVector) : Integrable (fun y : V =>
      ⟪modeCharacter k (center + a⁻¹ • chart y) • z k, φ y⟫_ℂ) vol :=
    (integral_annularMode_reproducer a k center (z k) φ).1
  simp_rw [hv, inner_smul_left, sum_inner]
  let f (k : WaveVector) (y : V) := ⟪modeCharacter k (center + a⁻¹ • chart y) • z k, φ y⟫_ℂ
  let α := (starRingEnd ℂ) ((a : ℂ)⁻¹)
  have hPull : (∫ y : V, α * (∑ k ∈ S, f k y) ∂vol) = α * (∫ y : V, ∑ k ∈ S, f k y ∂vol) :=
    integral_const_mul α (fun y : V => ∑ k ∈ S, f k y)
  have hExchange : (∫ y : V, ∑ k ∈ S, f k y ∂vol) = ∑ k ∈ S, ∫ y : V, f k y ∂vol :=
    integral_finset_sum S (fun k _ => hInt k)
  have hTerm (k : WaveVector) (hk : k ∈ S) :
      (∫ y : V, ⟪modeCharacter k (center + a⁻¹ • chart y) • z k, φ y⟫_ℂ) =
        star (velocityFourierCoeff w k i * modeCharacter k center) := by
    rw [(integral_annularMode_reproducer a k center (z k) φ).2,
      ← inner_conj_symm, show ⟪(𝓕 φ : Field) (a⁻¹ • euclideanWaveVector k), z k⟫_ℂ = _ from hRead k hk,
      star_mul']
    exact mul_comm _ _
  have hSum : (∑ k ∈ S, ∫ y : V, f k y ∂vol) =
      ∑ k ∈ S, (starRingEnd ℂ) (velocityFourierCoeff w k i * modeCharacter k center) :=
    Finset.sum_congr rfl hTerm
  have hCenter : (∑ k ∈ S, (starRingEnd ℂ) (velocityFourierCoeff w k i * modeCharacter k center)) =
      (periodicTerminalAnnularVelocity S w center i : ℂ) := by
    rw [← map_sum (starRingEnd ℂ), ← hRec center i, Complex.conj_ofReal]
  have hα : α = ((a⁻¹ : ℝ) : ℂ) := by
    dsimp only [α]
    rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  change (∫ y : V, α * (∑ k ∈ S, f k y) ∂vol).re = _
  calc
    _ = (α * (∑ k ∈ S, ∫ y : V, f k y ∂vol)).re := congrArg Complex.re (hPull.trans (congrArg (α * ·) hExchange))
    _ = _ := by rw [hSum, hCenter, hα, Complex.re_ofReal_mul, Complex.ofReal_re]

#print axioms integral_inner_periodicAnnularVelocity_eq_center_of_reproducer

end NavierStokes
