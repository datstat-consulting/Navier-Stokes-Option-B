import OwnershipPacketFrame
import ParabolicAffineMomentum
import SourcePayment

/-!
# Moving affine band detectors

Fourier modes are indexed on the physical lattice. Pulling the test back from
the moving affine cell introduces a matrix action and a translation phase.
The parabolic time factor cancels the scale in the tested quadratic term.
-/

open MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

noncomputable def periodicBandPairing (O : Finset WaveVector) (v w : WaveVector → ComplexVelocity) : ℂ :=
  ∑ k ∈ O, ∑ i : Fin 3, (starRingEnd ℂ) (v k i) * w k i

theorem periodicBandPairing_eq_inner (O : Finset WaveVector) (v w : WaveVector → ComplexVelocity) :
    periodicBandPairing O v w = ∑ i : Fin 3, ⟪periodicModeSynthesis O (fun k => v k i),
      periodicModeSynthesis O (fun k => w k i)⟫_ℂ := by
  simp only [periodicBandPairing, inner_periodicModeSynthesis_eq_modePairing]
  exact Finset.sum_comm

/-- The complex extension of a real frame acting on a velocity mode. -/
noncomputable def complexFrameAction (F : Space →L[ℝ] Space) (v : ComplexVelocity) : ComplexVelocity :=
  fun i => ∑ j : Fin 3, (F (basis j) i : ℂ) * v j

theorem norm_complexFrameAction_le (F : Space →L[ℝ] Space) (v : ComplexVelocity)
    {M : ℝ} (hM : 0 ≤ M) (hF : ∀ i j, |F (basis j) i| ≤ M) :
    ‖complexFrameAction F v‖ ≤ 3 * M * ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  calc
    _ ≤ ∑ j : Fin 3, ‖(F (basis j) i : ℂ) * v j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin 3, M * ‖v‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul (hF i j) (norm_le_pi_norm v j) (norm_nonneg _) hM
    _ = _ := by simp [nsmul_eq_mul, mul_assoc]

theorem hasDerivWithinAt_complexFrameAction {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space →L[ℝ] Space} {F' : Space →L[ℝ] Space}
    {v : ℝ → ComplexVelocity} {v' : ComplexVelocity}
    (hF : HasDerivWithinAt F F' J τ) (hv : HasDerivWithinAt v v' J τ) :
    HasDerivWithinAt (fun t => complexFrameAction (F t) (v t))
      (complexFrameAction F' (v τ) + complexFrameAction (F τ) v') J τ := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  simp only [Pi.add_apply, complexFrameAction, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro j _
  let L : Space →L[ℝ] ℂ := Complex.ofRealCLM.comp (ContinuousLinearMap.proj i)
  have hb : HasDerivWithinAt (fun t => F t (basis j)) (F' (basis j)) J τ := by
    simpa only [ContinuousLinearMap.zero_apply, map_zero, add_zero, zero_add] using
      hF.clm_apply (hasDerivWithinAt_const τ J (basis j))
  have h₁ : HasDerivWithinAt (fun t => (F t (basis j) i : ℂ)) (F' (basis j) i : ℂ) J τ :=
    L.hasFDerivAt.comp_hasDerivWithinAt τ hb
  have h₂ := hasDerivWithinAt_pi.mp hv j
  exact h₁.mul h₂

/-- The physical test corresponding to a covector profile on the affine
    frequency lattice. Leray projection transfers a solenoidal test to the
    physical modes, with the center accounted for by the conjugate phase. -/
noncomputable def affineBandTest (F : Space →L[ℝ] Space) (center : Space)
    (v : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  lerayMode k ((starRingEnd ℂ) (modeCharacter k center) • complexFrameAction F (v k))

theorem waveDot_affineBandTest (F : Space →L[ℝ] Space) (center : Space)
    (v : WaveVector → ComplexVelocity) (k : WaveVector) : waveDot k (affineBandTest F center v k) = 0 :=
  waveDot_lerayMode _ _

theorem norm_affineBandTest_le (F : Space →L[ℝ] Space) (center : Space)
    (v : WaveVector → ComplexVelocity) (k : WaveVector) {M : ℝ}
    (hM : 0 ≤ M) (hF : ∀ i j, |F (basis j) i| ≤ M) :
    ‖affineBandTest F center v k‖ ≤ 12 * M * ‖v k‖ := by
  unfold affineBandTest
  refine (norm_lerayMode_le _ _).trans ?_
  rw [norm_smul, Complex.norm_conj, norm_modeCharacter, one_mul]
  exact (mul_le_mul_of_nonneg_left (norm_complexFrameAction_le F _ hM hF) (by norm_num : (0 : ℝ) ≤ 4)).trans_eq (by ring)

private noncomputable def complexFrameMap (F : Space →L[ℝ] Space) : ComplexVelocity →L[ℂ] ComplexVelocity :=
  ContinuousLinearMap.pi fun i => ∑ j : Fin 3, (F (basis j) i : ℂ) • ContinuousLinearMap.proj j

private theorem complexFrameMap_apply (F : Space →L[ℝ] Space) (v : ComplexVelocity) :
    complexFrameMap F v = complexFrameAction F v := by
  ext i
  simp [complexFrameMap, complexFrameAction, ContinuousLinearMap.sum_apply]

private theorem complexFrameMap_complexify (F : Space →L[ℝ] Space) (x : Space) :
    complexFrameMap F (complexifyVelocity x) = complexifyVelocity (F x) := by
  rw [complexFrameMap_apply]
  have hx : (∑ j : Fin 3, x j • basis j) = x := by
    ext i
    simp [basis, Finset.sum_apply, Pi.single_apply]
  ext i
  have h := congrArg (fun a : Space => (F a : Space) i) hx
  change (∑ j : Fin 3, (F (basis j) i : ℂ) * (x j : ℂ)) = (F x i : ℂ)
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
  exact_mod_cast (by simpa only [mul_comm] using h : (∑ j : Fin 3, F (basis j) i * x j) = F x i)

private theorem modeCharacter_center_split (k : WaveVector) (x b : Space) :
    modeCharacter (-k) (x - b) = modeCharacter k b * modeCharacter (-k) x := by
  unfold modeCharacter
  rw [map_sub, sub_eq_add_neg, Complex.exp_add, mul_comm]
  congr 1
  simp only [modePhase_apply, Pi.neg_apply, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_neg]

/-- The one-form Fourier coefficient integrated over the affine cell. The
    lattice character uses the index of the corresponding physical mode. -/
noncomputable def affineBandModeIntegral (scale : ℝ) (center : Space) (F : Space ≃L[ℝ] Space)
    (w : Space → Space) (k : WaveVector) : ComplexVelocity :=
  ∫ y in affinePosition scale center F ⁻¹' unitCell,
    modeCharacter (-k) (scale⁻¹ • F y) • complexifyVelocity
      (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (w (affinePosition scale center F y)))

/-- Changing variables on the determinant-one affine cell gives the phase,
    transpose, and exact scaling of the unnormalized Fourier coefficient. -/
theorem affineBandModeIntegral_eq {scale : ℝ} (hscale : 0 < scale) (center : Space) (F : Space ≃L[ℝ] Space)
    (hF : LinearMap.det F.toLinearEquiv.toLinearMap = 1) {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (k : WaveVector) :
    affineBandModeIntegral scale center F w k =
      (scale : ℂ) ^ 2 • (modeCharacter k center •
        complexFrameAction (spatialTranspose F.toContinuousLinearMap) (velocityFourierCoeff w k)) := by
  let B := complexFrameMap (spatialTranspose F.toContinuousLinearMap)
  let f (x : Space) : ComplexVelocity := modeCharacter (-k) x • complexifyVelocity (w x)
  let s := affinePosition scale center F ⁻¹' unitCell
  have hf : Continuous f := (smooth_modeCharacter (-k)).continuous.smul (complexifyVelocity.continuous.comp hw)
  have hB (y : Space) : (modeCharacter (-k) (scale⁻¹ • F y) • complexifyVelocity
      (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (w (affinePosition scale center F y)))) =
      scale⁻¹ • (modeCharacter k center • B (f (affinePosition scale center F y))) := by
    have hx : scale⁻¹ • F y = affinePosition scale center F y - center := by simp [affinePosition]
    rw [hx, modeCharacter_center_split, map_smul]
    simp only [f, map_smul, B, complexFrameMap_complexify]
    ext i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  have hcoeff : (∫ x in unitCell, f x) = velocityFourierCoeff w k :=
    (periodicFourierCoeff_eq_unitCell (f := fun x => complexifyVelocity (w x))
      (fun x i => congrArg complexifyVelocity (hper x i)) k).symm
  unfold affineBandModeIntegral
  change (∫ y in s, _) = _
  simp_rw [hB]
  let g (y : Space) := B (f (affinePosition scale center F y))
  have hscalar : (∫ y in s, scale⁻¹ • modeCharacter k center • g y) =
      scale⁻¹ • (modeCharacter k center • (∫ y in s, g y)) :=
    (integral_smul (μ := volume.restrict s) scale⁻¹ (fun y => modeCharacter k center • g y)).trans
      (congrArg (scale⁻¹ • ·) (integral_smul (μ := volume.restrict s) (modeCharacter k center) g))
  have hchange : (∫ y in s, B (f (affinePosition scale center F y))) = scale ^ 3 • (∫ x in unitCell, B (f x)) :=
    setIntegral_affinePosition_smul hscale center F hF (B.continuous.comp hf) measurableSet_Icc
  have hmap : (∫ x in unitCell, B (f x)) = B (∫ x in unitCell, f x) :=
    B.integral_comp_comm (hf.continuousOn.integrableOn_compact isCompact_Icc)
  calc
    _ = _ := hscalar
    _ = scale⁻¹ • (modeCharacter k center • (scale ^ 3 • B (velocityFourierCoeff w k))) :=
      congrArg (fun a : ComplexVelocity => scale⁻¹ • (modeCharacter k center • a))
        (hchange.trans (congrArg (scale ^ 3 • ·) (hmap.trans (congrArg B hcoeff))))
    _ = _ := by
      rw [complexFrameMap_apply]
      ext i
      simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      push_cast
      field_simp [show (scale : ℂ) ≠ 0 by exact_mod_cast hscale.ne']

private theorem sum_pair_leray_first {k : WaveVector} (v w : ComplexVelocity) (hw : waveDot k w = 0) :
    (∑ i : Fin 3, (starRingEnd ℂ) (lerayMode k v i) * w i) = ∑ i : Fin 3, (starRingEnd ℂ) (v i) * w i := by
  have h := congrArg (starRingEnd ℂ) (sum_conj_mul_lerayMode_eq_of_solenoidal k v w hw)
  simpa only [map_sum, map_mul, Complex.conj_conj, mul_comm] using h

private theorem sum_pair_complexFrameAction (F : Space →L[ℝ] Space) (v w : ComplexVelocity) (p : ℂ) :
    (∑ i : Fin 3, (starRingEnd ℂ) (((starRingEnd ℂ) p • complexFrameAction F v) i) * w i) =
      ∑ i : Fin 3, (starRingEnd ℂ) (v i) * (p • complexFrameAction (spatialTranspose F) w) i := by
  simp only [complexFrameAction, Pi.smul_apply, smul_eq_mul, map_mul, map_sum, Complex.conj_conj,
    Complex.conj_ofReal, spatialTranspose_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hentry : (∑ x : Fin 3, F (basis i) x * basis j x) = F (basis i) j := by
    simp [basis, Pi.single_apply]
  rw [hentry]
  ring

/-- Testing the actual affine one-form modes is exactly the physical Leray
    pairing with the pushed test, multiplied by the cell scaling. -/
theorem periodicBandPairing_affineBandModeIntegral {scale : ℝ} (hscale : 0 < scale) (center : Space)
    (F : Space ≃L[ℝ] Space) (hF : LinearMap.det F.toLinearEquiv.toLinearMap = 1)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    periodicBandPairing O v (affineBandModeIntegral scale center F w) =
      (scale : ℂ) ^ 2 * periodicBandPairing O (affineBandTest F.toContinuousLinearMap center v) (velocityFourierCoeff w) := by
  simp only [periodicBandPairing]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [affineBandModeIntegral_eq hscale center F hF hw.1.continuous hw.2.1]
  calc
    _ = (scale : ℂ) ^ 2 * ∑ i : Fin 3, (starRingEnd ℂ) (v k i) *
        (modeCharacter k center • complexFrameAction (spatialTranspose F.toContinuousLinearMap)
          (velocityFourierCoeff w k)) i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
    _ = _ := by
      unfold affineBandTest
      rw [sum_pair_leray_first _ _ (velocityFourierCoeff_solenoidal hw k), sum_pair_complexFrameAction]

private theorem hasDerivWithinAt_modeCharacter_comp {τ : ℝ} {J : Set ℝ}
    {center : ℝ → Space} {center' : Space} (hcenter : HasDerivWithinAt center center' J τ) (k : WaveVector) :
    HasDerivWithinAt (fun t => modeCharacter k (center t))
      (modeCharacter k (center τ) * modePhase k center') J τ := by
  exact (Complex.hasStrictFDerivAt_exp_real (modePhase k (center τ))).hasFDerivAt.comp_hasDerivWithinAt τ
    ((modePhase k).hasFDerivAt.comp_hasDerivWithinAt τ hcenter)

noncomputable def affineBandTestDerivative (F F' : Space →L[ℝ] Space) (center center' : Space)
    (v v' : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  let phase := (starRingEnd ℂ) (modeCharacter k center)
  let phase' := (starRingEnd ℂ) (modeCharacter k center * modePhase k center')
  lerayMode k (phase' • complexFrameAction F (v k) +
    phase • (complexFrameAction F' (v k) + complexFrameAction F (v' k)))

private theorem norm_modePhase_apply_le (k : WaveVector) (x : Space) :
    ‖modePhase k x‖ ≤ 3 * frequencyMagnitude k * ‖x‖ := by
  have hsize : waveSize k ≤ 3 * Real.sqrt (waveLengthSq k) := calc
    _ ≤ ∑ _i : Fin 3, Real.sqrt (waveLengthSq k) := Finset.sum_le_sum fun i _ => wave_coordinate_le k i
    _ = _ := by simp [nsmul_eq_mul]
  calc
    _ ≤ ‖modePhase k‖ * ‖x‖ := (modePhase k).le_opNorm x
    _ ≤ (2 * Real.pi * waveSize k) * ‖x‖ := mul_le_mul_of_nonneg_right (norm_modePhase_le k) (norm_nonneg _)
    _ ≤ (2 * Real.pi * (3 * Real.sqrt (waveLengthSq k))) * ‖x‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsize (by positivity)) (norm_nonneg _)
    _ = _ := by unfold frequencyMagnitude; ring

/-- Bounds on the moving center and frame control the differentiated test
    uniformly at the root scale. The profile derivative enters separately. -/
theorem norm_affineBandTestDerivative_le (F F' : Space →L[ℝ] Space) (center center' : Space)
    (v v' : WaveVector → ComplexVelocity) (k : WaveVector) {scale R V M M' : ℝ}
    (hscale : 0 < scale) (hR : 0 ≤ R) (hV : 0 ≤ V) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (hband : frequencyMagnitude k ≤ R * scale) (hc : ‖center'‖ ≤ V / scale)
    (hF : ∀ i j, |F (basis j) i| ≤ M) (hF' : ∀ i j, |F' (basis j) i| ≤ M') :
    ‖affineBandTestDerivative F F' center center' v v' k‖ ≤
      12 * ((3 * R * V * M + M') * ‖v k‖ + M * ‖v' k‖) := by
  have hphase : ‖modePhase k center'‖ ≤ 3 * R * V := calc
    _ ≤ 3 * frequencyMagnitude k * ‖center'‖ := norm_modePhase_apply_le k center'
    _ ≤ 3 * (R * scale) * (V / scale) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hband (by norm_num)) hc (norm_nonneg _) (by positivity)
    _ = _ := by field_simp [hscale.ne']
  let p := (starRingEnd ℂ) (modeCharacter k center)
  let p' := (starRingEnd ℂ) (modeCharacter k center * modePhase k center')
  have hp : ‖p‖ = 1 := by simp [p]
  have hp' : ‖p'‖ ≤ 3 * R * V := by simpa only [p', Complex.norm_conj, norm_mul, norm_modeCharacter, one_mul] using hphase
  let A := complexFrameAction F (v k)
  let D := complexFrameAction F' (v k) + complexFrameAction F (v' k)
  have hA : ‖A‖ ≤ 3 * M * ‖v k‖ := norm_complexFrameAction_le F _ hM hF
  have hD : ‖D‖ ≤ 3 * M' * ‖v k‖ + 3 * M * ‖v' k‖ :=
    (norm_add_le _ _).trans (add_le_add (norm_complexFrameAction_le F' _ hM' hF') (norm_complexFrameAction_le F _ hM hF))
  change ‖lerayMode k (p' • A + p • D)‖ ≤ _
  calc
    _ ≤ 4 * ‖p' • A + p • D‖ := norm_lerayMode_le _ _
    _ ≤ 4 * (‖p' • A‖ + ‖p • D‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ ≤ 4 * (3 * R * V * (3 * M * ‖v k‖) + (3 * M' * ‖v k‖ + 3 * M * ‖v' k‖)) := by
      rw [norm_smul, norm_smul, hp, one_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul hp' hA (norm_nonneg _) (by positivity)) hD) (by norm_num)
    _ = _ := by ring

theorem hasDerivWithinAt_affineBandTest {τ : ℝ} {J : Set ℝ}
    {F : ℝ → Space →L[ℝ] Space} {F' : Space →L[ℝ] Space} {center : ℝ → Space} {center' : Space}
    {v : ℝ → WaveVector → ComplexVelocity} {v' : WaveVector → ComplexVelocity}
    (hF : HasDerivWithinAt F F' J τ) (hcenter : HasDerivWithinAt center center' J τ)
    (hv : ∀ k, HasDerivWithinAt (fun t => v t k) (v' k) J τ) (k : WaveVector) :
    HasDerivWithinAt (fun t => affineBandTest (F t) (center t) (v t) k)
      (affineBandTestDerivative (F τ) F' (center τ) center' (v τ) v' k) J τ := by
  let p (t : ℝ) := (starRingEnd ℂ) (modeCharacter k (center t))
  let p' := (starRingEnd ℂ) (modeCharacter k (center τ) * modePhase k center')
  have hp : HasDerivWithinAt p p' J τ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt τ
    (hasDerivWithinAt_modeCharacter_comp hcenter k)
  have ha := hasDerivWithinAt_complexFrameAction hF (hv k)
  have hb : HasDerivWithinAt (fun t => p t • complexFrameAction (F t) (v t k))
      (p' • complexFrameAction (F τ) (v τ k) +
        p τ • (complexFrameAction F' (v τ k) + complexFrameAction (F τ) (v' k))) J τ := by
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact hp.mul (hasDerivWithinAt_pi.mp ha i)
  have h := (lerayModeCLM k).hasFDerivAt.comp_hasDerivWithinAt τ hb
  have heq : (lerayModeCLM k ∘ fun t => p t • complexFrameAction (F t) (v t k)) =
      (fun t => affineBandTest (F t) (center t) (v t) k) := by
    funext t
    exact lerayModeCLM_apply _ _
  rw [heq, lerayModeCLM_apply] at h
  exact h

theorem hasDerivWithinAt_periodicBandPairing {τ : ℝ} {J : Set ℝ}
    {v w : ℝ → WaveVector → ComplexVelocity} {v' w' : WaveVector → ComplexVelocity} (O : Finset WaveVector)
    (hv : ∀ k ∈ O, HasDerivWithinAt (fun t => v t k) (v' k) J τ)
    (hw : ∀ k ∈ O, HasDerivWithinAt (fun t => w t k) (w' k) J τ) :
    HasDerivWithinAt (fun t => periodicBandPairing O (v t) (w t))
      (periodicBandPairing O v' (w τ) + periodicBandPairing O (v τ) w') J τ := by
  simp only [periodicBandPairing, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro k hk
  apply HasDerivWithinAt.fun_sum
  intro i _
  have h₁ := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt τ
    (hasDerivWithinAt_pi.mp (hv k hk) i)
  exact h₁.mul (hasDerivWithinAt_pi.mp (hw k hk) i)

/-- Exact tested equation in the parabolic clock. The derivative on the
    moving profile and the viscous term account for the linear contribution. -/
theorem SolvesOn.hasDerivWithinAt_movingBand_pairing {T ν τ scale origin : ℝ} {J : Set ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hτ : physicalTime scale origin τ ∈ Ico 0 T) (hJ : J ⊆ Ici τ)
    (O : Finset WaveVector) (v : ℝ → WaveVector → ComplexVelocity) (v' : WaveVector → ComplexVelocity)
    (hv : ∀ k ∈ O, HasDerivWithinAt (fun t => v t k) (v' k) J τ) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin t))
    HasDerivWithinAt (fun t => (scale : ℂ) ^ 2 * periodicBandPairing O (v t) (c t))
      ((scale : ℂ) ^ 2 * periodicBandPairing O v' (c τ) -
        periodicBandPairing O (v τ) (fun k => (viscousRate ν k : ℂ) • c τ k) -
        periodicBandPairing O (v τ) (fun k => fullProjectedConvection (c τ) (c τ) k)) J τ := by
  intro c
  have hc (k : WaveVector) : HasDerivWithinAt (fun t => c t k)
      (scale⁻¹ ^ 2 • fourierRhs ν (c τ) k) J τ := by
    have h := hu.hasDerivWithinAt_velocityFourierCoeff hν hτ k
    exact h.scomp τ (physicalTime_hasDerivAt scale origin τ).hasDerivWithinAt
      (fun t ht => physicalTime_monotone scale origin (hJ ht))
  have h := (hasDerivWithinAt_periodicBandPairing O hv (fun k _ => hc k)).const_mul ((scale : ℂ) ^ 2)
  have hs : (scale : ℂ) ≠ 0 := by exact_mod_cast hscale.ne'
  have hfactor : (scale : ℂ) ^ 2 * (scale⁻¹ ^ 2 : ℝ) = 1 := by
    push_cast
    field_simp [hs]
  have hclock : periodicBandPairing O (v τ) (fun k => scale⁻¹ ^ 2 • fourierRhs ν (c τ) k) =
      (scale⁻¹ ^ 2 : ℝ) * periodicBandPairing O (v τ) (fourierRhs ν (c τ)) := by
    simp only [periodicBandPairing, Pi.smul_apply, Complex.real_smul]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have hsplit : periodicBandPairing O (v τ) (fourierRhs ν (c τ)) =
      -periodicBandPairing O (v τ) (fun k => fullProjectedConvection (c τ) (c τ) k) -
        periodicBandPairing O (v τ) (fun k => (viscousRate ν k : ℂ) • c τ k) := by
    simp only [periodicBandPairing, fourierRhs, Pi.sub_apply, Pi.neg_apply,
      mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  rw [hclock, mul_add, ← mul_assoc, hfactor, one_mul, hsplit] at h
  convert h using 1
  abel

/-- The exact moving detector equation for the one-form Fourier coefficient
    on the transported cell. The quadratic contribution uses the full
    physical projected convection and the pushed affine test. -/
theorem SolvesOn.hasDerivWithinAt_affineBandMode_pairing {T ν τ scale origin : ℝ} {J : Set ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hτ : τ ∈ J) (hJ : J ⊆ Ici τ)
    (htime : MapsTo (physicalTime scale origin) J (Ico 0 T))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hdet : ∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    {F' : Space →L[ℝ] Space} {center' : Space}
    (hF : HasDerivWithinAt (fun t => (F t).toContinuousLinearMap) F' J τ)
    (hc : HasDerivWithinAt center center' J τ) (O : Finset WaveVector)
    (v : ℝ → WaveVector → ComplexVelocity) (v' : WaveVector → ComplexVelocity)
    (hv : ∀ k, HasDerivWithinAt (fun t => v t k) (v' k) J τ) :
    let uτ (t : ℝ) (x : Space) := u (x, physicalTime scale origin t)
    let c := fun t => velocityFourierCoeff (uτ t)
    let q := fun t => affineBandTest (F t).toContinuousLinearMap (center t) (v t)
    let q' := affineBandTestDerivative (F τ).toContinuousLinearMap F' (center τ) center' (v τ) v'
    HasDerivWithinAt (fun t => periodicBandPairing O (v t) (affineBandModeIntegral scale (center t) (F t) (uτ t)))
      ((scale : ℂ) ^ 2 * periodicBandPairing O q' (c τ) -
        periodicBandPairing O (q τ) (fun k => (viscousRate ν k : ℂ) • c τ k) -
        periodicBandPairing O (q τ) (fun k => fullProjectedConvection (c τ) (c τ) k)) J τ := by
  intro uτ c q q'
  have hq (k : WaveVector) : HasDerivWithinAt (fun t => q t k) (q' k) J τ :=
    hasDerivWithinAt_affineBandTest hF hc hv k
  have h := hu.hasDerivWithinAt_movingBand_pairing hν hscale (htime hτ) hJ O q q' (fun k _ => hq k)
  have heq (t : ℝ) (ht : t ∈ J) := periodicBandPairing_affineBandModeIntegral hscale (center t) (F t) (hdet t ht)
    (hu.smoothPeriodicSolenoidal_slice (htime ht)) O (v t)
  exact h.congr heq (heq τ hτ)

theorem affineBandTest_profile_bound {scale M B : ℝ} (hscale : 0 < scale) (hM : 0 ≤ M)
    (F : Space →L[ℝ] Space) (center : Space) (v : WaveVector → ComplexVelocity) (O : Finset WaveVector)
    (hF : ∀ i j, |F (basis j) i| ≤ M) (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    scale ^ 3 * (∑ k ∈ O, ‖affineBandTest F center v k‖ ^ 2) ≤ (12 * M * B) ^ 2 := by
  calc
    _ ≤ scale ^ 3 * (∑ k ∈ O, (12 * M * ‖v k‖) ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_affineBandTest_le F center v k hM hF) 2) (by positivity)
    _ = (12 * M) ^ 2 * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) := by
      simp only [mul_pow, ← Finset.mul_sum]
      ring
    _ ≤ (12 * M) ^ 2 * B ^ 2 := mul_le_mul_of_nonneg_left hv (sq_nonneg _)
    _ = _ := (mul_pow _ _ _).symm

theorem norm_sq_periodicBandPairing_le (O : Finset WaveVector) (v w : WaveVector → ComplexVelocity) :
    ‖periodicBandPairing O v w‖ ^ 2 ≤
      9 * (∑ k ∈ O, ‖v k‖ ^ 2) * (∑ k ∈ O, ‖w k‖ ^ 2) := by
  have hpair : ‖periodicBandPairing O v w‖ ≤ 3 * ∑ k ∈ O, ‖v k‖ * ‖w k‖ := by
    unfold periodicBandPairing
    calc
      _ ≤ ∑ k ∈ O, ‖∑ i : Fin 3, (starRingEnd ℂ) (v k i) * w k i‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ O, 3 * (‖v k‖ * ‖w k‖) := by
        apply Finset.sum_le_sum
        intro k _
        calc
          _ ≤ ∑ i : Fin 3, ‖(starRingEnd ℂ) (v k i) * w k i‖ := norm_sum_le _ _
          _ ≤ ∑ _i : Fin 3, ‖v k‖ * ‖w k‖ := by
            apply Finset.sum_le_sum
            intro i _
            rw [norm_mul, Complex.norm_conj]
            exact mul_le_mul (norm_le_pi_norm _ _) (norm_le_pi_norm _ _) (norm_nonneg _) (norm_nonneg _)
          _ = _ := by simp [nsmul_eq_mul]
      _ = _ := (Finset.mul_sum _ _ _).symm
  have hn (a : WaveVector → ComplexVelocity) : 0 ≤ ∑ k ∈ O, ‖a k‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc
    _ ≤ (3 * (Real.sqrt (∑ k ∈ O, ‖v k‖ ^ 2) * Real.sqrt (∑ k ∈ O, ‖w k‖ ^ 2))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hpair.trans (mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt O (fun k => ‖v k‖) (fun k => ‖w k‖)) (by norm_num))) 2
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (hn v), Real.sq_sqrt (hn w)]; ring

/-- A band separated from zero controls the detector through the actual
    gradient energy. The estimate keeps the affine-cell scaling of the
    detector and uses the physical frequency for the lower band edge. -/
theorem norm_sq_scaled_periodicBandPairing_le_gradient {scale ρ B : ℝ} (hscale : 0 < scale) (hρ : 0 < ρ)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (a : Space) (O : Finset WaveVector) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) :
    ‖(scale : ℂ) ^ 2 * periodicBandPairing O v (velocityFourierCoeff w)‖ ^ 2 ≤
      (9 * B ^ 2 / ρ ^ 2) * (scale⁻¹ * cellIntegral a (gradientSquared w)) := by
  let c := velocityFourierCoeff w
  let E := cellIntegral a (gradientSquared w)
  obtain ⟨hSummable, hgrad⟩ := modeGradientPower_of_velocity hw.1 hw.2.1 a
  have hc : (∑ k ∈ O, ‖c k‖ ^ 2) ≤ E / (ρ * scale) ^ 2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ k ∈ O, (frequencyMagnitude k * ‖c k‖) ^ 2 := by
        apply Finset.sum_le_sum
        intro k hk
        rw [← mul_pow, mul_comm ‖c k‖]
        exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (hband k hk) (norm_nonneg _)) 2
      _ ≤ E := (hSummable.sum_le_tsum O (fun k _ => sq_nonneg _)).trans hgrad
  have hv' : (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2 / scale ^ 3 :=
    (le_div_iff₀ (by positivity)).mpr (by rwa [mul_comm])
  simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hscale]
  rw [mul_pow]
  calc
    _ ≤ (scale ^ 2) ^ 2 * (9 * (∑ k ∈ O, ‖v k‖ ^ 2) * (∑ k ∈ O, ‖c k‖ ^ 2)) :=
      mul_le_mul_of_nonneg_left (norm_sq_periodicBandPairing_le O v c) (sq_nonneg _)
    _ ≤ (scale ^ 2) ^ 2 * (9 * (B ^ 2 / scale ^ 3) * (E / (ρ * scale) ^ 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact mul_le_mul (mul_le_mul_of_nonneg_left hv' (by norm_num)) hc (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (by positivity)
    _ = _ := by field_simp [hscale.ne', hρ.ne']; ring

/-- The differentiated profile with the adjoint viscous term included. -/
noncomputable def affineBandLinearProfile (ν scale : ℝ) (F F' : Space →L[ℝ] Space) (center center' : Space)
    (v v' : WaveVector → ComplexVelocity) (k : WaveVector) : ComplexVelocity :=
  affineBandTestDerivative F F' center center' v v' k -
    ((viscousRate ν k / scale ^ 2 : ℝ) : ℂ) • affineBandTest F center v k

theorem scaled_periodicBandPairing_affineBandLinearProfile {scale : ℝ} (hscale : 0 < scale) (ν : ℝ)
    (F F' : Space →L[ℝ] Space) (center center' : Space) (O : Finset WaveVector)
    (v v' c : WaveVector → ComplexVelocity) :
    (scale : ℂ) ^ 2 * periodicBandPairing O (affineBandLinearProfile ν scale F F' center center' v v') c =
      (scale : ℂ) ^ 2 * periodicBandPairing O (affineBandTestDerivative F F' center center' v v') c -
        periodicBandPairing O (affineBandTest F center v) (fun k => (viscousRate ν k : ℂ) • c k) := by
  simp only [periodicBandPairing, affineBandLinearProfile, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    map_sub, map_mul, Complex.conj_ofReal, sub_mul, Finset.sum_sub_distrib, mul_sub]
  congr 1
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp [show (scale : ℂ) ≠ 0 by exact_mod_cast hscale.ne']

/-- On the normalized output band, the moving derivative and viscosity give a
    bounded linear test profile from the frame and profile frontiers. -/
theorem norm_sq_affineBandLinearProfile_le {ν scale R V M M' B B' : ℝ}
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hR : 0 ≤ R) (hV : 0 ≤ V) (hM : 0 ≤ M) (hM' : 0 ≤ M')
    (F F' : Space →L[ℝ] Space) (center center' : Space) (O : Finset WaveVector) (v v' : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale) (hc : ‖center'‖ ≤ V / scale)
    (hF : ∀ i j, |F (basis j) i| ≤ M) (hF' : ∀ i j, |F' (basis j) i| ≤ M')
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) (hv' : scale ^ 3 * (∑ k ∈ O, ‖v' k‖ ^ 2) ≤ B' ^ 2) :
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    scale ^ 3 * (∑ k ∈ O, ‖affineBandLinearProfile ν scale F F' center center' v v' k‖ ^ 2) ≤
      288 * (U ^ 2 * B ^ 2 + M ^ 2 * B' ^ 2) := by
  intro U
  have hrate (k : WaveVector) (hk : k ∈ O) : viscousRate ν k / scale ^ 2 ≤ ν * R ^ 2 := by
    have heq : viscousRate ν k = ν * frequencyMagnitude k ^ 2 := by
      simp only [viscousRate, frequencyMagnitude, mul_pow, Real.sq_sqrt (waveLengthSq_nonneg k)]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [heq]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (frequencyMagnitude_nonneg k) (hband k hk) 2) hν).trans_eq (by ring)
  have hprofile (k : WaveVector) (hk : k ∈ O) :
      ‖affineBandLinearProfile ν scale F F' center center' v v' k‖ ≤ 12 * (U * ‖v k‖ + M * ‖v' k‖) := by
    unfold affineBandLinearProfile
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (viscousRate_nonneg hν k) (sq_nonneg _))]
    calc
      _ ≤ 12 * ((3 * R * V * M + M') * ‖v k‖ + M * ‖v' k‖) + (ν * R ^ 2) * (12 * M * ‖v k‖) :=
        add_le_add (norm_affineBandTestDerivative_le F F' center center' v v' k hscale hR hV hM hM' (hband k hk) hc hF hF')
          (mul_le_mul (hrate k hk) (norm_affineBandTest_le F center v k hM hF) (norm_nonneg _) (by positivity))
      _ = _ := by dsimp only [U]; ring
  have hsq (k : WaveVector) (hk : k ∈ O) :
      ‖affineBandLinearProfile ν scale F F' center center' v v' k‖ ^ 2 ≤
        288 * (U ^ 2 * ‖v k‖ ^ 2 + M ^ 2 * ‖v' k‖ ^ 2) := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (hprofile k hk) 2).trans ?_
    nlinarith only [sq_nonneg (U * ‖v k‖ - M * ‖v' k‖)]
  calc
    _ ≤ scale ^ 3 * ∑ k ∈ O, 288 * (U ^ 2 * ‖v k‖ ^ 2 + M ^ 2 * ‖v' k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsq) (by positivity)
    _ = 288 * (U ^ 2 * (scale ^ 3 * ∑ k ∈ O, ‖v k‖ ^ 2) + M ^ 2 * (scale ^ 3 * ∑ k ∈ O, ‖v' k‖ ^ 2)) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (mul_le_mul_of_nonneg_left hv' (sq_nonneg _))) (by norm_num)

/-- The complete linear term of the moving detector is controlled by the
    gradient energy when its band stays away from zero. -/
theorem norm_sq_affineBand_linearTerm_le_gradient {ν scale ρ R V M M' B B' : ℝ}
    (hν : 0 ≤ ν) (hscale : 0 < scale) (hρ : 0 < ρ) (hR : 0 ≤ R) (hV : 0 ≤ V)
    (hM : 0 ≤ M) (hM' : 0 ≤ M') {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (a : Space)
    (F F' : Space →L[ℝ] Space) (center center' : Space) (O : Finset WaveVector) (v v' : WaveVector → ComplexVelocity)
    (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (hc : ‖center'‖ ≤ V / scale) (hF : ∀ i j, |F (basis j) i| ≤ M) (hF' : ∀ i j, |F' (basis j) i| ≤ M')
    (hv : scale ^ 3 * (∑ k ∈ O, ‖v k‖ ^ 2) ≤ B ^ 2) (hv' : scale ^ 3 * (∑ k ∈ O, ‖v' k‖ ^ 2) ≤ B' ^ 2) :
    let c := velocityFourierCoeff w
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    ‖(scale : ℂ) ^ 2 * periodicBandPairing O (affineBandTestDerivative F F' center center' v v') c -
        periodicBandPairing O (affineBandTest F center v) (fun k => (viscousRate ν k : ℂ) • c k)‖ ^ 2 ≤
      (2592 * (U ^ 2 * B ^ 2 + M ^ 2 * B' ^ 2) / ρ ^ 2) * (scale⁻¹ * cellIntegral a (gradientSquared w)) := by
  intro c U
  let S := 288 * (U ^ 2 * B ^ 2 + M ^ 2 * B' ^ 2)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  let q := affineBandLinearProfile ν scale F F' center center' v v'
  have hq : scale ^ 3 * (∑ k ∈ O, ‖q k‖ ^ 2) ≤ Real.sqrt S ^ 2 := by
    rw [Real.sq_sqrt hS]
    exact norm_sq_affineBandLinearProfile_le hν hscale hR hV hM hM' F F' center center' O v v' hhi hc hF hF' hv hv'
  rw [← scaled_periodicBandPairing_affineBandLinearProfile hscale ν F F' center center' O v v']
  exact (norm_sq_scaled_periodicBandPairing_le_gradient hscale hρ hw a O q hlo hq).trans_eq (by
    rw [Real.sq_sqrt hS]
    dsimp only [S]
    ring)

/-- A large integrated linear term of the moving affine detector itself
    certifies a dissipation payment. This uses the differentiated-profile
    bounds and the lower edge of the physical output band. -/
theorem SolvesOn.root_payment_of_affineBand_linear_charge {T ν scale origin r s ρ R V M M' B B' d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (a : Space)
    (hρ : 0 < ρ) (hR : 0 ≤ R) (hV : 0 ≤ V) (hM : 0 ≤ M) (hM' : 0 ≤ M') (hd : 0 < d)
    (O : Finset WaveVector) (hlo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (hhi : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space) (center center' : ℝ → Space)
    (v v' : ℝ → WaveVector → ComplexVelocity) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let I := Ioc A Z
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let W (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing O
      (affineBandLinearProfile ν scale (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)) (c τ)
    let U := 3 * R * V * M + M' + ν * R ^ 2 * M
    let K := 1 + 2592 * (U ^ 2 * B ^ 2 + M ^ 2 * B' ^ 2) / ρ ^ 2
    (∀ᵐ τ ∂volume.restrict I, ‖center' τ‖ ≤ V / scale ∧ (∀ i j, |F τ (basis j) i| ≤ M) ∧
      (∀ i j, |F' τ (basis j) i| ≤ M') ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2 ∧
        scale ^ 3 * (∑ k ∈ O, ‖v' τ k‖ ^ 2) ≤ B' ^ 2) →
    IntegrableOn W I → d ≤ ‖∫ τ in I, W τ‖ →
    (ν * d ^ 2 / ((Z - A) * K)) * scale⁻¹ ≤ (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A Z I c W U K hprofile hW hcharge
  have hAZ : A < Z := mul_lt_mul_of_pos_left (sub_lt_sub_right hrs origin) (sq_pos_of_pos hscale)
  have hK : 0 < K := by dsimp only [K]; positivity
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  have hD : IntegrableOn D I := normalizedGradientIntegral_integrableOn_refl hu.velocitySmooth hscale hr hrs.le hs a center
  have hpoint : ∀ᵐ τ ∂volume.restrict I, ‖W τ‖ ^ 2 ≤ K * D τ := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc), hprofile] with τ hτ hVτ
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hw := hu.smoothPeriodicSolenoidal_slice ht
    have hdτ := affineGradientIntegral_refl hw.1 hscale (center τ) a
    have h := norm_sq_affineBand_linearTerm_le_gradient hν.le hscale hρ hR hV hM hM' hw a
      (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) O (v τ) (v' τ)
      hlo hhi hVτ.1 hVτ.2.1 hVτ.2.2.1 hVτ.2.2.2.1 hVτ.2.2.2.2
    dsimp only at h
    rw [← scaled_periodicBandPairing_affineBandLinearProfile hscale ν (F τ).toContinuousLinearMap (F' τ)
      (center τ) (center' τ) O (v τ) (v' τ)] at h
    change ‖W τ‖ ^ 2 ≤ K * D τ
    change D τ = _ at hdτ
    rw [hdτ]
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (mul_nonneg (inv_nonneg.mpr hscale.le) (integral_nonneg (gradientSquared_nonneg _))))
  have hsD : (∫ τ in I, D τ) = scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) :=
    normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs.le hs a center
  exact root_payment_of_square_work_charge hν hscale hAZ hK hd hW hD hpoint hcharge hsD

/-- Persistence of the affine detector on a band separated from zero pays
    dissipation in proportion to the normalized residence length. -/
theorem SolvesOn.root_payment_of_affineBand_residence {T ν scale origin r s ρ M B b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hscale : 0 < scale) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space)
    (hρ : 0 < ρ) (hM : 0 < M) (hB : 0 < B) (hb : 0 < b)
    (O : Finset WaveVector) (hband : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (v : ℝ → WaveVector → ComplexVelocity) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let I := Ioc A Z
    let uτ (τ : ℝ) (x : Space) := u (x, physicalTime scale origin τ)
    (∀ᵐ τ ∂volume.restrict I, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1 ∧
      (∀ i j, |F τ (basis j) i| ≤ M) ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2 ∧
      b ≤ ‖periodicBandPairing O (v τ) (affineBandModeIntegral scale (center τ) (F τ) (uτ τ))‖) →
    (ν * (Z - A) / (9 * (12 * M * B) ^ 2 / (ρ ^ 2 * b ^ 2))) * scale⁻¹ ≤
      (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro A Z I uτ hprofile
  let D := normalizedGradientIntegral scale origin a center (fun _ => ContinuousLinearEquiv.refl ℝ Space) u
  let K := 9 * (12 * M * B) ^ 2 / (ρ ^ 2 * b ^ 2)
  have hAZ : A ≤ Z := normalizedTime_monotone scale origin hrs
  have hK : 0 < K := by dsimp only [K]; positivity
  have hD : IntegrableOn D I := normalizedGradientIntegral_integrableOn_refl hu.velocitySmooth hscale hr hrs hs a center
  have hbound : ∀ᵐ t ∂volume.restrict I, ‖(1 : ℝ)‖ ≤ K * D t := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc), hprofile] with τ hτ hV
    have ht := physicalTime_mem_Ico hscale.ne' hr hs (Ioc_subset_Icc_self hτ)
    have hw := hu.smoothPeriodicSolenoidal_slice ht
    let q := affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ)
    have hq := affineBandTest_profile_bound hscale hM.le (F τ).toContinuousLinearMap (center τ) (v τ) O hV.2.1 hV.2.2.1
    have hy := periodicBandPairing_affineBandModeIntegral hscale (center τ) (F τ) hV.1 hw O (v τ)
    have hdetector := hV.2.2.2
    rw [hy] at hdetector
    have hd : D τ = scale⁻¹ * cellIntegral a (gradientSquared (uτ τ)) :=
      affineGradientIntegral_refl hw.1 hscale (center τ) a
    have hsq : b ^ 2 ≤ (9 * (12 * M * B) ^ 2 / ρ ^ 2) * D τ := by
      rw [hd]
      exact (pow_le_pow_left₀ hb.le hdetector 2).trans
        (norm_sq_scaled_periodicBandPairing_le_gradient hscale hρ hw a O q hband hq)
    rw [norm_one]
    calc
      (1 : ℝ) = b ^ 2 / b ^ 2 := (div_self (pow_ne_zero 2 hb.ne')).symm
      _ ≤ ((9 * (12 * M * B) ^ 2 / ρ ^ 2) * D τ) / b ^ 2 := div_le_div_of_nonneg_right hsq (sq_nonneg b)
      _ = _ := by
        dsimp only [K]
        field_simp [hρ.ne', hb.ne']
  have hconst : IntegrableOn (fun _ : ℝ => (1 : ℝ)) I :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hAZ).mp intervalIntegrable_const
  have hmass : Z - A ≤ ‖∫ _ in I, (1 : ℝ)‖ := by
    rw [← intervalIntegral.integral_of_le hAZ, intervalIntegral.integral_const, smul_eq_mul, mul_one,
      Real.norm_of_nonneg (sub_nonneg.mpr hAZ)]
  have hsD : (∫ t in I, D t) = scale * ((dissipationMeasure T ν a u (Ioc r s)).toReal / ν) :=
    normalizedDissipation_integral_eq_refl hu.velocitySmooth hν hscale hr hrs hs a center
  have hp := root_payment_of_work_charge hν hK zero_lt_one hscale hconst hD hbound hmass
    (by simpa only [one_mul] using hsD.le)
  simpa only [one_mul, K] using hp

/-- A uniform affine-frame bound preserves the physical root payment for an
    integrated charge of the moving detector's exact quadratic term. -/
theorem SolvesOn.root_payment_of_affineBand_charge {T ν scale origin r s R M B d : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (hR : 0 < R) (hM : 0 < M) (hB : 0 < B)
    (O : Finset WaveVector) (hO : 0 ∉ O) (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (v : ℝ → WaveVector → ComplexVelocity) :
    let I := Ioc (normalizedTime scale origin r) (normalizedTime scale origin s)
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let q (τ : ℝ) := affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ)
    let W (τ : ℝ) := periodicBandPairing O (q τ) (fun k => fullProjectedConvection (c τ) (c τ) k)
    (∀ᵐ τ ∂volume.restrict I, (∀ i j, |F τ (basis j) i| ≤ M) ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2) →
    IntegrableOn W I → d ≤ ‖∫ τ in I, W τ‖ →
    (ν * d / Real.sqrt (360 * R * (12 * M * B) ^ 2)) * scale⁻¹ ≤
      (dissipationMeasure T ν a u (Ioc r s)).toReal := by
  intro I c q W hprofile hW hd
  apply hu.root_payment_of_projectedConvection_band_charge hν hmean hscale hr hrs hs a hR
    (show 0 < 12 * M * B by positivity) O hO hband q
  · simpa only [W, periodicBandPairing_eq_inner] using hW
  · filter_upwards [hprofile] with τ hτ
    exact ⟨fun k _ => waveDot_affineBandTest _ _ _ k,
      affineBandTest_profile_bound hscale hM.le _ _ _ O hτ.1 hτ.2⟩
  · simpa only [W, periodicBandPairing_eq_inner] using hd

private theorem continuousOn_periodicBandPairing {J : Set ℝ} {v w : ℝ → WaveVector → ComplexVelocity}
    (O : Finset WaveVector) (hv : ∀ k ∈ O, ContinuousOn (fun t => v t k) J)
    (hw : ∀ k ∈ O, ContinuousOn (fun t => w t k) J) :
    ContinuousOn (fun t => periodicBandPairing O (v t) (w t)) J := by
  unfold periodicBandPairing
  apply continuousOn_finset_sum
  intro k hk
  apply continuousOn_finset_sum
  intro i _
  exact (Complex.continuous_conj.comp_continuousOn ((continuous_apply i).comp_continuousOn (hv k hk))).mul
    ((continuous_apply i).comp_continuousOn (hw k hk))

set_option maxHeartbeats 1000000 in
/-- A moving affine band detector either keeps half its initial value, or
    its first drop produces a calibrated physical source test and a finite
    bundle of charged packets at the first charge crossing. -/
theorem SolvesOn.affineBand_residence_or_firstDrop_payment {T ν scale origin r s ρ R M B b : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0) (hscale : 0 < scale)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) (hρ : 0 < ρ) (hR : 0 < R)
    (hM : 0 < M) (hB : 0 < B) (hb : 0 < b) (O : Finset WaveVector) (hO : 0 ∉ O)
    (hbandLo : ∀ k ∈ O, ρ * scale ≤ frequencyMagnitude k) (hband : ∀ k ∈ O, frequencyMagnitude k ≤ R * scale)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (v : ℝ → WaveVector → ComplexVelocity)
    (F' : ℝ → Space →L[ℝ] Space) (center' : ℝ → Space) (v' : ℝ → WaveVector → ComplexVelocity) :
    let A := normalizedTime scale origin r
    let Z := normalizedTime scale origin s
    let J := Icc A Z
    let uτ (τ : ℝ) (x : Space) := u (x, physicalTime scale origin τ)
    let c (τ : ℝ) := velocityFourierCoeff (uτ τ)
    let q (τ : ℝ) := affineBandTest (F τ).toContinuousLinearMap (center τ) (v τ)
    let q' (τ : ℝ) := affineBandTestDerivative (F τ).toContinuousLinearMap (F' τ) (center τ) (center' τ) (v τ) (v' τ)
    let Y (τ : ℝ) := periodicBandPairing O (v τ) (affineBandModeIntegral scale (center τ) (F τ) (uτ τ))
    let L (τ : ℝ) := (scale : ℂ) ^ 2 * periodicBandPairing O (q' τ) (c τ) -
      periodicBandPairing O (q τ) (fun k => (viscousRate ν k : ℂ) • c τ k)
    let W (τ : ℝ) := periodicBandPairing O (q τ) (fun k => fullProjectedConvection (c τ) (c τ) k)
    let run (τ : ℝ) := (∫ t in A..τ, W t).re
    (∀ τ ∈ J, LinearMap.det (F τ).toLinearEquiv.toLinearMap = 1) →
    (∀ τ ∈ J, HasDerivAt (fun t => (F t).toContinuousLinearMap) (F' τ) τ) →
    (∀ τ ∈ J, HasDerivAt center (center' τ) τ) →
    (∀ τ ∈ J, ∀ k, HasDerivAt (fun t => v t k) (v' τ k) τ) →
    (∀ τ ∈ J, (∀ i j, |F τ (basis j) i| ≤ M) ∧ scale ^ 3 * (∑ k ∈ O, ‖v τ k‖ ^ 2) ≤ B ^ 2) →
    IntervalIntegrable L volume A Z →
    (∀ τ ∈ J, |(∫ t in A..τ, L t).re| ≤ b / 8) → b ≤ (Y A).re →
    ((∀ τ ∈ J, b / 2 ≤ (Y τ).re) ∧
      (ν * (Z - A) / (9 * (12 * M * B) ^ 2 / (ρ ^ 2 * (b / 2) ^ 2))) * scale⁻¹ ≤
        (dissipationMeasure T ν a u (Ioc r s)).toReal) ∨
      ∃ t ∈ Ioc r s, (Y (normalizedTime scale origin t)).re = b / 2 ∧
        (∀ τ ∈ Ico A (normalizedTime scale origin t), b / 2 < (Y τ).re) ∧
        ∃ t₁ ∈ Ioc r t, run (normalizedTime scale origin t₁) = 3 * b / 8 ∧
          (∀ τ ∈ Ico A (normalizedTime scale origin t₁), run τ < 3 * b / 8) ∧
          (ν * (3 * b / 8) / Real.sqrt (360 * R * (12 * M * B) ^ 2)) * scale⁻¹ ≤
            (dissipationMeasure T ν a u (Ioc r t₁)).toReal ∧
          ∀ C > (0 : ℝ), ∃ G : Lp PhysicalPeriodicSource 2 (volume.restrict (Ioc r t₁)),
            let Fphys (t : ℝ) := normalizedFourierSourceAt hu zero_lt_one 0 t
            let D := (C / Real.sqrt ν) * (3 * b / 8) /
              (Real.sqrt (normalizedTime scale origin t₁ - A) * Real.sqrt (360 * R * (12 * M * B) ^ 2))
            ‖G‖ = C / Real.sqrt ν ∧ IntegrableOn (fun t => ⟪G t, Fphys t⟫_ℂ) (Ioc r t₁) ∧
              D ≤ ‖∫ t in Ioc r t₁, ⟪G t, Fphys t⟫_ℂ‖ ∧
              ∃ K : Finset OwnershipInteractionPacketIndex, D ^ 2 / 2 ≤
                ∑ z ∈ K, ‖∫ t in Ioc r t₁,
                  ⟪(((C / Real.sqrt ν : ℝ) : ℂ) • ownershipInteractionPacketAtom (r := r) (s := t₁) z) t,
                    Fphys t⟫_ℂ‖ ^ 2 := by
  intro A Z J uτ c q q' Y L W run hdet hF hcenter hv hprofile hL hallow hstart
  have hAZ : A ≤ Z := normalizedTime_monotone scale origin hrs
  have htime : MapsTo (physicalTime scale origin) J (Ico 0 T) :=
    fun _ ht => physicalTime_mem_Ico hscale.ne' hr hs ht
  have hclock : MapsTo (physicalTime scale origin) J (Icc 0 s) := by
    intro τ hτ
    exact ⟨(htime hτ).1, ((physicalTime_monotone scale origin hτ.2).trans_eq
      (physicalTime_normalizedTime hscale.ne' origin s))⟩
  have hq (k : WaveVector) : ContinuousOn (fun t => q t k) J := by
    intro τ hτ
    exact (hasDerivWithinAt_affineBandTest (hF τ hτ).hasDerivWithinAt (hcenter τ hτ).hasDerivWithinAt
      (fun m => (hv τ hτ m).hasDerivWithinAt) k).continuousWithinAt
  have hc₀ (k : WaveVector) := hu.continuousOn_velocityFourierCoeff hs k
  have htimeCont : ContinuousOn (physicalTime scale origin) J :=
    fun τ _ => (physicalTime_hasDerivAt scale origin τ).continuousAt.continuousWithinAt
  have hc (k : WaveVector) : ContinuousOn (fun t => c t k) J :=
    (hc₀ k).comp htimeCont hclock
  have hY : ContinuousOn Y J := by
    have heq (t : ℝ) (ht : t ∈ J) : Y t = (scale : ℂ) ^ 2 * periodicBandPairing O (q t) (c t) :=
      periodicBandPairing_affineBandModeIntegral hscale (center t) (F t) (hdet t ht)
        (hu.smoothPeriodicSolenoidal_slice (htime ht)) O (v t)
    exact (continuousOn_const.mul (continuousOn_periodicBandPairing O (fun k _ => hq k) (fun k _ => hc k))).congr heq
  have hdec := uniformFourierDecayOn_of_smooth_periodic_prefix hu.velocitySmooth hu.velocityPeriodic hs
  have hW : ContinuousOn W J := by
    apply continuousOn_periodicBandPairing O (fun k _ => hq k)
    intro k _
    simp only [fullProjectedConvection_eq_leray]
    exact (smooth_lerayMode k).continuous.comp_continuousOn
      ((continuousOn_fullConvection hdec hdec hc₀ hc₀ k).comp htimeCont hclock)
  by_cases hres : ∀ τ ∈ J, b / 2 ≤ (Y τ).re
  · refine Or.inl ⟨hres, ?_⟩
    apply hu.root_payment_of_affineBand_residence hν hscale hr hrs hs a hρ hM hB
      (show 0 < b / 2 by positivity) O hbandLo F center v
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := A) (b := Z))] with τ hτ
    obtain ⟨hFrame, hprofile⟩ := hprofile τ (Ioc_subset_Icc_self hτ)
    exact ⟨hdet τ (Ioc_subset_Icc_self hτ), hFrame, hprofile,
      (hres τ (Ioc_subset_Icc_self hτ)).trans (Complex.re_le_norm (Y τ))⟩
  push Not at hres
  obtain ⟨z, hz, hdrop⟩ := hres
  obtain ⟨q₀, hq₀, hlevel, hearly⟩ := exists_first_crossing hz.1
    ((Complex.continuous_re.comp_continuousOn hY).neg.mono (Icc_subset_Icc_right hz.2))
    (show -(Y A).re < -(b / 2) by linarith) (show -(b / 2) ≤ -(Y z).re by linarith)
  have hqZ : q₀ ≤ Z := hq₀.2.trans hz.2
  have hI : uIcc A q₀ ⊆ J := by rw [uIcc_of_le hq₀.1.le]; exact Icc_subset_Icc_right hqZ
  have hLi : IntervalIntegrable L volume A q₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hq₀.1.le).mpr
      (((intervalIntegrable_iff_integrableOn_Icc_of_le hAZ).mp hL).mono_set (Icc_subset_Icc_right hqZ))
  have hWi := (hW.mono hI).intervalIntegrable (μ := volume)
  have hder (t : ℝ) (ht : t ∈ Ioo (min A q₀) (max A q₀)) :
      HasDerivWithinAt Y (L t - W t) (Ioi t) t := by
    rw [min_eq_left hq₀.1.le, max_eq_right hq₀.1.le] at ht
    have htZ := ht.2.trans_le hqZ
    have htJ : t ∈ J := ⟨ht.1.le, htZ.le⟩
    have hsub : Icc t Z ⊆ J := Icc_subset_Icc_left ht.1.le
    have h := hu.hasDerivWithinAt_affineBandMode_pairing hν hscale (left_mem_Icc.mpr htZ.le)
      (fun x hx => hx.1) (htime.mono_left hsub) F center (fun x hx => hdet x (hsub hx))
      (hF t htJ).hasDerivWithinAt (hcenter t htJ).hasDerivWithinAt O v (v' t)
      (fun k => (hv t htJ k).hasDerivWithinAt)
    have hset : Icc t Z =ᶠ[𝓝 t] Ici t := by
      filter_upwards [Iio_mem_nhds htZ] with x hx
      exact propext (and_iff_left hx.le)
    exact (h.congr_set hset).mono Ioi_subset_Ici_self
  have hbalance := intervalIntegral.integral_eq_sub_of_hasDeriv_right (hY.mono hI) hder (hLi.sub hWi)
  rw [intervalIntegral.integral_sub hLi hWi] at hbalance
  have hreal := congrArg Complex.re hbalance
  simp only [Complex.sub_re] at hreal
  have hlevel' : (Y q₀).re = b / 2 := neg_injective hlevel
  have hcharge' : 3 * b / 8 ≤ run q₀ := by
    change 3 * b / 8 ≤ (∫ t in A..q₀, W t).re
    linarith only [hreal, hlevel', hstart, (abs_le.mp (hallow q₀ ⟨hq₀.1.le, hqZ⟩)).1]
  have hrun : ContinuousOn run (Icc A q₀) := by
    have h := intervalIntegral.continuousOn_primitive_interval' hWi (left_mem_uIcc : A ∈ uIcc A q₀)
    rw [uIcc_of_le hq₀.1.le] at h
    exact Complex.continuous_re.comp_continuousOn h
  obtain ⟨q₁, hq₁, hcharge, hbefore⟩ := exists_first_crossing hq₀.1.le hrun
    (show run A < 3 * b / 8 by simp only [run, intervalIntegral.integral_same, Complex.zero_re]; positivity) hcharge'
  have hphysical (τ : ℝ) : normalizedTime scale origin (physicalTime scale origin τ) = τ := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [hscale.ne']
    ring
  have hafter (τ : ℝ) (hτ : A < τ) : r < physicalTime scale origin τ := by
    by_contra! h
    exact hτ.not_ge ((hphysical τ).symm.trans_le (normalizedTime_monotone scale origin h))
  let t := physicalTime scale origin q₀
  have hqtime : normalizedTime scale origin t = q₀ := hphysical q₀
  have hts : t ≤ s := (physicalTime_monotone scale origin hqZ).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)
  refine Or.inr ⟨t, ⟨hafter q₀ hq₀.1, hts⟩, by rw [hqtime]; exact hlevel', ?_, ?_⟩
  · rw [hqtime]
    exact fun z hz => neg_lt_neg_iff.mp (hearly z hz)
  · let t₁ := physicalTime scale origin q₁
    have h₁time : normalizedTime scale origin t₁ = q₁ := hphysical q₁
    have ht₁ : r < t₁ := hafter q₁ hq₁.1
    have h₁t : t₁ ≤ t := physicalTime_monotone scale origin hq₁.2
    have ht₁J : Icc A (normalizedTime scale origin t₁) ⊆ J := by
      rw [h₁time]
      exact Icc_subset_Icc_right (hq₁.2.trans hqZ)
    have hchargeNorm : 3 * b / 8 ≤ ‖∫ τ in Ioc A (normalizedTime scale origin t₁), W τ‖ := by
      rw [h₁time, ← intervalIntegral.integral_of_le hq₁.1.le]
      exact hcharge.ge.trans (Complex.re_le_norm _)
    have ht₁T : t₁ < T := (h₁t.trans hts).trans_lt hs
    refine ⟨t₁, ⟨ht₁, h₁t⟩, by rw [h₁time]; exact hcharge, by rw [h₁time]; exact hbefore, ?_, ?_⟩
    · apply hu.root_payment_of_affineBand_charge hν hmean hscale hr ht₁.le ht₁T a hR hM hB O hO hband F center v
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := A) (b := normalizedTime scale origin t₁))] with τ hτ
        exact hprofile τ (ht₁J (Ioc_subset_Icc_self hτ))
      · exact (hW.mono ht₁J).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      · exact hchargeNorm
    · intro C hC
      have hprofile₁ (τ : ℝ) (hτ : τ ∈ Icc A (normalizedTime scale origin t₁)) :
          (∀ k ∈ O, waveDot k (q τ k) = 0) ∧
            scale ^ 3 * (∑ k ∈ O, ‖q τ k‖ ^ 2) ≤ (12 * M * B) ^ 2 := by
        obtain ⟨hFτ, hvτ⟩ := hprofile τ (ht₁J hτ)
        exact ⟨fun k _ => waveDot_affineBandTest _ _ _ k,
          affineBandTest_profile_bound hscale hM.le _ _ _ O hFτ hvτ⟩
      obtain ⟨G, hG, hpair, hchargeG⟩ := hu.exists_ownership_normalized_fullConvectionTest hν hmean hscale
        hr ht₁ ht₁T hR.le (show 0 < 3 * b / 8 by positivity) hC O hO q hband
        (fun k _ => (hq k).mono ht₁J) hprofile₁ (by simpa only [W, periodicBandPairing_eq_inner] using hchargeNorm)
      refine ⟨G, hG, hpair, hchargeG, ?_⟩
      have hspan : 0 < normalizedTime scale origin t₁ - A := by
        rw [h₁time]
        exact sub_pos.mpr hq₁.1
      have hfloor : 0 < (C / Real.sqrt ν) * (3 * b / 8) /
          (Real.sqrt (normalizedTime scale origin t₁ - A) * Real.sqrt (360 * R * (12 * M * B) ^ 2)) := by
        positivity
      obtain ⟨K, hK⟩ := hu.exists_finite_ownership_interaction_packet_charge hr ht₁ ht₁T G hG
        (hfloor.trans_le hchargeG)
      exact ⟨K, (div_le_div_of_nonneg_right (pow_le_pow_left₀ hfloor.le hchargeG 2) (by norm_num)).trans hK⟩

end NavierStokes
