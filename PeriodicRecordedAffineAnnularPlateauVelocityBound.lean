import PeriodicRecordedAffineAnnularVelocityShellPayment
import PeriodicAffineCellEnergyPairing
import PeriodicRecordedAffineAnnularEnergyCapAlternative
import AffineCutoffShellDetector

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private theorem sqrt_integral_weighted_frame_norm_sq_le
    (F : Space ≃L[ℝ] Space) {E A : ℝ} (hE : 0 ≤ E) (hA : 0 ≤ A)
    (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    {Ψ : Space → Space} (hI : Integrable (fun x => ‖Ψ x‖ ^ 2))
    {a : Space → ℝ} (ha : Continuous a) (hac : HasCompactSupport a) (haCap : ∀ x, |a x| ≤ A)
    (hΨ : Continuous Ψ) :
    Real.sqrt (∫ x, ‖a x • F (Ψ x)‖ ^ 2) ≤ A * E * Real.sqrt (∫ x, ‖Ψ x‖ ^ 2) := by
  let Φ (x : Space) := a x • F (Ψ x)
  have hΦc : HasCompactSupport Φ := hac.smul_right
  have hΦ : Continuous Φ := ha.smul (F.continuous.comp hΨ)
  have hSqc : HasCompactSupport (fun x => ‖Φ x‖ ^ 2) :=
    hΦc.comp_left (g := fun v => ‖v‖ ^ (2 : ℕ)) (by simp)
  have hΦi : Integrable (fun x : Space => ‖Φ x‖ ^ 2) := (hΦ.norm.pow 2).integrable_of_hasCompactSupport hSqc
  have hPoint (x : Space) : ‖Φ x‖ ^ 2 ≤ (A * E) ^ 2 * ‖Ψ x‖ ^ 2 := by
    have h := (F.toContinuousLinearMap.le_of_opNorm_le hF) (Ψ x)
    have hCap : ‖Φ x‖ ≤ A * E * ‖Ψ x‖ := by
      change ‖a x • F (Ψ x)‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul (haCap x) h (norm_nonneg _) hA
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hCap 2
  have hSq := integral_mono hΦi (hI.const_mul ((A * E) ^ 2)) hPoint
  rw [integral_const_mul] at hSq
  refine (Real.sqrt_le_sqrt hSq).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hA hE)]

private theorem cellEnergy_directional_slice_le_gradient
    {v : Space → Space} (hv : ContDiff ℝ ∞ v) (cell : Space) (i : Fin 3) :
    cellEnergy cell (fun x => fderiv ℝ v x (basis i)) ≤ cellIntegral cell (gradientSquared v) := by
  let d (x : Space) := fderiv ℝ v x (basis i)
  have hd : Continuous d := ((hv.continuous_fderiv (by simp))).clm_apply continuous_const
  have hG : Continuous (gradientSquared v) := by
    unfold gradientSquared coordinateDerivative
    apply continuous_finset_sum
    intro k _
    apply continuous_finset_sum
    intro j _
    exact (((smooth_velocity_component hv k).continuous_fderiv (by simp)).clm_apply continuous_const).pow 2
  apply integral_mono (cell_integrable (smooth_squaredSpeed.continuous.comp hd) cell) (cell_integrable hG cell)
  intro x
  change (∑ k : Fin 3, (d x k) ^ 2) ≤ _
  unfold gradientSquared
  apply Finset.sum_le_sum
  intro k _
  have hComp : d x k = coordinateDerivative i (fun y => v y k) x := by
    let P : Space →L[ℝ] ℝ := ContinuousLinearMap.proj k
    have h := (P.hasFDerivAt.comp x ((hv.differentiable (by simp) x).hasFDerivAt)).fderiv
    exact congrArg (fun L : Space →L[ℝ] ℝ => L (basis i)) h.symm
  rw [hComp]
  exact Finset.single_le_sum (f := fun j : Fin 3 => (coordinateDerivative j (fun y => v y k) x) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem cellEnergy_periodicTerminalAnnularVelocity_le_gradient_floor
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    (O : Finset WaveVector) (hO : ∀ k, -k ∈ O ↔ k ∈ O)
    (cell : Space) {L : ℝ} (hL : 0 < L) (hFloor : ∀ k ∈ O, L ≤ frequencyMagnitude k) :
    cellEnergy cell (periodicTerminalAnnularVelocity O w) ≤
      cellIntegral cell (gradientSquared w) / L ^ 2 := by
  apply (le_div_iff₀ (pow_pos hL 2)).mpr
  rw [cellEnergy_periodicTerminalAnnularVelocity_eq_sum_modeEnergy hw cell O hO, Finset.sum_mul]
  calc
    _ ≤ ∑ k ∈ O, frequencyMagnitude k ^ 2 * velocityModeEnergy w k := by
      apply Finset.sum_le_sum
      intro k hk
      rw [mul_comm (velocityModeEnergy w k)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hL.le (hFloor k hk) 2)
        (velocityModeEnergy_nonneg w k)
    _ ≤ _ := by
      have hG := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 cell
      exact (hG.summable.sum_le_tsum O (fun k _ => mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg _ _))).trans_eq hG.tsum_eq

private theorem dotVelocity_scale_right (b : ℝ) (v w : Space) :
    dotVelocity v (b • w) = b * dotVelocity v w := by
  simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem dotVelocity_transpose_on_right (F : Space ≃L[ℝ] Space) (v w : Space) :
    dotVelocity v (spatialTranspose F.toContinuousLinearMap w) = dotVelocity (F v) w := by
  have hSwap (x y : Space) : dotVelocity x y = dotVelocity y x := by simp only [dotVelocity, mul_comm]
  rw [hSwap v, dotVelocity_spatialTranspose, hSwap w]
  rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4400000 in
/-- The velocity part of the actual plateau shell is paid by the original
    gradient. Only the represented test's L² norm enters the one-cell bound. -/
theorem abs_annularPlateauShellVelocity_work_le_cellGradient
    {a lo ν E A B : ℝ} (ha : 0 < a) (hlo : 0 < lo) (hν : 0 ≤ ν)
    (hE : 0 ≤ E) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (F : Space ≃L[ℝ] Space) (hF : ‖F.toContinuousLinearMap‖ ≤ E)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) (center corner cell : Space)
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector)
    (hO : ∀ k, -k ∈ O ↔ k ∈ O) (hFloor : ∀ k ∈ O, lo * a ≤ frequencyMagnitude k)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hCell : tsupport χ ⊆ affinePosition a center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (low Ψ : Space → Space) (hlow : Continuous low) (hΨ : Continuous Ψ)
    (hΨ₂ : Integrable (fun x => ‖Ψ x‖ ^ 2))
    (hDiff : ∀ x, |fderiv ℝ χ x (low x) - ν * metricCutoffLaplacian F χ x| ≤ A)
    (hDeriv : ∀ (i : Fin 3) x, |fderiv ℝ χ x (F.symm (basis i))| ≤ B)
    (W : Velocity) (t : ℝ)
    (hW : ∀ x, W (x, t) = a⁻¹ • spatialTranspose F.toContinuousLinearMap
      (periodicTerminalAnnularVelocity O w (affinePosition a center F x))) :
    |∫ x, dotVelocity (Ψ x) (fderiv ℝ χ x (low x) • W (x, t) -
        ν • affineDiffusionCutoffError F χ W (x, t))| ≤
      (3 * E * (A / lo + 6 * ν * B) / Real.sqrt a) *
        Real.sqrt (∫ x, ‖Ψ x‖ ^ 2) * Real.sqrt (cellIntegral cell (gradientSquared w)) := by
  let v := periodicTerminalAnnularVelocity O w
  let pos := affinePosition a center F
  let d (i : Fin 3) (x : Space) := fderiv ℝ v x (basis i)
  let G := cellIntegral cell (gradientSquared w)
  let N := Real.sqrt (∫ x, ‖Ψ x‖ ^ 2)
  let c (x : Space) := fderiv ℝ χ x (low x) - ν * metricCutoffLaplacian F χ x
  let b (i : Fin 3) (x : Space) := fderiv ℝ χ x (F.symm (basis i))
  have hv : ContDiff ℝ ∞ v := (smoothPeriodicSolenoidal_periodicTerminalAnnularVelocity hw O).1
  have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  have hDc (i : Fin 3) : Continuous (d i) := (hv.continuous_fderiv (by simp)).clm_apply continuous_const
  have hGCell : cellIntegral corner (gradientSquared w) = G :=
    (frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 corner).tsum_eq.symm.trans
      (frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 cell).tsum_eq
  have hGd (i : Fin 3) : cellEnergy corner (d i) ≤ G :=
    ((cellEnergy_directional_slice_le_gradient hv corner i).trans
      (cellIntegral_gradientSquared_periodicTerminalAnnularVelocity_le hw O hO corner)).trans_eq hGCell
  have hGv : cellEnergy corner v ≤ G / (lo * a) ^ 2 := by
    rw [← hGCell]
    exact cellEnergy_periodicTerminalAnnularVelocity_le_gradient_floor hw O hO corner (mul_pos hlo ha) hFloor
  have hD (x : Space) (i : Fin 3) :
      spatialFDeriv W (x, t) (F.symm (basis i)) =
        a⁻¹ ^ 2 • spatialTranspose F.toContinuousLinearMap (d i (pos x)) := by
    let L : Space →L[ℝ] Space := a⁻¹ • F.toContinuousLinearMap
    let T := spatialTranspose F.toContinuousLinearMap
    have hpos : HasFDerivAt pos L x := L.hasFDerivAt.add_const center
    have hp : HasFDerivAt (fun y => a⁻¹ • T (v (pos y)))
        (a⁻¹ • T.comp ((fderiv ℝ v (pos x)).comp L)) x :=
      (T.hasFDerivAt.comp x
        ((hv.differentiable (by simp) (pos x)).hasFDerivAt.comp x hpos)).const_smul a⁻¹
    have hEq : (fun x => W (x, t)) = fun x => a⁻¹ • T (v (pos x)) := funext hW
    change fderiv ℝ (fun y => W (y, t)) x (F.symm (basis i)) = _
    rw [hEq, hp.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply, L,
      ContinuousLinearEquiv.coe_coe, F.apply_symm_apply, map_smul, smul_smul, pow_two, T, d]
  have hGradχ := hχ.continuous_fderiv (by simp)
  have hc : Continuous c :=
    (hGradχ.clm_apply hlow).sub ((cutoffShell_metricLaplacian_contDiff F hχ).continuous.const_mul ν)
  have hb (i : Fin 3) : Continuous (b i) := hGradχ.clm_apply continuous_const
  have hcSupp : tsupport c ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [c, fderiv_of_notMem_tsupport ℝ hn, cutoffShell_metricLaplacian_off_support F hn])
  have hbSupp (i : Fin 3) : tsupport (b i) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [b, fderiv_of_notMem_tsupport ℝ hn])
  have hWeighted {k : Space → ℝ} (hk : tsupport k ⊆ tsupport χ) :
      tsupport (fun x => k x • F (Ψ x)) ⊆ tsupport χ := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport (fun hh => hn (hk hh))])
  let U := ∫ x, dotVelocity (c x • F (Ψ x)) (v (pos x))
  let J (i : Fin 3) := ∫ x, dotVelocity (b i x • F (Ψ x)) (d i (pos x))
  have hU : |U| ≤ 3 * (Real.sqrt (a ^ 3) * Real.sqrt (G / (lo * a) ^ 2) * (A * E * N)) := by
    refine (abs_integral_affinePosition_dotVelocity_le_cellEnergy ha F hdet center corner
      (hc.smul (F.continuous.comp hΨ)) hv.continuous ((hWeighted hcSupp).trans hCell)).trans ?_
    have hL := sqrt_integral_weighted_frame_norm_sq_le F hE hA hF hΨ₂ hc
      (hχc.of_isClosed_subset (isClosed_tsupport _) hcSupp) hDiff hΨ
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hGv) (Real.sqrt_nonneg _)) hL
      (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
  have hJ (i : Fin 3) : |J i| ≤ 3 * (Real.sqrt (a ^ 3) * Real.sqrt G * (B * E * N)) := by
    refine (abs_integral_affinePosition_dotVelocity_le_cellEnergy ha F hdet center corner
      ((hb i).smul (F.continuous.comp hΨ)) (hDc i) ((hWeighted (hbSupp i)).trans hCell)).trans ?_
    have hL := sqrt_integral_weighted_frame_norm_sq_le F hE hB hF hΨ₂ (hb i)
      (hχc.of_isClosed_subset (isClosed_tsupport _) (hbSupp i)) (hDeriv i) hΨ
    exact mul_le_mul_of_nonneg_left (mul_le_mul
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hGd i)) (Real.sqrt_nonneg _)) hL
      (Real.sqrt_nonneg _) (by positivity)) (by norm_num)
  have hPos : Continuous pos :=
    ((F.continuous.const_smul a⁻¹).add continuous_const)
  have hIntU : Integrable (fun x => dotVelocity (c x • F (Ψ x)) (v (pos x))) :=
    integrable_dotVelocity_of_hasCompactSupport_left (hc.smul (F.continuous.comp hΨ))
      (hv.continuous.comp hPos) (hχc.of_isClosed_subset (isClosed_tsupport _) (hWeighted hcSupp))
  have hIntJ (i : Fin 3) : Integrable (fun x => dotVelocity (b i x • F (Ψ x)) (d i (pos x))) :=
    integrable_dotVelocity_of_hasCompactSupport_left ((hb i).smul (F.continuous.comp hΨ))
      ((hDc i).comp hPos) (hχc.of_isClosed_subset (isClosed_tsupport _) (hWeighted (hbSupp i)))
  have hPoint (x : Space) :
      dotVelocity (Ψ x) (fderiv ℝ χ x (low x) • W (x, t) - ν • affineDiffusionCutoffError F χ W (x, t)) =
        a⁻¹ * dotVelocity (c x • F (Ψ x)) (v (pos x)) -
          (2 * ν * a⁻¹ ^ 2) * ∑ i : Fin 3, dotVelocity (b i x • F (Ψ x)) (d i (pos x)) := by
    have hForce : fderiv ℝ χ x (low x) • W (x, t) - ν • affineDiffusionCutoffError F χ W (x, t) =
        c x • W (x, t) - (2 * ν) • ∑ i : Fin 3, b i x • spatialFDeriv W (x, t) (F.symm (basis i)) := by
      simp only [affineDiffusionCutoffError, c, b, smul_add, smul_smul, sub_smul, mul_comm ν]
      abel
    rw [hForce, hW]
    simp_rw [hD]
    have hsub (v x y : Space) : dotVelocity v (x - y) = dotVelocity v x - dotVelocity v y := by
      simp only [dotVelocity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    have hsum (v : Space) (f : Fin 3 → Space) : dotVelocity v (∑ i, f i) = ∑ i, dotVelocity v (f i) := by
      simp only [dotVelocity, Finset.sum_apply, Finset.mul_sum]
      exact Finset.sum_comm
    have hscale (z : ℝ) (v w : Space) : dotVelocity (z • v) w = z * dotVelocity v w := by
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    simp only [hsub, dotVelocity_scale_right, hsum, dotVelocity_transpose_on_right, hscale, Finset.mul_sum]
    congr 1
    · ring
    · apply Finset.sum_congr rfl
      intro i _
      ring
  have hEq : (∫ x, dotVelocity (Ψ x) (fderiv ℝ χ x (low x) • W (x, t) -
      ν • affineDiffusionCutoffError F χ W (x, t))) =
      a⁻¹ * U - (2 * ν * a⁻¹ ^ 2) * ∑ i, J i := by
    simp_rw [hPoint]
    rw [integral_sub (hIntU.const_mul _) ((integrable_finset_sum _ (fun i _ => hIntJ i)).const_mul _),
      integral_const_mul, integral_const_mul, integral_finset_sum _ (fun i _ => hIntJ i)]
  rw [hEq]
  have hAInv : 0 ≤ a⁻¹ := inv_nonneg.mpr ha.le
  have hK : 0 ≤ 2 * ν * a⁻¹ ^ 2 := by positivity
  calc
    _ ≤ a⁻¹ * |U| + (2 * ν * a⁻¹ ^ 2) * (∑ i, |J i|) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hAInv, abs_mul, abs_of_nonneg hK]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hK)
    _ ≤ a⁻¹ * (3 * (Real.sqrt (a ^ 3) * Real.sqrt (G / (lo * a) ^ 2) * (A * E * N))) +
        (2 * ν * a⁻¹ ^ 2) * ∑ _i : Fin 3, (3 * (Real.sqrt (a ^ 3) * Real.sqrt G * (B * E * N))) :=
      add_le_add (mul_le_mul_of_nonneg_left hU hAInv)
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hJ i) hK)
    _ = _ := by
      have ha' := Real.sqrt_pos.2 ha
      have hsqrt : Real.sqrt (a ^ 3) = a * Real.sqrt a := by
        rw [show a ^ 3 = a ^ 2 * a by ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ha.le]
      rw [hsqrt, Real.sqrt_div hG, Real.sqrt_sq (mul_nonneg hlo.le ha.le)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = (3 * E * (A / lo + 6 * ν * B) / Real.sqrt a) * N * Real.sqrt G
      have hRatio : Real.sqrt a / a = 1 / Real.sqrt a := by
        apply (div_eq_div_iff ha.ne' ha'.ne').mpr
        rw [← sq, Real.sq_sqrt ha.le, one_mul]
      calc
        _ = (3 * E * (A / lo + 6 * ν * B)) * (Real.sqrt a / a) * N * Real.sqrt G := by
          field_simp [ha.ne', hlo.ne']
          ring
        _ = _ := by rw [hRatio]; ring

#print axioms abs_annularPlateauShellVelocity_work_le_cellGradient

end NavierStokes
