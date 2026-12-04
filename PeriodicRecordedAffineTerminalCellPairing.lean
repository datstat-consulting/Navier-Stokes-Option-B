import PeriodicRecordedAffineTerminalSampling
import FourierPacket

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem halfOpenCell_ae_eq_periodicCell (corner : Space) :
    {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} =ᵐ[volume] periodicCell corner := by
  have hz : ∀ᵐ x : Space ∂volume, ∀ i : Fin 3, x i ≠ corner i := by
    rw [volume_pi, ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i (corner i)
  filter_upwards [hz] with x hx
  change (∀ i : Fin 3, x i ∈ Ioc (corner i) (corner i + 1)) = (x ∈ periodicCell corner)
  apply propext
  simp only [mem_Ioc, periodicCell, mem_Icc, Pi.le_def, Pi.one_apply, Pi.add_apply]
  exact ⟨fun h => ⟨fun i => (h i).1.le, fun i => (h i).2⟩,
    fun ⟨hl, hu⟩ i => ⟨lt_of_le_of_ne (hl i) (Ne.symm (hx i)), hu i⟩⟩

/-- Integration of a continuous periodic scalar is independent of the
    origin of the period cell. -/
theorem cellIntegral_periodic_real_eq_origin {f : Space → ℝ} (hf : Continuous f)
    (hper : ∀ x j, f (x + basis j) = f x) (corner : Space) :
    cellIntegral corner f = cellIntegral 0 f := by
  let F (x : Space) := (f x : ℂ)
  have hF (x : Space) (j : Fin 3) : F (x + basis j) = F x := by simp [F, hper x j]
  have hRead (a : Space) : (periodicFourierCoeff F 0).re = cellIntegral a f := by
    let cell : Set Space := {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
    have hsub : cell ⊆ periodicCell a := fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
    have hInt : IntegrableOn F cell :=
      ((Complex.continuous_ofReal.comp hf).continuousOn.integrableOn_compact isCompact_Icc).mono_set hsub
    rw [periodicFourierCoeff_eq_cellIntegral hF 0 a]
    simp only [neg_zero]
    have hOne (x : Space) : modeCharacter 0 x = 1 := by simp [modeCharacter, modePhase_apply]
    simp only [hOne, one_smul]
    change Complex.reCLM (∫ x in cell, F x) = _
    rw [← Complex.reCLM.integral_comp_comm hInt]
    exact setIntegral_congr_set (halfOpenCell_ae_eq_periodicCell a)
  exact (hRead corner).symm.trans (hRead 0)

/-- A Fourier detector's real pairing is the physical dot product on
    any containing unit cell. -/
theorem cellIntegral_realFourierDetector_eq_bandPairing
    {w : Space → Space} (hw : Continuous w) (hper : PeriodicField w)
    (corner : Space) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) :
    cellIntegral corner (fun x => dotVelocity (realFourierPacket D (fun k => conjugateVelocity (v k)) x) (w x)) =
      (periodicBandPairing D v (velocityFourierCoeff w)).re := by
  let detector := realFourierPacket D (fun k => conjugateVelocity (v k))
  have hV := periodic_realFourierPacket D (fun k => conjugateVelocity (v k))
  have hperiodic (x : Space) (j : Fin 3) : dotVelocity (detector (x + basis j)) (w (x + basis j)) =
      dotVelocity (detector x) (w x) := by simp only [detector, hV x j, hper x j]
  change cellIntegral corner (fun x => dotVelocity (detector x) (w x)) = _
  rw [cellIntegral_periodic_real_eq_origin (continuous_dotVelocity (smooth_realFourierPacket _ _).continuous hw)
    hperiodic corner, cellIntegral_realFourierPacket_pair hw hper]
  simp only [conjugateVelocity, periodicBandPairing, Complex.re_sum]
  exact Finset.sum_comm

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5900000 in
/-- A continuous physical slice pairs with the cutoff detector through the
    same determinant-one chart, including after annular preprojection. -/
theorem recordedAffine_cutoffSlicePairing_eq_cellIntegral
    (scale : ℝ) (hscale : 0 < scale) (center : Space) (F : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det F.toLinearEquiv.toLinearMap = 1) (corner : Space)
    (w : Space → Space) (hw : Continuous w)
    (χ : V → ℝ) (hχ : Continuous χ)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition scale center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (U φ : Packet) (Ψ : V → C³) (hΨ : Continuous Ψ)
    (hrep : ∀ᵐ y ∂(volume : Measure V), φ y = Ψ y)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity
      (χ y • (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (w (affinePosition scale center F (chart y)))))) :
    let θ (y : Space) := F (χ (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y)))
    let push (x : Space) := θ (scale • F.symm (x - center))
    ⟪U, φ⟫_ℝ = scale ^ 2 * cellIntegral corner (fun x => dotVelocity (push x) (w x)) := by
  intro θ push
  let pos := affinePosition scale center F
  let cell : Set Space := {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)}
  let value := ∫ y : Space, dotVelocity (θ y) (w (pos y))
  have hθ : Continuous θ :=
    F.continuous.comp ((hχ.comp chart.symm.continuous).smul
      (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)))
  have hPush : Continuous push := hθ.comp (continuous_const.smul
    (F.symm.continuous.comp (continuous_id.sub continuous_const)))
  have hPushPos (y : Space) : push (pos y) = θ y := by
    change θ (scale • F.symm (pos y - center)) = θ y
    simp [pos, affinePosition, smul_smul, hscale.ne']
  have hZero (y : Space) (hy : y ∉ pos ⁻¹' cell) :
      dotVelocity (push (pos y)) (w (pos y)) = 0 := by
    have hχ₀ := image_eq_zero_of_notMem_tsupport (fun h => hy (hCell h))
    rw [hPushPos]
    simp only [θ, hχ₀, zero_smul, map_zero, dotVelocity, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
  have hValue : value = scale ^ 3 * cellIntegral corner (fun x => dotVelocity (push x) (w x)) := by
    calc
      _ = ∫ y in pos ⁻¹' cell, dotVelocity (push (pos y)) (w (pos y)) := by
        rw [setIntegral_eq_integral_of_forall_compl_eq_zero hZero]
        apply integral_congr_ae
        exact Eventually.of_forall fun y => congrArg (fun d => dotVelocity d (w (pos y))) (hPushPos y).symm
      _ = scale ^ 3 * ∫ x in cell, dotVelocity (push x) (w x) :=
        setIntegral_affinePosition hscale center F hdet
          (continuous_dotVelocity hPush hw) (MeasurableSet.univ_pi' fun _ => measurableSet_Ioc)
      _ = _ := congrArg (scale ^ 3 * ·) (setIntegral_congr_set (halfOpenCell_ae_eq_periodicCell corner))
  have hPair : ⟪U, φ⟫_ℝ = scale⁻¹ * value := by
    let field (y : V) := χ y • (scale⁻¹ • spatialTranspose F.toContinuousLinearMap (w (pos (chart y))))
    have hpair := (realField_complexPacket_pairing U φ field Ψ hU hrep).2
    have hchart : MeasurePreserving (chart : V → Space) volume volume :=
      PiLp.volume_preserving_ofLp (Fin 3)
    rw [← hpair, ← integral_const_mul,
      ← hchart.integral_comp chart.toHomeomorph.measurableEmbedding
        (fun y : Space => scale⁻¹ * dotVelocity (θ y) (w (pos y)))]
    apply integral_congr_ae
    refine Eventually.of_forall fun y => ?_
    simp only [field, θ, chart.symm_apply_apply]
    have hcomm (a d : Space) : dotVelocity a d = dotVelocity d a := by simp only [dotVelocity, mul_comm]
    have hsmul (r : ℝ) (a d : Space) : dotVelocity (r • a) d = r * dotVelocity a d := by
      simp only [dotVelocity, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
    rw [hcomm (complexPacketRealVelocity (Ψ y)), hsmul, hsmul, dotVelocity_spatialTranspose,
      F.map_smul, hsmul, hcomm (F _)]
    simp only [ContinuousLinearEquiv.coe_coe]
    ring
  rw [hPair, hValue]
  field_simp [hscale.ne']

/-- The actual cutoff chart pairing is the physical-cell pairing with
    the affine pushforward of the same localized adjoint detector. -/
theorem SolvesOn.recordedAffine_cutoffPairing_eq_cellIntegral
    {T ν origin b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ) (hscale : 0 < (scale : ℝ))
    (hb : physicalTime scale origin b ∈ Ico 0 T)
    (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space)
    (hdet : LinearMap.det (F b).toLinearEquiv.toLinearMap = 1) (corner : Space)
    (χ : V → ℝ) (hχ : Continuous χ)
    (hCell : tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (scale : ℝ) (center b) (F b) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (U φ : Packet) (Ψ : V → C³) (hΨ : Continuous Ψ)
    (hrep : ∀ᵐ y ∂(volume : Measure V), φ y = Ψ y)
    (hU : ∀ᵐ y ∂(volume : Measure V), U y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, b))) :
    let w (x : Space) := u (x, physicalTime scale origin b)
    let θ (y : Space) := (F b) (χ (chart.symm y) • complexPacketRealVelocity (Ψ (chart.symm y)))
    let push (x : Space) := θ ((scale : ℝ) • (F b).symm (x - center b))
    ⟪U, φ⟫_ℝ = (scale : ℝ) ^ 2 * cellIntegral corner (fun x => dotVelocity (push x) (w x)) := by
  exact recordedAffine_cutoffSlicePairing_eq_cellIntegral (scale : ℝ) hscale (center b) (F b) hdet
    corner _ (hu.smoothPeriodicSolenoidal_slice hb).1.continuous χ hχ hCell U φ Ψ hΨ hrep
    (by simpa only [parabolicOneForm_eq, affinePosition] using hU)

#print axioms cellIntegral_realFourierDetector_eq_bandPairing
#print axioms recordedAffine_cutoffSlicePairing_eq_cellIntegral
#print axioms SolvesOn.recordedAffine_cutoffPairing_eq_cellIntegral

end NavierStokes
