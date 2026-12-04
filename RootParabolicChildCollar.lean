import RootParabolicMaskTransport

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

private theorem rootParabolic_frame_adjoint_inverse (A : V ≃L[ℝ] V) (x : V) :
    A.toContinuousLinearMap.adjoint (A.symm.toContinuousLinearMap.adjoint x) = x := by
  have h : A.symm.toContinuousLinearMap.comp A.toContinuousLinearMap = ContinuousLinearMap.id ℝ V := by
    apply ContinuousLinearMap.ext
    intro y
    exact A.symm_apply_apply y
  have h' : A.toContinuousLinearMap.adjoint.comp A.symm.toContinuousLinearMap.adjoint =
      ContinuousLinearMap.id ℝ V := by
    rw [← ContinuousLinearMap.adjoint_comp, h, ContinuousLinearMap.adjoint_id]
  exact DFunLike.congr_fun h' x

/-- The inverse frequency map for one prescribed root band. -/
noncomputable def rootParabolicChildFrequency (q : ℝ) (A : V ≃L[ℝ] V) (ξ : V) : V :=
  q • A.toContinuousLinearMap.adjoint ξ

theorem rootParabolicChildFrequency_transport (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V) (ξ : V) :
    rootParabolicChildFrequency q A (A.symm.toContinuousLinearMap.adjoint (q⁻¹ • ξ)) = ξ := by
  rw [rootParabolicChildFrequency, rootParabolic_frame_adjoint_inverse, smul_smul,
    mul_inv_cancel₀ hq.ne', one_smul]

/-- The inverse phase map retains both the actual spatial offset and the
    dual action of the relative frame. -/
noncomputable def rootParabolicChildPhase (q : ℝ) (A : V ≃L[ℝ] V) (b : V) (z : V × V) : V × V :=
  (q⁻¹ • A.symm (z.1 - b), rootParabolicChildFrequency q A z.2)

theorem continuous_rootParabolicChildPhase (q : ℝ) (A : V ≃L[ℝ] V) (b : V) :
    Continuous (rootParabolicChildPhase q A b) := by
  exact ((A.symm.continuous.comp (continuous_fst.sub continuous_const)).const_smul _).prodMk
    ((A.toContinuousLinearMap.adjoint.continuous.comp continuous_snd).const_smul _)

theorem rootParabolicChildPhase_transport (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V) (b : V)
    (z : V × V) :
    rootParabolicChildPhase q A b
      ((transportedPhase A ∘ (rootPhaseTranslation (A.symm b) ∘ rootPhaseDilation q)) z) = z := by
  apply Prod.ext
  · change q⁻¹ • A.symm (A (q • z.1 + A.symm b) - b) = z.1
    rw [A.map_add, A.apply_symm_apply, add_sub_cancel_right, A.symm_apply_apply, smul_smul,
      inv_mul_cancel₀ hq.ne', one_smul]
  · exact rootParabolicChildFrequency_transport q hq A z.2

/-- Pull a prescribed root window back to the child chart while keeping
    its squared `L²` mass. -/
noncomputable def rootParabolicChildWindow
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V) (ψ : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  transportedWindow A.symm (rootSchwartzDilation q⁻¹ (inv_pos.mpr hq) ψ)

theorem rootParabolicChildWindow_normalized
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1) :
    (∫⁻ x : V, ‖rootParabolicChildWindow q hq A ψ x‖ₑ ^ (2 : ℕ)) = 1 :=
  transportedWindow_normalized _ ((lintegral_sq_rootSchwartzDilation q⁻¹ (inv_pos.mpr hq) ψ).trans hψ)
    A.symm (affine_frame_det_symm_eq_one A hdet)

theorem rootParabolicChildWindow_transport
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V) (ψ : 𝓢(V, ℂ)) :
    rootSchwartzDilation q hq (transportedWindow A (rootParabolicChildWindow q hq A ψ)) = ψ := by
  have hamp : (Real.sqrt (q ^ 3) : ℂ) * (Real.sqrt ((q⁻¹) ^ 3) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, inv_pow, Real.sqrt_inv, mul_inv_cancel₀ (Real.sqrt_pos.2 (pow_pos hq _)).ne',
      Complex.ofReal_one]
  ext x
  rw [rootSchwartzDilation_apply]
  change (Real.sqrt (q ^ 3) : ℂ) • rootSchwartzDilation q⁻¹ (inv_pos.mpr hq) ψ (A.symm (A (q • x))) = ψ x
  rw [A.symm_apply_apply, rootSchwartzDilation_apply, smul_smul, smul_smul, inv_mul_cancel₀ hq.ne',
    one_smul, hamp, one_smul]

/-- The child data for a prescribed root collar are obtained by inverse
    transport of each actual band, window and mask. -/
theorem finiteRootVelocity_rootParabolic_of_prescribed_root_collar {ι : Type*} (S : Finset ι)
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (pRoot : ι → V → ℝ) (hpRoot : ∀ j, Measurable (pRoot j)) (hbRoot : ∀ j ξ, |pRoot j ξ| ≤ 1)
    (ψRoot : ι → 𝓢(V, ℂ)) (hψRoot : ∀ j, (∫⁻ y : V, ‖ψRoot j y‖ₑ ^ (2 : ℕ)) = 1)
    (aRoot : ι → V × V → ℝ) (haRoot : ∀ j, Measurable (aRoot j)) (habRoot : ∀ j z, |aRoot j z| ≤ 1)
    (amp : ℂ) (D : C³ →L[ℂ] C³) (u : Packet) :
    let p (j : ι) := pRoot j ∘ rootParabolicChildFrequency q A
    let hp (j : ι) : Measurable (p j) :=
      (hpRoot j).comp (A.toContinuousLinearMap.adjoint.continuous.const_smul q).measurable
    let ψ := fun j => rootParabolicChildWindow q hq A (ψRoot j)
    let hψ := fun j => rootParabolicChildWindow_normalized q hq A hdet (ψRoot j) (hψRoot j)
    let a (j : ι) := aRoot j ∘ rootParabolicChildPhase q A b
    let ha (j : ι) : Measurable (a j) := (haRoot j).comp (continuous_rootParabolicChildPhase q A b).measurable
    let U := rootParabolicSignalTransport q hq A hdet b
    let L := (amp / (Real.sqrt (q ^ 3) : ℂ)) • D
    finiteRootVelocity S pRoot hpRoot hbRoot ψRoot hψRoot aRoot haRoot habRoot
        (L.compLpL 2 vol (rootVectorSignalTransport U u)) =
      L.compLpL 2 vol (rootVectorSignalTransport U
        (finiteRootVelocity S p hp (fun j _ => hbRoot j _) ψ hψ a ha (fun j _ => habRoot j _) u)) := by
  intro p hp ψ hψ a ha U L
  refine finiteRootVelocity_rootParabolic_of_matched_data S q hq A hdet b
    p pRoot hp (fun j _ => hbRoot j _) hpRoot hbRoot ψ ψRoot hψ hψRoot a aRoot ha
    (fun j _ => habRoot j _) haRoot habRoot ?_ ?_ ?_ amp D u
  · intro j _ ξ
    exact congrArg (pRoot j) (rootParabolicChildFrequency_transport q hq A ξ).symm
  · intro j _
    exact (rootParabolicChildWindow_transport q hq A (ψRoot j)).symm
  · intro j _
    funext z
    exact congrArg (aRoot j) (rootParabolicChildPhase_transport q hq A b z).symm

end NavierStokes
