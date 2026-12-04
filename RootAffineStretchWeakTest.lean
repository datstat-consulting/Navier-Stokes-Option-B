import RootSignedLedgerWeakMomentum

open Filter MeasureTheory
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable abbrev negThree : Packet →L[ℝ] Packet :=
  @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)

private noncomputable def affineStretchMatrixAction (F : Space ≃L[ℝ] Space) :
    MatrixMap →L[ℝ] (Packet →L[ℝ] Packet) :=
  (affineMatrixLpLift.comp complexAffineOperator).comp
    (((ContinuousLinearMap.compL ℝ Space Space Space).flip
      (spatialTranspose F.symm.toContinuousLinearMap)).comp spatialTranspose)

/-- The weak stretch term acts on the frame derivative through a bounded
    real-linear test determined by the inverse frame, velocity, and probe. -/
noncomputable def rootAffineStretchWeakTest (F : Space ≃L[ℝ] Space) (w z : Packet) :
    MatrixMap →L[ℝ] ℝ :=
  (((realSobolevResidualPairing (F := C³)).flip z).comp negThree).comp
    ((ContinuousLinearMap.apply ℝ Packet w).comp (affineStretchMatrixAction F))

theorem rootAffineStretchWeakTest_apply (F : Space ≃L[ℝ] Space) (w z : Packet) (dF : MatrixMap) :
    rootAffineStretchWeakTest F w z dF =
      (⟪negativeBesselSnapshot 3 (by norm_num) (affineFramePacketStretch F dF w), z⟫_ℂ).re := rfl

/-- A strong limit of the velocity, inverse frame, and probe gives strong
    operator-norm convergence of the tests of the weak frame derivative. -/
theorem continuous_rootAffineStretchWeakTest {X : Type*} [TopologicalSpace X]
    (F : X → Space ≃L[ℝ] Space) (w z : X → Packet)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (hw : Continuous w) (hz : Continuous z) : Continuous fun x => rootAffineStretchWeakTest (F x) (w x) (z x) := by
  have hMatrix : Continuous fun x => affineStretchMatrixAction (F x) := by
    unfold affineStretchMatrixAction
    exact continuous_const.clm_comp
      ((((ContinuousLinearMap.compL ℝ Space Space Space).flip.continuous).comp
        (spatialTranspose.continuous.comp hFi)).clm_comp continuous_const)
  have hEval := (ContinuousLinearMap.apply ℝ Packet).continuous.comp hw
  have hPair := (realSobolevResidualPairing (F := C³)).flip.continuous.comp hz
  exact (hPair.clm_comp continuous_const).clm_comp (hEval.clm_comp hMatrix)

set_option maxHeartbeats 1800000 in
/-- Strong convergence of the affine stretch tests and weak convergence of
    the bounded frame derivatives pass the signed stretch term. The
    coordinate map reads the actual real matrix derivative. -/
theorem tendsto_integral_rootAffineStretch_of_weak_derivative
    {X E : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (matrix : E →L[ℝ] MatrixMap)
    (F : ℕ → X → Space ≃L[ℝ] Space) (G : X → Space ≃L[ℝ] Space)
    (w z : ℕ → X → Packet) (w₀ z₀ : X → Packet)
    (d : ℕ → Lp E 2 μ) (d₀ : Lp E 2 μ) {M : ℝ}
    (hd : ∀ᶠ n in atTop, ‖d n‖ ≤ M)
    (hWeak : ∀ test : Lp E 2 μ, Tendsto (fun n => ⟪test, d n⟫_ℝ) atTop (𝓝 ⟪test, d₀⟫_ℝ)) :
    let test (n : ℕ) (t : X) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (F n t) (w n t) (z n t)).comp matrix)
    let test₀ (t : X) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (G t) (w₀ t) (z₀ t)).comp matrix)
    ∀ (hTest : ∀ n, MemLp (test n) 2 μ) (hTest₀ : MemLp test₀ 2 μ),
    Tendsto (fun n => (hTest n).toLp (test n)) atTop (𝓝 (hTest₀.toLp test₀)) →
    Tendsto (fun n => ∫ t, (⟪negThree (affineFramePacketStretch (F n t) (matrix (d n t)) (w n t)), z n t⟫_ℂ).re ∂μ)
      atTop (𝓝 (∫ t, (⟪negThree (affineFramePacketStretch (G t) (matrix (d₀ t)) (w₀ t)), z₀ t⟫_ℂ).re ∂μ)) := by
  intro test test₀ hTest hTest₀ hStrong
  let T (n : ℕ) := (hTest n).toLp (test n)
  let T₀ := hTest₀.toLp test₀
  change Tendsto T atTop (𝓝 T₀) at hStrong
  have hΔ : Tendsto (fun n => T n - T₀) atTop (𝓝 0) := by
    simpa only [sub_self] using hStrong.sub_const T₀
  have hErr : Tendsto (fun n => ⟪T n - T₀, d n⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (g := fun n => ‖T n - T₀‖ * M)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
    · filter_upwards [hd] with n hn
      exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
    · simpa only [norm_zero, zero_mul] using hΔ.norm.mul_const M
  have hLimit : Tendsto (fun n => ⟪T n, d n⟫_ℝ) atTop (𝓝 ⟪T₀, d₀⟫_ℝ) := by
    simpa only [inner_sub_left, sub_add_cancel, zero_add] using hErr.add (hWeak T₀)
  have hForm (A : X → Space ≃L[ℝ] Space) (v p : X → Packet) (a : Lp E 2 μ)
      (P : X → E) (hP : MemLp P 2 μ)
      (hRead : ∀ t, P t = (InnerProductSpace.toDual ℝ E).symm
        ((rootAffineStretchWeakTest (A t) (v t) (p t)).comp matrix)) :
      ⟪hP.toLp P, a⟫_ℝ =
        ∫ t, (⟪negThree (affineFramePacketStretch (A t) (matrix (a t)) (v t)), p t⟫_ℂ).re ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hP.coeFn_toLp] with t ht
    rw [ht, hRead t, InnerProductSpace.toDual_symm_apply]
    exact rootAffineStretchWeakTest_apply (A t) (v t) (p t) (matrix (a t))
  have hEq (n : ℕ) := hForm (F n) (w n) (z n) (d n) (test n) (hTest n) (fun _ => rfl)
  simpa only [T, T₀, hEq, hForm G w₀ z₀ d₀ test₀ hTest₀ (fun _ => rfl)] using hLimit

#print axioms rootAffineStretchWeakTest_apply
#print axioms continuous_rootAffineStretchWeakTest
#print axioms tendsto_integral_rootAffineStretch_of_weak_derivative

end NavierStokes
