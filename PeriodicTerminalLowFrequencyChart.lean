import PeriodicAffineChartContinuation
import Mathlib.Analysis.ODE.Gronwall

open ODE Set
open scoped NNReal

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

private theorem exists_terminalCenter_of_lipschitz_field
    {a b : ℝ} (hab : a ≤ b) (field : ℝ → Space → Space) (terminal : Space) (K : ℝ≥0)
    (hLip : ∀ t ∈ Icc a b, LipschitzWith K (field t))
    (hCont : ∀ x, ContinuousOn (fun t => field t x) (Icc a b))
    (hBound : ∀ t ∈ Icc a b, ∀ x, ‖field t x‖ ≤ (K : ℝ)) :
    ∃ center : ℝ → Space, center b = terminal ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt center (field t (center t)) (Icc a b) t := by
  let radius : ℝ≥0 := ⟨(K : ℝ) * (b - a), mul_nonneg K.coe_nonneg (sub_nonneg.mpr hab)⟩
  let endpoint : Icc a b := ⟨b, hab, le_rfl⟩
  have hPicard : IsPicardLindelof field endpoint terminal radius 0 K K := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith, fun x _ => hCont x,
      fun t ht x _ => hBound t ht x, ?_⟩
    change (K : ℝ) * max (b - b) (b - a) ≤ (K : ℝ) * (b - a) - 0
    rw [sub_self, max_eq_right (sub_nonneg.mpr hab), sub_zero]
  exact hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt (Metric.mem_closedBall_self (by simp))

private theorem spatialFrameMatrix_det_symm_of_one (F : Space ≃L[ℝ] Space)
    (hDet : (spatialFrameMatrix F.toContinuousLinearMap).det = 1) :
    (spatialFrameMatrix F.symm.toContinuousLinearMap).det = 1 := by
  have hComp : F.toContinuousLinearMap.comp F.symm.toContinuousLinearMap = (1 : EndSpace) := by
    apply ContinuousLinearMap.ext
    intro v
    exact F.apply_symm_apply v
  have h := congrArg (fun L : EndSpace => (spatialFrameMatrix L).det) hComp
  dsimp only at h
  rwa [spatialFrameMatrix_comp, Matrix.det_mul, hDet, one_mul, spatialFrameMatrix_one, Matrix.det_one] at h

set_option maxHeartbeats 1400000 in
/-- A regular clock strip admits the same affine ODE with prescribed
    terminal center and determinant-one frame. The momentum equation uses
    the original velocity, pressure and chart cutoff scale. -/
theorem SolvesOn.exists_periodicLowFrequency_affineChart_with_terminal
    {T ν origin M a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (hab : a ≤ b) (scale : ℝˣ)
    (hClock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (terminal : Space) (F₀ : Space ≃L[ℝ] Space) (hDet₀ : LinearMap.det F₀.toLinearEquiv.toLinearMap = 1) :
    let clock := physicalTime scale origin
    let U (t : ℝ) := periodicLowFrequencyVelocity M (fun x => u (x, clock t))
    let σ := (scale : ℝ)⁻¹ ^ 2
    ∃ (center : ℝ → Space) (F : ℝ → Space ≃L[ℝ] Space),
      center b = terminal ∧ F b = F₀ ∧ SolvesAffineChartOn U σ center F (Icc a b) ∧
      (∀ t ∈ Icc a b, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) ∧
      ∀ t ∈ Icc a b, ∀ y : Space,
        HasDerivWithinAt (fun q => affineOneForm clock center (parabolicFrame (fun _ => scale) F) u (y, q))
          (periodicLowFrequencyChartMomentum ν M origin scale center F u p (y, t)) (Icc a b) t := by
  intro clock U σ
  obtain ⟨B, hB, hLow⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  let field (t : ℝ) (y : Space) := σ • U t y
  have hσ : 0 ≤ σ := sq_nonneg _
  let K : ℝ≥0 := ⟨σ * B, mul_nonneg hσ (zero_le_one.trans hB)⟩
  have hb := hClock (right_mem_Icc.mpr hab)
  have hClock' : MapsTo clock (Icc a b) (Icc 0 (clock b)) := fun t ht =>
    ⟨(hClock ht).1, physicalTime_monotone scale origin ht.2⟩
  have hClockC : ContinuousOn clock (Icc a b) := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  have hCont (y : Space) : ContinuousOn (fun t => field t y) (Icc a b) :=
    (((hu.continuousOn_periodicLowFrequencyVelocity_and_fderiv (M := M) hb.2 y).1).comp
      hClockC hClock').const_smul σ
  have hLip (t : ℝ) (ht : t ∈ Icc a b) : LipschitzWith K (field t) := by
    apply LipschitzWith.of_dist_le_mul
    intro y z
    change dist (σ • U t y) (σ • U t z) ≤ (σ * B) * dist y z
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hσ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hLow (clock t) (hClock ht) z y).2.2.1 hσ
  have hBound (t : ℝ) (ht : t ∈ Icc a b) (y : Space) : ‖field t y‖ ≤ (K : ℝ) := by
    change ‖σ • U t y‖ ≤ σ * B
    rw [norm_smul, Real.norm_of_nonneg hσ]
    exact mul_le_mul_of_nonneg_left (hLow (clock t) (hClock ht) y y).1 hσ
  obtain ⟨back, hBackTerminal, hBack⟩ := exists_terminalCenter_of_lipschitz_field hab field terminal K hLip hCont hBound
  obtain ⟨center, F, hStart, _, hChart, hFrame⟩ :=
    hu.exists_periodicLowFrequency_affineChart_on_window hν hM hab scale hClock (back a)
  have hC (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt center (field t (center t)) (Icc a b) t :=
    (hChart t ht).1
  have hSame := ODE_solution_unique_of_mem_Icc_right (v := field) (s := fun _ => univ) (K := K)
    (fun t ht => (hLip t (Ico_subset_Icc_self ht)).lipschitzOnWith)
    (fun t ht => (hC t ht).continuousWithinAt)
    (fun t ht => (hC t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => mem_univ (center t)) (fun t ht => (hBack t ht).continuousWithinAt)
    (fun t ht => (hBack t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => mem_univ (back t)) hStart
  let J := F₀.trans (F b).symm
  let G (t : ℝ) := J.trans (F t)
  have hTerminal : G b = F₀ := by
    apply ContinuousLinearEquiv.ext
    funext y
    change (F b) ((F b).symm (F₀ y)) = F₀ y
    exact (F b).apply_symm_apply _
  have hG : SolvesAffineChartOn U σ center G (Icc a b) := hChart.rebase J
  have hDet₀' : (spatialFrameMatrix F₀.toContinuousLinearMap).det = 1 :=
    (spatialFrameMatrix_det_eq_linearMap_det F₀.toContinuousLinearMap).trans hDet₀
  have hJ : (spatialFrameMatrix J.toContinuousLinearMap).det = 1 := by
    change (spatialFrameMatrix ((F b).symm.toContinuousLinearMap.comp F₀.toContinuousLinearMap)).det = 1
    rw [spatialFrameMatrix_comp, Matrix.det_mul,
      spatialFrameMatrix_det_symm_of_one (F b) (hFrame b (right_mem_Icc.mpr hab)).1,
      hDet₀', mul_one]
  refine ⟨center, G, (hSame (right_mem_Icc.mpr hab)).trans hBackTerminal, hTerminal, hG, ?_, ?_⟩
  · intro t ht
    change LinearMap.det (G t).toContinuousLinearMap.toLinearMap = 1
    rw [← spatialFrameMatrix_det_eq_linearMap_det]
    change (spatialFrameMatrix ((F t).toContinuousLinearMap.comp J.toContinuousLinearMap)).det = 1
    rw [spatialFrameMatrix_comp, Matrix.det_mul, (hFrame t ht).1, hJ, mul_one]
  · intro t ht y
    exact hu.parabolicOneForm_fixedScale_lowFrequency_transport scale G center ht hClock
      (hG t ht).1 (hG t ht).2 y

#print axioms SolvesOn.exists_periodicLowFrequency_affineChart_with_terminal

end NavierStokes
