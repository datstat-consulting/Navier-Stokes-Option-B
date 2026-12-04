import PeriodicLowFrequencyChart
import Mathlib.Analysis.Normed.Ring.Units

/-!
# First ellipticity crossing of an affine chart

The first time a frame or its inverse reaches the prescribed frontier,
the accumulated norm of the frame coefficient has a positive lower bound.
-/

open MeasureTheory Set

namespace NavierStokes

local notation "EndSpace" => (Space →L[ℝ] Space)

/-- The ellipticity bound controls the frame and its inverse together. -/
noncomputable def affineFrameEllipticity (e : Space ≃L[ℝ] Space) : ℝ :=
  max ‖e.toContinuousLinearMap‖ ‖e.symm.toContinuousLinearMap‖

theorem continuousOn_affineFrame_inverse {e : ℝ → Space ≃L[ℝ] Space} {J : Set ℝ}
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) J) :
    ContinuousOn (fun t => (e t).symm.toContinuousLinearMap) J := by
  intro t ht
  let a := (ContinuousLinearEquiv.unitsEquiv ℝ Space).symm (e t)
  have ha : (a : EndSpace) = (e t).toContinuousLinearMap := rfl
  have hc : ContinuousAt (Ring.inverse : EndSpace → EndSpace) (e t).toContinuousLinearMap :=
    ha ▸ NormedRing.inverse_continuousAt a
  have h := hc.comp_continuousWithinAt (f := fun q : ℝ => (e q).toContinuousLinearMap) (he t ht)
  have hEq : (fun q => Ring.inverse ((e q).toContinuousLinearMap)) = fun q => (e q).symm.toContinuousLinearMap := by
    funext q
    rw [ContinuousLinearMap.ringInverse_equiv, ContinuousLinearMap.inverse_equiv]
  change ContinuousWithinAt (fun q => Ring.inverse ((e q).toContinuousLinearMap)) J t at h
  rwa [hEq] at h

theorem continuousOn_affineFrameEllipticity {e : ℝ → Space ≃L[ℝ] Space} {J : Set ℝ}
    (he : ContinuousOn (fun t => (e t).toContinuousLinearMap) J) :
    ContinuousOn (fun t => affineFrameEllipticity (e t)) J :=
  continuous_max.comp_continuousOn (he.norm.prodMk (continuousOn_affineFrame_inverse he).norm)

private theorem le_frame_displacement_of_ellipticity {E : ℝ} (hE : 1 < E) (e : Space ≃L[ℝ] Space)
    (he : E ≤ affineFrameEllipticity e) : 1 - E⁻¹ ≤ ‖e.toContinuousLinearMap - 1‖ := by
  let F := e.toContinuousLinearMap
  let G := e.symm.toContinuousLinearMap
  let d := ‖F - 1‖
  have hE₀ : 0 < E := zero_lt_one.trans hE
  change 1 - E⁻¹ ≤ d
  by_contra! hd
  have hfirst : ‖F‖ < E := by
    have hid : ‖(1 : EndSpace)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have hbound := (norm_le_norm_sub_add F 1).trans (add_le_add le_rfl hid)
    have hE' : 2 - E⁻¹ ≤ E := by
      apply (le_of_mul_le_mul_right _ hE₀)
      rw [sub_mul, inv_mul_cancel₀ hE₀.ne']
      nlinarith [sq_nonneg (E - 1)]
    exact hbound.trans_lt (by linarith)
  have hsecond : E ≤ ‖G‖ := by
    rcases (le_max_iff.mp he) with h | h
    · exact (not_le_of_gt hfirst h).elim
    · exact h
  have hG : G - 1 = G.comp (1 - F) := by
    ext x : 1
    change G x - x = G (x - e x)
    rw [map_sub]
    exact congrArg (fun z : Space => G x - z) (e.symm_apply_apply x).symm
  have hnorm : ‖G‖ ≤ ‖G‖ * d + 1 := by
    have h := norm_le_norm_sub_add G 1
    rw [hG] at h
    have hcomp := G.opNorm_comp_le (1 - F)
    rw [norm_sub_rev] at hcomp
    exact h.trans (add_le_add hcomp ContinuousLinearMap.norm_id_le)
  have hprod : 1 < E * (1 - d) := by
    have hh := mul_lt_mul_of_pos_left hd hE₀
    rw [mul_sub, mul_inv_cancel₀ hE₀.ne'] at hh
    linarith
  have hpos : 0 ≤ 1 - d := by linarith [inv_pos.mpr hE₀]
  have hh := mul_le_mul_of_nonneg_right hsecond hpos
  nlinarith only [hprod, hh, hnorm]

set_option maxHeartbeats 800000 in
/-- An ellipticity failure has a first hit. The frame equation forces a
    positive strain budget on the interval up to that hit. The coefficient
    in the budget includes the parabolic clock factor. -/
theorem exists_first_affineFrameEllipticity_crossing {r s E : ℝ} (hrs : r ≤ s) (hE : 1 < E)
    {e : ℝ → Space ≃L[ℝ] Space} {A : ℝ → EndSpace}
    (hinit : e r = ContinuousLinearEquiv.refl ℝ Space) (hA : ContinuousOn A (Icc r s))
    (he : ∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
      ((A t).comp (e t).toContinuousLinearMap) (Icc r s) t)
    (hEnd : E ≤ affineFrameEllipticity (e s)) :
    ∃ q ∈ Ioc r s, affineFrameEllipticity (e q) = E ∧
      (∀ t ∈ Ico r q, affineFrameEllipticity (e t) < E) ∧
      1 - E⁻¹ ≤ E * ∫ t in r..q, ‖A t‖ := by
  let F (t : ℝ) := (e t).toContinuousLinearMap
  have hF : ContinuousOn F (Icc r s) := fun t ht => (he t ht).continuousWithinAt
  have hstart : affineFrameEllipticity (e r) < E := by
    rw [hinit]
    have hid : ‖ContinuousLinearMap.id ℝ Space‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    change max ‖ContinuousLinearMap.id ℝ Space‖ ‖ContinuousLinearMap.id ℝ Space‖ < E
    exact (max_le hid hid).trans_lt hE
  obtain ⟨q, hq, hhit, hbefore⟩ := exists_first_crossing hrs (continuousOn_affineFrameEllipticity hF) hstart hEnd
  refine ⟨q, hq, hhit, hbefore, ?_⟩
  have hsub : Icc r q ⊆ Icc r s := Icc_subset_Icc_right hq.2
  let D (t : ℝ) := (A t).comp (F t)
  have hD : ContinuousOn D (Icc r q) :=
    (((ContinuousLinearMap.compL ℝ Space Space Space).continuous.comp_continuousOn hA).clm_apply hF).mono hsub
  have hD' : ContinuousOn D (uIcc r q) := by rwa [uIcc_of_le hq.1.le]
  have hcont : ContinuousOn F (uIcc r q) := by rw [uIcc_of_le hq.1.le]; exact hF.mono hsub
  have hFTC : (∫ t in r..q, D t) = F q - 1 := by
    have heq := intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont (fun t ht => by
      rw [min_eq_left hq.1.le, max_eq_right hq.1.le] at ht
      exact ((he t (hsub ⟨ht.1.le, ht.2.le⟩)).hasDerivAt
        (Icc_mem_nhds ht.1 (ht.2.trans_le hq.2))).hasDerivWithinAt) hD'.intervalIntegrable
    exact heq.trans (by rw [show F r = 1 from congrArg ContinuousLinearEquiv.toContinuousLinearMap hinit])
  have hpoint (t : ℝ) (ht : t ∈ Icc r q) : ‖D t‖ ≤ E * ‖A t‖ := by
    have htE : affineFrameEllipticity (e t) ≤ E := by
      rcases eq_or_lt_of_le ht.2 with h | h
      · rw [h, hhit]
      · exact (hbefore t ⟨ht.1, h⟩).le
    have htF : ‖F t‖ ≤ E := (le_max_left _ _).trans htE
    exact ((A t).opNorm_comp_le (F t)).trans ((mul_le_mul_of_nonneg_left htF (norm_nonneg _)).trans_eq (mul_comm _ _))
  have hnormA : IntervalIntegrable (fun t => E * ‖A t‖) volume r q := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hq.1.le]
    exact continuousOn_const.mul (hA.mono hsub).norm
  calc
    _ ≤ ‖F q - 1‖ := le_frame_displacement_of_ellipticity hE (e q) hhit.ge
    _ = ‖∫ t in r..q, D t‖ := congrArg norm hFTC.symm
    _ ≤ ∫ t in r..q, ‖D t‖ := intervalIntegral.norm_integral_le_integral_norm hq.1.le
    _ ≤ ∫ t in r..q, E * ‖A t‖ :=
      intervalIntegral.integral_mono_on hq.1.le hD'.norm.intervalIntegrable hnormA hpoint
    _ = _ := intervalIntegral.integral_const_mul E (fun t => ‖A t‖)

/-- The finite-section strain is continuous along any continuous chart
    center on a regular time interval. -/
theorem SolvesOn.continuousOn_periodicLowFrequencyStrain {T ν origin M r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (scale : ℝˣ) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) :
    let A (t : ℝ) := fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t)
    ContinuousOn A (Icc r s) := by
  intro A
  let clock := physicalTime scale origin
  let σ := (scale : ℝ)⁻¹ ^ 2
  let D (p : Space × ℝ) := fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, p.2))) p.1
  have hσ : 0 ≤ σ := sq_nonneg _
  have hs₀ : clock s ∈ Ico 0 T := hclock ⟨hrs, le_rfl⟩
  have hclock' : MapsTo clock (Icc r s) (Icc 0 (clock s)) := by
    intro t ht
    refine ⟨(hclock ht).1, ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_left ht.2 hσ) le_rfl
  obtain ⟨B, hB, hD⟩ := hu.exists_periodicLowFrequencyVelocity_lipschitz_bounds hν hM
  have hDc : ContinuousOn D ((univ : Set Space) ×ˢ Icc 0 (clock s)) := by
    refine continuousOn_prod_of_continuousOn_lipschitzOnWith D ⟨B, zero_le_one.trans hB⟩ ?_ ?_
    · intro x _
      exact (hu.continuousOn_periodicLowFrequencyVelocity_and_fderiv hs₀.2 x).2
    · intro t ht
      refine LipschitzOnWith.of_dist_le_mul fun x _ y _ => ?_
      simpa only [dist_eq_norm] using (hD t ⟨ht.1, ht.2.trans_lt hs₀.2⟩ y x).2.2.2
  have hClockCont : ContinuousOn clock (Icc r s) := fun t _ =>
    (physicalTime_hasDerivAt scale origin t).continuousAt.continuousWithinAt
  let path (t : ℝ) := (center t, clock t)
  have hpath : ContinuousOn path (Icc r s) := hc.prodMk hClockCont
  have hpathMap : MapsTo path (Icc r s) ((univ : Set Space) ×ˢ Icc 0 (clock s)) :=
    fun _ ht => ⟨mem_univ _, hclock' ht⟩
  have hcomp : ContinuousOn (D ∘ path) (Icc r s) := hDc.comp hpath hpathMap
  dsimp only [A, D, path, Function.comp_def, clock] at hcomp ⊢
  exact hcomp

set_option maxHeartbeats 360000 in
/-- A first ellipticity hit of a periodic low-frequency chart spends a
    positive amount of normalized low strain. -/
theorem SolvesOn.exists_first_periodicLowFrequency_affineFrame_crossing {T ν origin M r s E : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hM : 1 ≤ M) (hrs : r ≤ s) (hE : 1 < E) (scale : ℝˣ)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc r s) (Ico 0 T))
    (hc : ContinuousOn center (Icc r s)) (he₀ : e r = ContinuousLinearEquiv.refl ℝ Space)
    (he : ∀ t ∈ Icc r s, HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
      ((scale : ℝ)⁻¹ ^ 2 • (fderiv ℝ (periodicLowFrequencyVelocity M
        (fun x => u (x, physicalTime scale origin t))) (center t)).comp (e t).toContinuousLinearMap) (Icc r s) t)
    (hEnd : E ≤ affineFrameEllipticity (e s)) :
    let A (t : ℝ) := fderiv ℝ (periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t))) (center t)
    ∃ q ∈ Ioc r s, affineFrameEllipticity (e q) = E ∧
      (∀ t ∈ Ico r q, affineFrameEllipticity (e t) < E) ∧
      1 - E⁻¹ ≤ E * ((scale : ℝ)⁻¹ ^ 2 * ∫ t in r..q, ‖A t‖) := by
  intro A
  let σ := (scale : ℝ)⁻¹ ^ 2
  have hσ : 0 ≤ σ := sq_nonneg _
  have hA : ContinuousOn A (Icc r s) := hu.continuousOn_periodicLowFrequencyStrain hν hM hrs scale center hclock hc
  have hder (t : ℝ) (ht : t ∈ Icc r s) : HasDerivWithinAt (fun q => (e q).toContinuousLinearMap)
      ((σ • A t).comp (e t).toContinuousLinearMap) (Icc r s) t := by
    rw [ContinuousLinearMap.smul_comp]
    exact he t ht
  have hScaled : ContinuousOn (fun t => σ • A t) (Icc r s) := hA.const_smul σ
  obtain ⟨q, hq, hh, hb, hbudget⟩ := exists_first_affineFrameEllipticity_crossing
    (A := fun t => σ • A t) hrs hE he₀ hScaled hder hEnd
  refine ⟨q, hq, hh, hb, ?_⟩
  simpa only [norm_smul, Real.norm_of_nonneg hσ, intervalIntegral.integral_const_mul] using hbudget

end NavierStokes
