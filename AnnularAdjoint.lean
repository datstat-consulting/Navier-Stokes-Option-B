import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Tactic

/-!
# Backward adjoint on a finite annular section

Forward solutions of a dissipative linear equation are global on each
compact time interval and satisfy the exponential energy estimate. Time
reflection gives the detector solving the terminal adjoint equation.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal

namespace NavierStokes

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem exists_forward_dissipative_linear [CompleteSpace E] [FiniteDimensional ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (D : ℝ → E →L[ℝ] E) (hD : ContinuousOn D (Icc 0 T))
    (hdiss : ∀ t ∈ Icc 0 T, ∀ x, ⟪x, D t x⟫_ℝ ≤ 0) (x : E) :
    ∃ y : ℝ → E, y 0 = x ∧ (∀ t ∈ Icc 0 T, HasDerivWithinAt y (D t (y t)) (Icc 0 T) t) := by
  let bump : ContDiffBump (0 : E) := ⟨‖x‖ + 1, ‖x‖ + 2, by positivity, by linarith⟩
  let g (v : E) := bump v • v
  let f (t : ℝ) (v : E) := D t (g v)
  have hgs : ContDiff ℝ ∞ g := bump.contDiff.smul contDiff_id
  have hgc : HasCompactSupport g := bump.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hgs.lipschitzWith_of_hasCompactSupport hgc (by simp)
  obtain ⟨b, hb⟩ := hgc.exists_bound_of_continuous hgs.continuous
  obtain ⟨m, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hD
  let M : ℝ≥0 := ⟨max m 0, le_max_right _ _⟩
  let B : ℝ≥0 := ⟨max b 0, le_max_right _ _⟩
  let t₀ : Icc (0 : ℝ) T := ⟨0, ⟨le_rfl, hT⟩⟩
  let L : ℝ≥0 := M * B
  let A : ℝ≥0 := L * ⟨T, hT⟩
  have hbound (t : ℝ) (ht : t ∈ Icc 0 T) (v : E) : ‖f t v‖ ≤ (L : ℝ) := by
    refine ((D t).le_opNorm (g v)).trans ?_
    change ‖D t‖ * ‖g v‖ ≤ (M : ℝ) * (B : ℝ)
    exact mul_le_mul ((hm t ht).trans (le_max_left _ _)) ((hb v).trans (le_max_left _ _)) (norm_nonneg _) M.2
  have hLip (t : ℝ) (ht : t ∈ Icc 0 T) : LipschitzWith (M * K) (f t) := by
    apply ((D t).lipschitz.comp hK).weaken
    simpa only [mul_comm K] using
      mul_le_mul_right (show ‖D t‖₊ ≤ M from (hm t ht).trans (le_max_left _ _)) K
  have hPicard : IsPicardLindelof f t₀ x A 0 L (M * K) := by
    refine ⟨fun t ht => (hLip t ht).lipschitzOnWith, fun v _ => hD.clm_apply continuousOn_const,
      fun t ht v _ => hbound t ht v, ?_⟩
    change (L : ℝ) * max (T - 0) (0 - 0) ≤ (L : ℝ) * T - 0
    simp [max_eq_left hT]
  obtain ⟨y, h₀, hy⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (show x ∈ Metric.closedBall x (↑(0 : ℝ≥0)) from by simp)
  change y 0 = x at h₀
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have hysq : AntitoneOn (fun t => ‖y t‖ ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (hyc.norm.pow 2)
      (f' := fun t => 2 * ⟪y t, f t (y t)⟫_ℝ) ?_ ?_
    · intro t ht
      exact ((hy t (interior_subset ht)).norm_sq).mono interior_subset
    · intro t ht
      have h := hdiss t (interior_subset ht) (y t)
      change 2 * ⟪y t, D t (bump (y t) • y t)⟫_ℝ ≤ 0
      rw [map_smul, real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (mul_nonpos_of_nonneg_of_nonpos bump.nonneg h)
  refine ⟨y, h₀, fun t ht => (hy t ht).congr_deriv ?_⟩
  have hnorm : ‖y t‖ ≤ ‖x‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [h₀] using hysq ⟨le_rfl, hT⟩ ht ht.1
  have hball : y t ∈ Metric.closedBall (0 : E) bump.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hnorm.trans (le_add_of_nonneg_right zero_le_one)
  change D t (bump (y t) • y t) = D t (y t)
  rw [bump.one_of_mem_closedBall hball, one_smul]

/-- The energy bound for a coercive time-dependent linear equation on a
    compact forward interval. -/
theorem norm_le_exp_of_hasDerivWithinAt_dissipative {T κ : ℝ} (hT : 0 ≤ T)
    (D : ℝ → E →L[ℝ] E) (hdiss : ∀ t ∈ Icc 0 T, ∀ x, ⟪x, D t x⟫_ℝ ≤ -κ * ‖x‖ ^ 2)
    {y : ℝ → E} (hy : ∀ t ∈ Icc 0 T, HasDerivWithinAt y (D t (y t)) (Icc 0 T) t) :
    ∀ t ∈ Icc 0 T, ‖y t‖ ≤ Real.exp (-κ * t) * ‖y 0‖ := by
  let weight (t : ℝ) := Real.exp (2 * κ * t)
  have hw (t : ℝ) : HasDerivAt weight (Real.exp (2 * κ * t) * (2 * κ)) t := by
    simpa only [weight, id_eq, mul_one] using ((hasDerivAt_id t).const_mul (2 * κ)).exp
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht => (hy t ht).continuousWithinAt
  have henergy : AntitoneOn (fun t => weight t * ‖y t‖ ^ 2) (Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) (by fun_prop)
      (f' := fun t => weight t * (2 * κ) * ‖y t‖ ^ 2 +
        weight t * (2 * ⟪y t, D t (y t)⟫_ℝ)) ?_ ?_
    · intro t ht
      exact (((hw t).hasDerivWithinAt).mul (hy t (interior_subset ht)).norm_sq).mono interior_subset
    · intro t ht
      have h := hdiss t (interior_subset ht) (y t)
      have hw₀ : 0 ≤ weight t := Real.exp_nonneg _
      calc
        _ ≤ weight t * (2 * κ) * ‖y t‖ ^ 2 + weight t * (2 * (-κ * ‖y t‖ ^ 2)) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 2)) hw₀)
        _ = 0 := by ring
  intro t ht
  have h := henergy (show 0 ∈ Icc 0 T from ⟨le_rfl, hT⟩) ht ht.1
  change weight t * ‖y t‖ ^ 2 ≤ weight 0 * ‖y 0‖ ^ 2 at h
  have h₀ : weight 0 = 1 := by simp [weight]
  rw [h₀, one_mul] at h
  have hsq : ‖y t‖ ^ 2 ≤ Real.exp (-(2 * κ * t)) * ‖y 0‖ ^ 2 := by
    rw [Real.exp_neg, ← div_eq_inv_mul]
    exact (le_div_iff₀ (Real.exp_pos _)).mpr (by simpa only [weight, mul_comm] using h)
  apply le_of_sq_le_sq _ (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _))
  rw [mul_pow, pow_two (Real.exp _)]
  exact hsq.trans_eq (by rw [show -(2 * κ * t) = -κ * t + -κ * t by ring, Real.exp_add])

/-- A continuous coercive operator on the finite section admits a backward
    adjoint detector with the prescribed terminal value. The decay constant
    is the coercivity constant of the original operator. -/
theorem exists_backward_annular_adjoint [CompleteSpace E] [FiniteDimensional ℝ E] {a b κ : ℝ}
    (hab : a ≤ b) (hκ : 0 ≤ κ) (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ) (φ : E) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖ := by
  let D (t : ℝ) := -(A (b - t)).adjoint
  have hT : 0 ≤ b - a := sub_nonneg.mpr hab
  have hback : MapsTo (fun t => b - t) (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hforward : MapsTo (fun t => b - t) (Icc a b) (Icc 0 (b - a)) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.2, sub_le_sub_left ht.1 b⟩
  have hD : ContinuousOn D (Icc 0 (b - a)) :=
    (ContinuousLinearMap.adjoint.continuous.comp_continuousOn
      (hA.comp (continuous_const.sub continuous_id).continuousOn hback)).neg
  have hdiss (t : ℝ) (ht : t ∈ Icc 0 (b - a)) (x : E) : ⟪x, D t x⟫_ℝ ≤ -κ * ‖x‖ ^ 2 := by
    change ⟪x, -(A (b - t)).adjoint x⟫_ℝ ≤ _
    rw [inner_neg_right, ContinuousLinearMap.adjoint_inner_right, real_inner_comm x (A (b - t) x), neg_mul]
    exact neg_le_neg (hcoercive (b - t) (hback ht) x)
  obtain ⟨y, hy₀, hy⟩ := exists_forward_dissipative_linear hT D hD
    (fun t ht x => (hdiss t ht x).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sq_nonneg _))) φ
  refine ⟨fun t => y (b - t), by simpa only [sub_self] using hy₀, ?_, ?_⟩
  · intro t ht
    have hclock : HasDerivAt (fun s : ℝ => b - s) (-1) t := by
      simpa using (hasDerivAt_const t b).sub (hasDerivAt_id t)
    have h := (hy (b - t) (hforward ht)).scomp t hclock.hasDerivWithinAt hforward
    simpa only [D, ContinuousLinearMap.neg_apply, neg_one_smul, neg_neg, sub_sub_cancel, Function.comp_apply] using h
  · intro t ht
    simpa only [hy₀] using norm_le_exp_of_hasDerivWithinAt_dissipative hT D hdiss hy (b - t) (hforward ht)

/-- The adjoint energy integrated over its backward window is bounded by
    the terminal energy divided by twice the coercivity constant. -/
theorem integral_sq_norm_annular_adjoint_le {F : Type*} [NormedAddCommGroup F]
    {a b κ : ℝ} (hab : a ≤ b) (hκ : 0 < κ)
    {z : ℝ → F} {φ : F} (hz : ContinuousOn z (Icc a b))
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)) * ‖φ‖) :
    (∫ t in a..b, ‖z t‖ ^ 2) ≤ ‖φ‖ ^ 2 / (2 * κ) := by
  let F (t : ℝ) := Real.exp (2 * κ * (t - b)) * ‖φ‖ ^ 2
  let G (t : ℝ) := (‖φ‖ ^ 2 / (2 * κ)) * Real.exp (2 * κ * (t - b))
  have hF : IntervalIntegrable F volume a b := (show Continuous F by fun_prop).intervalIntegrable _ _
  have hG (t : ℝ) : HasDerivAt G (F t) t := by
    have h := (((hasDerivAt_id t).sub_const b).const_mul (2 * κ)).exp.const_mul (‖φ‖ ^ 2 / (2 * κ))
    refine (by simpa only [id_eq, mul_one] using h :
      HasDerivAt G ((‖φ‖ ^ 2 / (2 * κ)) * (Real.exp (2 * κ * (t - b)) * (2 * κ))) t).congr_deriv ?_
    dsimp only [F]
    field_simp [hκ.ne']
  calc
    _ ≤ ∫ t in a..b, F t := by
      apply intervalIntegral.integral_mono_on hab ((hz.norm.pow 2).intervalIntegrable_of_Icc hab) hF
      intro t ht
      refine (pow_le_pow_left₀ (norm_nonneg _) (hdecay t ht) 2).trans_eq ?_
      rw [mul_pow, pow_two (Real.exp _), ← Real.exp_add]
      dsimp only [F]
      congr 2
      ring
    _ = G b - G a := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hG t) hF
    _ ≤ _ := by
      have hGa : 0 ≤ G a := by dsimp only [G]; positivity
      simpa only [G, sub_self, mul_zero, Real.exp_zero, mul_one] using sub_le_self (G b) hGa

/-- A bounded perturbation of the annular diffusion spends at most its
    operator norm from the spectral gap. -/
theorem annular_coercivity_of_small_perturbation {gap loss : ℝ} (D S : E →L[ℝ] E)
    (hD : ∀ x, gap * ‖x‖ ^ 2 ≤ ⟪x, D x⟫_ℝ) (hS : ‖S‖ ≤ loss) (x : E) :
    (gap - loss) * ‖x‖ ^ 2 ≤ ⟪x, (D + S) x⟫_ℝ := by
  have hpert : |⟪x, S x⟫_ℝ| ≤ loss * ‖x‖ ^ 2 := by
    calc
      _ ≤ ‖x‖ * ‖S x‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖x‖ * (loss * ‖x‖) := mul_le_mul_of_nonneg_left
        ((S.le_opNorm x).trans (mul_le_mul_of_nonneg_right hS (norm_nonneg _))) (norm_nonneg _)
      _ = _ := by ring
  rw [ContinuousLinearMap.add_apply, inner_add_right, sub_mul]
  linarith only [hD x, (abs_le.mp hpert).1]

/-- The backward adjoint of annular diffusion with a low-strain perturbation
    retains the leftover spectral gap, including the time-integrated bound
    used in calibration of the source detector. -/
theorem exists_backward_annular_adjoint_of_small_perturbation [CompleteSpace E] [FiniteDimensional ℝ E]
    {a b gap loss : ℝ} (hab : a ≤ b) (hgap : loss < gap) (D S : ℝ → E →L[ℝ] E)
    (hDc : ContinuousOn D (Icc a b)) (hSc : ContinuousOn S (Icc a b))
    (hD : ∀ t ∈ Icc a b, ∀ x, gap * ‖x‖ ^ 2 ≤ ⟪x, D t x⟫_ℝ)
    (hS : ∀ t ∈ Icc a b, ‖S t‖ ≤ loss) (φ : E) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((D t + S t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-(gap - loss) * (b - t)) * ‖φ‖) ∧
      (∫ t in a..b, ‖z t‖ ^ 2) ≤ ‖φ‖ ^ 2 / (2 * (gap - loss)) := by
  have hκ : 0 < gap - loss := sub_pos.mpr hgap
  obtain ⟨z, hterm, hz, hdecay⟩ := exists_backward_annular_adjoint hab hκ.le (fun t => D t + S t) (hDc.add hSc)
    (fun t ht => annular_coercivity_of_small_perturbation (D t) (S t) (hD t ht) (hS t ht)) φ
  exact ⟨z, hterm, hz, hdecay, integral_sq_norm_annular_adjoint_le hab hκ
    (fun t ht => (hz t ht).continuousWithinAt) hdecay⟩

/-- Testing the forward equation with the exact backward adjoint cancels
    the full linear term between any two times in the section. -/
theorem annular_adjoint_pairing_balance [CompleteSpace E] {a q b : ℝ} (haq : a ≤ q) (hqb : q ≤ b)
    (A : ℝ → E →L[ℝ] E) {y z f : ℝ → E}
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + f t) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hint : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume q b) :
    ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ = ∫ t in q..b, ⟪f t, z t⟫_ℝ := by
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hcont : ContinuousOn (fun t => ⟪y t, z t⟫_ℝ) (uIcc q b) := by
    rw [uIcc_of_le hqb]
    exact (hyc.inner hzc).mono (Icc_subset_Icc_left haq)
  refine (intervalIntegral.integral_eq_sub_of_hasDeriv_right hcont (fun t ht => ?_) hint).symm
  rw [min_eq_left hqb, max_eq_right hqb] at ht
  have hat := haq.trans_lt ht.1
  have ht₀ : t ∈ Icc a b := ⟨hat.le, ht.2.le⟩
  have h := ((hy t ht₀).inner ℝ (hz t ht₀)).hasDerivAt (Icc_mem_nhds hat ht.2)
  convert h.hasDerivWithinAt using 1
  rw [ContinuousLinearMap.adjoint_inner_right, inner_add_left, inner_neg_left]
  ring

/-- A terminal hit with a subthreshold reset has a last half-frontier
    crossing. Adjoint decay bounds the length of the remaining window. -/
theorem exists_last_annular_adjoint_half_crossing {a b κ frontier cap : ℝ}
    (hab : a ≤ b) (hκ : 0 < κ) (hfrontier : 0 < frontier) (hcap : 0 < cap) {y z : ℝ → E}
    (hy : ContinuousOn y (Icc a b)) (hz : ContinuousOn z (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t)))
    (hreset : |⟪y a, z a⟫_ℝ| < frontier / 2) (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|) :
    ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
      (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧
      b - q ≤ Real.log (2 * cap / frontier) / κ := by
  let c (t : ℝ) := |⟪y t, z t⟫_ℝ|
  let hit := Icc a b ∩ c ⁻¹' ({frontier / 2} : Set ℝ)
  have hc : ContinuousOn c (Icc a b) := (hy.inner hz).abs
  have hb : frontier / 2 < c b := (half_lt_self hfrontier).trans_le hhit
  have hhit₀ : hit.Nonempty := by
    obtain ⟨t, ht, ht'⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hc ⟨hreset.le, hb.le⟩
    exact ⟨t, ht, ht'⟩
  have hcompact : IsCompact hit := isCompact_Icc.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨q, hq, hmax⟩ := hcompact.exists_isMaxOn hhit₀ continuous_id.continuousOn
  have hhalf : c q = frontier / 2 := hq.2
  refine ⟨q, ⟨lt_of_le_of_ne hq.1.1 (fun h => hreset.ne (h ▸ hhalf)),
    lt_of_le_of_ne hq.1.2 (fun h => hb.ne (h ▸ hhalf).symm)⟩, hhalf, ?_, ?_⟩
  · intro t ht
    by_contra! ht'
    have ht₀ : a ≤ t := hq.1.1.trans ht.1.le
    obtain ⟨s, hs, hshalf⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr ht.2) (right_mem_Icc.mpr ht.2) (hc.mono (Icc_subset_Icc_left ht₀))
      (show frontier / 2 ∈ Icc (c t) (c b) from ⟨ht', hb.le⟩)
    have hs' : s ∈ hit := ⟨⟨ht₀.trans hs.1, hs.2⟩, hshalf⟩
    exact (not_lt_of_ge (hmax hs')) (ht.1.trans_le hs.1)
  · have hupper : frontier / 2 ≤ cap * Real.exp (-κ * (b - q)) := by
      rw [← hhalf]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hsize q hq.1) (hdecay q hq.1) (norm_nonneg _) hcap.le)
    have hratio : frontier / 2 / cap ≤ Real.exp (-κ * (b - q)) :=
      (div_le_iff₀ hcap).mpr (hupper.trans_eq (mul_comm _ _))
    have hlog := Real.log_le_log (div_pos (half_pos hfrontier) hcap) hratio
    rw [Real.log_exp] at hlog
    have hinv : 2 * cap / frontier = (frontier / 2 / cap)⁻¹ := by
      field_simp [hfrontier.ne', hcap.ne']
    apply (le_div_iff₀ hκ).mpr
    rw [hinv, Real.log_inv]
    linarith only [hlog]

/-- At the half-frontier crossing, an exact adjoint pairing detects either
    the integrated quadratic term or one member of the residual registry. -/
theorem annular_adjoint_forcing_or_residual [CompleteSpace E] {a q b frontier : ℝ} {N : ℕ}
    (haq : a ≤ q) (hqb : q ≤ b) (hN : 0 < N) (A : ℝ → E →L[ℝ] E) {y z f : ℝ → E}
    (R : Fin N → ℝ → E)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hf : IntervalIntegrable (fun t => ⟪f t, z t⟫_ℝ) volume q b)
    (hR : ∀ j, IntervalIntegrable (fun t => ⟪R j t, z t⟫_ℝ) volume q b)
    (hhalf : |⟪y q, z q⟫_ℝ| = frontier / 2) (hhit : frontier ≤ |⟪y b, z b⟫_ℝ|) :
    frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∨
      ∃ j, frontier / (4 * (N : ℝ)) ≤ |∫ t in q..b, ⟪R j t, z t⟫_ℝ| := by
  let I := ∫ t in q..b, ⟪f t, z t⟫_ℝ
  let S (j : Fin N) := ∫ t in q..b, ⟪R j t, z t⟫_ℝ
  have hsum : IntervalIntegrable (fun t => ∑ j, ⟪R j t, z t⟫_ℝ) volume q b := by
    have hfun : (∑ j : Fin N, fun t => ⟪R j t, z t⟫_ℝ) = (fun t => ∑ j, ⟪R j t, z t⟫_ℝ) := by
      funext t
      rw [Finset.sum_apply]
    rw [← hfun]
    exact IntervalIntegrable.sum Finset.univ fun j _ => hR j
  have hbalance : ⟪y b, z b⟫_ℝ - ⟪y q, z q⟫_ℝ = I + ∑ j, S j := by
    have h := annular_adjoint_pairing_balance haq hqb A hy hz
      (by simpa only [inner_add_left, sum_inner] using hf.add hsum)
    simpa only [inner_add_left, sum_inner, intervalIntegral.integral_add hf hsum,
      intervalIntegral.integral_finset_sum (fun j _ => hR j), I, S] using h
  have hgap : frontier / 2 ≤ |I + ∑ j, S j| := by
    rw [← hbalance]
    calc
      _ ≤ |⟪y b, z b⟫_ℝ| - |⟪y q, z q⟫_ℝ| := by rw [hhalf]; linarith only [hhit]
      _ ≤ _ := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
  by_cases hmain : frontier / 4 ≤ |I|
  · exact Or.inl hmain
  have hsumLarge : frontier / 4 ≤ ∑ j, |S j| := by
    have h := hgap.trans ((abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)))
    linarith only [h, lt_of_not_ge hmain]
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  obtain ⟨j, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => |S j|) hne
  have hbound : (∑ i, |S i|) ≤ (N : ℝ) * |S j| := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i hi => hmax i hi)
  refine Or.inr ⟨j, (div_le_iff₀ (by positivity : 0 < 4 * (N : ℝ))).mpr ?_⟩
  linarith only [hsumLarge.trans hbound]

/-- The finite-section backward test of a terminal hit gives a reset hit,
    a residual detection, or a retained quadratic pairing on the bounded
    half-frontier window. -/
theorem exists_annular_adjoint_first_crossing [CompleteSpace E] [FiniteDimensional ℝ E]
    {a b κ frontier cap : ℝ} {N : ℕ} (hab : a ≤ b) (hκ : 0 < κ)
    (hfrontier : 0 < frontier) (hcap : 0 < cap) (hN : 0 < N)
    (A : ℝ → E →L[ℝ] E) (hA : ContinuousOn A (Icc a b))
    (hcoercive : ∀ t ∈ Icc a b, ∀ x, κ * ‖x‖ ^ 2 ≤ ⟪x, A t x⟫_ℝ)
    {y f : ℝ → E} (R : Fin N → ℝ → E) (φ : E) (hφ : ‖φ‖ = 1)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (-(A t) (y t) + (f t + ∑ j, R j t)) (Icc a b) t)
    (hf : ContinuousOn f (Icc a b)) (hR : ∀ j, ContinuousOn (R j) (Icc a b))
    (hsize : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap) (hhit : frontier ≤ |⟪y b, φ⟫_ℝ|) :
    ∃ z : ℝ → E, z b = φ ∧ (∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t) ∧
      (∀ t ∈ Icc a b, ‖z t‖ ≤ Real.exp (-κ * (b - t))) ∧ (∫ t in a..b, ‖z t‖ ^ 2) ≤ 1 / (2 * κ) ∧
      (frontier / 2 ≤ |⟪y a, z a⟫_ℝ| ∨ ∃ q ∈ Ioo a b, |⟪y q, z q⟫_ℝ| = frontier / 2 ∧
        (∀ t ∈ Ioc q b, frontier / 2 < |⟪y t, z t⟫_ℝ|) ∧ b - q ≤ Real.log (2 * cap / frontier) / κ ∧
        (frontier / 4 ≤ |∫ t in q..b, ⟪f t, z t⟫_ℝ| ∨
          ∃ j, frontier / (4 * (N : ℝ)) ≤ |∫ t in q..b, ⟪R j t, z t⟫_ℝ|)) := by
  obtain ⟨z, hterm, hz, hdecay⟩ := exists_backward_annular_adjoint hab hκ.le A hA hcoercive φ
  have hyc : ContinuousOn y (Icc a b) := fun t ht => (hy t ht).continuousWithinAt
  have hzc : ContinuousOn z (Icc a b) := fun t ht => (hz t ht).continuousWithinAt
  have hd (t : ℝ) (ht : t ∈ Icc a b) : ‖z t‖ ≤ Real.exp (-κ * (b - t)) := by
    simpa only [hφ, mul_one] using hdecay t ht
  refine ⟨z, hterm, hz, hd, ?_, ?_⟩
  · simpa only [hφ, one_pow] using integral_sq_norm_annular_adjoint_le hab hκ hzc hdecay
  by_cases hr : frontier / 2 ≤ |⟪y a, z a⟫_ℝ|
  · exact Or.inl hr
  obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := exists_last_annular_adjoint_half_crossing hab hκ hfrontier hcap
    hyc hzc hsize hd (lt_of_not_ge hr) (by rwa [hterm])
  have hI : Icc q b ⊆ Icc a b := Icc_subset_Icc_left hq.1.le
  refine Or.inr ⟨q, hq, hhalf, hafter, hwindow, annular_adjoint_forcing_or_residual hq.1.le hq.2.le hN A R hy hz
    (((hf.inner hzc).mono hI).intervalIntegrable_of_Icc hq.2.le)
    (fun j => (((hR j).inner hzc).mono hI).intervalIntegrable_of_Icc hq.2.le) hhalf (by rwa [hterm])⟩

end NavierStokes
