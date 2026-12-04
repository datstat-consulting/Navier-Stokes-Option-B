import PeriodicAnnularSupDerivative
import PeriodicAnnularSupFirstHit
import PeriodicWavelengthCellMass
import AffineCutoffGradientProduct

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem norm_space_le_norm_complexAffineVelocity (v : Space) : ‖v‖ ≤ ‖complexAffineVelocity v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have h := PiLp.norm_apply_le (complexAffineVelocity v) i
  change ‖(v i : ℂ)‖ ≤ ‖complexAffineVelocity v‖ at h
  simpa only [Complex.norm_real] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3800000 in
/-- The actual symmetric annular velocity at a critical point has a
    reciprocal-wavelength mass in its cell. One fixed cutoff produces
    a nonzero normalized Euclidean field at every such point. -/
theorem exists_periodicTerminalAnnular_pointCore {c A : ℝ} (hc : 0 < c) (hA : 0 < A) :
    ∃ D > (0 : ℝ), let r := c / (2 * (D * A))
      ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
        (∀ y, |χ y| ≤ 1) ∧ (∀ y ∈ Metric.closedBall (0 : V) r, χ y = 1) ∧
        ∃ m > (0 : ℝ), ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w →
          ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
          ∀ {a : ℝ}, 0 < a → (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) →
          let v := periodicTerminalAnnularVelocity S w
          (∀ x, ‖v x‖ ≤ A * a) → ∀ center : Space, c * a ≤ ‖v center‖ →
          c ^ 5 / (4 * (D * A) ^ 3 * a) ≤ ∫ x in Metric.closedBall center (r / a), squaredSpeed (v x) ∧
          ∃ U : Packet, (∀ᵐ y ∂vol, U y =
            complexAffineVelocity (χ y • (a⁻¹ • v (center + a⁻¹ • chart y)))) ∧ m ≤ ‖U‖ ^ 2 := by
  obtain ⟨D, hD, hBernstein⟩ := exists_periodicTerminalAnnularVelocity_supDerivative_bound
  let r := c / (2 * (D * A))
  have hr : 0 < r := by dsimp only [r]; positivity
  let χ : ContDiffBump (0 : V) := ⟨r, r + 1, hr, lt_add_one _⟩
  let B := Metric.ball (0 : V) r
  let m := (vol B).toReal * (c / 2) ^ 2
  have hBne : vol B ≠ ⊤ := measure_ball_ne_top
  have hm : 0 < m := mul_pos
    (ENNReal.toReal_pos (Metric.measure_ball_pos vol 0 hr).ne' hBne)
    (sq_pos_of_pos (half_pos hc))
  have hOne (y : V) (hy : y ∈ Metric.closedBall 0 r) : χ y = 1 := χ.one_of_mem_closedBall hy
  refine ⟨D, hD, χ, χ.contDiff, χ.hasCompactSupport, fun y => (abs_of_nonneg χ.nonneg).trans_le χ.le_one,
    hOne, m, hm, ?_⟩
  intro w hw S hSym a ha hModes v hsup center hpoint
  have hDa : 0 < D * A := mul_pos hD hA
  have hd (y : Space) : ‖fderiv ℝ v y‖ ≤ (D * A) * a ^ 2 :=
    (hBernstein hw S hSym ha (mul_nonneg hA.le ha.le) hModes hsup y).trans_eq (by ring)
  have hdiff : Differentiable ℝ v :=
    (smooth_periodicTerminalAnnularVelocity S w).differentiable (by simp)
  have hScaleRadius : r / a = c / (2 * (D * A) * a) := by dsimp only [r]; rw [div_div]
  refine ⟨?_, ?_⟩
  · rw [hScaleRadius]
    exact reciprocal_scale_le_integral_squaredSpeed_wavelengthCell hdiff center ha hc hDa hpoint (fun y _ => hd y)
  let pos (y : V) := center + a⁻¹ • chart y
  let field (y : V) := complexAffineVelocityCLM (χ y • (a⁻¹ • v (pos y)))
  have hpos : Continuous pos := continuous_const.add (chart.continuous.const_smul _)
  have hfield : Continuous field := complexAffineVelocityCLM.continuous.comp
    (χ.continuous.smul ((hdiff.continuous.comp hpos).const_smul _))
  have hcompact : HasCompactSupport field := by
    apply χ.hasCompactSupport.mono'
    intro y hy
    by_contra hn
    apply hy
    change complexAffineVelocityCLM (χ y • (a⁻¹ • v (pos y))) = 0
    rw [image_eq_zero_of_notMem_tsupport hn, zero_smul, map_zero]
  have hMem : MemLp field 2 vol := hfield.memLp_of_hasCompactSupport hcompact
  let U : Packet := hMem.toLp field
  have hU : ∀ᵐ y ∂vol, U y = field y := hMem.coeFn_toLp
  refine ⟨U, hU, ?_⟩
  have hFieldLower (y : V) (hy : y ∈ B) : c / 2 ≤ ‖field y‖ := by
    have hy' : y ∈ Metric.closedBall (0 : V) r := Metric.ball_subset_closedBall hy
    have hyChart : ‖chart y‖ ≤ r := by
      have hChart : ‖chart y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
        fun i => PiLp.norm_apply_le y i
      exact hChart.trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hy')
    have hyPos : pos y ∈ Metric.closedBall center (c / (2 * (D * A) * a)) := by
      rw [Metric.mem_closedBall, dist_eq_norm, ← hScaleRadius]
      change ‖center + a⁻¹ • chart y - center‖ ≤ r / a
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm r]
      exact mul_le_mul_of_nonneg_left hyChart (inv_nonneg.mpr ha.le)
    have hnorm := half_amplitude_le_norm_on_wavelengthCell hdiff center ha hc hDa hpoint
      (fun z _ => hd z) hyPos
    have hscale : c / 2 ≤ ‖a⁻¹ • v (pos y)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), ← div_eq_inv_mul]
      exact (le_div_iff₀ ha).mpr (by linarith only [hnorm])
    change c / 2 ≤ ‖complexAffineVelocity (χ y • (a⁻¹ • v (pos y)))‖
    rw [hOne y hy', one_smul]
    exact hscale.trans (norm_space_le_norm_complexAffineVelocity _)
  letI : IsFiniteMeasure ((vol).restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hBne.lt_top⟩
  have hInt : Integrable (fun y => ‖U y‖ ^ 2) vol :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable U)).mp (Lp.memLp U)
  have hLower : ∀ᵐ y ∂((vol).restrict B), (c / 2) ^ 2 ≤ ‖U y‖ ^ 2 := by
    filter_upwards [ae_restrict_of_ae hU, ae_restrict_mem measurableSet_ball] with y hy hyB
    rw [hy]
    exact pow_le_pow_left₀ (half_pos hc).le (hFieldLower y hyB) 2
  calc
    _ = ∫ _y in B, (c / 2) ^ 2 := (setIntegral_const _).symm
    _ ≤ ∫ y in B, ‖U y‖ ^ 2 := integral_mono_ae (integrable_const _) hInt.integrableOn hLower
    _ ≤ ∫ y : V, ‖U y‖ ^ 2 := setIntegral_le_integral hInt (Eventually.of_forall fun _ => sq_nonneg _)
    _ = _ := integral_sq_norm_lp_eq U

set_option maxHeartbeats 2400000 in
/-- Select the core on the physical first amplitude crossing after the
    regular reset. Its cutoff and norm lower bound are fixed before the
    terminal section and the center are selected. -/
theorem SolvesOn.exists_periodicTerminalAnnular_pointCore_at_firstHit
    {T ν r c : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (hc : 0 < c) :
    ∃ Λ ≥ (1 : ℝ), ∃ D > (0 : ℝ), ∃ χ : V → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
      (∀ y, |χ y| ≤ 1) ∧ ∃ m > (0 : ℝ),
      ∀ a ≥ Λ, ∀ S : Finset WaveVector, (∀ k, -k ∈ S ↔ k ∈ S) →
      (∀ k ∈ S, frequencyMagnitude k ≤ 4 * a) → ∀ (corner : Space) {s : ℝ}, r ≤ s → s < T →
      let v (t : ℝ) := periodicTerminalAnnularVelocity S (fun x => u (x, t))
      (∃ x, c * a ≤ ‖v s x‖) →
      ∃ t ∈ Ioc r s, ∃ center ∈ periodicCell corner,
        ‖v t center‖ = c * a ∧ (∀ y, ‖v t y‖ ≤ c * a) ∧
        (∀ q ∈ Ico r t, ∀ y, ‖v q y‖ < c * a) ∧
        c ^ 5 / (4 * (D * c) ^ 3 * a) ≤
          (∫ x in Metric.closedBall center (c / (2 * (D * c)) / a), squaredSpeed (v t x)) ∧
        ∃ U : Packet, (∀ᵐ y ∂vol, U y =
          complexAffineVelocity (χ y • (a⁻¹ • v t (center + a⁻¹ • chart y)))) ∧ m ≤ ‖U‖ ^ 2 := by
  obtain ⟨Λ, hΛ, hFirst⟩ := hu.exists_periodicTerminalAnnularSup_firstHit_of_critical hr hc
  obtain ⟨D, hD, χ, hχ, hcχ, hχ₁, _, m, hm, hCore⟩ := exists_periodicTerminalAnnular_pointCore hc hc
  refine ⟨Λ, hΛ, D, hD, χ, hχ, hcχ, hχ₁, m, hm, ?_⟩
  intro a ha S hSym hModes corner s hrs hs v hHit
  obtain ⟨t, ht, center, hcenter, hfront, hUpper, hBefore⟩ := hFirst a ha S corner hrs hs hHit
  have htT : t ∈ Ico 0 T := ⟨hr.1.trans ht.1.le, ht.2.trans_lt hs⟩
  have ha' : 0 < a := zero_lt_one.trans_le (hΛ.trans ha)
  obtain ⟨hMass, hPacket⟩ := hCore (hu.smoothPeriodicSolenoidal_slice htT) S hSym ha' hModes hUpper center hfront.ge
  exact ⟨t, ht, center, hcenter, hfront, hUpper, hBefore, hMass, hPacket⟩

#print axioms exists_periodicTerminalAnnular_pointCore
#print axioms SolvesOn.exists_periodicTerminalAnnular_pointCore_at_firstHit

end NavierStokes
