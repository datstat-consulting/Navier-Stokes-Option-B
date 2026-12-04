import PeriodicAffineSourceFrequencyIntegral
import FourierProducts

open Filter MeasureTheory Set

namespace NavierStokes

/-- Products of two absolutely summable scalar families are summable on
    their product index set. -/
theorem summable_norm_mul_pair_general {α β : Type*} {a : α → ℂ} {b : β → ℂ}
    (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun k => ‖b k‖)) :
    Summable (fun p : α × β => ‖a p.1‖ * ‖b p.2‖) := by
  apply (summable_prod_of_nonneg fun p => mul_nonneg (norm_nonneg _) (norm_nonneg _)).mpr
  refine ⟨fun n => hb.mul_left (‖a n‖), ?_⟩
  simpa only [hb.tsum_mul_left] using ha.mul_right (∑' k, ‖b k‖)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A compact affine profile may be integrated against two absolutely
    convergent periodic Fourier series term by term. -/
theorem integral_affineProfile_mul_twoFourierSeries
    {α β : Type*} [Countable α] [Countable β] (wave₁ : α → WaveVector) (wave₂ : β → WaveVector)
    (B : Space →L[ℝ] Space) (center : Space) {F : Space → ℂ}
    (hF : Continuous F) (hc : HasCompactSupport F)
    {a : α → ℂ} {b : β → ℂ} (ha : Summable (fun n => ‖a n‖)) (hb : Summable (fun k => ‖b k‖)) :
    (∫ y, F y * ((∑' n, a n * modeCharacter (wave₁ n) (B y + center)) *
      (∑' k, b k * modeCharacter (wave₂ k) (B y + center)))) =
      ∑' p : α × β, a p.1 * b p.2 * affineScalarFourierTest B center F (wave₁ p.1 + wave₂ p.2) := by
  let h (p : α × β) (y : Space) := F y *
    ((a p.1 * modeCharacter (wave₁ p.1) (B y + center)) * (b p.2 * modeCharacter (wave₂ p.2) (B y + center)))
  let L := ∫ y, ‖F y‖
  have hFi : Integrable (fun y => ‖F y‖) := hF.norm.integrable_of_hasCompactSupport (hc.comp_left norm_zero)
  have hI (p : α × β) : Integrable (h p) := by
    have hcont : Continuous (h p) := hF.mul
      ((continuous_const.mul ((smooth_modeCharacter (wave₁ p.1)).continuous.comp (B.continuous.add continuous_const))).mul
        (continuous_const.mul ((smooth_modeCharacter (wave₂ p.2)).continuous.comp (B.continuous.add continuous_const))))
    apply hcont.integrable_of_hasCompactSupport
    apply hc.of_isClosed_subset (isClosed_tsupport _)
    exact closure_mono fun y hy hz => hy (by simp [h, hz])
  have hnorm (p : α × β) :
      (∫ y, ‖h p y‖) = (‖a p.1‖ * ‖b p.2‖) * L := by
    calc
      _ = ∫ y, (‖a p.1‖ * ‖b p.2‖) * ‖F y‖ := by
        apply integral_congr_ae
        filter_upwards [] with y
        simp only [h, norm_mul, norm_modeCharacter, mul_one]
        ring
      _ = _ := by rw [integral_const_mul]
  have hsum : Summable (fun p : α × β => ∫ y, ‖h p y‖) := by
    have hmajor := (summable_norm_mul_pair_general (a := a) (b := b) ha hb).mul_right L
    exact hmajor.congr (fun p => (hnorm p).symm)
  have hpoint (y : Space) : (∑' p, h p y) = F y *
      ((∑' n, a n * modeCharacter (wave₁ n) (B y + center)) *
        (∑' k, b k * modeCharacter (wave₂ k) (B y + center))) := by
    let f (n : α) := a n * modeCharacter (wave₁ n) (B y + center)
    let g (k : β) := b k * modeCharacter (wave₂ k) (B y + center)
    have hf : Summable f := Summable.of_norm (by simpa only [f, norm_mul, norm_modeCharacter, mul_one] using ha)
    have hg : Summable g := Summable.of_norm (by simpa only [g, norm_mul, norm_modeCharacter, mul_one] using hb)
    have hp : Summable (fun p : α × β => f p.1 * g p.2) := Summable.of_norm (by
      simpa only [f, g, norm_mul, norm_modeCharacter, mul_one] using summable_norm_mul_pair_general (a := a) (b := b) ha hb)
    change (∑' p : α × β, F y * (f p.1 * g p.2)) = F y * ((∑' n, f n) * ∑' k, g k)
    rw [tsum_mul_left, hf.tsum_mul_tsum hg hp]
  have hcoef (p : α × β) : (∫ y, h p y) =
      a p.1 * b p.2 * affineScalarFourierTest B center F (wave₁ p.1 + wave₂ p.2) := by
    unfold affineScalarFourierTest
    calc
      _ = ∫ y, (a p.1 * b p.2) * (F y * modeCharacter (wave₁ p.1 + wave₂ p.2) (B y + center)) := by
        apply integral_congr_ae
        filter_upwards [] with y
        rw [modeCharacter_add]
        dsimp only [h]
        ring
      _ = _ := integral_const_mul _ _
  calc
    _ = ∫ y, ∑' p, h p y := integral_congr_ae (Eventually.of_forall fun y => (hpoint y).symm)
    _ = ∑' p, ∫ y, h p y := (integral_tsum_of_summable_integral_norm hI hsum).symm
    _ = _ := tsum_congr hcoef

end NavierStokes
