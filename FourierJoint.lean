import FourierHigherTime

/-!
# Joint differentiation of the Fourier synthesis

On a bounded open time strip, the primitives extending the coefficients have
uniform summable derivative bounds. The resulting Fréchet derivative
restricts to the closed time interval, including both endpoints.
-/

open Set
open scoped ContDiff

namespace NavierStokes

noncomputable def spacetimeFourierSeries (a : ℝ → WaveVector → ℂ) (z : Spacetime) : ℂ :=
  scalarFourierSeries (a z.2) z.1

private noncomputable abbrev spaceProjection : Spacetime →L[ℝ] Space := ContinuousLinearMap.fst ℝ Space ℝ
private noncomputable abbrev timeProjection : Spacetime →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ Space ℝ

private noncomputable def jointModeDerivative (k : WaveVector) (a d : ℂ) (x : Space) : Spacetime →L[ℝ] ℂ :=
  ((a * modeCharacter k x) • modePhase k).comp spaceProjection +
    timeProjection.smulRight (d * modeCharacter k x)

private theorem jointModeDerivative_apply (k : WaveVector) (a d : ℂ) (x : Space) (w : Spacetime) :
    jointModeDerivative k a d x w =
      (a * modeCharacter k x) * modePhase k w.1 + (w.2 : ℂ) * (d * modeCharacter k x) := rfl

private theorem hasFDerivAt_jointMode {A : ℝ → ℂ} {d : ℂ} (k : WaveVector) (z : Spacetime)
    (hA : HasDerivAt A d z.2) :
    HasFDerivAt (fun w : Spacetime => A w.2 * modeCharacter k w.1)
      (jointModeDerivative k (A z.2) d z.1) z := by
  letI : ContinuousSMul ℝ ℂ := by
    constructor
    change Continuous (fun w : ℝ × ℂ => (w.1 : ℂ) * w.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  have ht := hA.hasFDerivAt.comp z timeProjection.hasFDerivAt
  have hx := (hasFDerivAt_modeCharacter k z.1).comp z spaceProjection.hasFDerivAt
  have h := HasFDerivAt.mul (𝕜 := ℝ) ht hx
  convert h using 1
  apply ContinuousLinearMap.ext
  intro w
  change (A z.2 * modeCharacter k z.1) * modePhase k w.1 + (w.2 : ℂ) * (d * modeCharacter k z.1) =
    A z.2 * (modeCharacter k z.1 * modePhase k w.1) + modeCharacter k z.1 * ((w.2 : ℂ) * d)
  ring

private theorem norm_jointModeDerivative_le (k : WaveVector) (a d : ℂ) (x : Space) :
    ‖jointModeDerivative k a d x‖ ≤ (2 * Real.pi) * (waveWeight 1 k * ‖a‖) + ‖d‖ := by
  have hW : 0 ≤ waveWeight 1 k := waveWeight_nonneg 1 k
  have hs : waveSize k ≤ waveWeight 1 k := by
    rw [waveWeight, pow_one]
    exact le_add_of_nonneg_left zero_le_one
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  have hphase : ‖modePhase k w.1‖ ≤ ((2 * Real.pi) * waveWeight 1 k) * ‖w‖ := by
    refine ((modePhase k).le_opNorm w.1).trans (mul_le_mul ?_ (norm_fst_le w) (norm_nonneg _) (by positivity))
    exact (norm_modePhase_le k).trans (mul_le_mul_of_nonneg_left hs (by positivity))
  rw [jointModeDerivative_apply]
  calc
    _ ≤ ‖(a * modeCharacter k x) * modePhase k w.1‖ + ‖(w.2 : ℂ) * (d * modeCharacter k x)‖ := norm_add_le _ _
    _ = ‖a‖ * ‖modePhase k w.1‖ + ‖w.2‖ * ‖d‖ := by
      simp only [norm_mul, norm_modeCharacter, mul_one, Complex.norm_real]
    _ ≤ ‖a‖ * (((2 * Real.pi) * waveWeight 1 k) * ‖w‖) + ‖w‖ * ‖d‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hphase (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (norm_snd_le w) (norm_nonneg _))
    _ = _ := by ring

theorem spacetimeFourierSeries_hasFDerivWithinAt {T : ℝ} (hT : 0 ≤ T) {a d : ℝ → WaveVector → ℂ}
    (ha : UniformFourierDecayOn (Icc 0 T) a) (hd : UniformFourierDecayOn (Icc 0 T) d)
    (hcd : ∀ k, ContinuousOn (fun t => d t k) (Icc 0 T)) (hda : ModeHasDerivOn T a d)
    {z : Spacetime} (hz : z ∈ (univ : Set Space) ×ˢ Icc 0 T) :
    HasFDerivWithinAt (spacetimeFourierSeries a)
      ((fderiv ℝ (scalarFourierSeries (a z.2)) z.1).comp spaceProjection +
        timeProjection.smulRight (scalarFourierSeries (d z.2) z.1))
      (univ ×ˢ Icc 0 T) z := by
  let S : Set Spacetime := (univ : Set Space) ×ˢ Ioo (-1) (T + 1)
  have hS : IsOpen S := isOpen_univ.prod isOpen_Ioo
  have hSpre : IsPreconnected S := ((convex_univ (𝕜 := ℝ) (E := Space)).prod (convex_Ioo (-1 : ℝ) (T + 1))).isPreconnected
  have hsub : (univ : Set Space) ×ˢ Icc 0 T ⊆ S := fun y hy =>
    ⟨mem_univ _, by constructor <;> linarith [hy.2.1, hy.2.2]⟩
  have h0S : (0 : Spacetime) ∈ S := ⟨mem_univ _, by change -1 < (0 : ℝ) ∧ 0 < T + 1; constructor <;> linarith⟩
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  let A (k : WaveVector) := intervalPrimitiveExtension hT (fun t => a t k) (fun t => d t k)
  let D (k : WaveVector) (t : ℝ) := d (projIcc 0 T hT t) k
  let F (k : WaveVector) (y : Spacetime) := A k y.2 * modeCharacter k y.1
  let DF (k : WaveVector) (y : Spacetime) := jointModeDerivative k (A k y.2) (D k y.2) y.1
  have hA (k : WaveVector) (t : ℝ) : HasDerivAt (A k) (D k t) t :=
    intervalPrimitiveExtension_hasDerivAt hT (hcd k) t
  have hAeq (k : WaveVector) (t : ℝ) (ht : t ∈ Icc 0 T) : A k t = a t k :=
    intervalPrimitiveExtension_eq hT (hcd k) (hda k) ht
  have hDeq (k : WaveVector) (t : ℝ) (ht : t ∈ Icc 0 T) : D k t = d t k := by
    change d (projIcc 0 T hT t) k = d t k
    rw [projIcc_of_mem hT ht]
  obtain ⟨g₀, hg₀, _, ha₀⟩ := ha.summable_majorant 1
  obtain ⟨g₁, hg₁, hgn₁, hd₁⟩ := hd.summable_majorant 1
  let g k := (2 * Real.pi) * (g₀ k + (T + 1) * g₁ k) + g₁ k
  have hg : Summable g := ((hg₀.add (hg₁.mul_left (T + 1))).mul_left (2 * Real.pi)).add hg₁
  have hW (k : WaveVector) : 1 ≤ waveWeight 1 k := by
    rw [waveWeight, pow_one]
    exact le_add_of_nonneg_right (waveSize_nonneg k)
  have hWpos (k : WaveVector) : 0 < waveWeight 1 k := waveWeight_pos 1 k
  have hbound (k : WaveVector) (y : Spacetime) (hy : y ∈ S) : ‖DF k y‖ ≤ g k := by
    have hlen : |y.2| ≤ T + 1 := abs_le.mpr ⟨by linarith [hy.2.1], hy.2.2.le⟩
    have hdB (s : ℝ) (hs : s ∈ Icc 0 T) : ‖d s k‖ ≤ g₁ k / waveWeight 1 k := by
      rw [le_div_iff₀ (hWpos k), mul_comm]
      exact hd₁ s hs k
    have haB := norm_intervalPrimitiveExtension_le (a := fun s => a s k) hT hdB y.2
    have hmul : waveWeight 1 k * ‖A k y.2‖ ≤ g₀ k + (T + 1) * g₁ k := by
      calc
        _ ≤ waveWeight 1 k * (‖a 0 k‖ + g₁ k / waveWeight 1 k * |y.2|) :=
          mul_le_mul_of_nonneg_left haB (hWpos k).le
        _ = waveWeight 1 k * ‖a 0 k‖ + |y.2| * g₁ k := by field_simp [(hWpos k).ne']
        _ ≤ _ := add_le_add (ha₀ 0 ht₀ k) (mul_le_mul_of_nonneg_right hlen (hgn₁ k))
    have hD : ‖D k y.2‖ ≤ g₁ k :=
      (le_mul_of_one_le_left (norm_nonneg _) (hW k)).trans
        (hd₁ _ (projIcc 0 T hT y.2).property k)
    exact (norm_jointModeDerivative_le k (A k y.2) (D k y.2) y.1).trans
      (add_le_add (mul_le_mul_of_nonneg_left hmul (by positivity)) hD)
  obtain ⟨M₀, _, hm₀⟩ := ha.uniform_moment 0
  obtain ⟨M₁, _, hm₁⟩ := ha.uniform_moment 1
  obtain ⟨M₂, _, hm₂⟩ := hd.uniform_moment 0
  have ha₀sum (s : ℝ) (hs : s ∈ Icc 0 T) : Summable (fun k => ‖a s k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using (hm₀ s hs).1
  have hd₀sum : Summable (fun k => ‖d z.2 k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using (hm₂ z.2 hz.2).1
  have hstart : Summable (fun k => F k (0 : Spacetime)) := by
    apply Summable.of_norm
    simpa only [F, Prod.snd_zero, Prod.fst_zero, hAeq _ _ ht₀, norm_mul, norm_modeCharacter, mul_one]
      using ha₀sum 0 ht₀
  have hDF : HasFDerivAt (fun y : Spacetime => ∑' k, F k y) (∑' k, DF k z) z :=
    hasFDerivAt_tsum_of_isPreconnected hg hS hSpre (fun k y _ => hasFDerivAt_jointMode k y (hA k y.2))
      hbound h0S hstart (hsub hz)
  have hnorm : Summable (fun k => ‖DF k z‖) :=
    hg.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => hbound k z (hsub hz))
  have hJac : (∑' k, DF k z) = (fderiv ℝ (scalarFourierSeries (a z.2)) z.1).comp spaceProjection +
      timeProjection.smulRight (scalarFourierSeries (d z.2) z.1) := by
    apply ContinuousLinearMap.ext
    intro w
    let L := ContinuousLinearMap.apply ℝ ℂ w
    change L (∑' k, DF k z) = _
    rw [L.map_tsum hnorm.of_norm]
    have hev (k : WaveVector) : L (DF k z) =
        (a z.2 k * modeCharacter k z.1) * modePhase k w.1 + (w.2 : ℂ) * (d z.2 k * modeCharacter k z.1) := by
      change jointModeDerivative k (A k z.2) (D k z.2) z.1 w = _
      rw [hAeq k z.2 hz.2, hDeq k z.2 hz.2, jointModeDerivative_apply]
    simp_rw [hev]
    have hs := hasSum_scalarFourierSeries_fderiv_apply (ha₀sum z.2 hz.2) (hm₁ z.2 hz.2).1 z.1 w.1
    have hs' : Summable (fun k => d z.2 k * modeCharacter k z.1) :=
      Summable.of_norm (by simpa only [norm_mul, norm_modeCharacter, mul_one] using hd₀sum)
    rw [hs.summable.tsum_add (hs'.mul_left (w.2 : ℂ)), hs.tsum_eq, hs'.tsum_mul_left]
    rfl
  rw [hJac] at hDF
  have he (y : Spacetime) (hy : y ∈ (univ : Set Space) ×ˢ Icc 0 T) :
      spacetimeFourierSeries a y = ∑' k, F k y :=
    tsum_congr fun k => by
      change a y.2 k * modeCharacter k y.1 = A k y.2 * modeCharacter k y.1
      rw [hAeq k y.2 hy.2]
  exact hDF.hasFDerivWithinAt.congr he (he z hz)

end NavierStokes
