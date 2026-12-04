import AnnularFourierFrontier
import PeriodicLowFrequencyAffine
import PeriodicCoreEquation
import PeriodicCoreStopping
import FourierWavelengthPayment

/-!
# Annular energy bounds for a finite input cutoff

The two low inputs cannot reach the annular output. In the mixed term the
low input pays in Fourier mass and the high input pays in square-sum
energy. Thus the estimate uses a high-input energy cap independent of the
upper cutoff.
-/

open Filter MeasureTheory Set
open scoped BigOperators Topology

namespace NavierStokes

private theorem sum_weighted_absoluteConvolution_le {D A : Finset WaveVector}
    {a b v : WaveVector → ComplexVelocity} (ha : ∀ k ∉ A, a k = 0)
    (hb : Summable (fun k => ‖b k‖ ^ 2)) :
    (∑ k ∈ D, ‖v k‖ * ∑' l, ‖a l‖ * ‖b (k - l)‖) ≤
      (∑ l ∈ A, ‖a l‖) * (Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2) * Real.sqrt (∑' l, ‖b l‖ ^ 2)) := by
  classical
  have hsum (l : WaveVector) : (∑ k ∈ D, ‖v k‖ * ‖b (k - l)‖) ≤
      Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2) * Real.sqrt (∑' k, ‖b k‖ ^ 2) := by
    let e : WaveVector ≃ WaveVector := Equiv.subRight l
    have hshift : (∑ k ∈ D, ‖b (k - l)‖ ^ 2) ≤ ∑' k, ‖b k‖ ^ 2 := by
      have heq : (∑ k ∈ D.image e, ‖b k‖ ^ 2) = ∑ k ∈ D, ‖b (e k)‖ ^ 2 :=
        Finset.sum_image e.injective.injOn
      exact heq.symm.trans_le (hb.sum_le_tsum _ fun _ _ => sq_nonneg _)
    exact (Real.sum_mul_le_sqrt_mul_sqrt D (fun k => ‖v k‖) (fun k => ‖b (k - l)‖)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hshift) (Real.sqrt_nonneg _))
  have hcut (k : WaveVector) : (∑' l, ‖a l‖ * ‖b (k - l)‖) = ∑ l ∈ A, ‖a l‖ * ‖b (k - l)‖ :=
    tsum_eq_sum fun l hl => by rw [ha l hl, norm_zero, zero_mul]
  calc
    _ = ∑ l ∈ A, ‖a l‖ * ∑ k ∈ D, ‖v k‖ * ‖b (k - l)‖ := by
      simp_rw [hcut, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => by ring
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (hsum l) (norm_nonneg _)

/-- The mass of one finite input and the square-sum energy of the other
    control both orders of the mixed annular convection term. -/
theorem norm_fourierOutputPairing_mixed_le_of_input_mass_energy
    {D A : Finset WaveVector} {a b v : WaveVector → ComplexVelocity} {R : ℝ} (hR : 0 ≤ R)
    (hD : ∀ k ∈ D, frequencyMagnitude k ≤ R) (ha : ∀ k ∉ A, a k = 0)
    (hb₁ : Summable (fun k => ‖b k‖)) (hb₂ : Summable (fun k => ‖b k‖ ^ 2)) :
    let C := 36 * R * (∑ l ∈ A, ‖a l‖) *
      (Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2) * Real.sqrt (∑' l, ‖b l‖ ^ 2))
    ‖fourierOutputPairing D (fullProjectedConvection a b) v‖ ≤ C ∧
      ‖fourierOutputPairing D (fullProjectedConvection b a) v‖ ≤ C := by
  intro C
  have ha₁ : Summable (fun k => ‖a k‖) :=
    summable_of_ne_finset_zero (s := A) fun k hk => by rw [ha k hk, norm_zero]
  let conv (k : WaveVector) := ∑' l, ‖a l‖ * ‖b (k - l)‖
  have hconv (k : WaveVector) : 0 ≤ conv k := tsum_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hswap (k : WaveVector) : (∑' l, ‖b l‖ * ‖a (k - l)‖) = conv k := by
    let e := Equiv.subLeft k
    have he := e.tsum_eq (fun l => ‖b l‖ * ‖a (k - l)‖)
    change (∑' l, ‖b (k - l)‖ * ‖a (k - (k - l))‖) = _ at he
    refine he.symm.trans (tsum_congr fun l => ?_)
    simp only [sub_sub_cancel]
    exact mul_comm _ _
  have hbound (f : WaveVector → ComplexVelocity)
      (hf : ∀ k ∈ D, ‖f k‖ ≤ (12 * frequencyMagnitude k) * conv k) :
      ‖fourierOutputPairing D f v‖ ≤ C := by
    calc
      _ ≤ ∑ k ∈ D, 3 * (‖f k‖ * ‖v k‖) := norm_fourierOutputPairing_le_sum f v
      _ ≤ ∑ k ∈ D, ((36 * R) * (‖v k‖ * conv k)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hrow := (hf k hk).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hD k hk) (by norm_num)) (hconv k))
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrow (norm_nonneg _)) (by norm_num)).trans_eq (by ring)
      _ = (36 * R) * ∑ k ∈ D, ‖v k‖ * conv k := (Finset.mul_sum _ _ _).symm
      _ ≤ C := by
        rw [show C = (36 * R) * ((∑ l ∈ A, ‖a l‖) *
            (Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2) * Real.sqrt (∑' l, ‖b l‖ ^ 2))) from by dsimp only [C]; ring]
        exact mul_le_mul_of_nonneg_left (sum_weighted_absoluteConvolution_le ha hb₂) (by positivity)
  refine ⟨hbound _ (fun k _ => norm_fullProjectedConvection_le_absolute_sum ha₁ hb₁ k), hbound _ ?_⟩
  intro k _
  rw [← hswap k]
  exact norm_fullProjectedConvection_le_absolute_sum hb₁ ha₁ k

/-- A fixed-output test on an annulus sees only the high-high and the two
    mixed interactions. The high input enters through its energy, with
    no factor depending on how many higher shells are present. -/
theorem norm_fourierOutputPairing_annular_split_le
    {D A B : Finset WaveVector} {a b v : WaveVector → ComplexVelocity} {scale radius : ℝ}
    (hscale : 0 < scale) (hRadius : 0 ≤ radius)
    (hDlo : ∀ k ∈ D, scale / 2 ≤ frequencyMagnitude k) (hDhi : ∀ k ∈ D, frequencyMagnitude k ≤ radius * scale)
    (ha : ∀ k ∉ A, a k = 0) (hb : ∀ k ∉ B, b k = 0)
    (hA : ∀ k ∈ A, frequencyMagnitude k < scale / 4) :
    let energy := ∑ k ∈ B, ‖b k‖ ^ 2
    ‖fourierOutputPairing D (fullProjectedConvection (a + b) (a + b)) v‖ ≤
      36 * radius * scale * ((∑ k ∈ D, ‖v k‖) * energy +
        2 * (∑ k ∈ A, ‖a k‖) * (Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2) * Real.sqrt energy)) := by
  intro energy
  have ha₁ : Summable (fun k => ‖a k‖) :=
    summable_of_ne_finset_zero (s := A) fun k hk => by rw [ha k hk, norm_zero]
  have hb₁ : Summable (fun k => ‖b k‖) :=
    summable_of_ne_finset_zero (s := B) fun k hk => by rw [hb k hk, norm_zero]
  have hb₂ : Summable (fun k => ‖b k‖ ^ 2) :=
    summable_of_ne_finset_zero (s := B) fun k hk => by rw [hb k hk, norm_zero, zero_pow (by decide)]
  have hsum : (∑' l, ‖b l‖ ^ 2) = energy :=
    tsum_eq_sum fun k hk => by rw [hb k hk, norm_zero, zero_pow (by decide)]
  have henergy : 0 ≤ energy := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hzero (k : WaveVector) (hk : k ∈ D) : fullProjectedConvection a a k = 0 := by
    have hterm (l : WaveVector) : convectionSummand k a a l = 0 := by
      by_cases hl : l ∈ A
      · have hnot : k - l ∉ A := by
          intro hm
          have htri := frequencyMagnitude_add_le l (k - l)
          rw [show l + (k - l) = k by abel] at htri
          linarith only [hDlo k hk, hA l hl, hA (k - l) hm, htri, hscale]
        simp [convectionSummand, ha (k - l) hnot]
      · simp [convectionSummand, ha l hl]
    simp only [fullProjectedConvection, hterm, tsum_zero, smul_zero, lerayMode_zero]
  have hadd : Summable (fun k => ‖(a + b) k‖) :=
    (ha₁.add hb₁).of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => norm_add_le (a k) (b k))
  have hsplit (k : WaveVector) :
      fullProjectedConvection (a + b) (a + b) k =
        fullProjectedConvection a a k +
          (fullProjectedConvection b a k + fullProjectedConvection a b k + fullProjectedConvection b b k) := by
    have h := fullProjectedConvection_section_core_split hadd hadd ha₁ k
    rw [show a + b - a = b by abel, sub_self] at h
    have hl : fullProjectedConvection 0 (a + b) k = 0 := by simp [fullProjectedConvection, convectionSummand]
    have hr : fullProjectedConvection (a + b) 0 k = 0 := by simp [fullProjectedConvection, convectionSummand]
    simpa only [hl, hr, add_zero] using h
  have hsplitPair : fourierOutputPairing D (fullProjectedConvection (a + b) (a + b)) v =
      fourierOutputPairing D (fullProjectedConvection b a) v + fourierOutputPairing D (fullProjectedConvection a b) v +
        fourierOutputPairing D (fullProjectedConvection b b) v := by
    rw [← fourierOutputPairing_add, ← fourierOutputPairing_add]
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Pi.add_apply, hsplit k, hzero k hk, Pi.zero_apply, zero_add]
  have hhigh (k : WaveVector) (hk : k ∈ D) : ‖fullProjectedConvection b b k‖ ≤ (12 * radius * scale) * energy := by
    have h := norm_fullProjectedConvection_le_l2 hb₁ hb₁ hb₂ hb₂ k
    rw [hsum, ← pow_two, Real.sq_sqrt henergy] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by linarith only [hDhi k hk]) henergy)
  have hHH : ‖fourierOutputPairing D (fullProjectedConvection b b) v‖ ≤
      (36 * radius * scale) * ((∑ k ∈ D, ‖v k‖) * energy) := by
    refine (norm_fourierOutputPairing_le_sum _ _).trans ?_
    calc
      _ ≤ ∑ k ∈ D, (36 * radius * scale * energy) * ‖v k‖ := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hhigh k hk) (norm_nonneg _))
          (by norm_num)).trans_eq (by ring)
      _ = _ := by rw [← Finset.mul_sum]; ring
  obtain ⟨hab, hba⟩ := norm_fourierOutputPairing_mixed_le_of_input_mass_energy
    (v := v) (mul_nonneg hRadius hscale.le) hDhi ha hb₁ hb₂
  simp only [hsum] at hab hba
  rw [hsplitPair]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hba hab)) hHH)).trans_eq (by ring)

set_option maxHeartbeats 1400000 in
/-- Below the same normalized energy threshold on every retained band,
    the annular convection charge is quadratically small. The constant
    is independent of the upper input cutoff. -/
theorem exists_uniform_annular_convection_bound_of_dyadic_caps {radius profile : ℝ}
    (hRadius : 1 ≤ radius) (hProfile : 0 < profile) :
    ∃ C > (0 : ℝ), ∀ {w : Space → Space} {L scale cutoff δ : ℝ},
      1 ≤ L → 16 * L ≤ scale → scale / 4 ≤ cutoff → 0 < δ →
      velocityFourierCoeff w 0 = 0 →
      (∑ k ∈ annularCutoffModes (4 * L), ‖velocityFourierCoeff w k‖) ≤ δ * scale →
      (∀ j : ℤ, L ≤ periodicDyadicScale j → periodicDyadicScale j ≤ cutoff →
        periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy w k) < δ ^ 2) →
      ∀ (D : Finset WaveVector) (v : WaveVector → ComplexVelocity),
        (∀ k ∈ D, scale / 2 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ radius * scale) →
        scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ profile ^ 2 →
        let f := lowInputModes cutoff (velocityFourierCoeff w)
        ‖fourierOutputPairing D (fullProjectedConvection f f) v‖ ≤ C * δ ^ 2 := by
  classical
  obtain ⟨Cmass, hCmass, hmass⟩ := exists_uniform_dyadicBand_energy_of_mass
  let K := Real.sqrt ((5 * radius) ^ 3 * profile ^ 2)
  have hRadiusPos := zero_lt_one.trans_le hRadius
  let C := 36 * radius * (32 * K + 2 * (1 + Cmass / 4) * (profile * Real.sqrt 32))
  refine ⟨C, by dsimp only [C, K]; positivity, ?_⟩
  intro w L scale cutoff δ hL hscale hU hδ hmean hsmall hcap D v hD hv f
  let S := annularCutoffModes cutoff
  let A := S.filter (fun k => frequencyMagnitude k < scale / 4)
  let B := S.filter (fun k => ¬frequencyMagnitude k < scale / 4)
  let c := velocityFourierCoeff w
  let a (k : WaveVector) := if k ∈ A then c k else 0
  let b (k : WaveVector) := if k ∈ B then c k else 0
  have hpos : 0 < scale := (show 0 < 16 * L by linarith).trans_le hscale
  have hA (k : WaveVector) (hk : k ∈ A) : frequencyMagnitude k < scale / 4 := (Finset.mem_filter.mp hk).2
  have ha (k : WaveVector) (hk : k ∉ A) : a k = 0 := if_neg hk
  have hb (k : WaveVector) (hk : k ∉ B) : b k = 0 := if_neg hk
  have hf : f = a + b := by
    funext k
    by_cases h₀ : k = 0
    · subst k
      simp [f, lowInputModes, a, b, c, hmean]
    by_cases hk : frequencyMagnitude k ≤ cutoff
    · by_cases hlow : frequencyMagnitude k < scale / 4
      · simp [f, lowInputModes, a, b, A, B, S, c, mem_annularCutoffModes, h₀, hk, hlow, not_le.mpr hlow]
      · simp [f, lowInputModes, a, b, A, B, S, c, mem_annularCutoffModes, h₀, hk, hlow, le_of_not_gt hlow]
    · simp [f, lowInputModes, a, b, A, B, S, mem_annularCutoffModes, h₀, hk]
  let E := ∑ k ∈ B, ‖b k‖ ^ 2
  have hB (k : WaveVector) (hk : k ∈ B) :
      4 * (scale / 16) ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ cutoff := by
    obtain ⟨hkS, hklo⟩ := Finset.mem_filter.mp hk
    exact ⟨by linarith only [le_of_not_gt hklo], (mem_annularCutoffModes.mp hkS).2⟩
  have hLE : L ≤ scale / 16 := by linarith only [hscale]
  have hE : E ≤ 32 / scale * δ ^ 2 := calc
    E ≤ ∑ k ∈ B, velocityModeEnergy w k := by
      exact Finset.sum_le_sum fun k hk => by simpa only [b, if_pos hk, c] using norm_velocityFourierCoeff_sq_le_modeEnergy w k
    _ ≤ 2 / (scale / 16) * δ ^ 2 := sum_modeEnergy_le_of_dyadic_caps (hL.trans hLE) B hB
      (fun j hj hj' => (hcap j (hLE.trans hj) hj').le)
    _ = _ := by ring
  let M := ∑ k ∈ A, ‖a k‖
  let P := A.filter (fun k => frequencyMagnitude k ≤ 4 * L)
  let Q := A.filter (fun k => ¬frequencyMagnitude k ≤ 4 * L)
  have hP : (∑ k ∈ P, ‖c k‖) ≤ δ * scale := by
    apply le_trans _ hsmall
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun k _ _ => norm_nonneg _)
    intro k hk
    obtain ⟨hkA, hkhi⟩ := Finset.mem_filter.mp hk
    have hkS := (Finset.mem_filter.mp hkA).1
    exact mem_annularCutoffModes.mpr ⟨(mem_annularCutoffModes.mp hkS).1, hkhi⟩
  have hQ (k : WaveVector) (hk : k ∈ Q) : 4 * L ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ scale / 4 :=
    ⟨(lt_of_not_ge (Finset.mem_filter.mp hk).2).le, (hA k (Finset.mem_filter.mp hk).1).le⟩
  have hQmass : (∑ k ∈ Q, ‖c k‖) ≤ Cmass * δ * (scale / 4) := by
    by_contra! hhigh
    obtain ⟨j, hj, hj', hE⟩ := hmass hL (by linarith only [hscale]) hδ.le Q hQ hhigh
    exact (not_lt_of_ge hE) (hcap j hj (hj'.trans hU))
  have hM : M ≤ (1 + Cmass / 4) * δ * scale := by
    have hsplit := Finset.sum_filter_add_sum_filter_not A (fun k => frequencyMagnitude k ≤ 4 * L) (fun k => ‖c k‖)
    have heq : M = ∑ k ∈ A, ‖c k‖ := Finset.sum_congr rfl fun k hk => by simp only [a, if_pos hk]
    rw [heq, ← hsplit]
    exact (add_le_add hP hQmass).trans_eq (by ring)
  have hDsub : D ⊆ annularCutoffModes (radius * scale) := by
    intro k hk
    refine mem_annularCutoffModes.mpr ⟨?_, (hD k hk).2⟩
    rintro rfl
    have hzero := (hD 0 hk).1
    simp [frequencyMagnitude] at hzero
    exact (half_pos hpos).not_ge hzero
  have hcard : (D.card : ℝ) ≤ (5 * (radius * scale)) ^ 3 :=
    (show (D.card : ℝ) ≤ (annularCutoffModes (radius * scale)).card from
      by exact_mod_cast Finset.card_le_card hDsub).trans
      (annularCutoffModes_card_le ((by linarith : 1 ≤ scale).trans (le_mul_of_one_le_left hpos.le hRadius)))
  have hvMass : (∑ k ∈ D, ‖v k‖) ≤ K := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (D.card : ℝ) * (∑ k ∈ D, ‖v k‖ ^ 2) := by
        simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq D (fun k => ‖v k‖) (fun _ => (1 : ℝ))
      _ ≤ (5 * (radius * scale)) ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (5 * radius) ^ 3 * (scale ^ 3 * ∑ k ∈ D, ‖v k‖ ^ 2) := by ring
      _ ≤ (5 * radius) ^ 3 * profile ^ 2 := mul_le_mul_of_nonneg_left hv (by positivity)
      _ = K ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hE' : scale * E ≤ 32 * δ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hE hpos.le
    rw [show scale * (32 / scale * δ ^ 2) = 32 * δ ^ 2 by field_simp [hpos.ne']] at h
    exact h
  have hhigh : scale * ((∑ k ∈ D, ‖v k‖) * E) ≤ (32 * K) * δ ^ 2 := by
    rw [show scale * ((∑ k ∈ D, ‖v k‖) * E) = (∑ k ∈ D, ‖v k‖) * (scale * E) by ring]
    exact (mul_le_mul hvMass hE' (by positivity) (Real.sqrt_nonneg _)).trans_eq (by ring)
  let V := Real.sqrt (∑ k ∈ D, ‖v k‖ ^ 2)
  have hvR : (scale * Real.sqrt scale) * V ≤ profile := by
    apply le_of_sq_le_sq _ hProfile.le
    dsimp only [V]
    rw [mul_pow, mul_pow, Real.sq_sqrt hpos.le, show scale ^ 2 * scale = scale ^ 3 by ring,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    exact hv
  have hbR : Real.sqrt scale * Real.sqrt E ≤ Real.sqrt 32 * δ := by
    rw [← Real.sqrt_mul hpos.le, ← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 32)]
    exact Real.sqrt_le_sqrt hE'
  have hmixed : scale * (M * (V * Real.sqrt E)) ≤ ((1 + Cmass / 4) * (profile * Real.sqrt 32)) * δ ^ 2 := by
    calc
      _ = M * V * Real.sqrt E * (Real.sqrt scale) ^ 2 := by rw [Real.sq_sqrt hpos.le]; ring
      _ = (M / scale) * (((scale * Real.sqrt scale) * V) * (Real.sqrt scale * Real.sqrt E)) := by
        field_simp [hpos.ne']
      _ ≤ ((1 + Cmass / 4) * δ) * (profile * (Real.sqrt 32 * δ)) := by
        exact mul_le_mul ((div_le_iff₀ hpos).mpr hM) (mul_le_mul hvR hbR (by positivity) hProfile.le)
          (by positivity) (by positivity)
      _ = _ := by ring
  rw [hf]
  have hsplit := norm_fourierOutputPairing_annular_split_le (v := v) hpos hRadiusPos.le
    (fun k hk => (hD k hk).1) (fun k hk => (hD k hk).2) ha hb hA
  refine hsplit.trans ?_
  have hsum := add_le_add hhigh (mul_le_mul_of_nonneg_left hmixed (show (0 : ℝ) ≤ 2 by norm_num))
  calc
    _ = (36 * radius) * (scale * ((∑ k ∈ D, ‖v k‖) * E) + 2 * (scale * (M * (V * Real.sqrt E)))) := by
      dsimp only [E, M, V]
      ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (by dsimp only [C]; ring)

set_option maxHeartbeats 1100000 in
/-- A fixed charge on a bounded normalized window forces a fixed
    annular energy frontier strictly inside the window, uniformly in the
    upper input cutoff. The selected band can lie above the square root
    of the output scale. -/
theorem SolvesOn.exists_annular_energy_hit_of_short_lowInput_charge
    {T ν d duration radius profile : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hd : 0 < d) (hduration : 0 < duration) (hRadius : 1 ≤ radius) (hProfile : 0 < profile) :
    ∃ δ > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ L ∈ Icc 1 (Real.sqrt scale), ∀ ratio ≥ (1 : ℝ),
      ∀ {origin a s : ℝ}, 0 ≤ a → a < s → s < T → scale ^ 2 * (s - a) ≤ duration →
        ∀ (D : Finset WaveVector) (v : ℝ → WaveVector → ComplexVelocity),
        (∀ k ∈ D, scale / 2 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ radius * scale) →
        let l := normalizedTime scale origin a
        let b := normalizedTime scale origin s
        (∀ k ∈ D, ContinuousOn (fun τ => v τ k) (Icc l b)) →
        (∀ᵐ τ ∂volume.restrict (Ioc l b), scale ^ 3 * (∑ k ∈ D, ‖v τ k‖ ^ 2) ≤ profile ^ 2) →
        d ≤ ‖∫ τ in Ioc l b, normalizedLowInputPairing D scale origin ratio u v τ‖ →
        ∃ t ∈ Ioo a s, ∃ j : ℤ, L ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ ratio * scale ∧
          δ ^ 2 ≤ periodicDyadicScale j * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k := by
  obtain ⟨C, hC, hbound⟩ := exists_uniform_annular_convection_bound_of_dyadic_caps hRadius hProfile
  let δ := Real.sqrt (d / (2 * C * duration))
  have hδ : 0 < δ := Real.sqrt_pos.mpr (by positivity)
  have hδ₂ : δ ^ 2 = d / (2 * C * duration) := Real.sq_sqrt (by positivity)
  let E := cellEnergy 0 u₀
  have hE₀ : 0 ≤ E := cellEnergy_nonneg 0 u₀
  let M := 8000 * E / δ ^ 2
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  refine ⟨δ, hδ, max 256 (M ^ 2), (by norm_num : (1 : ℝ) ≤ 256).trans (le_max_left _ _), ?_⟩
  intro scale hscale L hL' ratio hratio origin a s ha has hs hlen D v hD l b hv hprofile hcharge
  have hL := hL'.1
  have hpos : 0 < scale := (by norm_num : (0 : ℝ) < 256).trans_le ((le_max_left _ _).trans hscale)
  have hroot : 16 ≤ Real.sqrt scale :=
    (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 16) hpos.le).mpr
      ((by norm_num : (16 : ℝ) ^ 2 ≤ 256).trans ((le_max_left _ _).trans hscale))
  have hΛ : 16 * L ≤ scale := calc
    _ ≤ 16 * Real.sqrt scale := mul_le_mul_of_nonneg_left hL'.2 (by norm_num)
    _ ≤ Real.sqrt scale * Real.sqrt scale := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = _ := Real.mul_self_sqrt hpos.le
  let S := annularCutoffModes (4 * L)
  have hMroot := (Real.le_sqrt hM hpos.le).mpr ((le_max_right _ _).trans hscale)
  have hMenergy : 8000 * E ≤ δ ^ 2 * Real.sqrt scale :=
    ((div_le_iff₀ (sq_pos_of_pos hδ)).mp hMroot).trans_eq (mul_comm _ _)
  have hmass (t : ℝ) (ht : t ∈ Ico 0 T) :
      (∑ k ∈ S, ‖velocityFourierCoeff (fun y => u (y, t)) k‖) ≤ δ * scale := by
    let w (y : Space) := u (y, t)
    have hw := hu.smoothPeriodicSolenoidal_slice ht
    have hsum := velocityModeEnergy_hasSum hw.1.continuous hw.2.1 0
    have hfinite := (hsum.summable.sum_le_tsum S (fun k _ => velocityModeEnergy_nonneg w k)).trans
      (hsum.tsum_eq.trans_le (cellEnergy_le_initial hu hν.le ht 0))
    apply le_of_sq_le_sq _ (mul_nonneg hδ.le hpos.le)
    calc
      _ ≤ (S.card : ℝ) * E := (fourierMass_finset_sq_le_card_mul_modeEnergy w S).trans
        (mul_le_mul_of_nonneg_left hfinite (Nat.cast_nonneg _))
      _ ≤ (5 * (4 * L)) ^ 3 * E :=
        mul_le_mul_of_nonneg_right (annularCutoffModes_card_le (by linarith only [hL])) hE₀
      _ ≤ (5 * (4 * Real.sqrt scale)) ^ 3 * E := by
        apply mul_le_mul_of_nonneg_right _ hE₀
        exact pow_le_pow_left₀ (by positivity) (by linarith only [hL'.2]) 3
      _ = (Real.sqrt scale) ^ 3 * (8000 * E) := by ring
      _ ≤ (Real.sqrt scale) ^ 3 * (δ ^ 2 * Real.sqrt scale) := mul_le_mul_of_nonneg_left hMenergy (by positivity)
      _ = δ ^ 2 * ((Real.sqrt scale) ^ 2) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt hpos.le, mul_pow]
  let W := normalizedLowInputPairing D scale origin ratio u v
  have hreg (τ : ℝ) (hτ : τ ∈ Ioc l b) : physicalTime scale origin τ ∈ Ico 0 T :=
    physicalTime_mem_Ico hpos.ne' ha hs (Ioc_subset_Icc_self hτ)
  have hmeas : MeasurableSet (Ioc l b) := measurableSet_Ioc
  obtain ⟨hF, hH⟩ := hu.integrableOn_normalizedConvectionPairings (ratio := ratio) hpos.ne' ha hs D v hv
  have hW : IntegrableOn W (Ioc l b) := by
    refine (hF.sub hH).congr ?_
    filter_upwards [ae_restrict_mem hmeas] with τ hτ
    dsimp only [W, Pi.sub_apply]
    rw [normalizedConvectionPairing_eq_low_add_high hu (hreg τ hτ) D v, add_sub_cancel_right]
  by_contra! hmiss
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ b := by
    rw [ae_iff]
    simpa only [not_ne_iff, setOf_eq_eq_singleton] using (measure_singleton b : (volume : Measure ℝ) {b} = 0)
  have hclock : StrictMono (physicalTime scale origin) := by
    intro τ σ h
    simpa only [physicalTime, add_comm origin] using
      add_lt_add_right (mul_lt_mul_of_pos_left h (sq_pos_of_pos (inv_pos.mpr hpos))) origin
  have hpoint : ∀ᵐ τ ∂volume.restrict (Ioc l b), ‖W τ‖ ≤ C * δ ^ 2 := by
    filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae hne, hprofile] with τ hτ hneτ hprofileτ
    let t := physicalTime scale origin τ
    have hbefore : t ∈ Ioo a s :=
      ⟨(physicalTime_normalizedTime hpos.ne' origin a).symm.trans_lt (hclock hτ.1),
        (hclock (lt_of_le_of_ne hτ.2 hneτ)).trans_eq (physicalTime_normalizedTime hpos.ne' origin s)⟩
    have hU : scale / 4 ≤ ratio * scale :=
      (by linarith : scale / 4 ≤ scale).trans (le_mul_of_one_le_left hpos.le hratio)
    have hmeanTime := (hu.velocityFourierCoeff_zero_eq_initial hν (hreg τ hτ)).trans hmean
    exact hbound (w := fun y => u (y, t)) (L := L) (scale := scale) (cutoff := ratio * scale) (δ := δ)
      hL hΛ hU hδ hmeanTime (hmass t (hreg τ hτ))
      (fun j hj hj' => hmiss t hbefore j hj hj') D (v τ) hD hprofileτ
  have hconst : IntegrableOn (fun _ : ℝ => C * δ ^ 2) (Ioc l b) :=
    (continuous_const.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hab : l ≤ b := normalizedTime_monotone scale origin has.le
  have hwidth : b - l ≤ duration := by
    dsimp only [l, b, normalizedTime]
    linarith only [hlen]
  have hpaid : d ≤ C * δ ^ 2 * duration := calc
    _ ≤ ‖∫ τ in Ioc l b, W τ‖ := hcharge
    _ ≤ ∫ τ in Ioc l b, ‖W τ‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ _ in Ioc l b, C * δ ^ 2 := integral_mono_ae hW.norm hconst hpoint
    _ = C * δ ^ 2 * (b - l) := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
        smul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hwidth (by positivity)
  rw [hδ₂, show C * (d / (2 * C * duration)) * duration = d / 2 by field_simp [hC.ne', hduration.ne']] at hpaid
  linarith only [hpaid, hd]

/-- Once a bounded window retains the fixed cutoff charge, it produces
    a paid annular residence interval after reset with the same positive
    energy frontier for every upper input ratio. -/
theorem SolvesOn.exists_paid_annulus_of_short_lowInput_charge
    {T ν d duration radius profile : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hd : 0 < d) (hduration : 0 < duration) (hRadius : 1 ≤ radius) (hProfile : 0 < profile) (base : Space) :
    ∃ δ > (0 : ℝ), ∀ r ∈ Ico 0 T, ∀ lower : ℝ, ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ ratio ≥ (1 : ℝ),
      ∀ {origin a s : ℝ}, r ≤ a → a < s → s < T → scale ^ 2 * (s - a) ≤ duration →
        ∀ (D : Finset WaveVector) (v : ℝ → WaveVector → ComplexVelocity),
        (∀ k ∈ D, scale / 2 ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ radius * scale) →
        let l := normalizedTime scale origin a
        let b := normalizedTime scale origin s
        (∀ k ∈ D, ContinuousOn (fun τ => v τ k) (Icc l b)) →
        (∀ᵐ τ ∂volume.restrict (Ioc l b), scale ^ 3 * (∑ k ∈ D, ‖v τ k‖ ^ 2) ≤ profile ^ 2) →
        d ≤ ‖∫ τ in Ioc l b, normalizedLowInputPairing D scale origin ratio u v τ‖ →
        ∃ j : ℤ, ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          r < w.left ∧ w.right < s ∧ lower ≤ w.scale ∧ Real.sqrt scale ≤ w.scale ∧ w.scale ≤ ratio * scale ∧
          w.scale = periodicDyadicScale j ∧ δ ^ 2 = w.scale *
            ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, w.right)) k := by
  obtain ⟨δ, hδ, Λ, hΛ, hfirst⟩ :=
    hu.exists_annular_energy_hit_of_short_lowInput_charge hν hmean hd hduration hRadius hProfile
  refine ⟨δ, hδ, fun r hr lower => ?_⟩
  let E := cellIntegral base (gradientSquared (fun x => u (x, r)))
  let M := max (max 1 lower) ((4 * E + 1) / δ ^ 2)
  have hM : 1 ≤ M := (le_max_left _ _).trans (le_max_left _ _)
  refine ⟨max Λ (M ^ 2), hΛ.trans (le_max_left _ _), ?_⟩
  intro scale hscale ratio hratio origin a s hra has hs hlen D v hD l b hv hprofile hcharge
  have hΛscale := (le_max_left _ _).trans hscale
  have hpos := zero_lt_one.trans_le (hΛ.trans hΛscale)
  have hMroot := (Real.le_sqrt (zero_le_one.trans hM) hpos.le).mpr ((le_max_right _ _).trans hscale)
  have hlower : lower ≤ Real.sqrt scale := ((le_max_right _ _).trans (le_max_left _ _)).trans hMroot
  have hreset : 4 * E < Real.sqrt scale * δ ^ 2 :=
    (lt_add_of_pos_right _ zero_lt_one).trans_le
      ((div_le_iff₀ (sq_pos_of_pos hδ)).mp ((le_max_right _ _).trans hMroot))
  obtain ⟨t, ht, j, hjL, hjhi, he⟩ := hfirst scale hΛscale (Real.sqrt scale) ⟨hM.trans hMroot, le_rfl⟩ ratio hratio
    (hr.1.trans hra) has hs hlen D v hD hv hprofile hcharge
  obtain ⟨w, hleft, hright, hscalej, heq⟩ := hu.exists_paid_annular_core_interval hmean hν
    (periodicDyadicScale_pos j) hδ hr.1 (hra.trans ht.1.le) (ht.2.trans hs)
    (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le) (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    base (hreset.trans_le (mul_le_mul_of_nonneg_right hjL (sq_nonneg δ))) he
  refine ⟨j, w, hleft, hright.trans_lt ht.2, hlower.trans (hjL.trans_eq hscalej.symm),
    hjL.trans_eq hscalej.symm, hscalej.trans_le hjhi, hscalej, ?_⟩
  rw [hscalej]
  exact heq

end NavierStokes
