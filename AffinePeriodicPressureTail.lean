import AffineFarPressureKernel
import DissipationScaling
import PeriodicTorus

/-!
# Bounds for the weighted stress tail in an affine chart

An exterior Newton pressure remainder uses the stress weighted by the
inverse sixth power of distance. A cubic bound on the mass of the stress
in balls therefore suffices for the weighted tail to be integrable.
-/

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

/-- Each point outside `B_a` belongs to a dyadic shell based at `a`. -/
private theorem iUnion_dyadicShells_eq_compl_ball {a : ℝ} (ha : 0 < a) :
    (⋃ n : ℕ, Metric.ball (0 : V) (a * 2 ^ (n + 1)) \ Metric.ball (0 : V) (a * 2 ^ n)) =
      (Metric.ball (0 : V) a)ᶜ := by
  classical
  ext x
  constructor
  · intro h
    obtain ⟨n, hx⟩ := mem_iUnion.mp h
    have hp : (1 : ℝ) ≤ 2 ^ n := by
      simpa only [pow_zero] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le n)
    exact fun hx₀ => hx.2 (Metric.ball_subset_ball
      (le_mul_of_one_le_right ha.le hp) hx₀)
  · intro hx
    have hex : ∃ n : ℕ, x ∈ Metric.ball (0 : V) (a * 2 ^ (n + 1)) := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖x‖ / a) (by norm_num : (1 : ℝ) < 2)
      refine ⟨k, ?_⟩
      rw [Metric.mem_ball, dist_zero_right, mul_comm]
      exact (div_lt_iff₀ ha).mp (hk.trans_le (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k)))
    refine mem_iUnion.mpr ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
    intro hn
    rcases Nat.eq_zero_or_pos (Nat.find hex) with he | hp
    · apply hx
      simpa only [he, pow_zero, mul_one] using hn
    · have hp' : Nat.find hex - 1 < Nat.find hex := Nat.sub_lt hp (by decide)
      have hsucc : Nat.find hex - 1 + 1 = Nat.find hex := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp.ne')
      exact Nat.find_min hex hp' (by simpa only [hsucc] using hn)

private theorem dyadic_inverseSixth_mul_cubic (a E : ℝ) {n : ℕ} (ha : 0 < a) :
    (a * (2 : ℝ) ^ n)⁻¹ ^ 6 * (E * ((2 : ℝ) ^ (n + 1)) ^ 3) =
      (8 * E * a⁻¹ ^ 6) * (1 / 8 : ℝ) ^ n := by
  have hinv : (1 / 8 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ ^ 3 := by
    rw [show (1 / 8 : ℝ) = ((2 : ℝ)⁻¹) ^ 3 by norm_num, ← pow_mul, mul_comm 3 n, pow_mul, inv_pow]
  have hnext : ((2 : ℝ) ^ (n + 1)) ^ 3 = ((2 : ℝ) ^ n) ^ 3 * 8 := by
    rw [pow_succ (2 : ℝ) n, mul_pow]
    norm_num
  rw [hinv, hnext, mul_inv, mul_pow]
  field_simp [ha.ne', show (2 : ℝ) ^ n ≠ 0 by positivity]

/-- A bound `E * 2^(3(n+1))` on the mass in `B_(a * 2^(n+1))` controls the
    inverse-sixth-power stress tail outside `B_a`. -/
theorem integrableOn_and_integral_invSixth_le_of_dyadic_mass {a E : ℝ} (ha : 0 < a) (hE : 0 ≤ E)
    {S : V → ℝ} (hS : Measurable S)
    (hmass : ∀ n : ℕ, ∫⁻ y in Metric.ball (0 : V) (a * (2 : ℝ) ^ (n + 1)), ENNReal.ofReal ‖S y‖ ≤
      ENNReal.ofReal (E * ((2 : ℝ) ^ (n + 1)) ^ 3)) :
    IntegrableOn (fun y => ‖y‖⁻¹ ^ 6 * ‖S y‖) (Metric.ball (0 : V) a)ᶜ ∧
      ∫ y in (Metric.ball (0 : V) a)ᶜ, ‖y‖⁻¹ ^ 6 * ‖S y‖ ≤ 16 * E * a⁻¹ ^ 6 := by
  let B (n : ℕ) := Metric.ball (0 : V) (a * (2 : ℝ) ^ n)
  let D (n : ℕ) := B (n + 1) \ B n
  let A := (Metric.ball (0 : V) a)ᶜ
  let p (y : V) := ‖y‖⁻¹ ^ 6 * ‖S y‖
  let P (y : V) := ENNReal.ofReal (p y)
  let C := 8 * E * a⁻¹ ^ 6
  have hp : Measurable p := (measurable_norm.inv.pow_const 6).mul hS.norm
  have hp₀ (y : V) : 0 ≤ p y := by dsimp [p]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hterm (n : ℕ) : ∫⁻ y in D n, P y ≤ ENNReal.ofReal (C * (1 / 8 : ℝ) ^ n) := by
    let w := (a * (2 : ℝ) ^ n)⁻¹ ^ 6
    have hw : 0 ≤ w := by dsimp [w]; positivity
    calc
      _ ≤ ∫⁻ y in D n, ENNReal.ofReal (w * ‖S y‖) := by
        apply setLIntegral_mono (ENNReal.measurable_ofReal.comp (measurable_const.mul hS.norm))
        intro y hy
        have hy₀ : a * (2 : ℝ) ^ n ≤ ‖y‖ := by
          simpa only [B, Metric.mem_ball, dist_zero_right, not_lt] using hy.2
        have hr : 0 < a * (2 : ℝ) ^ n := by positivity
        have hi := (inv_le_inv₀ (hr.trans_le hy₀) hr).mpr hy₀
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hi 6) (norm_nonneg _))
      _ ≤ ∫⁻ y in B (n + 1), ENNReal.ofReal (w * ‖S y‖) := lintegral_mono_set fun _ hy => hy.1
      _ = ENNReal.ofReal w * ∫⁻ y in B (n + 1), ENNReal.ofReal ‖S y‖ := by
        simp only [ENNReal.ofReal_mul hw]
        exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal w * ENNReal.ofReal (E * ((2 : ℝ) ^ (n + 1)) ^ 3) :=
        mul_le_mul_right (hmass n) _
      _ = _ := by rw [← ENNReal.ofReal_mul hw, dyadic_inverseSixth_mul_cubic a E ha]
  have hsum : Summable (fun n : ℕ => C * (1 / 8 : ℝ) ^ n) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)).mul_left C
  have hCeq : C / (1 - (1 / 8 : ℝ)) ≤ 16 * E * a⁻¹ ^ 6 := by
    apply (div_le_iff₀ (by norm_num : 0 < 1 - (1 / 8 : ℝ))).mpr
    dsimp [C]
    have hn : 0 ≤ E * a⁻¹ ^ 6 := by positivity
    nlinarith
  have htail : ∫⁻ y in A, P y ≤ ENNReal.ofReal (16 * E * a⁻¹ ^ 6) := by
    calc
      _ ≤ ∑' n, ∫⁻ y in D n, P y := by
        change ∫⁻ y in (Metric.ball (0 : V) a)ᶜ, P y ≤ _
        rw [← iUnion_dyadicShells_eq_compl_ball ha]
        exact lintegral_iUnion_le D P
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (C * (1 / 8 : ℝ) ^ n) := ENNReal.tsum_le_tsum hterm
      _ = ENNReal.ofReal (C / (1 - (1 / 8 : ℝ))) := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum, tsum_mul_left,
          tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 8) (by norm_num)]
        simp only [div_eq_mul_inv]
      _ ≤ _ := ENNReal.ofReal_le_ofReal hCeq
  have hP : (fun y => ‖p y‖ₑ) = P := by
    funext y
    rw [← ofReal_norm, Real.norm_of_nonneg (hp₀ y)]
  have hpint : IntegrableOn p A := ⟨hp.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr (by
    rw [hP]
    exact htail.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hpint, ?_⟩
  change ∫ y in A, p y ≤ _
  rw [integral_eq_lintegral_of_nonneg_ae (.of_forall hp₀) hp.aestronglyMeasurable]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htail).trans_eq (ENNReal.toReal_ofReal (by positivity))

private theorem cellIntegral_periodic_integer_shift {f : Space → ℝ} (hf : Continuous f)
    (hper : PeriodicScalar f) (c : Space) (n : WaveVector) :
    cellIntegral (c + fun i => (n i : ℝ)) f = cellIntegral c f := by
  let d : Space := fun i => (n i : ℝ)
  have hm : MeasurePreserving (fun x : Space => x + d) volume volume := measurePreserving_add_right _ _
  have hpre : (fun x : Space => x + d) ⁻¹' periodicCell (c + d) = periodicCell c := by
    have h : c + d + 1 = c + 1 + d := by abel
    ext x
    simp only [periodicCell, mem_preimage, mem_Icc, h, add_le_add_iff_right]
  have hmap := setIntegral_map (μ := (volume : Measure Space)) (f := f)
    (s := periodicCell (c + d)) measurableSet_Icc
    (by rw [hm.map_eq]; exact hf.aestronglyMeasurable) hm.measurable.aemeasurable
  rw [hm.map_eq, hpre] at hmap
  rw [cellIntegral, hmap]
  exact integral_congr_ae (.of_forall fun x => periodic_integer_translate hper n x)

/-- A cube of radius `r` contains at most `(2r + 3)^3` unit-cell masses of a
    nonnegative periodic density. The center need not lie on the lattice. -/
theorem lintegral_periodic_cube_le_cellIntegral {f : Space → ℝ}
    (hf : Continuous f) (hper : PeriodicScalar f) (hf₀ : ∀ x, 0 ≤ f x) (c : Space) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ x in Icc (c - fun _ => r) (c + fun _ => r), ENNReal.ofReal (f x) ≤
      ENNReal.ofReal ((2 * r + 3) ^ 3 * cellIntegral c f) := by
  classical
  let m := ⌈r⌉₊
  let N := 2 * m + 1
  let δ (n : Fin 3 → Fin N) : WaveVector := fun i => (n i : ℕ) - (m : ℤ)
  let Q (n : Fin 3 → Fin N) := periodicCell (c + fun i => (δ n i : ℝ))
  have hm : r ≤ m := Nat.le_ceil _
  have hcover : Icc (c - fun _ => r) (c + fun _ => r) ⊆ ⋃ n, Q n := by
    intro x hx
    let j (i : Fin 3) := ⌊x i - c i⌋
    have hlo (i : Fin 3) : -(m : ℤ) ≤ j i := by
      apply Int.le_floor.mpr
      push_cast
      have hz : c i - r ≤ x i := hx.1 i
      linarith
    have hhi (i : Fin 3) : j i ≤ (m : ℤ) := by
      have hz : x i ≤ c i + r := hx.2 i
      have hj : (j i : ℝ) ≤ x i - c i := Int.floor_le _
      exact_mod_cast (show (j i : ℝ) ≤ (m : ℝ) by linarith)
    have hj₀ (i : Fin 3) : 0 ≤ j i + (m : ℤ) := by linarith [hlo i]
    have hj₁ (i : Fin 3) : j i + (m : ℤ) < (N : ℤ) := by
      dsimp [N]
      linarith [hhi i]
    let n (i : Fin 3) : Fin N := ⟨(j i + (m : ℤ)).toNat, by
      have hcast := Int.toNat_of_nonneg (hj₀ i)
      exact_mod_cast (hcast.trans_lt (hj₁ i))⟩
    have hn (i : Fin 3) : δ n i = j i := by
      change ((j i + (m : ℤ)).toNat : ℤ) - (m : ℤ) = j i
      rw [Int.toNat_of_nonneg (hj₀ i)]
      ring
    refine mem_iUnion.mpr ⟨n, ⟨fun i => ?_, fun i => ?_⟩⟩
    · change c i + (δ n i : ℝ) ≤ x i
      rw [hn]
      have h := Int.floor_le (x i - c i)
      linarith
    · change x i ≤ c i + (δ n i : ℝ) + 1
      rw [hn]
      have h := Int.lt_floor_add_one (x i - c i)
      linarith
  have hQ (n : Fin 3 → Fin N) :
      ∫⁻ x in Q n, ENNReal.ofReal (f x) = ENNReal.ofReal (cellIntegral c f) := by
    rw [← cellIntegral_periodic_integer_shift hf hper c (δ n)]
    exact (ofReal_integral_eq_lintegral_ofReal (cell_integrable hf _) (.of_forall hf₀)).symm
  have hmass : 0 ≤ cellIntegral c f := integral_nonneg hf₀
  have hN : (N : ℝ) ≤ 2 * r + 3 := by
    have hceil := Nat.ceil_lt_add_one hr
    dsimp [N, m]
    push_cast
    linarith
  calc
    _ ≤ ∫⁻ x in ⋃ n, Q n, ENNReal.ofReal (f x) := lintegral_mono_set hcover
    _ ≤ ∑' n, ∫⁻ x in Q n, ENNReal.ofReal (f x) := lintegral_iUnion_le _ _
    _ = ENNReal.ofReal ((N : ℝ) ^ 3 * cellIntegral c f) := by
      simp only [hQ, tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg _) _),
        ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hN 3) hmass)

private noncomputable abbrev pressureChart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A physical scalar stress entry after velocity dilation and the affine change of chart. -/
noncomputable def affinePressureStressPullback (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    (S : Space → ℝ) (y : V) : ℝ :=
  scale⁻¹ ^ 2 * S (affinePosition scale c A (pressureChart y))

theorem affinePressureStressPullback_velocity_product (scale : ℝ) (c : Space) (A : Space ≃L[ℝ] Space)
    (u : Space → Space) (i j : Fin 3) (y : V) :
    affinePressureStressPullback scale c A (fun z => u z i * u z j) y =
      affineVelocity scale c A u (pressureChart y) i * affineVelocity scale c A u (pressureChart y) j := by
  simp only [affinePressureStressPullback, affineVelocity, Pi.smul_apply, smul_eq_mul]
  ring

/-- Pullback by the normalized affine chart gives a stress mass factor of `scale`.
    A spatial ball in the chart fits into a physical cube whose radius is at most
    `‖A‖ / scale` times the chart radius. -/
theorem lintegral_affinePressureStress_ball_le {scale : ℝ} (hscale : 0 < scale)
    (c : Space) (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {S : Space → ℝ} (hS : Continuous S) (hper : PeriodicScalar S) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ y in Metric.ball (0 : V) r, ENNReal.ofReal ‖affinePressureStressPullback scale c A S y‖ ≤
      ENNReal.ofReal (scale * (2 * (scale⁻¹ * ‖A.toContinuousLinearMap‖ * r) + 3) ^ 3 *
        cellIntegral c (fun x => ‖S x‖)) := by
  let P (y : V) := affinePosition scale c A (pressureChart y)
  let s := scale⁻¹ * ‖A.toContinuousLinearMap‖ * r
  let Q := Icc (c - fun _ => s) (c + fun _ => s)
  have hs : 0 ≤ s := by dsimp [s]; positivity
  have hmChart : MeasurePreserving (pressureChart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hcAff : Continuous (affinePosition scale c A) := (continuous_const.smul A.continuous).add continuous_const
  have hP : Measurable P := hcAff.measurable.comp hmChart.measurable
  have hmap : Measure.map P volume = ENNReal.ofReal (scale ^ 3) • (volume : Measure Space) := by
    change Measure.map (affinePosition scale c A ∘ pressureChart) volume = _
    rw [← Measure.map_map hcAff.measurable hmChart.measurable, hmChart.map_eq, affinePosition_map_volume hscale c A hA]
  have hsub : Metric.ball (0 : V) r ⊆ P ⁻¹' Q := by
    intro y hy
    have hy' : ‖y‖ ≤ r := (by simpa only [Metric.mem_ball, dist_zero_right] using hy : ‖y‖ < r).le
    have hyChart : ‖pressureChart y‖ ≤ ‖y‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg y)).2
      fun i => PiLp.norm_apply_le y i
    have hyP : ‖P y - c‖ ≤ s := by
      have he : P y - c = scale⁻¹ • A (pressureChart y) := by simp [P, affinePosition]
      rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hscale.le)]
      calc
        _ ≤ scale⁻¹ * (‖A.toContinuousLinearMap‖ * ‖pressureChart y‖) :=
          mul_le_mul_of_nonneg_left (A.toContinuousLinearMap.le_opNorm _) (inv_nonneg.mpr hscale.le)
        _ ≤ s := by
          dsimp only [s]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hyChart.trans hy') (norm_nonneg _))
            (inv_nonneg.mpr hscale.le)
    have hyPi (i : Fin 3) : |P y i - c i| ≤ s := by
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using (norm_le_pi_norm (P y - c) i).trans hyP
    exact ⟨fun i => by have h := neg_le_of_abs_le (hyPi i); change c i - s ≤ P y i; linarith,
      fun i => by have h := le_of_abs_le (hyPi i); change P y i ≤ c i + s; linarith⟩
  let G (z : Space) := ENNReal.ofReal (scale⁻¹ ^ 2 * ‖S z‖)
  have hG : Measurable G := ENNReal.measurable_ofReal.comp (measurable_const.mul hS.measurable.norm)
  have hmass := setLIntegral_map (μ := (volume : Measure V)) (s := Q) measurableSet_Icc hG hP
  have hscale₀ : 0 ≤ scale⁻¹ ^ 2 := sq_nonneg _
  have hscaleEq : ENNReal.ofReal (scale ^ 3) * ENNReal.ofReal (scale⁻¹ ^ 2) = ENNReal.ofReal scale := by
    rw [← ENNReal.ofReal_mul (pow_nonneg hscale.le _)]
    congr 1
    field_simp [hscale.ne']
  calc
    _ = ∫⁻ y in Metric.ball (0 : V) r, G (P y) := by
      simp only [affinePressureStressPullback, P, G, norm_mul, Real.norm_of_nonneg hscale₀]
    _ ≤ ∫⁻ y in P ⁻¹' Q, G (P y) := lintegral_mono_set hsub
    _ = ∫⁻ z in Q, G z ∂(Measure.map P volume) := hmass.symm
    _ = ENNReal.ofReal scale * ∫⁻ z in Q, ENNReal.ofReal ‖S z‖ := by
      rw [hmap, Measure.restrict_smul, lintegral_smul_measure]
      simp only [smul_eq_mul, G, ENNReal.ofReal_mul hscale₀]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc, hscaleEq]
    _ ≤ ENNReal.ofReal scale * ENNReal.ofReal ((2 * s + 3) ^ 3 * cellIntegral c (fun x => ‖S x‖)) :=
      mul_le_mul_right (lintegral_periodic_cube_le_cellIntegral hS.norm
        (fun x i => congrArg norm (hper x i)) (fun _ => norm_nonneg _) c hs) _
    _ = _ := by simp only [← ENNReal.ofReal_mul hscale.le, s, mul_assoc]

theorem continuous_affinePressureStressPullback {scale : ℝ} (c : Space) (A : Space ≃L[ℝ] Space)
    {S : Space → ℝ} (hS : Continuous S) : Continuous (affinePressureStressPullback scale c A S) := by
  have hpos : Continuous (affinePosition scale c A) := (continuous_const.smul A.continuous).add continuous_const
  exact continuous_const.mul (hS.comp (hpos.comp pressureChart.continuous))

/-- A periodic stress with finite unit-cell mass has an integrable exterior tail under the
    Newton remainder weight. The bound tracks both the period scale and the cutoff radius. -/
theorem integrableOn_and_integral_affinePressureStress_tail_le {scale : ℝ} (hscale : 0 < scale)
    (c : Space) (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {S : Space → ℝ} (hS : Continuous S) (hper : PeriodicScalar S) {a : ℝ} (ha : 0 < a) :
    let f := affinePressureStressPullback scale c A S
    let E := scale * (2 * (scale⁻¹ * ‖A.toContinuousLinearMap‖ * a) + 3) ^ 3 *
      cellIntegral c (fun x => ‖S x‖)
    IntegrableOn (fun y => ‖y‖⁻¹ ^ 6 * ‖f y‖) (Metric.ball (0 : V) a)ᶜ ∧
      ∫ y in (Metric.ball (0 : V) a)ᶜ, ‖y‖⁻¹ ^ 6 * ‖f y‖ ≤ 16 * E * a⁻¹ ^ 6 := by
  intro f E
  let M := cellIntegral c (fun x => ‖S x‖)
  let b := scale⁻¹ * ‖A.toContinuousLinearMap‖ * a
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  have hb : 0 ≤ b := by dsimp [b]; positivity
  have hE : 0 ≤ E := by dsimp [E]; exact mul_nonneg (by positivity) hM
  refine integrableOn_and_integral_invSixth_le_of_dyadic_mass ha hE
    (continuous_affinePressureStressPullback c A hS).measurable ?_
  intro n
  let q : ℝ := 2 ^ (n + 1)
  have hq : 1 ≤ q := by
    simpa only [q, pow_zero] using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.zero_le (n + 1))
  have hcube : 2 * (scale⁻¹ * ‖A.toContinuousLinearMap‖ * (a * q)) + 3 ≤ (2 * b + 3) * q := by
    calc
      _ = 2 * b * q + 3 := by dsimp [b]; ring
      _ ≤ 2 * b * q + 3 * q := add_le_add le_rfl (le_mul_of_one_le_right (by norm_num) hq)
      _ = _ := by ring
  calc
    _ ≤ ENNReal.ofReal (scale * (2 * (scale⁻¹ * ‖A.toContinuousLinearMap‖ * (a * q)) + 3) ^ 3 * M) :=
      lintegral_affinePressureStress_ball_le hscale c A hA hS hper (mul_nonneg ha.le (zero_le_one.trans hq))
    _ ≤ ENNReal.ofReal (scale * ((2 * b + 3) * q) ^ 3 * M) := ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hcube 3) hscale.le) hM)
    _ = _ := by
      rw [mul_pow]
      apply congrArg ENNReal.ofReal
      dsimp only [E, b, M, q]
      ring

/-- At cutoff radius `2R` and frequency `R²`, the periodic energy bound gives a
    weighted stress tail of order `R⁻⁴`. -/
theorem integrableOn_and_integral_affinePressureStress_tail_le_at_square_scale {R : ℝ} (hR : 1 ≤ R)
    (c : Space) (A : Space ≃L[ℝ] Space) (hA : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    {L : ℝ} (hL : ‖A.toContinuousLinearMap‖ ≤ L)
    {S : Space → ℝ} (hS : Continuous S) (hper : PeriodicScalar S) {E : ℝ}
    (hE : cellIntegral c (fun x => ‖S x‖) ≤ E) :
    let f := affinePressureStressPullback (R ^ 2) c A S
    IntegrableOn (fun y => ‖y‖⁻¹ ^ 6 * ‖f y‖) (Metric.ball (0 : V) (2 * R))ᶜ ∧
      ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, ‖y‖⁻¹ ^ 6 * ‖f y‖ ≤
        (4 * L + 3) ^ 3 * E * R⁻¹ ^ 4 / 4 := by
  intro f
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hL₀ : 0 ≤ L := (norm_nonneg _).trans hL
  have hM : 0 ≤ cellIntegral c (fun x => ‖S x‖) := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨hint, htail⟩ := integrableOn_and_integral_affinePressureStress_tail_le (pow_pos hR₀ 2)
    c A hA hS hper (by positivity : 0 < 2 * R)
  have hs : 2 * ((R ^ 2)⁻¹ * ‖A.toContinuousLinearMap‖ * (2 * R)) + 3 ≤ 4 * L + 3 := by
    have hi : R⁻¹ ≤ 1 := (inv_le_one₀ hR₀).mpr hR
    calc
      _ = 4 * (R⁻¹ * ‖A.toContinuousLinearMap‖) + 3 := by field_simp [hR₀.ne']; ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hL) (by norm_num)) le_rfl
  refine ⟨hint, htail.trans ?_⟩
  calc
    _ ≤ 16 * (R ^ 2 * (4 * L + 3) ^ 3 * E) * (2 * R)⁻¹ ^ 6 := by
      have hpow := pow_le_pow_left₀ (by positivity : 0 ≤ 2 * ((R ^ 2)⁻¹ * ‖A.toContinuousLinearMap‖ * (2 * R)) + 3)
        hs 3
      have h := mul_le_mul (mul_le_mul_of_nonneg_left hpow (sq_nonneg R)) hE hM
        (by positivity : 0 ≤ R ^ 2 * (4 * L + 3) ^ 3)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h (by norm_num)) (by positivity)
    _ = _ := by field_simp [hR₀.ne']; ring

theorem cellIntegral_norm_stress_le_cellEnergy (c : Space) {u : Space → Space}
    (hu : Continuous u) (i j : Fin 3) :
    cellIntegral c (fun x => ‖u x i * u x j‖) ≤ cellEnergy c u := by
  apply integral_mono (cell_integrable (((continuous_apply i).comp hu).mul ((continuous_apply j).comp hu)).norm c)
    (cell_integrable (smooth_squaredSpeed.continuous.comp hu) c)
  intro x
  have hterm (k : Fin 3) : (u x k) ^ 2 ≤ squaredSpeed (u x) := by
    unfold squaredSpeed
    exact Finset.single_le_sum (fun l _ => sq_nonneg (u x l)) (Finset.mem_univ k)
  change ‖u x i * u x j‖ ≤ squaredSpeed (u x)
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|u x i| - |u x j|), sq_abs (u x i), sq_abs (u x j), hterm i, hterm j]

/-- The exterior Newton contribution to a regular slice is controlled by the initial physical
    energy. Taking cutoff `2R` at frequency `R²` gives the factor `R⁻⁴` on any fixed interior ball. -/
theorem exists_newtonFarPressureGradientRemainder_bounds_of_periodic_energy (i j k : Fin 3) :
    ∃ C ≥ (0 : ℝ), ∀ {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure},
      SolvesOn (before T) ν u₀ u p → 0 ≤ ν → t ∈ Ico 0 T →
      ∀ {R : ℝ}, 1 ≤ R → ∀ (c : Space) (A : Space ≃L[ℝ] Space),
      LinearMap.det A.toLinearEquiv.toLinearMap = 1 → ∀ {L : ℝ}, ‖A.toContinuousLinearMap‖ ≤ L →
      ∀ x : V, ‖x‖ < R →
      let S := affinePressureStressPullback (R ^ 2) c A (fun z => u (z, t) i * u (z, t) j)
      let F := newtonFarPressureGradientRemainder i j k R S
      let B := C * ((4 * L + 3) ^ 3 * cellEnergy c u₀ * R⁻¹ ^ 4 / 4)
      DifferentiableAt ℝ F x ∧ |F x| ≤ B * ‖x‖ ^ 2 ∧ ‖fderiv ℝ F x‖ ≤ B * ‖x‖ := by
  obtain ⟨C₀, hC₀, hvalue⟩ := exists_abs_newtonFarPressureGradientRemainder_le_weighted i j k
  obtain ⟨C₁, hC₁, hderiv⟩ := exists_norm_fderiv_newtonFarPressureGradientRemainder_le_weighted i j k
  let C := max C₀ C₁
  refine ⟨C, hC₀.trans (le_max_left _ _), ?_⟩
  intro T t ν u₀ u p hu hν ht R hR c A hA L hL x hx S F B
  let v (z : Space) := u (z, t)
  let f (z : Space) := v z i * v z j
  have hv : Continuous v := (smooth_space_slice hu.velocitySmooth ht).continuous
  have hf : Continuous f := ((continuous_apply i).comp hv).mul ((continuous_apply j).comp hv)
  have hper : PeriodicScalar f := fun z l => congrArg (fun w : Space => w i * w j)
    (hu.velocityPeriodic (z, t) ((mem_before (z, t) T).mpr ht) l)
  have hE : cellIntegral c (fun z => ‖f z‖) ≤ cellEnergy c u₀ :=
    (cellIntegral_norm_stress_le_cellEnergy c hv i j).trans (cellEnergy_le_initial hu hν ht c)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hint, htail⟩ := integrableOn_and_integral_affinePressureStress_tail_le_at_square_scale hR c A hA hL hf hper hE
  have hm : AEStronglyMeasurable S (volume : Measure V) :=
    (continuous_affinePressureStressPullback c A hf).aestronglyMeasurable
  have hval := (hvalue R hR₀ ‖x‖ hx.le S x le_rfl hm hint).2
  obtain ⟨hd, hdval⟩ := hderiv R hR₀ S x hx hm hint
  let W := (4 * L + 3) ^ 3 * cellEnergy c u₀ * R⁻¹ ^ 4 / 4
  have hW : 0 ≤ W := (integral_nonneg (fun _ => by positivity)).trans htail
  refine ⟨hd, ?_, ?_⟩
  · calc
      _ ≤ C₀ * ‖x‖ ^ 2 * ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, ‖y‖⁻¹ ^ 6 * ‖S y‖ := hval
      _ ≤ C₀ * ‖x‖ ^ 2 * W := mul_le_mul_of_nonneg_left htail (mul_nonneg hC₀ (sq_nonneg _))
      _ ≤ C * ‖x‖ ^ 2 * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (sq_nonneg _)) hW
      _ = _ := by change C * ‖x‖ ^ 2 * W = (C * W) * ‖x‖ ^ 2; ring
  · calc
      _ ≤ C₁ * ‖x‖ * ∫ y in (Metric.ball (0 : V) (2 * R))ᶜ, ‖y‖⁻¹ ^ 6 * ‖S y‖ := hdval
      _ ≤ C₁ * ‖x‖ * W := mul_le_mul_of_nonneg_left htail (mul_nonneg hC₁ (norm_nonneg _))
      _ ≤ C * ‖x‖ * W := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) (norm_nonneg _)) hW
      _ = _ := by change C * ‖x‖ * W = (C * W) * ‖x‖; ring

end NavierStokes
