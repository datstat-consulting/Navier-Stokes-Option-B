import AffineHeatStressConvolution

/-!
# Heat stress through bounded localization

The Fourier divergence of an integrable stress has an order-minus-two
pointwise envelope in its order-minus-three coordinate. A quarter derivative
of this envelope is still square-integrable in three dimensions. This gives
a uniform estimate before the inner localization acts.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 1 vol

private theorem memLp_heatStressWeight :
    MemLp (annularSobolevWeight (-(7 / 4))) 2 vol := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_annularSobolevWeight _).aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := vol) (r := 7 / 2) (by
    norm_num [finrank_euclideanSpace])
  convert hi using 1
  ext ξ
  rw [Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le, pow_two, ← annularSobolevWeight_add]
  norm_num [annularSobolevWeight]

noncomputable def inverseBesselWeightSevenQuartersNorm : ℝ :=
  (eLpNorm (annularSobolevWeight (-(7 / 4))) 2 vol).toReal

private theorem norm_heatFourierMultiplier_sub_besselFluxDerivativeL1_le
    (i : Fin 3) (q : Lp C³ 1 vol) {h : ℝ} (hh : 0 ≤ h) :
    let b := besselFluxDerivativeL1 i q
    ‖heatFourierMultiplier h b - b‖ ≤
      ((2 * Real.pi) * inverseBesselWeightSevenQuartersNorm) * ‖q‖ * (2 * Real.pi * h) ^ (1 / 4 : ℝ) := by
  intro b
  let a := (2 * Real.pi * h) ^ (1 / 4 : ℝ)
  let c := (2 * Real.pi) * ‖q‖
  let w := annularSobolevWeight (-(7 / 4))
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hm : MemLp ((a * c) • w) 2 vol := memLp_heatStressWeight.const_smul (a * c)
  have hdom : ∀ᵐ ξ ∂vol, ‖(heatFourierMultiplier h b - b) ξ‖ ≤ ‖((a * c) • w) ξ‖ := by
    filter_upwards [Lp.coeFn_sub (heatFourierMultiplier h b) b, coeFn_heatFourierMultiplier h b,
      ae_norm_besselFluxDerivativeL1_le i q] with ξ hsub hhξ hbξ
    rw [hsub, Pi.sub_apply, hhξ]
    have hscalar : heatSymbol h ξ • b ξ - b ξ = ((heatSymbol h ξ - 1 : ℝ) : ℂ) • b ξ := by
      have hreal : heatSymbol h ξ • b ξ - b ξ = (heatSymbol h ξ - 1) • b ξ := by
        simpa only [one_smul] using (sub_smul (heatSymbol h ξ) (1 : ℝ) (b ξ)).symm
      rw [hreal]
      ext j
      exact Complex.real_smul
    rw [hscalar, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    change |heatSymbol h ξ - 1| * ‖b ξ‖ ≤ ‖(a * c) * w ξ‖
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hc) (annularSobolevWeight_pos _ _).le)]
    calc
      _ ≤ (a * annularSobolevWeight (1 / 4) ξ) * (c * annularSobolevWeight (-2) ξ) :=
        mul_le_mul (abs_heatSymbol_sub_one_le_rpow hh (by norm_num) (by norm_num) ξ)
          hbξ (norm_nonneg _) (mul_nonneg ha (annularSobolevWeight_pos _ _).le)
      _ = (a * c) * (annularSobolevWeight (1 / 4) ξ * annularSobolevWeight (-2) ξ) := by ring
      _ = _ := by
        rw [← annularSobolevWeight_add, show (1 / 4 : ℝ) + -2 = -(7 / 4) by norm_num]
  have hnorm := ENNReal.toReal_mono hm.eLpNorm_lt_top.ne (eLpNorm_mono_ae (p := 2) hdom)
  rw [← Lp.norm_def, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg ha hc),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (mul_nonneg ha hc)] at hnorm
  exact hnorm.trans_eq (by dsimp only [c, w, inverseBesselWeightSevenQuartersNorm]; ring)

/-- Heat changes the projected stress divergence by a uniform small amount
    in the order-minus-three coordinate over the entire Fourier space. -/
theorem norm_heatFourierMultiplier_sub_affineBesselStressDivergenceL1_le
    (G : C³ ≃L[ℂ] C³) (S : Stress) {h : ℝ} (hh : 0 ≤ h) :
    let b := affineBesselStressDivergenceL1 G S
    ‖heatFourierMultiplier h b - b‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
        (3 * ((2 * Real.pi) * inverseBesselWeightSevenQuartersNorm))) * ‖S‖ * (2 * Real.pi * h) ^ (1 / 4 : ℝ) := by
  intro b
  let T (i : Fin 3) := besselFluxDerivativeL1 i ((affineStressColumn i).compLpL 1 vol S)
  let H := heatFourierMultiplier h
  let C := (2 * Real.pi) * inverseBesselWeightSevenQuartersNorm
  let a := (2 * Real.pi * h) ^ (1 / 4 : ℝ)
  let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
  have hC : 0 ≤ C := mul_nonneg (by positivity) ENNReal.toReal_nonneg
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hT (i : Fin 3) : ‖H (T i) - T i‖ ≤ C * ‖S‖ * a := by
    let P := (affineStressColumn i).compLpL 1 vol
    have hP : ‖P‖ ≤ 1 := (affineStressColumn i).norm_compLpL_le.trans (norm_affineStressColumn_le i)
    have hS : ‖P S‖ ≤ ‖S‖ := by simpa only [one_mul] using P.le_of_opNorm_le hP S
    exact (norm_heatFourierMultiplier_sub_besselFluxDerivativeL1_le i (P S) hh).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS hC) ha)
  have hsum : ‖∑ i, (H (T i) - T i)‖ ≤ 3 * (C * ‖S‖ * a) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hT i).trans_eq ?_)
    simp
  change ‖heatFourierMultiplier h (affineBesselLerayCoordinate G (besselStressDivergenceL1 S)) -
    affineBesselLerayCoordinate G (besselStressDivergenceL1 S)‖ ≤ (K * (3 * C)) * ‖S‖ * a
  rw [heatFourierMultiplier_affineBesselLerayCoordinate_commute, ← map_sub]
  simp only [besselStressDivergenceL1, ContinuousLinearMap.sum_apply, ContinuousLinearMap.comp_apply]
  change ‖affineBesselLerayCoordinate G (H (∑ i, T i) - ∑ i, T i)‖ ≤ _
  rw [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ K * ‖∑ i, (H (T i) - T i)‖ := (affineBesselLerayCoordinate G).le_of_opNorm_le
      (norm_affineBesselLerayCoordinate_le G) _
    _ ≤ K * (3 * (C * ‖S‖ * a)) := mul_le_mul_of_nonneg_left hsum hK
    _ = _ := by ring

/-- A coefficient for both the stress multiplier defect and the velocity
    smoothing defect in the order-minus-three coordinate. -/
noncomputable def affineLocalizedHeatStressBound (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) : ℝ :=
  affineBesselConvectionL1Bound G gInv +
    (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
      (3 * ((2 * Real.pi) * inverseBesselWeightSevenQuartersNorm))) * ‖gInv‖

theorem affineLocalizedHeatStressBound_nonneg (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) :
    0 ≤ affineLocalizedHeatStressBound G gInv := by
  unfold affineLocalizedHeatStressBound inverseBesselWeightSevenQuartersNorm
  exact add_nonneg (affineBesselConvectionL1Bound_nonneg _ _) (by positivity)

private theorem norm_heatFourierMultiplier_sub_affineBesselConvectionL1_le
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (u v : Packet) {h : ℝ} (hh : 0 ≤ h) :
    let b := affineBesselConvectionL1 G gInv u v
    ‖heatFourierMultiplier h b - b‖ ≤
      affineLocalizedHeatStressBound G gInv * (‖u‖ * ‖v‖) * (2 * Real.pi * h) ^ (1 / 4 : ℝ) := by
  intro b
  let C := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖ *
    (3 * ((2 * Real.pi) * inverseBesselWeightSevenQuartersNorm))
  let a := (2 * Real.pi * h) ^ (1 / 4 : ℝ)
  have hC : 0 ≤ C := by dsimp only [C, inverseBesselWeightSevenQuartersNorm]; positivity
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hv : ‖gInv.compLpL 2 vol v‖ ≤ ‖gInv‖ * ‖v‖ :=
    (gInv.compLpL 2 vol).le_of_opNorm_le gInv.norm_compLpL_le v
  calc
    _ ≤ C * ‖velocityPressureStressL1 u (gInv.compLpL 2 vol v)‖ * a :=
      norm_heatFourierMultiplier_sub_affineBesselStressDivergenceL1_le G _ hh
    _ ≤ C * (‖u‖ * (‖gInv‖ * ‖v‖)) * a := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((norm_velocityPressureStressL1_le _ _).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))) hC) ha
    _ = (C * ‖gInv‖) * (‖u‖ * ‖v‖) * a := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left (affineBesselConvectionL1Bound_nonneg G gInv))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))) ha

/-- The heat covariance can be estimated before any bounded operator acts
    on its order-minus-three coordinate. -/
theorem norm_affineAnnularHeatStress_le_of_bounded_operator (A : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {h : ℝ} (hh : 0 ≤ h)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ‖affineAnnularHeatStress A G gInv h u‖ ≤ ‖A‖ * affineLocalizedHeatStressBound G gInv *
      ((2 * Real.pi * h) ^ (1 / 4 : ℝ) * ‖u‖ ^ 2 + 2 * ‖u‖ * ((2 * Real.pi * h) * ‖z‖)) := by
  let B := affineBesselConvectionL1 G gInv
  let C := affineLocalizedHeatStressBound G gInv
  let w := heatVelocity h u
  let H := heatFourierMultiplier h
  let a := (2 * Real.pi * h) ^ (1 / 4 : ℝ)
  have hC := affineLocalizedHeatStressBound_nonneg G gInv
  have hC₀ := affineBesselConvectionL1Bound_nonneg G gInv
  have hb : affineBesselConvectionL1Bound G gInv ≤ C := by
    unfold C affineLocalizedHeatStressBound inverseBesselWeightSevenQuartersNorm
    exact le_add_of_nonneg_right (by positivity)
  have hdiscard := norm_affineBesselConvectionL1_sub_le_of_discarded G gInv
    (show w + (u - w) = u by abel) (norm_heatVelocity_le h u)
  have hd : ‖B u u - B w w‖ ≤ 2 * C * (‖u‖ * ((2 * Real.pi * h) * ‖z‖)) := by
    refine hdiscard.trans (mul_le_mul (mul_le_mul_of_nonneg_left hb zero_le_two)
      (mul_le_mul_of_nonneg_left (norm_sub_heatVelocity_le_orderOne hh hz) (norm_nonneg _)) ?_ ?_)
    · positivity
    · positivity
  change ‖A (H (B u u) - B w w)‖ ≤ ‖A‖ * C * (a * ‖u‖ ^ 2 + _)
  rw [mul_assoc ‖A‖ C]
  refine (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  rw [show H (B u u) - B w w = (H (B u u) - B u u) + (B u u - B w w) by abel]
  calc
    _ ≤ ‖H (B u u) - B u u‖ + ‖B u u - B w w‖ := norm_add_le _ _
    _ ≤ C * (‖u‖ * ‖u‖) * a + 2 * C * (‖u‖ * ((2 * Real.pi * h) * ‖z‖)) :=
      add_le_add (norm_heatFourierMultiplier_sub_affineBesselConvectionL1_le G gInv u u hh) hd
    _ = _ := by ring

private theorem continuous_affineAnnularHeatStress_through_family
    {X : Type*} [TopologicalSpace X] (h : ℝ) {A : X → Packet →L[ℝ] Packet}
    (hA : Continuous (fun a : X × Packet => A a.1 a.2))
    {G : X → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {gInv : X → C³ →L[ℂ] C³} (hgInv : Continuous gInv) :
    Continuous (fun a : X × Packet => affineAnnularHeatStress (A a.1) (G a.1) (gInv a.1) h a.2) := by
  let w (a : X × Packet) := heatVelocity h a.2
  have hw : Continuous w := (continuous_heatVelocity h).comp continuous_snd
  have hFull := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst)
    continuous_snd continuous_snd
  have hSmooth := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst) hw hw
  exact hA.comp (continuous_fst.prodMk (((heatFourierMultiplier h).continuous.comp hFull).sub hSmooth))

private theorem heatStress_scalar_majorant {a h E d : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h)
    (hE : 0 ≤ E) (hd : 0 ≤ d) :
    a * E ^ 2 + 2 * E * ((2 * Real.pi * h) * d) ≤
      (E ^ 2 + 4 * Real.pi * E) * (a + h) * (1 + d) := by
  have hs : a ≤ (a + h) * (1 + d) :=
    (le_add_of_nonneg_right hh).trans
      (le_mul_of_one_le_right (add_nonneg ha hh) (le_add_of_nonneg_right hd))
  have hl : h * d ≤ (a + h) * (1 + d) :=
    mul_le_mul (le_add_of_nonneg_left ha) (le_add_of_nonneg_left zero_le_one) hd (add_nonneg ha hh)
  calc
    _ = E ^ 2 * a + (4 * Real.pi * E) * (h * d) := by ring
    _ ≤ E ^ 2 * ((a + h) * (1 + d)) + (4 * Real.pi * E) * ((a + h) * (1 + d)) :=
      add_le_add (mul_le_mul_of_nonneg_left hs (sq_nonneg _))
        (mul_le_mul_of_nonneg_left hl (by positivity))
    _ = _ := by ring

set_option maxHeartbeats 650000 in
/-- Uniform convergence on finite time strips through a bounded family of
    operators on the order-minus-three source coordinate. -/
theorem exists_heatStress_tendsto_zero_through_bounded_operators
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {A : ℕ → X → Packet →L[ℝ] Packet}
    (hA : ∀ n, Continuous (fun a : X × Packet => A n a.1 a.2))
    {G : ℕ → X → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → X → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {a₀ b₀ E D : ℝ} (ha₀ : 0 ≤ a₀) (hb₀ : 0 ≤ b₀) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hAbound : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ a₀)
    (hBbound : ∀ n, ∀ᵐ t ∂μ, affineLocalizedHeatStressBound (G n t) (gInv n t) ≤ b₀)
    {u z : ℕ → X → Packet} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ E) (hz : ∀ n, MemLp (z n) 2 μ)
    (hzbound : ∀ n, (eLpNorm (z n) 2 μ).toReal ≤ D)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u n t) (z n t))
    {h : ℕ → ℝ} (hh : ∀ n, 0 ≤ h n) (hlim : Tendsto h atTop (𝓝 0)) :
    ∃ C ≥ (0 : ℝ),
      let e (n : ℕ) (t : X) := affineAnnularHeatStress (A n t) (G n t) (gInv n t) (h n) (u n t)
      (∀ n, MemLp (e n) (4 / 3) μ) ∧
      (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * ((2 * Real.pi * h n) ^ (1 / 4 : ℝ) + h n)) ∧
      Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  let e (n : ℕ) (t : X) := affineAnnularHeatStress (A n t) (G n t) (gInv n t) (h n) (u n t)
  let a (n : ℕ) := (2 * Real.pi * h n) ^ (1 / 4 : ℝ)
  let y (n : ℕ) (t : X) := 1 + ‖z n t‖
  let B := a₀ * b₀ * (E ^ 2 + 4 * Real.pi * E)
  let r (n : ℕ) := B * (a n + h n)
  have ha (n : ℕ) : 0 ≤ a n := Real.rpow_nonneg (by have := hh n; positivity) _
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hr (n : ℕ) : 0 ≤ r n := mul_nonneg hB (add_nonneg (ha n) (hh n))
  have hone : MemLp (fun _ : X => (1 : ℝ)) 2 μ := memLp_const 1
  have hy (n : ℕ) : MemLp (y n) 2 μ := hone.add (hz n).norm
  let Y := (eLpNorm (fun _ : X => (1 : ℝ)) 2 μ).toReal + D
  have hY : 0 ≤ Y := add_nonneg ENNReal.toReal_nonneg hD
  have hybound (n : ℕ) : (eLpNorm (y n) 2 μ).toReal ≤ Y := by
    have hs := eLpNorm_add_le hone.aestronglyMeasurable (hz n).norm.aestronglyMeasurable
      (show (1 : ℝ≥0∞) ≤ 2 by norm_num)
    rw [eLpNorm_norm] at hs
    have hfin := ENNReal.add_ne_top.mpr ⟨hone.eLpNorm_lt_top.ne, (hz n).eLpNorm_lt_top.ne⟩
    have ht := ENNReal.toReal_mono hfin hs
    rw [ENNReal.toReal_add hone.eLpNorm_lt_top.ne (hz n).eLpNorm_lt_top.ne] at ht
    exact ht.trans (add_le_add le_rfl (hzbound n))
  have hmeas (n : ℕ) : AEStronglyMeasurable (e n) μ := by
    let f (b : X × Packet) := affineAnnularHeatStress (A n b.1) (G n b.1) (gInv n b.1) (h n) b.2
    let v (t : X) : X × Packet := (t, u n t)
    have hf : Continuous f := continuous_affineAnnularHeatStress_through_family (h n)
      (A := A n) (hA n) (G := G n) (hG n) (hGi n) (gInv := gInv n) (hgInv n)
    have hv : AEStronglyMeasurable v μ := (aestronglyMeasurable_id (μ := μ)).prodMk (hu n)
    exact (hf.comp_aestronglyMeasurable (μ := μ) hv : AEStronglyMeasurable (f ∘ v) μ)
  have hmajor (n : ℕ) : ∀ᵐ t ∂μ, ‖e n t‖ ≤ ‖(r n • y n) t‖ := by
    filter_upwards [hrep n, hAbound n, hBbound n, hU n] with t ht hAn hbn hEn
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hr n), Real.norm_of_nonneg
      (show 0 ≤ y n t from add_nonneg zero_le_one (norm_nonneg _))]
    have hcoef := affineLocalizedHeatStressBound_nonneg (G n t) (gInv n t)
    have hh₀ := hh n
    have hs := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hEn 2) (ha n)
    have hl := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hEn (show (0 : ℝ) ≤ 2 by norm_num))
      (show 0 ≤ (2 * Real.pi * h n) * ‖z n t‖ by positivity)
    calc
      _ ≤ ‖A n t‖ * affineLocalizedHeatStressBound (G n t) (gInv n t) *
          (a n * ‖u n t‖ ^ 2 + 2 * ‖u n t‖ * ((2 * Real.pi * h n) * ‖z n t‖)) :=
        norm_affineAnnularHeatStress_le_of_bounded_operator (A n t) _ _ hh₀ ht
      _ ≤ a₀ * b₀ * (a n * E ^ 2 + 2 * E * ((2 * Real.pi * h n) * ‖z n t‖)) :=
        mul_le_mul (mul_le_mul hAn hbn hcoef ha₀) (add_le_add hs hl)
          (add_nonneg (mul_nonneg (ha n) (sq_nonneg _)) (by positivity)) (mul_nonneg ha₀ hb₀)
      _ ≤ a₀ * b₀ * ((E ^ 2 + 4 * Real.pi * E) * (a n + h n) * (1 + ‖z n t‖)) :=
        mul_le_mul_of_nonneg_left
          (heatStress_scalar_majorant (ha n) hh₀ hE (norm_nonneg _)) (mul_nonneg ha₀ hb₀)
      _ = r n * y n t := by dsimp only [r, y, B]; ring
  have haLim : Tendsto a atTop (𝓝 0) := by
    have hhLim : Tendsto (fun n => 2 * Real.pi * h n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hlim.const_mul (2 * Real.pi)
    have hc := Real.continuousAt_rpow_const 0 (1 / 4 : ℝ) (Or.inr (by norm_num))
    simpa only [Function.comp_apply, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
      hc.tendsto.comp hhLim
  have hrLim : Tendsto r atTop (𝓝 0) := by
    simpa only [add_zero, mul_zero] using (haLim.add hlim).const_mul B
  obtain ⟨C, hC, hLp, hrate, hzero⟩ := exists_fourThirds_rate_of_l2_majorant
    (μ := μ) (e := e) (y := y) (r := r) hmeas hy hY hybound hr hrLim hmajor
  refine ⟨C * B, mul_nonneg hC hB, hLp, fun n => (hrate n).trans_eq ?_, hzero⟩
  simp only [r, a, mul_assoc]

end NavierStokes
