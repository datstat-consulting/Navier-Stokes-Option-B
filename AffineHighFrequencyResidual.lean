import AffineCoreQuadraticResidual
import AffineDiffusionEnergyResidual

/-!
# High-frequency convection in a fixed output band

An order-one coordinate bounds the discarded physical velocity in the
time norm. The integrable-stress divergence and an outer Fourier cutoff
then bound all interactions that have at least one discarded input,
including pairs of high inputs that return to the output band.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev orderOneChart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem highFrequencyScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private theorem measurableSet_velocityLowFrequency (Λ : ℝ) :
    MeasurableSet {ξ : V | ‖ξ‖ < Λ} := measurable_norm measurableSet_Iio

/-- The physical snapshot reconstructed from the frequencies below `Λ`. -/
noncomputable def velocityLowFrequencyPart (Λ : ℝ) (u : Packet) : Packet :=
  𝓕⁻ (cutoffL2 (measurableSet_velocityLowFrequency Λ) (𝓕 u))

/-- The complementary snapshot includes the frequencies on the cutoff boundary. -/
noncomputable def velocityHighFrequencyPart (Λ : ℝ) (u : Packet) : Packet :=
  𝓕⁻ (cutoffL2 (measurableSet_velocityLowFrequency Λ).compl (𝓕 u))

theorem continuous_velocityLowFrequencyPart (Λ : ℝ) : Continuous (velocityLowFrequencyPart Λ) :=
  (Lp.fourierTransformₗᵢ V C³).symm.continuous.comp
    ((continuous_cutoffL2 (measurableSet_velocityLowFrequency Λ)).comp (Lp.fourierTransformₗᵢ V C³).continuous)

theorem norm_velocityLowFrequencyPart_le (Λ : ℝ) (u : Packet) : ‖velocityLowFrequencyPart Λ u‖ ≤ ‖u‖ := by
  change ‖(Lp.fourierTransformₗᵢ V C³).symm
    (cutoffL2 (measurableSet_velocityLowFrequency Λ) (𝓕 u))‖ ≤ ‖u‖
  rw [LinearIsometryEquiv.norm_map]
  exact (norm_cutoffL2_le _ _).trans_eq (Lp.norm_fourier_eq u)

theorem velocityLowFrequencyPart_add_highFrequencyPart (Λ : ℝ) (u : Packet) :
    velocityLowFrequencyPart Λ u + velocityHighFrequencyPart Λ u = u := by
  let F := Lp.fourierTransformₗᵢ V C³
  apply F.injective
  have hlo : F (velocityLowFrequencyPart Λ u) = cutoffL2 (measurableSet_velocityLowFrequency Λ) (F u) :=
    F.apply_symm_apply _
  have hhi : F (velocityHighFrequencyPart Λ u) = cutoffL2 (measurableSet_velocityLowFrequency Λ).compl (F u) :=
    F.apply_symm_apply _
  rw [map_add, hlo, hhi]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (cutoffL2 (measurableSet_velocityLowFrequency Λ) (F u))
    (cutoffL2 (measurableSet_velocityLowFrequency Λ).compl (F u)),
    ae_cutoffL2_eq (measurableSet_velocityLowFrequency Λ) (F u),
    ae_cutoffL2_eq (measurableSet_velocityLowFrequency Λ).compl (F u)] with ξ hsum hlo hhi
  rw [hsum, Pi.add_apply, hlo, hhi]
  by_cases hξ : ξ ∈ {ξ : V | ‖ξ‖ < Λ}
  · exact by simp only [indicator_of_mem hξ, indicator_of_notMem (show ξ ∉ {ξ : V | ‖ξ‖ < Λ}ᶜ from
      by simpa only [mem_compl_iff, not_not] using hξ),
      add_zero]
  · exact by simp only [indicator_of_notMem hξ, indicator_of_mem (show ξ ∈ {ξ : V | ‖ξ‖ < Λ}ᶜ from hξ),
      zero_add]

theorem norm_le_annularSobolevWeight_one (ξ : V) : ‖ξ‖ ≤ annularSobolevWeight 1 ξ := by
  rw [annularSobolevWeight, ← Real.sqrt_eq_rpow]
  exact (Real.le_sqrt (norm_nonneg ξ) (by positivity)).2 (le_add_of_nonneg_left zero_le_one)

/-- The discarded velocity costs one inverse frequency when an order-one
    Fourier coordinate is available. -/
theorem norm_velocityHighFrequencyPart_le_orderOne {Λ : ℝ} (hΛ : 0 < Λ)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ‖velocityHighFrequencyPart Λ u‖ ≤ Λ⁻¹ * ‖z‖ := by
  let g := cutoffL2 (measurableSet_velocityLowFrequency Λ).compl (𝓕 u)
  change ‖(Lp.fourierTransformₗᵢ V C³).symm g‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  have hgnorm : ‖g‖ ≤ ‖Λ⁻¹ • z‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_cutoffL2_eq (measurableSet_velocityLowFrequency Λ).compl (𝓕 u), hz,
      Lp.coeFn_smul Λ⁻¹ z] with ξ hg hzξ hs
    change ‖g ξ‖ ≤ ‖(Λ⁻¹ • z : Packet) ξ‖
    rw [hg, hs, Pi.smul_apply]
    by_cases hξ : ‖ξ‖ < Λ
    · rw [indicator_of_notMem (show ξ ∉ {ξ : V | ‖ξ‖ < Λ}ᶜ from by simpa using hξ), norm_zero]
      exact norm_nonneg _
    · rw [indicator_of_mem (show ξ ∈ {ξ : V | ‖ξ‖ < Λ}ᶜ from hξ), hzξ,
        norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le),
        Real.norm_of_nonneg (annularSobolevWeight_pos 1 ξ).le, ← mul_assoc]
      have h : 1 ≤ Λ⁻¹ * annularSobolevWeight 1 ξ := by
        have hw := (le_of_not_gt hξ).trans (norm_le_annularSobolevWeight_one ξ)
        rw [inv_mul_eq_div, le_div_iff₀ hΛ, one_mul]
        exact hw
      exact le_mul_of_one_le_left (norm_nonneg _) h
  exact hgnorm.trans_eq (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΛ.le)])

private theorem affineBesselConvectionL1_sub_eq_with_discarded
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {u w v : Packet} (h : w + v = u) :
    affineBesselConvectionL1 G gInv u u - affineBesselConvectionL1 G gInv w w =
      affineBesselConvectionL1 G gInv u v + affineBesselConvectionL1 G gInv v w := by
  nth_rewrite 2 [← h]
  rw [affineBesselConvectionL1_add_right]
  rw [show affineBesselConvectionL1 G gInv u w =
      affineBesselConvectionL1 G gInv w w + affineBesselConvectionL1 G gInv v w by
    rw [← h, affineBesselConvectionL1_add_left]]
  abel

theorem norm_affineBesselConvectionL1_sub_le_of_discarded
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {u w v : Packet} (h : w + v = u)
    (hw : ‖w‖ ≤ ‖u‖) :
    ‖affineBesselConvectionL1 G gInv u u - affineBesselConvectionL1 G gInv w w‖ ≤
      2 * affineBesselConvectionL1Bound G gInv * (‖u‖ * ‖v‖) := by
  let C := affineBesselConvectionL1Bound G gInv
  have hC := affineBesselConvectionL1Bound_nonneg G gInv
  rw [affineBesselConvectionL1_sub_eq_with_discarded G gInv h]
  calc
    _ ≤ C * (‖u‖ * ‖v‖) + C * (‖v‖ * ‖w‖) := (norm_add_le _ _).trans
      (add_le_add (norm_affineBesselConvectionL1_le G gInv u v) (norm_affineBesselConvectionL1_le G gInv v w))
    _ ≤ C * (‖u‖ * ‖v‖) + C * (‖v‖ * ‖u‖) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hC)
    _ = _ := by dsimp only [C]; ring

/-- The exact high-frequency return through an inner operator and a fixed outer
    Fourier band, in the order used to represent the annular source. -/
noncomputable def affineAnnularHighFrequencyConvection (U Q : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (Λ : ℝ) (u : Packet) : Packet :=
  U (Q (affineBesselConvectionL1 G gInv u u -
    affineBesselConvectionL1 G gInv (velocityLowFrequencyPart Λ u) (velocityLowFrequencyPart Λ u)))

theorem affineAnnularHighFrequencyConvection_eq_return (U Q : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) (Λ : ℝ) (u : Packet) :
    let w := velocityLowFrequencyPart Λ u
    let v := velocityHighFrequencyPart Λ u
    let B := affineBesselConvectionL1 G gInv
    affineAnnularHighFrequencyConvection U Q G gInv Λ u = U (Q (B w v + B v w + B v v)) := by
  intro w v B
  have h : w + v = u := velocityLowFrequencyPart_add_highFrequencyPart Λ u
  have heq := affineBesselConvectionL1_sub_eq_with_discarded G gInv h
  change U (Q (B u u - B w w)) = _
  rw [show B u u - B w w = B u v + B v w from heq]
  have hB : B u v = B w v + B v v :=
    (congrArg (fun b : Packet => B b v) h.symm).trans (affineBesselConvectionL1_add_left G gInv w v v)
  rw [hB]
  exact congrArg (fun b : Packet => U (Q b)) (add_right_comm (B w v) (B v v) (B v w))

/-- All high-frequency returns through the chosen annulus are controlled
    by one inverse cutoff and the order-one coordinate. -/
theorem norm_affineAnnularHighFrequencyConvection_le (U Q : Packet →L[ℝ] Packet)
    (G : C³ ≃L[ℂ] C³) (gInv : C³ →L[ℂ] C³) {Λ : ℝ} (hΛ : 0 < Λ)
    {u z : Packet} (hz : RepresentsFourierSobolev 1 u z) :
    ‖affineAnnularHighFrequencyConvection U Q G gInv Λ u‖ ≤
      (2 * ‖U‖ * ‖Q‖ * affineBesselConvectionL1Bound G gInv) * (‖u‖ * (Λ⁻¹ * ‖z‖)) := by
  let w := velocityLowFrequencyPart Λ u
  let v := velocityHighFrequencyPart Λ u
  let B := affineBesselConvectionL1 G gInv
  let C := affineBesselConvectionL1Bound G gInv
  have hC := affineBesselConvectionL1Bound_nonneg G gInv
  change ‖U (Q (B u u - B w w))‖ ≤ _
  calc
    _ ≤ ‖U‖ * (‖Q‖ * ‖B u u - B w w‖) :=
      (U.le_opNorm _).trans (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _))
    _ ≤ ‖U‖ * (‖Q‖ * (2 * C * (‖u‖ * ‖v‖))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (norm_affineBesselConvectionL1_sub_le_of_discarded G gInv
          (velocityLowFrequencyPart_add_highFrequencyPart Λ u) (norm_velocityLowFrequencyPart_le Λ u))
        (norm_nonneg _)) (norm_nonneg _)
    _ ≤ ‖U‖ * (‖Q‖ * (2 * C * (‖u‖ * (Λ⁻¹ * ‖z‖)))) := by
      gcongr
      exact norm_velocityHighFrequencyPart_le_orderOne hΛ hz
    _ = _ := by dsimp only [C]; ring

private theorem continuous_affineAnnularHighFrequencyConvection_family {X : Type*} [TopologicalSpace X]
    (U : Packet →L[ℝ] Packet) (Λ : ℝ) {Q : X → Packet →L[ℝ] Packet}
    (hQ : Continuous (fun a : X × Packet => Q a.1 a.2))
    {G : X → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).toContinuousLinearMap))
    (hGi : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {gInv : X → C³ →L[ℂ] C³} (hgInv : Continuous gInv) :
    Continuous (fun a : X × Packet => affineAnnularHighFrequencyConvection U (Q a.1)
      (G a.1) (gInv a.1) Λ a.2) := by
  let w (a : X × Packet) := velocityLowFrequencyPart Λ a.2
  have hw : Continuous w := (continuous_velocityLowFrequencyPart Λ).comp continuous_snd
  have hFull := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst)
    continuous_snd continuous_snd
  have hLow := continuous_affineBesselConvectionL1
    (hG.comp continuous_fst) (hGi.comp continuous_fst) (hgInv.comp continuous_fst) hw hw
  exact U.continuous.comp (hQ.comp (continuous_fst.prodMk (hFull.sub hLow)))

set_option maxHeartbeats 650000 in
/-- On a finite strip, the exact fixed-band source from discarded frequencies
    tends to zero in the negative Sobolev time norm. The bound includes the
    high--high terms even at output frequencies where their inputs cancel. -/
theorem exists_annularHighFrequencyConvection_tendsto_zero
    {K : Set V} (hK : IsCompact K) (σ : ℝ) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ]
    {G : ℕ → X → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → X → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {Q : ℕ → X → Packet →L[ℝ] Packet}
    (hQ : ∀ n, Continuous (fun a : X × Packet => Q n a.1 a.2))
    {q₀ b₀ E D : ℝ} (hq₀ : 0 ≤ q₀) (hb₀ : 0 ≤ b₀) (hE : 0 ≤ E) (hD : 0 ≤ D)
    (hQbound : ∀ n, ∀ᵐ t ∂μ, ‖Q n t‖ ≤ q₀)
    (hBbound : ∀ n, ∀ᵐ t ∂μ, affineBesselConvectionL1Bound (G n t) (gInv n t) ≤ b₀)
    {u z : ℕ → X → Packet} (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ E) (hz : ∀ n, MemLp (z n) 2 μ)
    (hzbound : ∀ n, (eLpNorm (z n) 2 μ).toReal ≤ D)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u n t) (z n t))
    {Λ : ℕ → ℝ} (hΛ : ∀ n, 0 < Λ n) (hΛlim : Tendsto Λ atTop atTop) :
    ∃ U : Packet →L[ℝ] Packet,
      (∀ b : Packet, (U b : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • b ξ) ∧
      ∃ C ≥ (0 : ℝ),
        let e (n : ℕ) (t : X) := affineAnnularHighFrequencyConvection U (Q n t)
          (G n t) (gInv n t) (Λ n) (u n t)
        (∀ n, MemLp (e n) (4 / 3) μ) ∧
        (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * (Λ n)⁻¹) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨P, _, hP⟩ := @exists_annularSobolevReweightOperator C³ _ _ highFrequencyScalarTower K hK (3 - σ)
  obtain ⟨U, _, hUrep⟩ := hP p hp
  let e (n : ℕ) (t : X) := affineAnnularHighFrequencyConvection U (Q n t)
    (G n t) (gInv n t) (Λ n) (u n t)
  let A := 2 * ‖U‖ * q₀ * b₀ * E
  let B (n : ℕ) := A * (Λ n)⁻¹
  let Vtime := μ univ ^ (1 / 4 : ℝ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hB (n : ℕ) : 0 ≤ B n := mul_nonneg hA (inv_nonneg.mpr (hΛ n).le)
  have hV : Vtime ≠ ⊤ := (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  have hmeas (n : ℕ) : AEStronglyMeasurable (e n) μ := by
    exact (continuous_affineAnnularHighFrequencyConvection_family U (Λ n) (hQ n) (hG n) (hGi n)
      (hgInv n)).comp_aestronglyMeasurable ((aestronglyMeasurable_id (μ := μ)).prodMk (hu n))
  have hmajor (n : ℕ) : ∀ᵐ t ∂μ, ‖e n t‖ ≤ ‖(B n • z n) t‖ := by
    filter_upwards [hrep n, hQbound n, hBbound n, hU n] with t ht hq hb hEn
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg (hB n)]
    calc
      _ ≤ (2 * ‖U‖ * ‖Q n t‖ * affineBesselConvectionL1Bound (G n t) (gInv n t)) *
          (‖u n t‖ * ((Λ n)⁻¹ * ‖z n t‖)) :=
        norm_affineAnnularHighFrequencyConvection_le U (Q n t) _ _ (hΛ n) ht
      _ ≤ (2 * ‖U‖ * q₀ * b₀) * (E * ((Λ n)⁻¹ * ‖z n t‖)) := by
        have hC := affineBesselConvectionL1Bound_nonneg (G n t) (gInv n t)
        have hi := inv_nonneg.mpr (hΛ n).le
        gcongr
      _ = _ := by dsimp only [A, B]; ring
  have he2 (n : ℕ) : MemLp (e n) 2 μ := ((hz n).const_smul (B n)).of_le (hmeas n) (hmajor n)
  have hnorm2 (n : ℕ) : eLpNorm (e n) 2 μ ≤ ENNReal.ofReal (B n) * eLpNorm (z n) 2 μ := by
    have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) (hmajor n)
    rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (hB n)] at h
  have hp₂ : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hpower : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  let C := A * D * Vtime.toReal
  have hrate (n : ℕ) : (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * (Λ n)⁻¹ := by
    have ht := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp₂ (hmeas n)
    rw [hpower] at ht
    have h := ht.trans (mul_le_mul_left (hnorm2 n) Vtime)
    have hfinite : (ENNReal.ofReal (B n) * eLpNorm (z n) 2 μ * Vtime) ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hz n).eLpNorm_lt_top.ne) hV
    have h' := ENNReal.toReal_mono hfinite h
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hB n)] at h'
    refine h'.trans ?_
    calc
      _ ≤ B n * D * Vtime.toReal :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hzbound n) (hB n)) ENNReal.toReal_nonneg
      _ = _ := by dsimp only [C, B]; ring
  have hInv : Tendsto (fun a : ℝ => a⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hlim : Tendsto (fun n => C * (Λ n)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hInv.comp hΛlim).const_mul C
  exact ⟨U, hUrep, C, by dsimp only [C]; positivity, fun n => (he2 n).mono_exponent hp₂, hrate,
    squeeze_zero' (.of_forall fun _ => ENNReal.toReal_nonneg) (.of_forall hrate) hlim⟩

set_option maxHeartbeats 550000 in
/-- A common energy bound and a common metric dissipation budget give one
    order-one time bound for all normalized slices. -/
theorem exists_orderOne_bound_of_metric_dissipation
    {μ : Measure ℝ} [IsFiniteMeasure μ] (M E D₀ : ℝ) (hD₀ : 0 ≤ D₀) :
    ∃ D ≥ (0 : ℝ), ∀ {F : ℝ → Space ≃L[ℝ] Space} {g : Spacetime → SpatialGradientTensor},
      (∀ᵐ t ∂μ, ‖(F t).toContinuousLinearMap‖ ≤ M) → Measurable g →
      let d (a : Spacetime) := ‖affineGradientTensorOperator (F a.2).symm.toContinuousLinearMap (g a)‖ ^ 2
      Integrable d ((volume : Measure Space).prod μ) → (∫ a, d a ∂((volume : Measure Space).prod μ)) ≤ D₀ →
      ∀ (U : Lp C³ 2 (μ.prod vol)) {q : ℝ → Fin 3 → Packet},
      (∀ᵐ t ∂μ, ‖productL2Slices U t‖ ≤ E) →
      (∀ᵐ t ∂μ, ∀ i,
        LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (Lp.toTemperedDistribution (productL2Slices U t)) = Lp.toTemperedDistribution (q t i) ∧
        ∀ᵐ x ∂vol, q t i x = affineGradientRow i (g (orderOneChart x, t))) →
      ∃ z : ℝ → Packet, MemLp z 2 μ ∧
        (∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (productL2Slices U t) (z t)) ∧
        (eLpNorm z 2 μ).toReal ≤ D := by
  obtain ⟨α, hα, hcoercive⟩ := exists_affineGradientTensor_coercivity M
  let c := ((2 * Real.pi) ^ 2)⁻¹
  let B := E ^ 2 * (μ univ).toReal + (c * 3 / α) * D₀
  have hB : 0 ≤ B := by dsimp only [B, c]; positivity
  refine ⟨Real.sqrt B, Real.sqrt_nonneg _, ?_⟩
  intro F g hF hg d hd hd₀ U q hU hq
  let u := productL2Slices U
  let z (t : ℝ) := @orderOneBesselCoordinate C³ _ _ _ highFrequencyScalarTower (u t) (q t)
  have hqLp : MemLp q 2 μ := memLp_affineGradientRows_of_metric_dissipation hF hg hd
    (hq.mono fun _ ht i => (ht i).2)
  have hz : MemLp z 2 μ :=
    @memLp_orderOneBesselCoordinate C³ _ _ _ highFrequencyScalarTower ℝ _ μ _ _ (Lp.memLp u) hqLp
  have hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev 1 (u t) (z t) :=
    hq.mono fun t ht => @represents_orderOneBesselCoordinate C³ _ _ _ highFrequencyScalarTower (u t) (q t)
      (fun i => (ht i).1)
  refine ⟨z, hz, hrep, ?_⟩
  let slice (t : ℝ) := ∫ x : Space, d (x, t)
  have hslice : Integrable slice μ := hd.integral_prod_right
  have hsum : (∫ t, slice t ∂μ) ≤ D₀ := by
    rw [← integral_prod_symm d hd]
    exact hd₀
  have hnorm : ∀ᵐ t ∂μ, ‖z t‖ ^ 2 ≤ E ^ 2 + (c * 3 / α) * slice t := by
    filter_upwards [hU, hq, hF, hd.prod_left_ae] with t hut hqt hFt hdt
    have hrow (i : Fin 3) : ‖q t i‖ ^ 2 ≤ slice t / α := by
      apply (le_div_iff₀ hα).mpr
      rw [mul_comm]
      exact norm_sq_affineGradientRowLp_le_of_metric_slice hα.le hdt
        (fun x => hcoercive (F t) (g (x, t)) hFt) (hqt i).2
    have heq := @norm_sq_orderOneBesselCoordinate C³ _ _ _ highFrequencyScalarTower (u t) (q t)
      (fun i => (hqt i).1)
    change ‖z t‖ ^ 2 = ‖u t‖ ^ 2 + c * ∑ i : Fin 3, ‖q t i‖ ^ 2 at heq
    calc
      _ = _ := heq
      _ ≤ E ^ 2 + c * ∑ _ : Fin 3, slice t / α :=
        add_le_add (pow_le_pow_left₀ (norm_nonneg _) hut 2)
          (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hrow i) (by dsimp only [c]; positivity))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        ring
  have hI : Integrable (fun t => ‖z t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hI' : Integrable (fun t => E ^ 2 + (c * 3 / α) * slice t) μ :=
    (integrable_const _).add (hslice.const_mul _)
  have hInt : (∫ t, ‖z t‖ ^ 2 ∂μ) ≤ B := by
    calc
      _ ≤ ∫ t, E ^ 2 + (c * 3 / α) * slice t ∂μ := integral_mono_ae hI hI' hnorm
      _ = (μ univ).toReal * E ^ 2 + (c * 3 / α) * ∫ t, slice t ∂μ := by
        rw [integral_add (integrable_const _) (hslice.const_mul _), integral_const_mul, integral_const,
          smul_eq_mul, Measure.real]
      _ ≤ _ := by
        have hcoef : 0 ≤ c * 3 / α := by dsimp only [c]; positivity
        calc
          _ ≤ (μ univ).toReal * E ^ 2 + (c * 3 / α) * D₀ :=
            add_le_add_right (mul_le_mul_of_nonneg_left hsum hcoef) _
          _ = _ := by dsimp only [B]; ring
  apply (sq_le_sq₀ ENNReal.toReal_nonneg (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt hB]
  have ht : ‖hz.toLp z‖ = (eLpNorm z 2 μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae hz.coeFn_toLp]
  have hsq : ‖hz.toLp z‖ ^ 2 = ∫ t, ‖z t‖ ^ 2 ∂μ := by
    rw [← integral_sq_norm_lp_eq]
    exact integral_congr_ae (hz.coeFn_toLp.mono fun _ he =>
      congrArg (fun v : Packet => ‖v‖ ^ 2) he)
  rw [← ht, hsq]
  exact hInt

set_option maxHeartbeats 650000 in
/-- The high-frequency source on the fixed output band tends to zero for
    families of normalized physical fields with a uniform energy and
    metric-dissipation budget. -/
theorem exists_annularHighFrequencyConvection_tendsto_zero_of_metric_dissipation
    {K : Set V} (hK : IsCompact K) (σ : ℝ) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    {G : ℕ → ℝ → C³ ≃L[ℂ] C³} (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {gInv : ℕ → ℝ → C³ →L[ℂ] C³} (hgInv : ∀ n, Continuous (gInv n))
    {Q : ℕ → ℝ → Packet →L[ℝ] Packet}
    (hQ : ∀ n, Continuous (fun a : ℝ × Packet => Q n a.1 a.2))
    {q₀ b₀ M E D₀ : ℝ} (hq₀ : 0 ≤ q₀) (hb₀ : 0 ≤ b₀) (hE : 0 ≤ E) (hD₀ : 0 ≤ D₀)
    (hQbound : ∀ n, ∀ᵐ t ∂μ, ‖Q n t‖ ≤ q₀)
    (hBbound : ∀ n, ∀ᵐ t ∂μ, affineBesselConvectionL1Bound (G n t) (gInv n t) ≤ b₀)
    {F : ℕ → ℝ → Space ≃L[ℝ] Space} {g : ℕ → Spacetime → SpatialGradientTensor}
    (hF : ∀ n, ∀ᵐ t ∂μ, ‖(F n t).toContinuousLinearMap‖ ≤ M)
    (hg : ∀ n, Measurable (g n))
    (hd : ∀ n, Integrable
      (fun a : Spacetime => ‖affineGradientTensorOperator (F n a.2).symm.toContinuousLinearMap (g n a)‖ ^ 2)
      ((volume : Measure Space).prod μ))
    (hd₀ : ∀ n, (∫ a : Spacetime, ‖affineGradientTensorOperator (F n a.2).symm.toContinuousLinearMap
      (g n a)‖ ^ 2 ∂((volume : Measure Space).prod μ)) ≤ D₀)
    (U : ℕ → Lp C³ 2 (μ.prod vol)) {q : ℕ → ℝ → Fin 3 → Packet}
    (hU : ∀ n, ∀ᵐ t ∂μ, ‖productL2Slices (U n) t‖ ≤ E)
    (hq : ∀ n, ∀ᵐ t ∂μ, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
        (Lp.toTemperedDistribution (productL2Slices (U n) t)) = Lp.toTemperedDistribution (q n t i) ∧
      ∀ᵐ x ∂vol, q n t i x = affineGradientRow i (g n (orderOneChart x, t)))
    {Λ : ℕ → ℝ} (hΛ : ∀ n, 0 < Λ n) (hΛlim : Tendsto Λ atTop atTop) :
    ∃ A : Packet →L[ℝ] Packet,
      (∀ b : Packet, (A b : V → C³) =ᵐ[vol]
        fun ξ => ((annularSobolevWeight (3 - σ) ξ : ℂ) * p ξ) • b ξ) ∧
      ∃ C ≥ (0 : ℝ),
        let e (n : ℕ) (t : ℝ) := affineAnnularHighFrequencyConvection A (Q n t)
          (G n t) (gInv n t) (Λ n) (productL2Slices (U n) t)
        (∀ n, MemLp (e n) (4 / 3) μ) ∧
        (∀ n, (eLpNorm (e n) (4 / 3) μ).toReal ≤ C * (Λ n)⁻¹) ∧
        Tendsto (fun n => (eLpNorm (e n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  obtain ⟨D, hD, hcoord⟩ := exists_orderOne_bound_of_metric_dissipation (μ := μ) M E D₀ hD₀
  choose z hz hzrep hzD using fun n => hcoord (hF n) (hg n) (hd n) (hd₀ n) (U n) (hU n) (hq n)
  exact exists_annularHighFrequencyConvection_tendsto_zero hK σ p hp hG hGi hgInv hQ hq₀ hb₀ hE hD
    hQbound hBbound (fun n => Lp.aestronglyMeasurable (productL2Slices (U n))) hU hz hzD hzrep hΛ hΛlim

end NavierStokes
