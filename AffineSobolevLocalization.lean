import AffineSobolevEnergyTest
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Spatial localization of affine Sobolev tests

Multiplication by a scaled spatial cutoff acts on the Bessel Fourier
coordinates with a bound independent of the radius. The argument first
uses integrable spectra on a dense set of coordinates, then extends the
bounded operator to the entire Sobolev test space.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

private theorem annularSobolevWeight_displacement {s : ℝ} (hs : 0 ≤ s) (x y : V) :
    annularSobolevWeight s x ≤
      2 ^ (s / 2) * annularSobolevWeight s (x - y) * annularSobolevWeight s y := by
  have ht : ‖x‖ ≤ ‖x - y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x - y) y
  have hsq := pow_le_pow_left₀ (norm_nonneg _) ht 2
  have hb : 1 + ‖x‖ ^ (2 : ℕ) ≤ 2 * (1 + ‖x - y‖ ^ (2 : ℕ)) * (1 + ‖y‖ ^ (2 : ℕ)) := by
    nlinarith [sq_nonneg (‖x - y‖ - ‖y‖), mul_nonneg (sq_nonneg ‖x - y‖) (sq_nonneg ‖y‖)]
  unfold annularSobolevWeight
  exact (Real.rpow_le_rpow (by positivity) hb (by positivity)).trans_eq (by
    rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity)])

theorem annularSobolevWeight_ratio_le {s : ℝ} (hs : 0 ≤ s) (m : ℕ)
    (hm : ∀ ξ : V, annularSobolevWeight s ξ ≤ (1 + ‖ξ‖) ^ m) (x y : V) :
    annularSobolevWeight s x / annularSobolevWeight s y ≤
      (2 ^ (s / 2) * 2 ^ m) * (1 + ‖x - y‖ ^ m) := by
  apply (div_le_iff₀ (annularSobolevWeight_pos s y)).mpr
  have hpoly : (1 + ‖x - y‖) ^ m ≤ 2 ^ m * (1 + ‖x - y‖ ^ m) := by
    simpa only [norm_zero, add_zero, one_pow, one_mul, sub_zero] using
      (cutoff_weight_displacement_le (x := x - y) (y := 0) m (le_refl (0 : ℝ)) (by simp))
  refine (annularSobolevWeight_displacement hs x y).trans ?_
  rw [mul_assoc (2 ^ (s / 2)) (2 ^ m) (1 + ‖x - y‖ ^ m)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hm _).trans hpoly) (by positivity))
    (annularSobolevWeight_pos _ _).le

section Localization

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

private theorem exists_sobolevCutoff_of_schwartzCoordinate (χ : 𝓢(V, ℂ)) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (q : 𝓢(V, F)),
      ∃ z : L² F,
        RepresentsFourierSobolev s
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')
            (physicalFourierSobolev s hs (q.toLp 2 volume))) z ∧
        ‖z‖ ≤ C * ‖q.toLp 2 (volume : Measure V)‖ := by
  letI : MeasurableSpace F := borel F
  letI : BorelSpace F := ⟨rfl⟩
  obtain ⟨m, hm⟩ := annularSobolevWeight_le_pow s
  let A : ℝ := 2 ^ (s / 2) * 2 ^ m
  let φ : 𝓢(V, ℂ) := 𝓕 χ
  let J : ℝ := ∫ z : V, (1 + ‖z‖ ^ m) * ‖φ z‖
  let C := A * J
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hJ : 0 ≤ J := integral_nonneg fun z => by positivity
  have hC : 0 ≤ C := mul_nonneg hA hJ
  refine ⟨C, hC, fun R hR q => ?_⟩
  have hRp := zero_lt_one.trans_le hR
  let q₀ := q.toLp 2 (volume : Measure V)
  let u := physicalFourierSobolev s hs q₀
  let v : L² F := 𝓕 u
  let χR := dilatedSpatialCutoff χ R hRp.ne'
  let w := schwartzCutoffL2 χR u
  let g (ξ : V) := annularSobolevWeight s ξ • (𝓕 w) ξ
  let a (ξ η : V) : ℂ := ((annularSobolevWeight s ξ / annularSobolevWeight s η : ℝ) : ℂ)
  let T (ξ : V) : F :=
    ∫ η, ((R ^ Module.finrank ℝ V : ℝ) : ℂ) • ((a ξ η * φ (R • (ξ - η))) • q η)
  have ha (ξ η : V) : ‖a ξ η‖ ≤ A * (1 + ‖ξ - η‖ ^ m) := by
    rw [show a ξ η = ((annularSobolevWeight s ξ / annularSobolevWeight s η : ℝ) : ℂ) from rfl,
      Complex.norm_real, Real.norm_of_nonneg (div_nonneg (annularSobolevWeight_pos _ _).le
        (annularSobolevWeight_pos _ _).le)]
    exact annularSobolevWeight_ratio_le hs m hm ξ η
  have hv : Integrable (v : V → F) := by
    refine (q.integrable (μ := (volume : Measure V))).norm.mono' (Lp.aestronglyMeasurable v) ?_
    filter_upwards [coeFn_lowerFourierSobolev 0 s hs q₀, q.coeFn_toLp 2 (volume : Measure V)]
      with ξ hl hq
    change ‖(𝓕 u) ξ‖ ≤ ‖q ξ‖
    rw [fourier_physicalFourierSobolev, hl, show q₀ ξ = q ξ from hq, norm_smul,
      Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      ((annularSobolevWeight_mono (sub_nonpos.mpr hs) ξ).trans_eq (annularSobolevWeight_zero ξ))
  have hu : 𝓕⁻ v = u := by simp only [v, FourierTransform.fourierInv_fourier_eq]
  have hconv := ae_fourier_schwartzCutoffL2_fourierInv χR v hv
  rw [hu] at hconv
  have hqrep : ∀ᵐ η ∂(volume : Measure V), q η = annularSobolevWeight s η • v η :=
    (q.coeFn_toLp 2 (volume : Measure V)).symm.trans
      (represents_physicalFourierSobolev s hs q₀)
  have hGT : g =ᵐ[volume] T := by
    filter_upwards [hconv] with ξ hξ
    change annularSobolevWeight s ξ • (𝓕 w) ξ = T ξ
    rw [hξ, ← integral_smul]
    refine integral_congr_ae ?_
    filter_upwards [hqrep] with η hη
    rw [hη, fourier_dilatedSpatialCutoff χ hRp]
    have hdiv : a ξ η * (annularSobolevWeight s η : ℂ) = (annularSobolevWeight s ξ : ℂ) := by
      change ((annularSobolevWeight s ξ / annularSobolevWeight s η : ℝ) : ℂ) *
        (annularSobolevWeight s η : ℂ) = (annularSobolevWeight s ξ : ℂ)
      rw [← Complex.ofReal_mul, div_mul_cancel₀ _ (annularSobolevWeight_pos _ _).ne']
    simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), smul_smul, φ]
    congr 1
    calc
      _ = ((R ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕 χ : 𝓢(V, ℂ)) (R • (ξ - η)) *
          (annularSobolevWeight s ξ : ℂ) := mul_comm _ _
      _ = ((R ^ Module.finrank ℝ V : ℝ) : ℂ) * (𝓕 χ : 𝓢(V, ℂ)) (R • (ξ - η)) *
          (a ξ η * (annularSobolevWeight s η : ℂ)) := congrArg (_ * ·) hdiv.symm
      _ = _ := by
        let d : ℂ := ((R ^ Module.finrank ℝ V : ℝ) : ℂ)
        let p : ℂ := (𝓕 χ : 𝓢(V, ℂ)) (R • (ξ - η))
        let e : ℂ := (annularSobolevWeight s η : ℂ)
        change (d * p) * (a ξ η * e) = d * ((a ξ η * p) * e)
        rw [mul_assoc d p, ← mul_assoc p (a ξ η) e, mul_comm p (a ξ η)]
  have hschur := scaled_smul_kernel_schur_with_moment (volume : Measure V) φ
    hA (δ := 1) one_pos hR 0 m (fun _ _ h => (h rfl).elim) ha q.continuous.measurable
  have henergy : (∫⁻ ξ, ‖g ξ‖ₑ ^ (2 : ℕ)) ≤
      ENNReal.ofReal C ^ (2 : ℕ) * ∫⁻ η, ‖q η‖ₑ ^ (2 : ℕ) := by
    calc
      _ = ∫⁻ ξ, ‖T ξ‖ₑ ^ (2 : ℕ) :=
        lintegral_congr_ae (hGT.mono fun _ h => congrArg (fun z : F => ‖z‖ₑ ^ (2 : ℕ)) h)
      _ ≤ _ := by simpa only [pow_zero, one_mul, mul_one, C, J] using hschur
  have hLp : eLpNorm g 2 (volume : Measure V) ≤ ENNReal.ofReal C * eLpNorm q 2 volume := by
    rw [eLpNorm_two_cutoff_eq g, eLpNorm_two_cutoff_eq (q : V → F)]
    refine (ENNReal.rpow_le_rpow henergy (by norm_num)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hfinite : ENNReal.ofReal C * eLpNorm q 2 volume ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (q.memLp 2 volume).eLpNorm_lt_top.ne
  have hg : MemLp g 2 (volume : Measure V) :=
    ⟨(continuous_annularSobolevWeight s).aestronglyMeasurable.smul (Lp.aestronglyMeasurable (𝓕 w)),
      hLp.trans_lt (lt_top_iff_ne_top.mpr hfinite)⟩
  refine ⟨hg.toLp g, hg.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp, SchwartzMap.norm_toLp]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono hfinite hLp

/-- Multiplication by a scaled spatial cutoff on the Sobolev Fourier
    coordinates. The operator bound is uniform for all radii at least one. -/
theorem exists_dilatedCutoff_fourierSobolevOperator (χ : 𝓢(V, ℂ)) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R),
      ∃ Z : L² F →L[ℝ] L² F, ‖Z‖ ≤ C ∧ ∀ u z : L² F, RepresentsFourierSobolev s u z →
        RepresentsFourierSobolev s
          (schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') u) (Z z) := by
  classical
  obtain ⟨C, hC, h⟩ := exists_sobolevCutoff_of_schwartzCoordinate (F := F) χ s hs
  refine ⟨C, hC, fun R hR => ?_⟩
  let B : 𝓢(V, F) →L[ℝ] L² F := SchwartzMap.toLpCLM ℝ F 2 volume
  let S := (((Lp.fourierTransformₗᵢ V F).symm.toContinuousLinearEquiv.toContinuousLinearMap).restrictScalars ℝ).comp
    (lowerFourierSobolev (F := F) 0 s hs)
  let U := (schwartzCutoffL2CLM (F := F) (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')).restrictScalars ℝ
  have hsDense : DenseRange B := SchwartzMap.denseRange_toLpCLM (by simp)
  have hi : Function.Injective S := physicalFourierSobolev_injective s hs
  have hlocal (q : 𝓢(V, F)) : ∃ z : L² F, S z = U (S (B q)) ∧ ‖z‖ ≤ C * ‖B q‖ := by
    obtain ⟨z, hz, hn⟩ := h R hR q
    exact ⟨z, (hz.eq_physical hs).symm, hn⟩
  choose P hP hnorm using hlocal
  let L : 𝓢(V, F) →ₗ[ℝ] L² F :=
    { toFun := P
      map_add' := by
        intro x y
        apply hi
        change S (P (x + y)) = S (P x + P y)
        simp only [hP, map_add]
      map_smul' := by
        intro c x
        apply hi
        change S (P (c • x)) = S (c • P x)
        simp only [hP, map_smul] }
  let Z := L.extendOfNorm B.toLinearMap
  have hZ : ‖Z‖ ≤ C := LinearMap.opNorm_extendOfNorm_le hsDense hC hnorm
  have hcomm (z : L² F) : S (Z z) = U (S z) := by
    refine hsDense.induction_on z (isClosed_eq (S.continuous.comp Z.continuous)
      (U.continuous.comp S.continuous)) fun q => ?_
    change S ((L.extendOfNorm B.toLinearMap) (B.toLinearMap q)) = U (S (B q))
    rw [LinearMap.extendOfNorm_eq hsDense ⟨C, hnorm⟩ q]
    exact hP q
  refine ⟨Z, hZ, fun u z hz => ?_⟩
  have he : S (Z z) = U u := (hcomm z).trans (congrArg U (hz.eq_physical hs).symm)
  have hrep := represents_physicalFourierSobolev s hs (Z z)
  change RepresentsFourierSobolev s (S (Z z)) (Z z) at hrep
  change RepresentsFourierSobolev s (U u) (Z z)
  rw [← he]
  exact hrep

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
private theorem compLpL_toLp_postcomp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (A : F →L[ℂ] G) (f : 𝓢(V, F)) :
    A.compLpL 2 (volume : Measure V) (f.toLp 2 volume) =
      (SchwartzMap.postcompCLM A f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (f.toLp 2 (volume : Measure V)), f.coeFn_toLp 2 (volume : Measure V),
    (SchwartzMap.postcompCLM A f).coeFn_toLp 2 (volume : Measure V)] with ξ hA hξ hg
  rw [hA, hξ, hg, SchwartzMap.postcompCLM_apply]

omit [IsScalarTower ℝ ℂ F] in
/-- A continuous complex-linear map between the value spaces commutes
    with the Fourier transform in `L²`. -/
theorem fourier_compLpL {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    (A : F →L[ℂ] G) (u : L² F) :
    𝓕 (A.compLpL 2 (volume : Measure V) u) = A.compLpL 2 volume (𝓕 u) := by
  let L := A.compLpL 2 (volume : Measure V)
  let T₀ := Lp.fourierTransformₗᵢ V F
  let T₁ := Lp.fourierTransformₗᵢ V G
  let B := SchwartzMap.toLpCLM ℂ F 2 (volume : Measure V)
  have hd : DenseRange B := SchwartzMap.denseRange_toLpCLM (by simp)
  change T₁ (L u) = L (T₀ u)
  refine hd.induction_on u (isClosed_eq (T₁.continuous.comp L.continuous)
    (L.continuous.comp T₀.continuous)) fun f => ?_
  change 𝓕 (A.compLpL 2 volume (f.toLp 2 volume)) = A.compLpL 2 volume (𝓕 (f.toLp 2 volume))
  rw [compLpL_toLp_postcomp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, compLpL_toLp_postcomp]
  have he : (𝓕 (SchwartzMap.postcompCLM A f) : 𝓢(V, G)) = SchwartzMap.postcompCLM A (𝓕 f) := by
    ext ξ
    let g (x : V) := 𝐞 (-⟪x, ξ⟫_ℝ) • f x
    have hg : Integrable g := by
      refine (f.integrable (μ := (volume : Measure V))).norm.mono' ?_ ?_
      · have hinner : Continuous (fun x : V => ⟪x, ξ⟫_ℝ) := continuous_id.inner continuous_const
        exact ((Real.continuous_fourierChar.comp hinner.neg).smul f.continuous).aestronglyMeasurable
      · refine Eventually.of_forall fun x => ?_
        simp only [g, Circle.smul_def, norm_smul, Circle.norm_coe, one_mul, le_rfl]
    simp only [SchwartzMap.postcompCLM_apply, SchwartzMap.fourier_coe, Real.fourier_eq]
    calc
      _ = ∫ x : V, A (g x) := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        simp only [g, Circle.smul_def, map_smul]
      _ = _ := A.integral_comp_comm hg
  rw [he]

omit [IsScalarTower ℝ ℂ F] in
/-- A spatially constant complex-linear coefficient commutes with the
    Fourier transform in `L²`. -/
theorem fourier_compLpL_affineCoefficient (A : F →L[ℂ] F) (u : L² F) :
    𝓕 (A.compLpL 2 (volume : Measure V) u) = A.compLpL 2 volume (𝓕 u) :=
  fourier_compLpL A u

theorem RepresentsFourierSobolev.affineCoefficient {s : ℝ} {u z : L² F}
    (hz : RepresentsFourierSobolev s u z) (A : F →L[ℂ] F) :
    RepresentsFourierSobolev s (A.compLpL 2 (volume : Measure V) u) (A.compLpL 2 volume z) := by
  rw [RepresentsFourierSobolev, fourier_compLpL_affineCoefficient]
  filter_upwards [hz, A.coeFn_compLpL z, A.coeFn_compLpL (𝓕 u)] with ξ hξ hzξ huξ
  rw [hzξ, huξ, hξ]
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem continuous_affineCoefficientLpLift :
    Continuous (fun A : F →L[ℂ] F => A.compLpL 2 (volume : Measure V)) := by
  have h : LipschitzWith 1 (fun A : F →L[ℂ] F => A.compLpL 2 (volume : Measure V)) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    have hneg : (-B).compLpL 2 (volume : Measure V) = -(B.compLpL 2 (volume : Measure V)) := by
      simpa only [neg_one_smul] using
        ContinuousLinearMap.smul_compLpL (p := 2) (μ := (volume : Measure V)) (-1 : ℂ) B
    have hsub : (A - B).compLpL 2 (volume : Measure V) =
        A.compLpL 2 volume - B.compLpL 2 volume := by
      rw [sub_eq_add_neg, ContinuousLinearMap.add_compLpL, hneg, sub_eq_add_neg]
    change dist (A.compLpL 2 (volume : Measure V)) (B.compLpL 2 volume) ≤ ↑(1 : NNReal) * dist A B
    rw [NNReal.coe_one, one_mul]
    have hin : dist A B = ‖A - B‖ :=
      @dist_eq_norm (F →L[ℂ] F) ContinuousLinearMap.toSeminormedAddCommGroup A B
    have hout : dist (A.compLpL 2 (volume : Measure V)) (B.compLpL 2 volume) =
        ‖A.compLpL 2 volume - B.compLpL 2 volume‖ :=
      @dist_eq_norm (L² F →L[ℂ] L² F) ContinuousLinearMap.toSeminormedAddCommGroup _ _
    rw [hin, hout, ← hsub]
    exact (A - B).norm_compLpL_le
  exact h.continuous

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem aestronglyMeasurable_affineCoefficientLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {A : X → F →L[ℂ] F} {u : X → L² F}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => (A t).compLpL 2 (volume : Measure V) (u t)) μ :=
  (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
    ((continuous_affineCoefficientLpLift.comp_aestronglyMeasurable hA).prodMk hu)

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem norm_affineCoefficientLp_le (A : F →L[ℂ] F) (u : L² F) :
    ‖A.compLpL 2 (volume : Measure V) u‖ ≤ ‖A‖ * ‖u‖ :=
  ((A.compLpL 2 (volume : Measure V)).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right A.norm_compLpL_le (norm_nonneg _))

/-- The physical energy test `χᵣ² A u`, with `A` the spatially constant
    inverse metric at the time of evaluation. -/
noncomputable def affineLocalizedEnergyVelocity (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0)
    (A : F →L[ℂ] F) (u : L² F) : L² F :=
  let χR := dilatedSpatialCutoff χ R hR
  schwartzCutoffL2 χR (schwartzCutoffL2 χR (A.compLpL 2 (volume : Measure V) u))

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem norm_affineLocalizedEnergyVelocity_le (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0)
    (A : F →L[ℂ] F) (u : L² F) :
    ‖affineLocalizedEnergyVelocity χ R hR A u‖ ≤ (SchwartzMap.seminorm ℂ 0 0 χ) ^ 2 * ‖A‖ * ‖u‖ := by
  let C := SchwartzMap.seminorm ℂ 0 0 χ
  let χR := dilatedSpatialCutoff χ R hR
  let v := A.compLpL 2 (volume : Measure V) u
  have hC : 0 ≤ C := apply_nonneg _ _
  change ‖schwartzCutoffL2 χR (schwartzCutoffL2 χR v)‖ ≤ C ^ 2 * ‖A‖ * ‖u‖
  calc
    _ ≤ C * ‖schwartzCutoffL2 χR v‖ := norm_dilatedSpatialCutoffL2_le χ R hR _
    _ ≤ C * (C * ‖v‖) := mul_le_mul_of_nonneg_left (norm_dilatedSpatialCutoffL2_le χ R hR v) hC
    _ ≤ C * (C * (‖A‖ * ‖u‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_affineCoefficientLp_le A u) hC) hC
    _ = _ := by ring

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem aestronglyMeasurable_affineLocalizedEnergyVelocity {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0) {A : X → F →L[ℂ] F} {u : X → L² F}
    (hA : AEStronglyMeasurable A μ) (hu : AEStronglyMeasurable u μ) :
    AEStronglyMeasurable (fun t => affineLocalizedEnergyVelocity χ R hR (A t) (u t)) μ := by
  let C := schwartzCutoffL2CLM (F := F) (dilatedSpatialCutoff χ R hR)
  exact (C.continuous.comp C.continuous).comp_aestronglyMeasurable
    (aestronglyMeasurable_affineCoefficientLp hA hu)

omit [CompleteSpace F] [IsScalarTower ℝ ℂ F] in
theorem coeFn_affineLocalizedEnergyVelocity (χ : 𝓢(V, ℂ)) (R : ℝ) (hR : R ≠ 0)
    (A : F →L[ℂ] F) (u : L² F) :
    (affineLocalizedEnergyVelocity χ R hR A u : V → F) =ᵐ[volume]
      fun x => (χ (R⁻¹ • x)) ^ 2 • A (u x) := by
  let χR := dilatedSpatialCutoff χ R hR
  let v := A.compLpL 2 (volume : Measure V) u
  filter_upwards [coeFn_schwartzCutoffL2 χR (schwartzCutoffL2 χR v), coeFn_schwartzCutoffL2 χR v,
    A.coeFn_compLpL u] with x h₁ h₂ h₃
  change schwartzCutoffL2 χR (schwartzCutoffL2 χR v) x = (χ (R⁻¹ • x)) ^ 2 • A (u x)
  rw [h₁, h₂, show v x = A (u x) from h₃, smul_smul, pow_two]
  simp only [χR, dilatedSpatialCutoff_apply]

/-- At a fixed radius the residual work against the Bessel coordinate
    of the localized metric velocity is integrable and tends to zero. -/
theorem exists_localized_energyTest_residual_integrable_and_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (χ : 𝓢(V, ℂ)) {R : ℝ} (hR : 1 ≤ R)
    {s m M D B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {u z : ℕ → X → L² F} {A : ℕ → X → F →L[ℂ] F} {res : ℕ → X → L² F →L[ℝ] ℝ}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hAb : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D)
    (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hres : ∀ n, MemLp (res n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (res n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    ∃ test : ℕ → X → L² F,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (A n t) (u n t)) (test n t)) ∧
      (∀ n, Integrable (fun t => res n t (test n t)) μ) ∧
      Tendsto (fun n => ∫ t, res n t (test n t) ∂μ) atTop (𝓝 0) := by
  have hsm : s ≤ m := by linarith
  have hm₀ : 0 ≤ m := hs.trans hsm
  have hR₀ := (zero_lt_one.trans_le hR).ne'
  obtain ⟨C, hC, HC⟩ := exists_dilatedCutoff_fourierSobolevOperator (F := F) χ m hm₀
  obtain ⟨Z, hZ, hZrep⟩ := HC R hR
  let χR := dilatedSpatialCutoff χ R hR₀
  let U (n : ℕ) (t : X) := affineLocalizedEnergyVelocity χ R hR₀ (A n t) (u n t)
  let W (n : ℕ) (t : X) := Z (Z ((A n t).compLpL 2 (volume : Measure V) (z n t)))
  let Cχ := SchwartzMap.seminorm ℂ 0 0 χ
  let H := C * C * D
  have hχ : 0 ≤ Cχ := apply_nonneg _ _
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hRepW (n : ℕ) : ∀ᵐ t ∂μ, RepresentsFourierSobolev m (U n t) (W n t) := by
    filter_upwards [hrep n] with t ht
    exact hZrep _ _ (hZrep _ _ (ht.affineCoefficient (A n t)))
  have hUp (n : ℕ) : ∀ᵐ t ∂μ, ‖U n t‖ ≤ Cχ * Cχ * D * M := by
    filter_upwards [hu n, hAb n] with t ht hAt
    exact (norm_affineLocalizedEnergyVelocity_le χ R hR₀ (A n t) (u n t)).trans (by
      simpa only [pow_two, Cχ] using
        mul_le_mul (mul_le_mul_of_nonneg_left hAt (sq_nonneg Cχ)) ht (norm_nonneg _) (by positivity))
  have hW (n : ℕ) : MemLp (W n) 2 μ ∧ eLpNorm (W n) 2 μ ≤ ENNReal.ofReal H * eLpNorm (z n) 2 μ := by
    have hmW : AEStronglyMeasurable (W n) μ :=
      (Z.continuous.comp Z.continuous).comp_aestronglyMeasurable
        (aestronglyMeasurable_affineCoefficientLp (hA n) (hz n).aestronglyMeasurable)
    have hb : ∀ᵐ t ∂μ, ‖W n t‖ ≤ ‖(H • z n) t‖ := by
      filter_upwards [hAb n] with t hAt
      let v := (A n t).compLpL 2 (volume : Measure V) (z n t)
      have hv : ‖v‖ ≤ D * ‖z n t‖ :=
        (norm_affineCoefficientLp_le (A n t) (z n t)).trans
          (mul_le_mul_of_nonneg_right hAt (norm_nonneg _))
      have hZapply (x : L² F) : ‖Z x‖ ≤ C * ‖x‖ :=
        (Z.le_opNorm x).trans (mul_le_mul_of_nonneg_right hZ (norm_nonneg _))
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hH]
      calc
        _ ≤ C * ‖Z v‖ := hZapply _
        _ ≤ C * (C * ‖v‖) := mul_le_mul_of_nonneg_left (hZapply v) hC
        _ ≤ C * (C * (D * ‖z n t‖)) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hC) hC
        _ = _ := by dsimp [H]; ring
    refine ⟨((hz n).const_smul H).of_le hmW hb, ?_⟩
    have h := eLpNorm_mono_ae (p := (2 : ℝ≥0∞)) hb
    rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hH] at h
  have hWBound : ∀ᶠ n in atTop, (eLpNorm (W n) 2 μ).toReal ≤ H * B := by
    filter_upwards [hB] with n hn
    have hfin : ENNReal.ofReal H * eLpNorm (z n) 2 μ ≠ ∞ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hz n).eLpNorm_lt_top.ne
    have h := ENNReal.toReal_mono hfin (hW n).2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hH] at h
    exact h.trans (mul_le_mul_of_nonneg_left hn hH)
  refine ⟨fun n t => lowerFourierSobolev s m hsm (W n t), ?_, ?_, ?_⟩
  · intro n
    exact (hRepW n).mono fun _ ht => ht.lower hsm
  · intro n
    exact (integrable_and_abs_integral_energy_residual_le (hres n)
      (memLp_lowerFourierSobolev_four hs hm (by positivity) (hUp n) (hW n).1 (hRepW n)).1).1
  · exact tendsto_energy_residual_fourierSobolev_zero hs hm (by positivity) hUp
      (fun n => (hW n).1) hRepW hWBound hres hlim

/-- The localized metric energy test has vanishing residual work. -/
theorem exists_localized_energyTest_residual_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} (χ : 𝓢(V, ℂ)) {R : ℝ} (hR : 1 ≤ R)
    {s m M D B : ℝ} (hs : 0 ≤ s) (hm : 2 * s ≤ m) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {u z : ℕ → X → L² F} {A : ℕ → X → F →L[ℂ] F} {res : ℕ → X → L² F →L[ℝ] ℝ}
    (hu : ∀ n, ∀ᵐ t ∂μ, ‖u n t‖ ≤ M)
    (hA : ∀ n, AEStronglyMeasurable (A n) μ) (hAb : ∀ n, ∀ᵐ t ∂μ, ‖A n t‖ ≤ D)
    (hz : ∀ n, MemLp (z n) 2 μ)
    (hrep : ∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev m (u n t) (z n t))
    (hB : ∀ᶠ n in atTop, (eLpNorm (z n) 2 μ).toReal ≤ B)
    (hres : ∀ n, MemLp (res n) (4 / 3) μ)
    (hlim : Tendsto (fun n => (eLpNorm (res n) (4 / 3) μ).toReal) atTop (𝓝 0)) :
    ∃ test : ℕ → X → L² F,
      (∀ n, ∀ᵐ t ∂μ, RepresentsFourierSobolev s
        (affineLocalizedEnergyVelocity χ R (zero_lt_one.trans_le hR).ne' (A n t) (u n t)) (test n t)) ∧
      Tendsto (fun n => ∫ t, res n t (test n t) ∂μ) atTop (𝓝 0) := by
  obtain ⟨test, htest, _, hwork⟩ :=
    exists_localized_energyTest_residual_integrable_and_zero χ hR hs hm hM hD hu hA hAb hz hrep hB hres hlim
  exact ⟨test, htest, hwork⟩

end Localization

end NavierStokes
