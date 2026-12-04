import AffineResidualBridge
import AncientOrbitExtraction
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Ancient limits from weak momentum in negative Sobolev order

The global time estimate in the lacunary argument uses order `-1 - η`.
The negative Bessel coordinate embeds the compact set of velocity snapshots
continuously and injectively into the space in which the derivative is
bounded. Scalar weak momentum tests determine the increments there.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Embed a physical velocity snapshot in the Fourier coordinate for
    Sobolev order `-σ`. -/
noncomputable def negativeBesselSnapshot (σ : ℝ) (hσ : 0 ≤ σ) (u : L² F) : L² F :=
  lowerFourierSobolev 0 σ hσ (𝓕 u)

theorem continuous_negativeBesselSnapshot (σ : ℝ) (hσ : 0 ≤ σ) :
    Continuous (negativeBesselSnapshot (F := F) σ hσ) :=
  (lowerFourierSobolev 0 σ hσ).continuous.comp (Lp.fourierTransformₗᵢ V F).continuous

theorem negativeBesselSnapshot_injective (σ : ℝ) (hσ : 0 ≤ σ) :
    Function.Injective (negativeBesselSnapshot (F := F) σ hσ) := by
  intro u v huv
  have h : physicalFourierSobolev σ hσ (𝓕 u) = physicalFourierSobolev σ hσ (𝓕 v) :=
    congrArg (fun z : L² F => 𝓕⁻ z) huv
  exact (Lp.fourierTransformₗᵢ V F).injective (physicalFourierSobolev_injective σ hσ h)

theorem represents_negativeBesselSnapshot (σ : ℝ) (hσ : 0 ≤ σ) (u : L² F) :
    RepresentsFourierSobolev (-σ) u (negativeBesselSnapshot σ hσ u) := by
  simpa only [negativeBesselSnapshot, RepresentsFourierSobolev, zero_sub] using
    coeFn_lowerFourierSobolev 0 σ hσ (𝓕 u)

private theorem negativeBesselSnapshot_sub (σ : ℝ) (hσ : 0 ≤ σ) (u v : L² F) :
    negativeBesselSnapshot σ hσ (u - v) =
      negativeBesselSnapshot σ hσ u - negativeBesselSnapshot σ hσ v := by
  change lowerFourierSobolev 0 σ hσ ((Lp.fourierTransformₗᵢ V F) (u - v)) = _
  rw [map_sub, map_sub]
  rfl

/-- Compactly supported smooth frequency tests are positive Bessel
    coordinates of Schwartz tests in physical space. -/
theorem dense_fourierSobolevCoordinates_schwartz (σ : ℝ) :
    Dense {z : L² F | ∃ φ : 𝓢(V, F), RepresentsFourierSobolev σ (φ.toLp 2 volume) z} := by
  apply (Lp.dense_hasCompactSupport_contDiff (F := F) (μ := (volume : Measure V))
    (by simp : (2 : ℝ≥0∞) ≠ ⊤)).mono
  rintro z ⟨f, hf, hcompact, hsmooth⟩
  have hbase : ContDiff ℝ ∞ (fun ξ : V => 1 + ‖ξ‖ ^ 2) :=
    contDiff_const.add (contDiff_norm_sq ℝ)
  have hweight : ContDiff ℝ ∞ (annularSobolevWeight (-σ)) := by
    unfold annularSobolevWeight
    exact hbase.rpow_const_of_ne fun ξ => (by positivity : (0 : ℝ) < 1 + ‖ξ‖ ^ 2).ne'
  let ψ := (hcompact.smul_left (f := annularSobolevWeight (-σ))).toSchwartzMap (hweight.smul hsmooth)
  let φ : 𝓢(V, F) := 𝓕⁻ ψ
  have hfourier : 𝓕 (φ.toLp 2 volume) = ψ.toLp 2 (volume : Measure V) := by
    rw [SchwartzMap.toLp_fourier_eq, show 𝓕 φ = ψ from FourierInvPair.fourier_fourierInv_eq ψ]
  refine ⟨φ, ?_⟩
  filter_upwards [hf, SchwartzMap.coeFn_toLp ψ 2 volume] with ξ hzξ hψξ
  change z ξ = annularSobolevWeight σ ξ • (𝓕 (φ.toLp 2 volume)) ξ
  rw [hfourier, hψξ]
  change z ξ = annularSobolevWeight σ ξ • (annularSobolevWeight (-σ) ξ • f ξ)
  rw [hzξ, smul_smul, ← annularSobolevWeight_add, add_neg_cancel, annularSobolevWeight_zero, one_smul]

variable [IsScalarTower ℝ ℂ F]

/-- Weak momentum on Schwartz tests gives the time increment in the
    negative Bessel coordinate. -/
theorem negativeBessel_increment_of_weak_momentum
    {σ a b : ℝ} (hσ : 0 ≤ σ) {u v : L² F} {g : ℝ → L² F}
    (hg : IntervalIntegrable g volume a b)
    (hmomentum : ∀ (φ : 𝓢(V, F)) (z : L² F), RepresentsFourierSobolev σ (φ.toLp 2 volume) z →
      (⟪v - u, φ.toLp 2 volume⟫_ℂ).re = ∫ r in a..b, (⟪g r, z⟫_ℂ).re) :
    negativeBesselSnapshot σ hσ v - negativeBesselSnapshot σ hσ u = ∫ r in a..b, g r := by
  rw [← negativeBesselSnapshot_sub]
  let P := negativeBesselSnapshot σ hσ (v - u)
  let Z := ∫ r in a..b, g r
  let pair : L² F →L[ℝ] (L² F →L[ℝ] ℝ) := realSobolevResidualPairing
  have hclosed : IsClosed {z : L² F | pair P z = pair Z z} :=
    isClosed_eq (pair P).continuous (pair Z).continuous
  have htests : {z : L² F | ∃ φ : 𝓢(V, F), RepresentsFourierSobolev σ (φ.toLp 2 volume) z} ⊆
      {z : L² F | pair P z = pair Z z} := by
    rintro z ⟨φ, hφ⟩
    have hpair := inner_eq_of_opposite_fourierSobolevCoordinates hφ
      (represents_negativeBesselSnapshot σ hσ (v - u))
    have heval := (pair.flip z).intervalIntegral_comp_comm hg
    change (∫ r in a..b, (⟪g r, z⟫_ℂ).re) = pair Z z at heval
    change (⟪P, z⟫_ℂ).re = pair Z z
    rw [hpair, hmomentum φ z hφ, heval]
  have hall (z : L² F) : pair P z = pair Z z :=
    closure_minimal htests hclosed (dense_fourierSobolevCoordinates_schwartz σ z)
  have hzero : pair (P - Z) (P - Z) = 0 := by
    rw [map_sub pair, ContinuousLinearMap.sub_apply, hall, sub_self]
  change (⟪P - Z, P - Z⟫_ℂ).re = 0 at hzero
  have hnorm : (⟪P - Z, P - Z⟫_ℂ).re = ‖P - Z‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) (P - Z)
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hnorm.symm.trans hzero)))

/-- A compact set of root snapshots and the negative-order weak time
    estimate give a strong ancient limit on every fixed backward strip.
    A positive terminal lower bound survives in the limit. -/
theorem exists_compact_ancient_orbit_of_bessel_weak_momentum
    {σ : ℝ} (hσ : 0 ≤ σ) {K : Set (L² F)} (hK : IsCompact K)
    {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    {u : ℕ → ℝ → L² F} (hu : ∀ n t, t ∈ Icc (-(L n)) 0 → u n t ∈ K)
    {D : ℕ → ℝ} (hD : ∀ k, 0 ≤ D k) {g : ℕ → ℝ → L² F}
    (hg : ∀ k n : ℕ, (k : ℝ) ≤ L n →
      MemLp (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (D k))
    (hmomentum : ∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ a b, a ∈ Icc (-(k : ℝ)) 0 →
      b ∈ Icc (-(k : ℝ)) 0 → a ≤ b →
      ∀ (φ : 𝓢(V, F)) (z : L² F), RepresentsFourierSobolev σ (φ.toLp 2 volume) z →
        (⟪u n b - u n a, φ.toLp 2 volume⟫_ℂ).re = ∫ r in a..b, (⟪g n r, z⟫_ℂ).re)
    {m : ℝ} (hm : ∀ n, m ≤ ‖u n 0‖) :
    ∃ (φ : ℕ → ℕ) (W : C(ℝ, L² F)), StrictMono φ ∧ IsCompact (closure (W '' Iic 0)) ∧
      m ≤ ‖W 0‖ ∧ ∀ k : ℕ, TendstoUniformlyOn (fun n => u (φ n)) W atTop (Icc (-(k : ℝ)) 0) := by
  obtain ⟨φ, W, hφ, hW, hconv⟩ :=
    exists_compact_ancient_orbit_of_L43_derivative hK (continuous_negativeBesselSnapshot σ hσ)
      (negativeBesselSnapshot_injective σ hσ) hL u hu hD g
      (fun k n hn => (hg k n hn).1.aestronglyMeasurable) (fun k n hn => (hg k n hn).2)
      (by
        intro k n hn a b ha hb hab
        have hset : Ioc a b ⊆ Ioc (-(k : ℝ)) 0 := by
          intro r hr
          exact ⟨ha.1.trans_lt hr.1, hr.2.trans hb.2⟩
        have hsub : volume.restrict (Ioc a b) ≤ volume.restrict (Ioc (-(k : ℝ)) 0) :=
          Measure.restrict_mono hset le_rfl
        letI : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
          isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
        have hexp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
          apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
          norm_num [ENNReal.toReal_div]
        have hgi : IntervalIntegrable (g n) volume a b :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
            (((hg k n hn).1.mono_measure hsub).integrable hexp)
        exact negativeBessel_increment_of_weak_momentum hσ hgi (hmomentum k n hn a b ha hb hab))
  refine ⟨φ, W, hφ, hW, ?_, hconv⟩
  have hlim : Tendsto (fun n => u (φ n) 0) atTop (𝓝 (W 0)) := (hconv 0).tendsto_at (by simp)
  exact ge_of_tendsto hlim.norm (Eventually.of_forall fun n => hm (φ n))

end NavierStokes
