import AffineCutoffGradientProduct
import AffineResidualBridge
import RootResidualRegistryDual
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Physical pairings of root Fourier residuals

The real physical dot integral is the real part of the weighted Fourier
pairing. The same identity applies to represented time tests in the
four-thirds residual duality.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem complexAffineVelocity_zero : complexAffineVelocity 0 = (0 : C³) := by
  apply PiLp.ext
  intro i
  simp [complexAffineVelocity]

private theorem real_smul_complexFourierValue (a : ℝ) (w : C³) : a • w = (a : ℂ) • w := by
  apply PiLp.ext
  intro i
  exact Complex.real_smul

/-- Complexification of a physical test in the volume-preserving Euclidean chart. -/
noncomputable def rootPhysicalTestSchwartz {φ : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) : 𝓢(V, C³) :=
  ((hφc.comp_homeomorph chart.toHomeomorph).comp_left complexAffineVelocity_zero).toSchwartzMap
    (contDiff_chartVelocity (W := fun z => φ z.1) (hφ.comp contDiff_fst) 0)

theorem ae_rootPhysicalTestSchwartz_toLp {φ : Space → Space}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ((rootPhysicalTestSchwartz hφ hφc).toLp 2 vol : V → C³) =ᵐ[vol]
      fun ξ => complexAffineVelocity (φ (chart ξ)) :=
  (rootPhysicalTestSchwartz hφ hφc).coeFn_toLp 2 vol

/-- A Schwartz test has a represented Fourier Sobolev coordinate at any order. -/
theorem exists_rootSchwartzTestFourierSobolevCoordinate (s : ℝ) (f : 𝓢(V, C³)) :
    ∃ z : Packet, RepresentsFourierSobolev s (f.toLp 2 vol) z := by
  obtain ⟨m, hm⟩ := exists_nat_ge (s / 2)
  let P₀ (ξ : V) := 1 + ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2
  let P (ξ : V) := P₀ ξ ^ m
  have hcoord (i : Fin 3) : Function.HasTemperateGrowth (fun ξ : V => ξ i) :=
    (EuclideanSpace.proj i).hasTemperateGrowth
  have hP₀ : Function.HasTemperateGrowth P₀ :=
    (((Function.HasTemperateGrowth.const (1 : ℝ)).add ((hcoord 0).mul (hcoord 0))).add
      ((hcoord 1).mul (hcoord 1))).add ((hcoord 2).mul (hcoord 2))
  have hP : Function.HasTemperateGrowth P := hP₀.pow m
  have hbound (ξ : V) : annularSobolevWeight s ξ ≤ P ξ := by
    have hP₀eq : P₀ ξ = 1 + ‖ξ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [P₀, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      ring
    rw [show P ξ = P₀ ξ ^ m from rfl, hP₀eq, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right (sq_nonneg ‖ξ‖)) hm
  let D : 𝓢(V, C³) := SchwartzMap.smulLeftCLM C³ P (𝓕 f)
  let g (ξ : V) := (annularSobolevWeight s ξ : ℂ) • (𝓕 f : 𝓢(V, C³)) ξ
  have hg : MemLp g 2 vol := by
    refine (D.memLp 2 vol).of_le
      ((Complex.continuous_ofReal.comp (continuous_annularSobolevWeight s)).smul
        (𝓕 f : 𝓢(V, C³)).continuous).aestronglyMeasurable ?_
    refine Eventually.of_forall fun ξ => ?_
    have hw := (annularSobolevWeight_pos s ξ).le
    have hDξ : SchwartzMap.smulLeftCLM C³ P (𝓕 f) ξ = (P ξ : ℂ) • (𝓕 f : 𝓢(V, C³)) ξ := by
      simpa only [SchwartzMap.smulLeftCLM_apply_apply hP] using
        real_smul_complexFourierValue (P ξ) ((𝓕 f : 𝓢(V, C³)) ξ)
    change ‖(annularSobolevWeight s ξ : ℂ) • (𝓕 f : 𝓢(V, C³)) ξ‖ ≤
      ‖SchwartzMap.smulLeftCLM C³ P (𝓕 f) ξ‖
    rw [hDξ, norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hw, Real.norm_of_nonneg (hw.trans (hbound ξ))]
    exact mul_le_mul_of_nonneg_right (hbound ξ) (norm_nonneg _)
  refine ⟨hg.toLp g, ?_⟩
  have hF : ((𝓕 (f.toLp 2 vol) : Packet) : V → C³) =ᵐ[vol] (𝓕 f : 𝓢(V, C³)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 f : 𝓢(V, C³)).coeFn_toLp 2 vol
  filter_upwards [hg.coeFn_toLp, hF] with ξ hz hξ
  change hg.toLp g ξ = annularSobolevWeight s ξ • (𝓕 (f.toLp 2 vol) : Packet) ξ
  exact hz.trans ((congrArg ((annularSobolevWeight s ξ : ℂ) • ·) hξ.symm).trans
    (real_smul_complexFourierValue _ _).symm)

theorem exists_rootPhysicalTestFourierSobolevCoordinate
    (s : ℝ) {φ : Space → Space} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∃ z : Packet, RepresentsFourierSobolev s ((rootPhysicalTestSchwartz hφ hφc).toLp 2 vol) z :=
  exists_rootSchwartzTestFourierSobolevCoordinate s (rootPhysicalTestSchwartz hφ hφc)

set_option maxHeartbeats 750000 in
/-- Pair opposite Bessel coordinates and recover the physical dot integral.
    The real force representative is needed wherever the physical test is nonzero. -/
theorem integral_dotVelocity_eq_re_inner_rootFourierResidual
    {s : ℝ} {R φ : Space → Space} {r u d z : Packet}
    (hr : RepresentsFourierSobolev (-s) r d) (hu : RepresentsFourierSobolev s u z)
    (hrrep : ∀ᵐ ξ ∂vol, φ (chart ξ) ≠ 0 → r ξ = complexAffineVelocity (R (chart ξ)))
    (hurep : ∀ᵐ ξ ∂vol, u ξ = complexAffineVelocity (φ (chart ξ))) :
    (∫ y : Space, dotVelocity (R y) (φ y)) = (⟪d, z⟫_ℂ).re := by
  have hchart : MeasurePreserving (chart : V → Space) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 3)
  have hpair := @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) s u r z d hu hr
  have hre : (∫ ξ : V, ⟪r ξ, u ξ⟫_ℂ).re = ∫ ξ : V, (⟪r ξ, u ξ⟫_ℂ).re :=
    (integral_re (𝕜 := ℂ) (L2.integrable_inner (𝕜 := ℂ) r u)).symm
  symm
  calc
    (⟪d, z⟫_ℂ).re = (⟪r, u⟫_ℂ).re := congrArg Complex.re hpair
    _ = (∫ ξ : V, ⟪r ξ, u ξ⟫_ℂ).re := congrArg Complex.re (L2.inner_def r u)
    _ = ∫ ξ : V, (⟪r ξ, u ξ⟫_ℂ).re := hre
    _ = ∫ y : Space, dotVelocity (R y) (φ y) := by
      rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding (fun y => dotVelocity (R y) (φ y))]
      apply integral_congr_ae
      filter_upwards [hrrep, hurep] with ξ hR hU
      by_cases hzero : φ (chart ξ) = 0
      · rw [hU, hzero, complexAffineVelocity_zero, inner_zero_right]
        simp [dotVelocity]
      · rw [hR hzero, hU, re_inner_complexAffineVelocity]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem integral_dotVelocity_eq_re_inner_rootPhysicalTestCoordinate
    {s : ℝ} {R φ : Space → Space} {r d z : Packet}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (hr : RepresentsFourierSobolev (-s) r d)
    (hφz : RepresentsFourierSobolev s ((rootPhysicalTestSchwartz hφ hφc).toLp 2 vol) z)
    (hrrep : ∀ᵐ ξ ∂vol, φ (chart ξ) ≠ 0 → r ξ = complexAffineVelocity (R (chart ξ))) :
    (∫ y : Space, dotVelocity (R y) (φ y)) = (⟪d, z⟫_ℂ).re :=
  integral_dotVelocity_eq_re_inner_rootFourierResidual hr hφz hrrep
    (ae_rootPhysicalTestSchwartz_toLp hφ hφc)

noncomputable local instance rootFourierPacketRealInner : InnerProductSpace ℝ Packet :=
  InnerProductSpace.complexToReal

noncomputable local instance : Inner ℝ Packet := rootFourierPacketRealInner.toInner

local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 1500000 in
/-- The physical interval pairing agrees with the registry dual pairing
    whenever the given time test represents the physical test at almost
    every time on the strip. -/
theorem intervalIntegral_dotVelocity_eq_rootResidualTimePairing
    {a b s : ℝ} (hab : a ≤ b) (R φ : Velocity) (r u d : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∀ (hd : MemLp d (4 / 3) μ) (test : Lp Packet 4 μ),
      (∀ᵐ t ∂μ, RepresentsFourierSobolev (-s) (r t) (d t)) →
      (∀ᵐ t ∂μ, RepresentsFourierSobolev s (u t) (test t)) →
      (∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, φ (chart ξ, t) ≠ 0 →
        r t ξ = complexAffineVelocity (R (chart ξ, t))) →
      (∀ᵐ t ∂μ, ∀ᵐ ξ ∂vol, u t ξ = complexAffineVelocity (φ (chart ξ, t))) →
      (∫ t in a..b, ∫ y : Space, dotVelocity (R (y, t)) (φ (y, t))) =
        rootResidualTimePairing (H := Packet) hd test := by
  intro μ hd test hr hu hrrep hurep
  have heq : (fun t => ∫ y : Space, dotVelocity (R (y, t)) (φ (y, t))) =ᵐ[μ]
      fun t => (⟪d t, test t⟫_ℂ).re := by
    filter_upwards [hr, hu, hrrep, hurep] with t hrt hut hRt hUt
    exact integral_dotVelocity_eq_re_inner_rootFourierResidual hrt hut hRt hUt
  have htest : rootResidualTimePairing (H := Packet) hd test =
      ∫ t, (⟪d t, test t⟫_ℂ).re ∂μ := rfl
  rw [intervalIntegral.integral_of_le hab, htest]
  exact integral_congr_ae heq

end NavierStokes
