import RootForceAffineCoordinate

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

private theorem exists_memLp_norm_le_mul_of_ae_bound
    {X H : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [NormedSpace ℝ H]
    {μ : Measure X} {p : ℝ≥0∞} {y z : X → H} (hz : MemLp z p μ)
    (hy : AEStronglyMeasurable y μ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ᵐ t ∂μ, ‖y t‖ ≤ C * ‖z t‖) :
    ∃ hY : MemLp y p μ, ‖hY.toLp y‖ ≤ C * ‖hz.toLp z‖ := by
  have hmaj : ∀ᵐ t ∂μ, ‖y t‖ ≤ ‖(C • z) t‖ := by
    filter_upwards [hbound] with t ht
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hC] using ht
  have hY := (hz.const_smul C).mono hy hmaj
  have hnorm := eLpNorm_mono_ae (p := p) hmaj
  rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC] at hnorm
  have hfinite : ENNReal.ofReal C * eLpNorm z p μ ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hz.eLpNorm_lt_top.ne
  refine ⟨hY, ?_⟩
  simpa only [Lp.norm_toLp, ENNReal.toReal_mul, ENNReal.toReal_ofReal hC] using
    ENNReal.toReal_mono hfinite hnorm

private theorem norm_affineForceCoordinate_le {s : ℝ} (hs : 0 ≤ s)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (z : Packet)
    {E : ℝ} (hE : ‖A.symm.toContinuousLinearMap‖ ≤ E) :
    ‖negativeBesselCovectorPullback s hs A hdet G z‖ ≤
      ‖G.symm.toContinuousLinearMap‖ * ((max 1 E ^ (2 : ℕ)) ^ (s / 2)) * ‖z‖ := by
  let M := G.symm.toContinuousLinearMap
  let P : Packet →L[ℝ] Packet := negativeBesselAffinePullback s hs A hdet
  let D := (max 1 E ^ (2 : ℕ)) ^ (s / 2)
  have hP : ‖P‖ ≤ D := norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs A hdet hE
  change ‖M.compLpL 2 vol (P z)‖ ≤ ‖M‖ * D * ‖z‖
  calc
    _ ≤ ‖M‖ * ‖P z‖ := (M.compLpL 2 vol).le_of_opNorm_le M.norm_compLpL_le (P z)
    _ ≤ ‖M‖ * (D * ‖z‖) := mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hP z) (norm_nonneg _)
    _ = _ := (mul_assoc _ _ _).symm

/-- A time-dependent determinant-one covector pullback preserves
    a Bochner time bound, including at exponent four thirds. -/
theorem memLp_rootForceAffine_coordinate
    {s : ℝ} (hs : 0 ≤ s) {μ : Measure ℝ} {p : ℝ≥0∞}
    {A : ℝ → V ≃L[ℝ] V} (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun t => (A t).toContinuousLinearMap))
    {G : ℝ → C³ ≃L[ℂ] C³} (hG : Continuous (fun t => (G t).symm.toContinuousLinearMap))
    {E L : ℝ} (hE : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ E)
    (hL : 0 ≤ L) (hGbound : ∀ᵐ t ∂μ, ‖(G t).symm.toContinuousLinearMap‖ ≤ L)
    {z : ℝ → Packet} (hz : Continuous z) (hzLp : MemLp z p μ) :
    let y := fun t => negativeBesselCovectorPullback s hs (A t) (hdet t) (G t) (z t)
    ∃ hyLp : MemLp y p μ,
      ‖hyLp.toLp y‖ ≤ (L * ((max 1 E ^ (2 : ℕ)) ^ (s / 2))) * ‖hzLp.toLp z‖ := by
  intro y
  let D := (max 1 E ^ (2 : ℕ)) ^ (s / 2)
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hy : Continuous y := continuous_rootForceAffine_coordinate hs hdet hA hG hE hz
  refine exists_memLp_norm_le_mul_of_ae_bound hzLp hy.aestronglyMeasurable (mul_nonneg hL hD) ?_
  filter_upwards [hGbound] with t ht
  exact (norm_affineForceCoordinate_le hs (A t) (hdet t) (G t) (z t) (hE t)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ht hD) (norm_nonneg _))

end NavierStokes
