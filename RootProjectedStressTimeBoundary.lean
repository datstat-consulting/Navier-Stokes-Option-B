import RootProjectedStressBoundaryDecay
import RootParabolicTimeTwoTerms

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- The projected stress boundary force on a root cylinder has separate
    low-stress and complementary Bessel decay factors. The child force is
    its supplied compact spectral realization. -/
theorem exists_memLp_rootProjectedStressBoundary_time_decay
    {s q M L Gcap : ℝ} (hs : 1 ≤ s) (hq : 1 ≤ q) (hL : 0 ≤ L) (hGcap : 0 ≤ Gcap)
    {K : Set V} (hK : IsCompact K) (origin a b : ℝ)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (offset : ℝ → V) (D : ℝ → C³ →L[ℂ] C³)
    (G : ℝ → C³ ≃L[ℂ] C³)
    (S : ℝ → Lp ComplexPressureStress 1 vol) (T : ℝ → Lp ComplexPressureStress 2 vol)
    (u : ℝ → Packet) :
    let I := Icc a b
    let σ (t : ℝ) := q ^ 2 * (t - origin)
    let J := Icc (σ a) (σ b)
    let μ := (volume : Measure ℝ).restrict I
    let ν := (volume : Measure ℝ).restrict J
    let z (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs) (u t)
    let R (t : ℝ) := negativeBesselSnapshot s (zero_le_one.trans hs)
      (rootParabolicForcePacket q (zero_lt_one.trans_le hq) (A t) (hdet t) (offset t) (D t) (u (σ t)))
    let F := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2)
    let C := Gcap * (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    (∀ t ∈ I, ‖(A t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ t ∈ I, ‖D t‖ ≤ L) →
    (∀ t ∈ J, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ Gcap) →
    (∀ t ∈ J, (S t : V → ComplexPressureStress) =ᵐ[vol] (T t : V → ComplexPressureStress)) →
    (∀ t ∈ J, z t = cutoffL2 hK.isClosed.measurableSet (affineBesselStressDivergence (G t) s hs (T t))) →
    ∀ (hS : MemLp S (4 / 3) ν) (hz : MemLp z (4 / 3) ν), AEStronglyMeasurable R μ →
    ∃ hR : MemLp R (4 / 3) μ,
      ‖hR.toLp R‖ ≤ (F * q ^ (-(5 / 4) : ℝ) * C) * ‖hS.toLp S‖ +
        (F * 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2))) * ‖hz.toLp z‖ := by
  intro I σ J μ ν z R F C hA hD hG hST hcoord hS hz hm
  let F1 := F * q ^ (-(5 / 4) : ℝ) * C
  let F2 := F * 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2))
  have hq' : 0 < q := zero_lt_one.trans_le hq
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hF1 : 0 ≤ F1 := by dsimp only [F1]; positivity
  have hF2 : 0 ≤ F2 := by dsimp only [F2]; positivity
  have hp : ∀ᵐ t ∂μ, ‖R t‖ ≤ q ^ (3 / 2 : ℝ) * (F1 * ‖S (σ t)‖ + F2 * ‖z (σ t)‖) := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc : MeasurableSet I)] with t ht
    have hσt : σ t ∈ J :=
      ⟨mul_le_mul_of_nonneg_left (sub_le_sub_right ht.1 origin) (sq_nonneg q),
        mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 origin) (sq_nonneg q)⟩
    let C' := (‖(G (σ t)).symm.toContinuousLinearMap‖ * ‖(G (σ t)).toContinuousLinearMap‖) *
      (3 * ((2 * Real.pi) * Real.sqrt (4 * Real.pi / 3)))
    have hC' : C' ≤ C := mul_le_mul_of_nonneg_right (hG (σ t) hσt) (by positivity)
    have hslice := norm_rootParabolicForcePacket_decay_of_banded_projected_stress hs hq hK
      (A t) (hdet t) (offset t) (hA t ht) (D t) (G (σ t)) (S (σ t)) (T (σ t))
      (hST (σ t) hσt) (u (σ t)) (hcoord (σ t) hσt)
    change ‖R t‖ ≤ (‖D t‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2)) * q ^ (3 / 2 : ℝ) *
      (q ^ (-(5 / 4) : ℝ) * (C' * ‖S (σ t)‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z (σ t)‖) at hslice
    calc
      _ ≤ _ := hslice
      _ ≤ F * q ^ (3 / 2 : ℝ) *
          (q ^ (-(5 / 4) : ℝ) * (C * ‖S (σ t)‖) + 2 ^ (s / 2 : ℝ) * q ^ (-(s / 2)) * ‖z (σ t)‖) := by
        dsimp only [F]
        gcongr
        exact hD t ht
      _ = _ := by dsimp only [F1, F2]; ring
  exact exists_memLp_parabolic_timeNorm_two_terms_bound_on_Icc hq' hF1 hF2 origin a b S z R hS hz hm hp

end NavierStokes
