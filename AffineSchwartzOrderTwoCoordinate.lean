import AffineSchwartzOrderOneCoordinate
import Mathlib.Analysis.Distribution.TemperateGrowth

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private def orderTwoPolynomial (ξ : V) : ℝ :=
  1 + ξ 0 * ξ 0 + ξ 1 * ξ 1 + ξ 2 * ξ 2

private theorem orderTwoPolynomial_temperate : Function.HasTemperateGrowth orderTwoPolynomial := by
  have h (i : Fin 3) : Function.HasTemperateGrowth (fun ξ : V => ξ i) :=
    (EuclideanSpace.proj i).hasTemperateGrowth
  exact (((Function.HasTemperateGrowth.const (1 : ℝ)).add ((h 0).mul (h 0))).add
    ((h 1).mul (h 1))).add ((h 2).mul (h 2))

private theorem annularSobolevWeight_two_eq_polynomial (ξ : V) :
    annularSobolevWeight 2 ξ = orderTwoPolynomial ξ := by
  unfold annularSobolevWeight orderTwoPolynomial
  norm_num only [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  ring

/-- An order-two Fourier coordinate of a Schwartz field, represented
    by the polynomially weighted Schwartz spectrum. -/
noncomputable def schwartzOrderTwoCoordinate (f : 𝓢(V, C³)) : Packet :=
  (SchwartzMap.smulLeftCLM C³ orderTwoPolynomial (𝓕 f)).toLp 2 vol

set_option maxHeartbeats 3000000 in
theorem schwartz_represents_orderTwoBesselCoordinate (f : 𝓢(V, C³)) :
    RepresentsFourierSobolev 2 (f.toLp 2 vol) (schwartzOrderTwoCoordinate f) := by
  let g : 𝓢(V, C³) := SchwartzMap.smulLeftCLM C³ orderTwoPolynomial (𝓕 f)
  have hF : ((𝓕 (f.toLp 2 vol) : Packet) : V → C³) =ᵐ[vol] (𝓕 f : 𝓢(V, C³)) := by
    rw [SchwartzMap.toLp_fourier_eq]
    exact SchwartzMap.coeFn_toLp (𝓕 f) 2 vol
  filter_upwards [g.coeFn_toLp 2 vol, hF] with ξ hg hξ
  change g.toLp 2 vol ξ = annularSobolevWeight 2 ξ • (𝓕 (f.toLp 2 vol) : Packet) ξ
  rw [hg, hξ]
  change SchwartzMap.smulLeftCLM C³ orderTwoPolynomial (𝓕 f) ξ = _
  rw [SchwartzMap.smulLeftCLM_apply_apply orderTwoPolynomial_temperate,
    annularSobolevWeight_two_eq_polynomial]
  rfl

end NavierStokes
