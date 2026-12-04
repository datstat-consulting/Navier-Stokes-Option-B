import AffineBesselMomentum
import AffineGradientLimit

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

private theorem schwartz_gradient_distribution (f : 𝓢(V, F)) (i : Fin 3) :
    LineDeriv.lineDerivOp (e i) (Lp.toTemperedDistribution (f.toLp 2 vol)) =
      Lp.toTemperedDistribution ((∂ₛ (e i) f).toLp 2 vol) := by
  rw [Lp.toTemperedDistribution_toLp_eq, Lp.toTemperedDistribution_toLp_eq]
  exact TemperedDistribution.lineDerivOp_toTemperedDistributionCLM_eq f (e i)

/-- The order-one coordinate constructed from a Schwartz packet and its
    three derivative rows. -/
noncomputable def schwartzOrderOneCoordinate (f : 𝓢(V, F)) : Lp F 2 vol :=
  orderOneBesselCoordinate (f.toLp 2 vol) (fun i => (∂ₛ (e i) f).toLp 2 vol)

set_option maxHeartbeats 1000000 in
/-- The constructed coordinate represents the original Schwartz packet. -/
theorem schwartz_represents_orderOneBesselCoordinate (f : 𝓢(V, F)) :
    RepresentsFourierSobolev 1 (f.toLp 2 vol) (schwartzOrderOneCoordinate f) :=
  represents_orderOneBesselCoordinate _ _ (schwartz_gradient_distribution f)

end NavierStokes
