import CompactSupportL2Continuity
import AffineSchwartzOrderOneCoordinate

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)

set_option maxRecDepth 4096
set_option maxHeartbeats 7000000 in
/-- A continuous L² field with continuous L² derivative rows has a
    continuous order-one Fourier Sobolev coordinate. -/
theorem continuousOn_orderOneCoordinate_of_gradient
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [IsScalarTower ℝ ℂ F] {I : Set ℝ}
    (u s : ℝ → Lp F 2 vol) (q : ℝ → Fin 3 → Lp F 2 vol)
    (hu : ContinuousOn u I) (hq : ContinuousOn q I)
    (hgrad : ∀ t ∈ I, ∀ i,
      LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) (Lp.toTemperedDistribution (u t)) =
        Lp.toTemperedDistribution (q t i))
    (hs : ∀ t ∈ I, RepresentsFourierSobolev 1 (u t) (s t)) :
    ContinuousOn s I := by
  let Fourier : Lp F 2 vol →L[ℝ] Lp F 2 vol :=
    (Lp.fourierTransformₗᵢ V F).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  let Snapshot : Lp F 2 vol →L[ℝ] Lp F 2 vol := (lowerFourierSobolev 0 1 zero_le_one).comp Fourier
  let Flux : (Fin 3 → Lp F 2 vol) →L[ℝ] Lp F 2 vol := besselFluxDivergence 1 le_rfl
  have hSnapshot : ContinuousOn (fun t => Snapshot (u t)) I := Snapshot.continuous.comp_continuousOn hu
  have hFlux : ContinuousOn (fun t => Flux (q t)) I := Flux.continuous.comp_continuousOn hq
  have hcontinuous : ContinuousOn (fun t => Snapshot (u t) - ((2 * Real.pi) ^ 2)⁻¹ • Flux (q t)) I :=
    hSnapshot.sub (hFlux.const_smul (((2 * Real.pi) ^ 2)⁻¹ : ℝ))
  apply hcontinuous.congr
  intro t ht
  change s t = orderOneBesselCoordinate (u t) (q t)
  exact (hs t ht).unique (represents_orderOneBesselCoordinate (u t) (q t) (hgrad t ht))


end NavierStokes
