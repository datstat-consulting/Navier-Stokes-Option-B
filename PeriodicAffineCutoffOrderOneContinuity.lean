import CompactFieldOrderOneContinuity
import PeriodicAffineCutoffGradientContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000 in
/-- The order-one coordinate of the physical periodic affine cutoff is
    continuous on every regular compact chart interval. -/
theorem SolvesOn.continuousOn_periodicAffine_cutoff_orderOneCoordinate
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (f : ℝ → 𝓢(V, C³)) (U s : ℝ → Packet)
    (hf : ∀ t ∈ Icc a b, ∀ y, f t y = complexAffineVelocity
      (χ y • affineOneForm (physicalTime scale origin) center
        (parabolicFrame (fun _ => scale) F) u (chart y, t)))
    (hU : ∀ t ∈ Icc a b, U t = (f t).toLp 2 vol)
    (hs : ∀ t ∈ Icc a b, RepresentsFourierSobolev 1 (U t) (s t)) :
    ContinuousOn s (Icc a b) := by
  let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
  let field (q : ℝ × V) := complexAffineVelocity (χ q.2 • W (chart q.2, q.1))
  have hfield (t : ℝ) (ht : t ∈ Icc a b) (y : V) : f t y = field (t, y) := hf t ht y
  have hzero (t : ℝ) (_ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : field (t, y) = 0 := by
    change complexAffineVelocity (χ y • W (chart y, t)) = 0
    rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
    apply PiLp.ext
    intro i
    simp [complexAffineVelocity]
  have hUrep (t : ℝ) (ht : t ∈ Icc a b) : ∀ᵐ y ∂vol,
      U t y = complexAffineVelocity (χ (chart.symm (chart y)) • W (chart y, t)) := by
    rw [hU t ht]
    filter_upwards [(f t).coeFn_toLp 2 vol] with y hy
    rw [hy, hf t ht y, chart.symm_apply_apply]
  have hUcont : ContinuousOn U (Icc a b) :=
    hu.continuousOn_periodicAffine_cutoff_L2 scale F center hclock hchart χ hχ.continuous hc U hUrep
  have hgrad (i : Fin 3) : ContinuousOn
      (fun q : ℝ × V => fderiv ℝ (fun y => field (q.1, y)) q.2 (e i)) (Icc a b ×ˢ univ) := by
    have h := hu.continuousOn_periodicAffine_cutoff_gradient scale F center hclock hchart χ hχ i
    exact h
  exact continuousOn_orderOneCoordinate_of_compact_field χ hc field f U s hUcont hzero hgrad hfield hU hs

end NavierStokes
