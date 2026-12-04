import PeriodicAffineCutoffAdjointSourceBound

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- One constant controls every compact-band cutoff source test over the
    specified affine frame class. -/
def CutoffAdjointHighSourceBound (K : Set V) (E : ℝ) (χ : V → ℝ) (C : ℝ) : Prop :=
    ∀ {scale lower : ℝ}, 1 ≤ scale →
      ∀ (e : Space ≃L[ℝ] Space), ‖e.toContinuousLinearMap‖ ≤ E →
      ‖e.symm.toContinuousLinearMap‖ ≤ E →
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ center corner : Space,
      tsupport (fun x : Space => χ (chart.symm x)) ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (u : Packet), u ∈ packetFourierBand K →
      ∀ (F : V → C³), Continuous F → F =ᵐ[vol] (u : V → C³) →
      ∀ (S : Set WaveVector), (∀ n ∈ S, lower ≤ frequencyMagnitude n) →
      let θ (x : Space) := χ (chart.symm x) • complexPacketRealVelocity (F (chart.symm x))
      ∃ hk : ∀ j i, Summable (periodicSourceKernelWeight (affineHighDerivativeKernel scale e center θ S j i)),
        let G : PhysicalPeriodicSource := ∑ q : Fin 3 × Fin 3, periodicSourceTest zero_lt_one
          (affineHighDerivativeKernel scale e center θ S q.1 q.2) (hk q.1 q.2)
        scale ^ 2 * ‖G‖ ^ 2 ≤ C * ‖u‖ ^ 2 ∧
        ∀ m : PeriodicSourceIndex, frequencyMagnitude m.1.1 < lower → physicalPeriodicSourceBasis.repr G m = 0

/-- A cutoff and a compact Fourier band determine a uniform source bound
    before any packet, scale, or test trajectory is selected. -/
theorem exists_cutoffAdjointHighSourceBound
    {K : Set V} (hK : IsCompact K) {r E : ℝ} (hr : 0 ≤ r)
    (hball : K ⊆ Metric.closedBall (0 : V) r) (hE : 0 ≤ E)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), CutoffAdjointHighSourceBound K E χ C := by
  exact exists_cutoffRealAdjoint_highBundle_uniform_bound hK hr hball hE χ hχ hc

end NavierStokes
