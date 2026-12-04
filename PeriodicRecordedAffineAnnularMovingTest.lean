import PeriodicRecordedAffineAnnularSplit
import CompactChartTimeChange

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The exact source of the preprojected velocity after the moving chart
    and cutoff, with the original high force and both projection terms. -/
noncomputable def periodicTerminalAnnularCutoffSplitSource
    (ν σ : ℝ) (O : Finset WaveVector)
    (clock : ℝ → ℝ) (B : ℝ → Space ≃L[ℝ] Space) (center center' : ℝ → Space)
    (B' : ℝ → Space →L[ℝ] Space) (low : ℝ → Space → Space) (χ : Space → ℝ)
    (u : Velocity) (z : Spacetime) : Space :=
  let w (x : Space) := u (x, clock z.2)
  let c := velocityFourierCoeff w
  let X := B z.2 z.1 + center z.2
  let U := low z.2
  let v := periodicTerminalAnnularVelocity O w
  let force := periodicTerminalSectionRead O (fun k => -(viscousRate ν k : ℂ) • c k) X -
    spatialGradient (periodicTerminalAnnularPressure O c) X - fderiv ℝ w X (w X - U X) +
    periodicTerminalAnnularHighProjectionError O U w X + periodicTerminalAnnularLowCommutator O U w X
  χ z.1 • (spatialTranspose (B' z.2) (v X) + spatialTranspose (B z.2).toContinuousLinearMap
    (σ • force + fderiv ℝ v X (B' z.2 z.1 + center' z.2 - σ • U X)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- Moving tests on the cutoff support see the actual preprojected equation
    with the full signed source in the moving chart. -/
theorem SolvesOn.periodicTerminalAnnularCutoff_movingTest
    {T ν σ s a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hab : a ≤ b) (hs : s < T)
    (O : Finset WaveVector) (clock : ℝ → ℝ) (B : ℝ → Space ≃L[ℝ] Space) (center center' : ℝ → Space)
    (B' : ℝ → Space →L[ℝ] Space) (low : ℝ → Space → Space)
    (hclockMap : MapsTo clock (Icc a b) (Icc 0 s))
    (hclock : ∀ t ∈ Icc a b, HasDerivWithinAt clock σ (Icc a b) t)
    (hcenter : ∀ t ∈ Icc a b, HasDerivWithinAt center (center' t) (Icc a b) t)
    (hB : ∀ t ∈ Icc a b, HasDerivWithinAt (fun q => (B q).toContinuousLinearMap) (B' t) (Icc a b) t)
    (χ : V → ℝ) (hc : HasCompactSupport χ)
    (Φ Φ' : V × ℝ → Space)
    (hΦderiv : ∀ y ∈ tsupport χ, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) (Icc a b) t) :
    let χS (x : Space) := χ (chart.symm x)
    let v : Velocity := fun q => periodicTerminalAnnularVelocity O (fun x => u (x, q.2)) q.1
    let W := affineOneForm clock center B v
    let Vcut (z : V × ℝ) := χS (chart z.1) • W (chart z.1, z.2)
    let R := periodicTerminalAnnularCutoffSplitSource ν σ O clock B center center' B' low χS u
    let f (z : V × ℝ) := dotVelocity (Φ z) (Vcut z)
    let g (z : V × ℝ) := dotVelocity (Φ' z) (Vcut z) + dotVelocity (Φ z) (R (chart z.1, z.2))
    ContinuousOn f (tsupport χ ×ˢ Icc a b) → ContinuousOn g (tsupport χ ×ˢ Icc a b) →
    (∫ y in tsupport χ, f (y, b)) - (∫ y in tsupport χ, f (y, a)) =
      ∫ t in a..b, ∫ y in tsupport χ, g (y, t) := by
  intro χS v W Vcut R f g hf hg
  apply compactChart_integral_time_change hc hab f g hf hg
  intro y hy t ht
  have hV := hu.hasDerivWithinAt_periodicTerminalAnnular_cutoffOneForm_split hν hs O ht hclockMap
    (hclock t ht) (hcenter t ht) B (hB t ht) χS (low t) (chart y)
  change HasDerivWithinAt (fun q => Vcut (y, q)) (R (chart y, t)) (Icc a b) t at hV
  change HasDerivWithinAt (fun q => dotVelocity (Φ (y, q)) (Vcut (y, q))) (g (y, t)) (Icc a b) t
  simp only [g, dotVelocity, ← Finset.sum_add_distrib]
  apply HasDerivWithinAt.fun_sum
  intro i _
  exact ((hasDerivWithinAt_pi.mp (hΦderiv y hy t ht)) i).mul ((hasDerivWithinAt_pi.mp hV) i)

end NavierStokes
