import PeriodicAffineShellSourceContinuity
import CompactSupportedRealFieldWorkRegistries

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- A fixed regular cutoff chart and bounded continuous adjoint family have
    finite physical shell-work records for every charged restarted window. -/
theorem SolvesOn.exists_periodicAffine_shellWork_family_registries
    {ι : Type*} {T ν M origin a b ε δ frontier W : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (hε : 0 < ε) (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (scale : ℝˣ) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (w : ι → ℝ → Packet) (Ψ : ι → V × ℝ → C³)
    (hw : ∀ i, ContinuousOn (w i) (Icc a b))
    (hwbound : ∀ i t, t ∈ Icc a b → ‖w i t‖ ≤ W)
    (hrep : ∀ i t, t ∈ Icc a b → (fun y => Ψ i (y, t)) =ᵐ[vol] (w i t : V → C³)) :
    let χS (x : Space) := χ (chart.symm x)
    let shell (t : ℝ) (y : V) := periodicAffineLowCutoffShellSource ν M scale origin F center χS u p (chart y, t)
    let work (i : ι) (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ i (y, t))) (shell t y)
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  intro χS shell work
  obtain ⟨hcont, hzero⟩ := hu.continuousOn_periodicAffine_shellSource hν hM hab
    scale F center hclock hchart χ hχ
  exact exists_compactSupportedRealField_work_registries hab hε hδ hgap χ hc
    (fun q => shell q.1 q.2) hcont hzero w Ψ hw hwbound hrep

end NavierStokes
