import CompactTimeMetricLeakageFamilyBound
import ContinuousWorkFamilyRestartRegistries

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- A bounded adjoint family on one compact chart has a finite registry
    covering all charged restarts of its complete metric leakage work. -/
theorem exists_compactTime_metricLeakage_family_registries
    {ι : Type*} {a b ε δ frontier : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (P C : Packet →L[ℝ] Packet) (G S T : ℝ → Packet →L[ℝ] Packet)
    (U s : ℝ → Packet) (w : ι → ℝ → Packet) (ρ : ℝ → Fin 3 → 𝓢(V, ℝ))
    {A D W : ℝ} (hG : ContinuousOn G (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hTbound : ∀ t ∈ Icc a b, ∀ v : Packet, ‖(T t).adjoint v‖ ≤ A * ‖v‖)
    (hU : ContinuousOn U (Icc a b)) (hs : ContinuousOn s (Icc a b))
    (hρ : ∀ t ∈ Icc a b, ∀ i x, |ρ t i x| ≤ D)
    (hw : ∀ i t, t ∈ Icc a b → ‖w i t‖ ≤ W)
    (work : ι → ℝ → ℝ) (hwork : ∀ i, ContinuousOn (work i) (Icc a b))
    (hmatch : ∀ i t, t ∈ Icc a b → work i t =
      ⟪S t (U t - G t (U t)), w i t⟫_ℝ + ⟪S t (G t (U t - P (U t))), w i t⟫_ℝ -
      ⟪U t - G t (U t), (T t).adjoint (w i t)⟫_ℝ -
      ⟪G t (U t - P (U t)), (T t).adjoint (w i t)⟫_ℝ -
      ⟪P (physicalBesselSchwartzDrift 1 le_rfl (ρ t) (s t - C (P (U t)))), w i t⟫_ℝ) :
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ v ∈ anchors i, ∃ q ∈ Ioo r t, (v, q) ∈ records i ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  obtain ⟨R, hR, hcap⟩ := exists_compactTime_affineMetric_leakage_family_bound
    isCompact_Icc P C G S T U s w ρ hG hS hTbound hU hs hρ hw
  let K := (R * R + R * R) * ((R + R * R) + R * (R + R * R)) +
    (R * ((9 * (2 * Real.pi) * R) * (R + R * (R * R)))) * R
  have hR0 : 0 ≤ R := by linarith
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hworkBound (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : ‖work i t‖ ≤ K := by
    rw [Real.norm_eq_abs, hmatch i t ht]
    exact hcap i t ht
  exact exists_continuousBoundedWorkFamily_restart_registries hab hε hδ hgap hK work hwork hworkBound

end NavierStokes
