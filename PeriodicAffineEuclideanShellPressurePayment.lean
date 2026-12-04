import PeriodicAffineShellPressureWindow
import PeriodicPhysicalSourceDissipation
import AffineEuclideanLerayOrthogonal
import PeriodicAffineCoreCell

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 7000000 in
/-- The Euclidean Leray representative of the forced detector is admissible
    for the pressure-shell source, and the chart core fits in its moving
    period cell at sufficiently large scale. -/
theorem SolvesOn.affineEuclidean_shellPressure_charge_pays_dissipation
    {T ν origin r s Eframe R E d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hE : 0 ≤ E)
    (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ)) (hlarge : 2 * (Eframe * R) < (scale : ℝ))
    (hEframe : 0 ≤ Eframe) (hR : 0 ≤ R)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    (z : ℝ → Packet) (Ψ : V × ℝ → C³) (cell : Space) :
    let a := normalizedTime scale origin r
    let b := normalizedTime scale origin s
    let J := Icc a b
    let B := parabolicFrame (fun _ => scale) F
    let P := affinePressure (physicalTime scale origin) center B p
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let profile (t : ℝ) (x : Space) : ℂ :=
      (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x, t))) (g x) : ℝ)
    let W (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      ((((scale : ℝ)⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J → ContinuousOn center J →
    ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t) : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe) →
    (∀ t ∈ J, velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) →
    (∀ t ∈ J, 2 * (∫ x, ‖profile t x‖) ^ 2 + (∫ x, ‖profile t x‖ ^ 2) ≤ E) →
    d ≤ |∫ t in a..b, W t| →
    ν * d ≤ ((scale : ℝ) * Real.sqrt (360 * E)) *
      (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  intro a b J B P g profile W hF hcenter hΨ hrep hdet hframe hmean henergy hcharge
  let D := ContinuousLinearEquiv.refl ℂ C³
  let corner (t : ℝ) (i : Fin 3) := center t i - 1 / 2
  have hl : 0 < (scale : ℝ) := zero_lt_one.trans_le hscale
  have ha : a ∈ J := ⟨le_rfl, normalizedTime_monotone scale origin hrs⟩
  have htreg := physicalTime_mem_Ico hl.ne' hr hs ha
  have hmean₀ : velocityFourierCoeff u₀ 0 = 0 :=
    (hu.velocityFourierCoeff_zero_eq_initial hν htreg).symm.trans (hmean a ha)
  have hrepAdj (t : ℝ) (ht : t ∈ J) : (fun y => Ψ (y, t)) =ᵐ[vol]
      ((affinePhysicalLeray D).adjoint (z t) : V → C³) := by
    rw [show (affinePhysicalLeray D).adjoint = affinePhysicalLeray D from affineEuclideanLeray_selfAdjoint]
    exact hrep t ht
  have hsup : tsupport (χ ∘ chart.symm) ⊆ chart.symm ⁻¹' tsupport χ :=
    closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage chart.symm.continuous)
  have hcell (t : ℝ) (ht : t ∈ J) : tsupport (χ ∘ chart.symm) ⊆
      affinePosition scale (center t) (F t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)} := by
    apply tsupport_subset_affine_unitCell_of_core hl hlarge (F t) (center t)
    intro x hx
    have hxR : ‖chart.symm x‖ ≤ R := mem_closedBall_zero_iff.mp (hsupp (hsup hx))
    have hnorm : ‖x‖ ≤ R := (pi_norm_le_iff_of_nonneg hR).mpr fun i =>
      (PiLp.norm_apply_le (chart.symm x) i).trans hxR
    exact ((F t).toContinuousLinearMap.le_of_opNorm_le (hframe t ht) x).trans
      (mul_le_mul_of_nonneg_left hnorm hEframe)
  obtain ⟨_, _, _, _, hbound⟩ := hu.exists_affineCutoffShellPressure_window_source_bound hν hmean₀
    hr hrs hs hE scale hscale F center χ hχ hc corner (fun _ => D) z Ψ
    hF hcenter hΨ hrepAdj hdet hcell henergy
  have hc' := hcharge.trans hbound
  rw [hu.integral_norm_physicalPeriodicSource_eq_dissipation hν hr hrs hs cell] at hc'
  exact (mul_le_mul_of_nonneg_left hc' hν.le).trans_eq (by field_simp)

end NavierStokes
