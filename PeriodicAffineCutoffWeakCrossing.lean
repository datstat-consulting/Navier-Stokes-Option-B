import PeriodicAffineCutoffAdjointTrajectory
import AffineEuclideanLerayOrthogonal
import HilbertAmplitudeCrossing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 10000000 in
/-- A decaying projected adjoint detects work in the actual pressure-free
    cutoff equation on the last half-frontier window. The displayed work
    still contains the test derivative and the full nonpressure source. -/
theorem SolvesOn.exists_periodicAffine_cutoff_weak_first_crossing
    {K : Set V} (hK : IsCompact K) {T ν M origin a b κ frontier cap C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a < b)
    (hκ : 0 < κ) (hfrontier : 0 < frontier) (hcap : 0 < cap) (hC : 0 < C) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (A : ℝ → Packet →L[ℝ] Packet) (hA : ContinuousOn A (Icc a b)) (z : ℝ → Packet)
    (hz : ∀ t ∈ Icc a b, HasDerivWithinAt z ((A t).adjoint (z t)) (Icc a b) t)
    (hband : ∀ t ∈ Icc a b, z t ∈ packetFourierBand K)
    (hdecay : ∀ t ∈ Icc a b, ‖z t‖ ≤ C * Real.exp (-κ * (b - t))) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    let w (t : ℝ) := L (z t)
    let χS (x : Space) := χ (chart.symm x)
    let W := affineOneForm (physicalTime scale origin) center (parabolicFrame (fun _ => scale) F) u
    let N := periodicAffineLowCutoffNonPressureSource ν M scale origin F center χS u p
    let Vcut (q : V × ℝ) := χS (chart q.1) • W (chart q.1, q.2)
    (∀ t ∈ Icc a b, ∀ v : Packet,
      (∀ᵐ y ∂vol, v y = complexAffineVelocity (Vcut (y, t))) → ‖v‖ ≤ cap) →
    (∀ v : Packet, (∀ᵐ y ∂vol, v y = complexAffineVelocity (Vcut (y, b))) →
      frontier ≤ |⟪v, w b⟫_ℝ|) →
    ∃ (U : ℝ → Packet) (Ψ Ψ' : V × ℝ → C³),
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (Vcut (y, t))) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ (y, t)) =ᵐ[vol] (w t : V → C³)) ∧
      (∀ t ∈ Icc a b, (fun y => Ψ' (y, t)) =ᵐ[vol]
        (L ((A t).adjoint (z t)) : V → C³)) ∧
      (frontier / 2 ≤ |⟪U a, w a⟫_ℝ| ∨
        ∃ q ∈ Ioo a b, |⟪U q, w q⟫_ℝ| = frontier / 2 ∧
          (∀ t ∈ Ioc q b, frontier / 2 < |⟪U t, w t⟫_ℝ|) ∧
          b - q ≤ Real.log (2 * (cap * C) / frontier) / κ ∧
          frontier / 2 ≤ |∫ t in q..b, ∫ y,
            (dotVelocity (complexPacketRealVelocity (Ψ' (y, t))) (Vcut (y, t)) +
              dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (N (chart y, t)))|) := by
  intro L w χS W N Vcut hsize hhit
  obtain ⟨U, Ψ, Ψ', _hΨ, _hΨ', _htime, hU, hrep, hrep', _hwband, _hwevol, hcont, hweak⟩ :=
    hu.exists_periodicAffine_cutoff_projectedAdjoint_trajectory hK hν hM hab scale F center
      hclock hchart χ hχ hc A hA z hz hband
  refine ⟨U, Ψ, Ψ', hU, hrep, hrep', ?_⟩
  let c (t : ℝ) := ⟪U t, w t⟫_ℝ
  have hwt (t : ℝ) (ht : t ∈ Icc a b) : ‖w t‖ ≤ C * Real.exp (-κ * (b - t)) := by
    have hL : ‖w t‖ ≤ ‖z t‖ := by
      simpa only [one_mul] using L.le_of_opNorm_le norm_affineEuclideanLeray_le_one (z t)
    exact hL.trans (hdecay t ht)
  have hdecayC (t : ℝ) (ht : t ∈ Icc a b) :
      ‖c t‖ ≤ (cap * C) * Real.exp (-κ * (b - t)) := by
    have h := (abs_real_inner_le_norm (U t) (w t)).trans
      (mul_le_mul (hsize t ht (U t) (hU t ht)) (hwt t ht) (norm_nonneg _) hcap.le)
    simpa only [c, Real.norm_eq_abs, mul_assoc] using h
  have hhitC : frontier ≤ |c b| := hhit (U b) (hU b ⟨hab.le, le_rfl⟩)
  have hscalar (x : ℝ) : ⟪(1 : ℝ), x⟫_ℝ = x := by
    simpa only [smul_eq_mul, mul_one, real_inner_self_eq_norm_sq, norm_one, one_pow] using
      (real_inner_smul_right (1 : ℝ) (1 : ℝ) x)
  by_cases hreset : frontier / 2 ≤ |c a|
  · exact Or.inl hreset
  · have hcross := exists_last_annular_adjoint_half_crossing_with_amplitude hab.le hκ hfrontier
      (show (0 : ℝ) < 1 by norm_num) (mul_pos hcap hC)
      (y := fun _ => (1 : ℝ)) (z := c) continuousOn_const hcont
      (fun _ _ => by norm_num) hdecayC (by simpa only [hscalar] using (lt_of_not_ge hreset))
      (by simpa only [hscalar] using hhitC)
    obtain ⟨q, hq, hhalf, hafter, hwindow⟩ := hcross
    have hhalf' : |c q| = frontier / 2 := by simpa only [hscalar] using hhalf
    have hafter' : ∀ t ∈ Ioc q b, frontier / 2 < |c t| := by
      intro t ht
      simpa only [hscalar] using hafter t ht
    have hgap : frontier / 2 ≤ |c b - c q| := by
      calc
        _ ≤ |c b| - |c q| := by rw [hhalf']; linarith only [hhitC]
        _ ≤ _ := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub _ _)
    rw [hweak q hq] at hgap
    refine Or.inr ⟨q, hq, hhalf', hafter', ?_, hgap⟩
    simpa only [one_mul] using hwindow

end NavierStokes
