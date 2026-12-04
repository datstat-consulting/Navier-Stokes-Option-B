import AffineTransportSkewIntegrable

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

private noncomputable def l2TransportPairing : Space →L[ℝ] Space →L[ℝ] ℝ :=
  ∑ i : Fin 3, (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).smulRight
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ)

private theorem l2TransportPairing_apply (v w : Space) : l2TransportPairing v w = dotVelocity v w := by
  simp [l2TransportPairing, dotVelocity, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply]

/-- Two continuous L² vector fields have an integrable pointwise pairing. -/
theorem integrable_dotVelocity_of_memLp_two {f g : Space → Space}
    (hf : Continuous f) (hg : Continuous g) (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume) :
    Integrable (fun x => dotVelocity (f x) (g x)) := by
  have hprod : Integrable (fun x => ‖f x‖ * ‖g x‖) := hf₂.norm.integrable_mul hg₂.norm
  have hmeas : AEStronglyMeasurable (fun x => dotVelocity (f x) (g x)) volume := by
    simpa only [l2TransportPairing_apply] using
      ((l2TransportPairing.continuous.comp hf).clm_apply hg).aestronglyMeasurable
  apply (hprod.const_mul 3).mono' hmeas
  filter_upwards [] with x
  simpa only [Real.norm_eq_abs] using abs_dotVelocity_le (f x) (g x)

set_option maxHeartbeats 1000000 in
/-- Divergence-free transport is skew when the field, its directional
    derivatives, and the drift-weighted field and derivatives lie in L². -/
theorem integral_dotVelocity_self_transport_eq_zero_of_memLp_two {W v : Space → Space}
    (hW : ContDiff ℝ 1 W) (hv : ContDiff ℝ 1 v)
    (hdiv : ∀ x, spatialDivergence v x = 0)
    (hW₂ : MemLp W 2 volume)
    (hDW₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ W x (basis i)) 2 volume)
    (hq₂ : ∀ i : Fin 3, MemLp (fun x => v x i • W x) 2 volume)
    (hDq₂ : ∀ i : Fin 3, MemLp (fun x => fderiv ℝ (fun y => v y i • W y) x (basis i)) 2 volume) :
    (∫ x, dotVelocity (W x) (fderiv ℝ W x (v x))) = 0 := by
  apply integral_dotVelocity_self_transport_eq_zero_of_integrable hW hv hdiv
  · intro i
    exact integrable_dotVelocity_of_memLp_two
      ((contDiff_apply ℝ ℝ i |>.comp hv).smul hW |>.continuous)
      ((hW.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hq₂ i) (hDW₂ i)
  · intro i
    have hq : ContDiff ℝ 1 (fun x => v x i • W x) := (contDiff_apply ℝ ℝ i |>.comp hv).smul hW
    exact integrable_dotVelocity_of_memLp_two
      ((hq.continuous_fderiv one_ne_zero).clm_apply continuous_const) hW.continuous (hDq₂ i) hW₂
  · intro i
    exact integrable_dotVelocity_of_memLp_two
      ((contDiff_apply ℝ ℝ i |>.comp hv).smul hW |>.continuous) hW.continuous (hq₂ i) hW₂

end NavierStokes
