import PeriodicAffineShellPressureSourceBound
import AffineCompactSupportL1L2
import AffineTransportWork

open Filter MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- A fixed smooth compact cutoff bounds the pressure-profile energy
    uniformly by the squared norm of the represented packet. -/
theorem exists_affineCutoffShellPressureProfile_energy_le_packetNorm
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) :
    ∃ C ≥ (0 : ℝ), ∀ (w : Packet) (Ψ : V → C³), Continuous Ψ → Ψ =ᵐ[vol] (w : V → C³) →
      let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
      let A (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
      2 * (∫ x, ‖A x‖) ^ 2 + (∫ x, ‖A x‖ ^ 2) ≤ C * ‖w‖ ^ 2 := by
  let χS := χ ∘ chart.symm
  let K := tsupport χS
  let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
  have hK : IsCompact K := hc.comp_homeomorph chart.symm.toHomeomorph
  have hK' : IsClosed K := isClosed_tsupport _
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hzero (x : Space) (hx : x ∉ K) : g x = 0 := by
    have hd : fderiv ℝ χS x = 0 := fderiv_of_notMem_tsupport ℝ hx
    ext i
    simp [g, hd]
  obtain ⟨L, hL⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let β := 3 * ‖complexPacketRealVelocity‖ * max L 0
  let V₀ := (volume K).toReal
  have hV₀ : 0 ≤ V₀ := ENNReal.toReal_nonneg
  refine ⟨(2 * V₀ + 1) * β ^ 2, by positivity, ?_⟩
  intro w Ψ hΨ hrep
  let A (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
  have hA : Continuous A := Complex.continuous_ofReal.comp
    (continuous_dotVelocity (complexPacketRealVelocity.continuous.comp (hΨ.comp chart.symm.continuous)) hg)
  have hsup : tsupport A ⊆ K := closure_minimal (fun x hx => by
    by_contra h
    apply hx
    simp [A, hzero x h, dotVelocity]) hK'
  have hcA : HasCompactSupport A := hK.of_isClosed_subset (isClosed_tsupport _) hsup
  have hAint : Integrable (fun x => ‖A x‖ ^ 2) := by
    apply (hA.norm.pow 2).integrable_of_hasCompactSupport
    apply hcA.mono'
    intro x hx
    by_contra hn
    exact hx (by simp [image_eq_zero_of_notMem_tsupport hn])
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hAchart : Integrable (fun y : V => ‖A (chart y)‖ ^ 2) :=
    (hchart.integrable_comp_emb chart.toHomeomorph.measurableEmbedding).mpr hAint
  have hw : Integrable (fun y : V => ‖w y‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  have hL₂ : (∫ x, ‖A x‖ ^ 2) ≤ β ^ 2 * ‖w‖ ^ 2 := by
    have heq : (∫ y : V, ‖A (chart y)‖ ^ 2) = ∫ x, ‖A x‖ ^ 2 :=
      hchart.integral_comp chart.toHomeomorph.measurableEmbedding (fun x => ‖A x‖ ^ 2)
    rw [← heq, ← integral_sq_norm_lp_eq w, ← integral_const_mul]
    apply integral_mono_ae hAchart (hw.const_mul _)
    filter_upwards [hrep] with y hy
    have hgcap : ‖g (chart y)‖ ≤ max L 0 := by
      by_cases h : chart y ∈ K
      · exact (hL _ h).trans (le_max_left _ _)
      · rw [hzero _ h, norm_zero]
        exact le_max_right _ _
    have hApoint : ‖A (chart y)‖ ≤ β * ‖w y‖ := by
      simp only [A, chart.symm_apply_apply, hy, Complex.norm_real, Real.norm_eq_abs]
      calc
        _ ≤ 3 * (‖complexPacketRealVelocity (w y)‖ * ‖g (chart y)‖) := abs_dotVelocity_le _ _
        _ ≤ 3 * ((‖complexPacketRealVelocity‖ * ‖w y‖) * max L 0) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul (complexPacketRealVelocity.le_opNorm _) hgcap (norm_nonneg _) (by positivity)) (by norm_num)
        _ = _ := by dsimp only [β]; ring
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hApoint 2
  have hL₁ := sq_integral_norm_le_support_volume_mul_integral_sq hA hK hK'.measurableSet hsup
  change 2 * (∫ x, ‖A x‖) ^ 2 + (∫ x, ‖A x‖ ^ 2) ≤ (2 * V₀ + 1) * β ^ 2 * ‖w‖ ^ 2
  calc
    _ ≤ 2 * (V₀ * ∫ x, ‖A x‖ ^ 2) + (∫ x, ‖A x‖ ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hL₁ (by norm_num)) le_rfl
    _ = (2 * V₀ + 1) * (∫ x, ‖A x‖ ^ 2) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hL₂ (by positivity)).trans_eq (by ring)

end NavierStokes
