import RootChannelAffineCommutator
import ShortTimeFourierAtoms

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

set_option maxHeartbeats 1600000 in
/-- A pointwise first hit at a fixed normalized atom supplies positive
    phase mass on a smaller ball inside its collar plateau. The ball and
    lower bound depend only on the window, threshold and input norm cap. -/
theorem exists_rootVelocityPacketMass_of_firstHitAtom
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (z₀ : V × V) {r₀ δ M : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) (hM : 0 < M) :
    ∃ r ∈ Ioc 0 r₀, ∃ c > (0 : ℝ), ∀ (u : Packet) (i : Fin 3), ‖u‖ ≤ M →
      δ ≤ ‖⟪shortTimeFourierAtom ψ z₀,
        rootFourierBand p hp hb ((vectorL2Coordinates vol) u i)⟫_ℂ‖ →
      c ≤ ∫ z in Metric.ball z₀ r, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  have hε : 0 < (δ / 2) / M := div_pos (half_pos hδ) hM
  have hContinuous : ContinuousAt (shortTimeFourierAtom ψ) z₀ :=
    (continuous_shortTimeFourierAtom ψ).continuousAt
  obtain ⟨r₁, hr₁, hAtom⟩ := Metric.continuousAt_iff.mp hContinuous _ hε
  let r := min r₀ r₁
  have hr : 0 < r := lt_min hr₀ hr₁
  let B := Metric.ball z₀ r
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hBpos : 0 < phaseVolume B := Metric.measure_ball_pos phaseVolume z₀ hr
  have hBfin : phaseVolume B ≠ ⊤ :=
    ((measure_mono Metric.ball_subset_closedBall).trans_lt (isCompact_closedBall z₀ r).measure_lt_top).ne
  let c := (phaseVolume B).toReal * (δ / 2) ^ 2
  refine ⟨r, ⟨hr, min_le_left _ _⟩, c,
    mul_pos (ENNReal.toReal_pos hBpos.ne' hBfin) (sq_pos_of_pos (half_pos hδ)), ?_⟩
  intro u i hu hhit
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let f (j : Fin 3) := rootFourierBand p hp hb (C u j)
  let v (j : Fin 3) := shortTimeFourierIsometry ψ hψ (f j)
  let W := rootVelocityPacketAnalysis p hp hb ψ hψ u
  have hf : ‖f i‖ ≤ M := calc
    _ ≤ ‖C u i‖ := norm_rootFourierBand_apply_le p hp hb _
    _ ≤ ‖C u‖ := PiLp.norm_apply_le _ _
    _ = ‖u‖ := C.norm_map u
    _ ≤ M := hu
  have hcoeff (z : V × V) (hz : z ∈ B) : δ / 2 ≤ ‖⟪shortTimeFourierAtom ψ z, f i⟫_ℂ‖ := by
    have hd : dist z z₀ < r₁ := (show dist z z₀ < r from hz).trans_le (min_le_right _ _)
    have hnear : ‖shortTimeFourierAtom ψ z - shortTimeFourierAtom ψ z₀‖ < (δ / 2) / M :=
      by simpa only [dist_eq_norm] using hAtom hd
    have hnear' : ‖shortTimeFourierAtom ψ z₀ - shortTimeFourierAtom ψ z‖ ≤ (δ / 2) / M := by
      rw [norm_sub_rev]
      exact hnear.le
    have hdiff : ‖⟪shortTimeFourierAtom ψ z₀, f i⟫_ℂ - ⟪shortTimeFourierAtom ψ z, f i⟫_ℂ‖ ≤ δ / 2 := by
      rw [← inner_sub_left]
      exact (norm_inner_le_norm (shortTimeFourierAtom ψ z₀ - shortTimeFourierAtom ψ z) (f i)).trans
        ((mul_le_mul hnear' hf (norm_nonneg _) hε.le).trans_eq (div_mul_cancel₀ _ hM.ne'))
    have htri' : ‖⟪shortTimeFourierAtom ψ z₀, f i⟫_ℂ‖ ≤ δ / 2 + ‖⟪shortTimeFourierAtom ψ z, f i⟫_ℂ‖ := by
      calc
        _ = ‖(⟪shortTimeFourierAtom ψ z₀, f i⟫_ℂ - ⟪shortTimeFourierAtom ψ z, f i⟫_ℂ) +
              ⟪shortTimeFourierAtom ψ z, f i⟫_ℂ‖ := by rw [sub_add_cancel]
        _ ≤ _ := (norm_add_le _ _).trans (add_le_add_left hdiff _)
    linarith only [hhit.trans htri']
  have hW : Integrable (fun z => ‖W z‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable W)).mp (Lp.memLp W)
  have hpoint : ∀ᵐ z ∂phaseVolume.restrict B, (δ / 2) ^ 2 ≤ ‖W z‖ ^ 2 := by
    filter_upwards [ae_restrict_mem hB,
      ae_restrict_of_ae (ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 v)),
      ae_restrict_of_ae (ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ (f i))] with z hz hv ha
    have hnorm : ‖v i z‖ ≤ ‖W z‖ := by
      change W z = WithLp.toLp 2 (fun j => v j z) at hv
      rw [hv]
      simpa only [WithLp.ofLp_toLp] using PiLp.norm_apply_le (WithLp.toLp 2 (fun j : Fin 3 => v j z)) i
    change v i z = ⟪shortTimeFourierAtom ψ z, f i⟫_ℂ at ha
    have hLower : δ / 2 ≤ ‖v i z‖ := (hcoeff z hz).trans_eq (congrArg norm ha).symm
    exact pow_le_pow_left₀ (half_pos hδ).le (hLower.trans hnorm) 2
  have hconst : IntegrableOn (fun _ : V × V => (δ / 2) ^ 2) B phaseVolume := by
    letI : IsFiniteMeasure (phaseVolume.restrict B) := isFiniteMeasure_restrict.mpr hBfin
    exact integrable_const _
  calc
    c = ∫ z in B, (δ / 2) ^ 2 ∂phaseVolume := by
      rw [setIntegral_const, smul_eq_mul] <;> rfl
    _ ≤ _ := integral_mono_ae hconst hW.integrableOn hpoint

end NavierStokes
