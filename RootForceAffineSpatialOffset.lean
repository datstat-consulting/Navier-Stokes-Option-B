import RootForceAffineClockBound
import RootBesselTranslation

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)

/-- A force pulled to the root chart with the spatial offset between
    the centers of the root and child charts. -/
noncomputable def rootForceAffineOffsetSchwartz
    (q : ℝˣ) (origin : ℝ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³)
    (offset : V) (f : ℝ → 𝓢(V, C³)) (t : ℝ) : 𝓢(V, C³) :=
  rootSchwartzTranslation ((q : ℝ)⁻¹ • A.symm offset)
    (rootForceAffineSchwartz q origin A G f t)

theorem rootForceAffineOffsetSchwartz_apply
    (q : ℝˣ) (origin : ℝ) (A : V ≃L[ℝ] V) (G : C³ ≃L[ℂ] C³)
    (offset : V) (f : ℝ → 𝓢(V, C³)) (t : ℝ) (x : V) :
    rootForceAffineOffsetSchwartz q origin A G offset f t x =
      G.symm ((((q : ℝ) ^ 3 : ℝ) : ℂ) • f ((q : ℝ) ^ 2 * (t - origin)) ((q : ℝ) • A x + offset)) := by
  rw [rootForceAffineOffsetSchwartz, rootSchwartzTranslation_apply, rootForceAffineSchwartz_apply]
  have h : (q : ℝ) • A (x + (q : ℝ)⁻¹ • A.symm offset) = (q : ℝ) • A x + offset := by
    rw [A.map_add, A.map_smul, A.apply_symm_apply, smul_add, smul_smul, mul_inv_cancel₀ q.ne_zero,
      one_smul]
  rw [h]

/-- Spatial offsets may vary with time. Their unit Fourier phases
    preserve the Bessel norm at every slice of the root time interval. -/
theorem exists_memLp_rootForceAffineOffset_coordinate_norm_eq
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {p : ℝ≥0∞}
    (s : ℝ) (hs : 0 ≤ s) (q : ℝˣ) (origin : ℝ)
    (A : X → V ≃L[ℝ] V) (G : X → C³ ≃L[ℂ] C³) (offset : X → V)
    (f : ℝ → 𝓢(V, C³)) (τ : X → ℝ)
    (h : MemLp (fun t => negativeBesselSnapshot s hs
      ((rootForceAffineSchwartz q origin (A t) (G t) f (τ t)).toLp 2 vol)) p μ)
    (hm : AEStronglyMeasurable (fun t => negativeBesselSnapshot s hs
      ((rootForceAffineOffsetSchwartz q origin (A t) (G t) (offset t) f (τ t)).toLp 2 vol)) μ) :
    let v := fun t => negativeBesselSnapshot s hs
      ((rootForceAffineSchwartz q origin (A t) (G t) f (τ t)).toLp 2 vol)
    let w := fun t => negativeBesselSnapshot s hs
      ((rootForceAffineOffsetSchwartz q origin (A t) (G t) (offset t) f (τ t)).toLp 2 vol)
    ∃ hw : MemLp w p μ, ‖hw.toLp w‖ = ‖h.toLp v‖ := by
  intro v w
  have hnorm (t : X) : ‖w t‖ = ‖v t‖ :=
    norm_negativeBesselSnapshot_rootSchwartzTranslation s hs ((q : ℝ)⁻¹ • (A t).symm (offset t))
      (rootForceAffineSchwartz q origin (A t) (G t) f (τ t))
  have hwv : ∀ᵐ t ∂μ, ‖w t‖ ≤ ‖v t‖ := Eventually.of_forall fun t => (hnorm t).le
  have hvw : ∀ᵐ t ∂μ, ‖v t‖ ≤ ‖w t‖ := Eventually.of_forall fun t => (hnorm t).ge
  refine ⟨h.of_le hm hwv, ?_⟩
  simp only [Lp.norm_toLp]
  exact congrArg ENNReal.toReal (le_antisymm (eLpNorm_mono_ae hwv) (eLpNorm_mono_ae hvw))

end NavierStokes
