import AffineSolenoidalGalerkinSections
import AffineEuclideanLerayOrthogonal

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A solenoidal detector pairs identically with the cutoff state and
    its Euclidean Leray projection. -/
theorem affineSolenoidalDetector_pairing {K : Set V} (U g : Packet)
    (hg : g ∈ annularEuclideanSolenoidalBand K) :
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    ⟪L U, g⟫_ℝ = ⟪U, g⟫_ℝ := by
  intro L
  have hfixed : L g = g := (mem_annularEuclideanSolenoidalBand.mp hg).2
  have h := ContinuousLinearMap.adjoint_inner_right L U g
  rw [affineEuclideanLeray_selfAdjoint] at h
  change ⟪U, L g⟫_ℝ = ⟪L U, g⟫_ℝ at h
  rw [hfixed] at h
  exact h.symm

/-- Projecting any detector onto the compact solenoidal band makes its
    work usable in the pressure-free forced-adjoint balance. -/
theorem affineSolenoidalProjectedDetector_work_pairing {K : Set V} (hK : IsCompact K)
    {a b : ℝ} (hab : a ≤ b) (U g : ℝ → Packet) :
    letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
      (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
    let Q := (annularEuclideanSolenoidalBand K).starProjection
    let L := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³)
    (∫ t in a..b, ⟪L (U t), Q (g t)⟫_ℝ) =
      ∫ t in a..b, ⟪U t, Q (g t)⟫_ℝ := by
  letI : CompleteSpace (annularEuclideanSolenoidalBand K) :=
    (isClosed_annularEuclideanSolenoidalBand hK.isClosed.measurableSet).completeSpace_coe
  intro Q L
  apply intervalIntegral.integral_congr
  intro t ht
  exact affineSolenoidalDetector_pairing (U t) (Q (g t))
    ((annularEuclideanSolenoidalBand K).starProjection_apply_mem _)

end NavierStokes
