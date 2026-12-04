import CompactSupportL2PacketConstruction
import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem continuous_complexRealField'' : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- A compactly supported continuous real source and a uniformly bounded
    continuous adjoint family give continuous signed work with one bound. -/
theorem exists_compactSupportedRealField_work_family_bound
    {ι : Type*} {a b W : ℝ} (χ : V → ℝ) (hc : HasCompactSupport χ)
    (field : ℝ × V → Space) (hfield : ContinuousOn field (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, field (t, y) = 0)
    (z : ι → ℝ → Packet) (Ψ : ι → V × ℝ → C³)
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hzbound : ∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ W)
    (hrep : ∀ i t, t ∈ Icc a b → (fun y => Ψ i (y, t)) =ᵐ[vol] (z i t : V → C³)) :
    let work (i : ι) (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ i (y, t))) (field (t, y))
    ∃ B ≥ (0 : ℝ), (∀ i, ContinuousOn (work i) (Icc a b)) ∧
      ∀ i t, t ∈ Icc a b → ‖work i t‖ ≤ B := by
  intro work
  let complexField (q : ℝ × V) := complexAffineVelocity (field q)
  have hcomplex : ContinuousOn complexField (Icc a b ×ˢ univ) :=
    continuous_complexRealField''.comp_continuousOn hfield
  have hzeroC (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : complexField (t, y) = 0 := by
    change complexAffineVelocity (field (t, y)) = 0
    rw [hzero t ht y hy]
    apply PiLp.ext
    intro k
    simp [complexAffineVelocity]
  obtain ⟨source, hsource, hsourceRep⟩ :=
    exists_continuous_packet_of_joint_continuous_compactSupport χ hc complexField hcomplex hzeroC
  have hpair (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : work i t = ⟪source t, z i t⟫_ℝ :=
    (realField_complexPacket_pairing (source t) (z i t) (fun y => field (t, y))
      (fun y => Ψ i (y, t)) (hsourceRep t ht) (hrep i t ht).symm).2
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hsource
  let R := 1 + |A| + |W|
  have hR : 0 ≤ R := by dsimp only [R]; positivity
  have hAR : A ≤ R := by dsimp only [R]; linarith [le_abs_self A, abs_nonneg W]
  have hWR : W ≤ R := by dsimp only [R]; linarith [le_abs_self W, abs_nonneg A]
  refine ⟨R * R, mul_nonneg hR hR, ?_, ?_⟩
  · intro i
    apply (hsource.inner (hz i)).congr
    intro t ht
    exact hpair i t ht
  · intro i t ht
    rw [Real.norm_eq_abs, hpair i t ht]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul ((hA t ht).trans hAR) ((hzbound i t ht).trans hWR) (norm_nonneg _) hR)

end NavierStokes
