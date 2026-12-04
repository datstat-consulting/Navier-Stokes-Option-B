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

private theorem continuous_complexRealField' : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

/-- Physical work against a continuous `L²` test is continuous when the
    real source is jointly continuous with common compact support. -/
theorem continuousOn_compactSupportedRealField_work
    {a b : ℝ} (χ : V → ℝ) (hc : HasCompactSupport χ) (field : ℝ × V → Space)
    (hfield : ContinuousOn field (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, field (t, y) = 0)
    (z : ℝ → Packet) (Ψ : V × ℝ → C³)
    (hz : ContinuousOn z (Icc a b))
    (hrep : ∀ t, t ∈ Icc a b → (fun y => Ψ (y, t)) =ᵐ[vol] (z t : V → C³)) :
    ContinuousOn (fun t => ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t))) (field (t, y)))
      (Icc a b) := by
  let complexField (q : ℝ × V) := complexAffineVelocity (field q)
  have hcomplex : ContinuousOn complexField (Icc a b ×ˢ univ) :=
    continuous_complexRealField'.comp_continuousOn hfield
  have hzeroC (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : complexField (t, y) = 0 := by
    change complexAffineVelocity (field (t, y)) = 0
    rw [hzero t ht y hy]
    apply PiLp.ext
    intro k
    simp [complexAffineVelocity]
  obtain ⟨source, hsource, hsourceRep⟩ :=
    exists_continuous_packet_of_joint_continuous_compactSupport χ hc complexField hcomplex hzeroC
  have hinner : ContinuousOn (fun t => ⟪source t, z t⟫_ℝ) (Icc a b) := hsource.inner hz
  apply hinner.congr
  intro t ht
  exact (realField_complexPacket_pairing (source t) (z t) (fun y => field (t, y))
    (fun y => Ψ (y, t)) (hsourceRep t ht) (hrep t ht).symm).2

end NavierStokes
