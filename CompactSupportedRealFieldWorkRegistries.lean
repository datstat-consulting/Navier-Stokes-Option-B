import CompactSupportL2PacketConstruction
import CompactTimeInnerWorkFamilyRegistries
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

private theorem continuous_complexRealField : Continuous complexAffineVelocity :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℂ)).comp
    (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- A jointly continuous compactly supported real source and a bounded
    continuous adjoint family admit finite records for their physical
    signed works on every restarted interval. -/
theorem exists_compactSupportedRealField_work_registries
    {ι : Type*} {a b ε δ frontier W : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hδ : 0 < δ) (hgap : 2 * ε < frontier)
    (χ : V → ℝ) (hc : HasCompactSupport χ) (field : ℝ × V → Space)
    (hfield : ContinuousOn field (Icc a b ×ˢ univ))
    (hzero : ∀ t ∈ Icc a b, ∀ y ∉ tsupport χ, field (t, y) = 0)
    (z : ι → ℝ → Packet) (Ψ : ι → V × ℝ → C³)
    (hz : ∀ i, ContinuousOn (z i) (Icc a b))
    (hzbound : ∀ i t, t ∈ Icc a b → ‖z i t‖ ≤ W)
    (hrep : ∀ i t, t ∈ Icc a b → (fun y => Ψ i (y, t)) =ᵐ[vol] (z i t : V → C³)) :
    let work (i : ι) (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ i (y, t))) (field (t, y))
    ∃ (labels : Finset ι) (anchors : labels → Finset ℝ) (records : labels → Finset (ℝ × ℝ)),
      ∀ j : ι, ∀ r ∈ Icc a b, ∀ t ∈ Icc r b,
        frontier + 2 * δ < |∫ τ in r..t, work j τ| →
          ∃ i : labels, ∃ s ∈ anchors i, ∃ q ∈ Ioo r t, (s, q) ∈ records i ∧
            frontier - 2 * ε - 2 * δ ≤ |∫ τ in r..q, work j τ| := by
  intro work
  let complexField (q : ℝ × V) := complexAffineVelocity (field q)
  have hcomplex : ContinuousOn complexField (Icc a b ×ˢ univ) :=
    continuous_complexRealField.comp_continuousOn hfield
  have hzeroC (t : ℝ) (ht : t ∈ Icc a b) (y : V) (hy : y ∉ tsupport χ) : complexField (t, y) = 0 := by
    change complexAffineVelocity (field (t, y)) = 0
    rw [hzero t ht y hy]
    apply PiLp.ext
    intro k
    simp [complexAffineVelocity]
  obtain ⟨source, hsource, hsourceRep⟩ :=
    exists_continuous_packet_of_joint_continuous_compactSupport χ hc complexField hcomplex hzeroC
  obtain ⟨labels, anchors, records, hrecords⟩ :=
    exists_compactTime_innerWork_family_registries hab hε hδ hgap source z hsource hz hzbound
  refine ⟨labels, anchors, records, ?_⟩
  have hpair (i : ι) (t : ℝ) (ht : t ∈ Icc a b) : work i t = ⟪z i t, source t⟫_ℝ := by
    have h := (realField_complexPacket_pairing (source t) (z i t) (fun y => field (t, y))
      (fun y => Ψ i (y, t)) (hsourceRep t ht) (hrep i t ht).symm).2
    exact h.trans (real_inner_comm _ _)
  have hwindow (i : ι) (r t : ℝ) (hr : r ∈ Icc a b) (ht : t ∈ Icc r b) :
      (∫ τ in r..t, work i τ) = ∫ τ in r..t, ⟪z i τ, source τ⟫_ℝ := by
    apply intervalIntegral.integral_congr
    intro τ hτ
    rw [uIcc_of_le ht.1] at hτ
    exact hpair i τ ⟨hr.1.trans hτ.1, hτ.2.trans ht.2⟩
  intro j r hr t ht hcharge
  have hcharge' : frontier + 2 * δ < |∫ τ in r..t, ⟪z j τ, source τ⟫_ℝ| := by
    rw [← hwindow j r t hr ht]
    exact hcharge
  obtain ⟨i, s, hs, q, hq, hrecord, hmass⟩ := hrecords j r hr t ht hcharge'
  refine ⟨i, s, hs, q, hq, hrecord, ?_⟩
  have hq' : q ∈ Icc r b := ⟨hq.1.le, hq.2.le.trans ht.2⟩
  rw [hwindow j r q hr hq']
  exact hmass

end NavierStokes
