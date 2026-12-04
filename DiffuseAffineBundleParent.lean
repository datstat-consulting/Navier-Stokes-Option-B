import DiffusePhaseSpaceBundleParent
import AffineCoreDetectedBilinear

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

set_option maxHeartbeats 4000000 in
/-- Phase-space tight affine snapshots share one finite packet space for
    every charged detected affine-convection bundle at the fixed stage. -/
theorem exists_phaseSpace_affineConvection_bundle_parents
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A D : Set Packet) {C cap decay frontier dInitial SInitial : ℝ}
    (hC : 0 < C) (hcap : 0 < cap) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial)
    (hbound : ∀ f ∈ A, ‖f‖ ≤ cap)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧
      ∀ f ∈ A, (∫ x in Kᶜ, ‖f x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧
      ∀ f ∈ A, (∫ x in Kᶜ, ‖(𝓕 f) x‖ ^ 2) ≤ ε ^ 2)
    (hpacket : A ⊆ closure D) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ P : Packet →L[ℝ] Packet, ∃ centers : Finset Packet,
      (∀ z ∈ centers, z ∈ D) ∧
      (∀ x : Packet, P x ∈ Submodule.span ℝ (↑centers : Set Packet)) ∧
      (∀ x : Packet, ‖P x‖ ≤ ‖x‖) ∧
    ∀ (a b S : ℝ), a ≤ b → 0 < S → b - a ≤ S → S ≤ SMax →
    ∀ (G : ℝ → C³ ≃L[ℂ] C³) (gInv : ℝ → C³ →L[ℂ] C³)
      (L : ℝ → Packet →L[ℝ] F) (y : ℝ → Packet),
      (∀ t ∈ Icc a b, ‖L t‖ * affineBesselConvectionL1Bound (G t) (gInv t) ≤ C) →
      (∀ t ∈ Icc a b, y t ∈ A) →
      IntervalIntegrable (fun t => L t (affineBesselConvectionL1 (G t) (gInv t) (y t) (y t))) volume a b →
      IntervalIntegrable (fun t => L t (affineBesselConvectionL1 (G t) (gInv t) (P (y t)) (P (y t)))) volume a b →
      2 * dMin ≤ ‖∫ t in a..b, L t (affineBesselConvectionL1 (G t) (gInv t) (y t) (y t))‖ →
      let gap := min (S / 4) (dMin / (8 * C * cap ^ 2))
      ∃ t ∈ Icc a (b - gap), ∃ φ : Packet,
        φ ∈ Submodule.span ℝ (↑centers : Set Packet) ∧ ‖φ‖ = 1 ∧
        φ = (‖P (y t)‖)⁻¹ • P (y t) ∧
        Real.sqrt (dMin / (4 * C * S)) ≤ ‖P (y t)‖ ∧
        2 * dMin ≤ ‖P (y t)‖ / 8 ∧
        max 0 (Real.log (frontier / ‖P (y t)‖)) / decay ≤ SMax := by
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers,
    hcenters, hspan, hcontract, hparent⟩ :=
    exists_phaseSpace_uniform_bundle_parents (F := F) A D hC hcap hdecay hfrontier
      hdInitial hSInitial hbound hspace hfreq hpacket
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, hcenters, hspan, hcontract, ?_⟩
  intro a b S hab hS hwidth hSle G gInv L y hboundB hy hfull hprojected hcharge
  let B (t : ℝ) := affineCoreDetectedBilinear (G t) (gInv t) (L t)
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖B t‖ ≤ C :=
    (norm_affineCoreDetectedBilinear_le (G t) (gInv t) (L t)).trans (hboundB t ht)
  have hfull' : IntervalIntegrable (fun t => B t (y t) (y t)) volume a b := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hfull
  have hprojected' : IntervalIntegrable (fun t => B t (P (y t)) (P (y t))) volume a b := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hprojected
  have hcharge' : 2 * dMin ≤ ‖∫ t in a..b, B t (y t) (y t)‖ := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hcharge
  exact hparent a b S hab hS hwidth hSle B y hB hy hfull' hprojected' hcharge'

end NavierStokes
