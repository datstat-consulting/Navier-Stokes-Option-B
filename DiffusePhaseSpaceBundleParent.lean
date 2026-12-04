import PhaseSpaceCompactness
import DiffuseUniformBundleParent

open Filter MeasureTheory Set
open scoped FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 4000000 in
/-- Uniform spatial and Fourier tails give one finite packet space for all
    admissible whole-bundle parent tests in the family. -/
theorem exists_phaseSpace_uniform_bundle_parents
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
    ∀ (B : ℝ → Packet →L[ℝ] Packet →L[ℝ] F) (y : ℝ → Packet),
      (∀ t ∈ Icc a b, ‖B t‖ ≤ C) → (∀ t ∈ Icc a b, y t ∈ A) →
      IntervalIntegrable (fun t => B t (y t) (y t)) volume a b →
      IntervalIntegrable (fun t => B t (P (y t)) (P (y t))) volume a b →
      2 * dMin ≤ ‖∫ t in a..b, B t (y t) (y t)‖ →
      let gap := min (S / 4) (dMin / (8 * C * cap ^ 2))
      ∃ t ∈ Icc a (b - gap), ∃ φ : Packet,
        φ ∈ Submodule.span ℝ (↑centers : Set Packet) ∧ ‖φ‖ = 1 ∧
        φ = (‖P (y t)‖)⁻¹ • P (y t) ∧
        Real.sqrt (dMin / (4 * C * S)) ≤ ‖P (y t)‖ ∧
        2 * dMin ≤ ‖P (y t)‖ / 8 ∧
        max 0 (Real.log (frontier / ‖P (y t)‖)) / decay ≤ SMax := by
  have hK : IsCompact (closure A) :=
    isCompact_closure_of_phaseSpace_tight hcap.le hbound hspace hfreq
  have hKD : closure A ⊆ closure D := closure_minimal hpacket isClosed_closure
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers,
    hcenters, hspan, hcontract, hparent⟩ :=
    exists_uniform_finitePacket_bundle_parents (F := F) (closure A) D hK hKD
      hC hcap hdecay hfrontier hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, hcenters, hspan, hcontract, ?_⟩
  intro a b S hab hS hwidth hSle B y hB hyA hfull hprojected hcharge gap
  obtain ⟨t, ht, _φ, _hφmem, _hφnorm, _hpair, hA, hfloor, hwindow⟩ :=
    hparent a b S hab hS hwidth hSle B y hB
      (fun t ht => subset_closure (hyA t ht)) (fun t ht => hbound _ (hyA t ht))
      hfull hprojected hcharge
  have hnorm : 0 < ‖P (y t)‖ :=
    (Real.sqrt_pos.mpr (div_pos hdMin.1 (by positivity))).trans_le hA
  let φ : Packet := (‖P (y t)‖)⁻¹ • P (y t)
  have hφmem : φ ∈ Submodule.span ℝ (↑centers : Set Packet) :=
    Submodule.smul_mem _ _ (hspan (y t))
  have hφnorm : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
    exact inv_mul_cancel₀ hnorm.ne'
  exact ⟨t, ht, φ, hφmem, hφnorm, rfl, hA, hfloor, hwindow⟩

end NavierStokes
