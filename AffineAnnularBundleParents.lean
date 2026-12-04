import AffineAnnularPacketDensity
import AffineTransportedBundleParents

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "Field" => 𝓢(V, C³)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

/-- A pointwise contractive annular multiplier is contractive on `L²`. -/
theorem norm_affineAnnularVelocityRealCLM_le_one (p : 𝓢(V, ℂ))
    (hp : ∀ ξ, ‖p ξ‖ ≤ 1) : ‖affineAnnularVelocityRealCLM p‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro u
  simp only [one_mul, affineAnnularVelocityRealCLM_apply]
  have hF : (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  rw [← Lp.norm_fourier_eq (affineAnnularVelocity p u), hF, ← Lp.norm_fourier_eq u]
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_schwartzCutoffL2 p (𝓕 u)] with ξ hξ
  rw [hξ, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hp ξ)

set_option maxHeartbeats 4000000 in
/-- Whole-bundle parents for the transported snapshots may be chosen from
    one finite space of smooth packets in the fixed annular band. -/
theorem exists_smooth_annular_bundle_parents
    {X ι F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E inputCap C decay frontier dInitial SInitial : ℝ}
    (hE : 0 ≤ E) (hinputCap : 0 ≤ inputCap) (hC : 0 < C)
    (hdecay : 0 < decay) (hfrontier : 0 < frontier) (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ inputCap)
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0) (hpBound : ∀ ξ, ‖p ξ‖ ≤ 1) :
    let cap := 1 + (E * E) ^ 2 * inputCap
    let snapshot (i : ι) := affineAnnularVelocity p (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ P : Packet →L[ℝ] Packet, ∃ centers : Finset Packet,
      (∀ z ∈ centers, ∃ f : Field, z = f.toLp 2 volume ∧ ∀ ξ ∉ K, (𝓕 f : Field) ξ = 0) ∧
      (∀ x : Packet, P x ∈ Submodule.span ℝ (↑centers : Set Packet)) ∧
      (∀ x : Packet, ‖P x‖ ≤ ‖x‖) ∧
    ∀ (a b S : ℝ), a ≤ b → 0 < S → b - a ≤ S → S ≤ SMax →
    ∀ (H : ℝ → C³ ≃L[ℂ] C³) (gInv : ℝ → C³ →L[ℂ] C³)
      (L : ℝ → Packet →L[ℝ] F) (y : ℝ → Packet),
      (∀ t ∈ Icc a b, ‖L t‖ * affineBesselConvectionL1Bound (H t) (gInv t) ≤ C) →
      (∀ t ∈ Icc a b, y t ∈ range snapshot) →
      IntervalIntegrable (fun t => L t (affineBesselConvectionL1 (H t) (gInv t) (y t) (y t))) volume a b →
      IntervalIntegrable (fun t => L t (affineBesselConvectionL1 (H t) (gInv t) (P (y t)) (P (y t)))) volume a b →
      2 * dMin ≤ ‖∫ t in a..b, L t (affineBesselConvectionL1 (H t) (gInv t) (y t) (y t))‖ →
      let gap := min (S / 4) (dMin / (8 * C * cap ^ 2))
      ∃ t ∈ Icc a (b - gap), ∃ φ : Packet,
        φ ∈ Submodule.span ℝ (↑centers : Set Packet) ∧ ‖φ‖ = 1 ∧
        φ = (‖P (y t)‖)⁻¹ • P (y t) ∧
        Real.sqrt (dMin / (4 * C * S)) ≤ ‖P (y t)‖ ∧
        2 * dMin ≤ ‖P (y t)‖ / 8 ∧
        max 0 (Real.log (frontier / ‖P (y t)‖)) / decay ≤ SMax := by
  intro cap snapshot
  let Q := affineAnnularVelocityRealCLM p
  let D := annularSchwartzPacketClass p
  have hpacket (i : ι) : Q (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)) ∈ closure D :=
    affineAnnularVelocity_mem_closure_annularSchwartzPacketClass p _
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers,
    hcenters, hspan, hcontract, hparent⟩ :=
    exists_transportedAntiWick_finitePacket_bundle_parents (F := F) A hdet hA G hG hGi
      hE hinputCap hC hdecay hfrontier hdInitial hSInitial hGnorm hGinorm m ψ hψ index u hu
      Q (norm_affineAnnularVelocityRealCLM_le_one p hpBound) D hpacket
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, ?_, hspan, hcontract, ?_⟩
  · intro z hz
    obtain ⟨f, hf⟩ := hcenters z hz
    exact ⟨schwartzAnnularCutoff p f, hf.symm, fourier_schwartzAnnularCutoff_eq_zero_off_band p K hp f⟩
  · exact hparent

end NavierStokes
