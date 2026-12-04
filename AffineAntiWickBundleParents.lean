import AffineVectorAntiWickCompactSnapshots
import DiffuseUniformBundleParent
import AffineCoreDetectedBilinear

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxHeartbeats 4000000 in
/-- The projected affine anti-Wick snapshots have one finite packet space
    for all charged affine-convection bundles at the fixed stage. -/
theorem exists_affineAntiWick_finitePacket_bundle_parents
    {ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (A : ι → V ≃L[ℝ] V) (m : ℕ) (u : ι → Packet) (Q : Packet →L[ℝ] Packet) (D : Set Packet)
    {frameBound C cap decay frontier dInitial SInitial : ℝ}
    (hframeBound : 0 ≤ frameBound) (hC : 0 < C) (hcap : 0 < cap)
    (hdecay : 0 < decay) (hfrontier : 0 < frontier) (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial)
    (hu : ∀ i, ‖u i‖ ≤ cap) (hQ : ‖Q‖ ≤ 1)
    (hA : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ frameBound)
    (hAi : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ frameBound)
    (hpacket : ∀ i, Q (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
      (measurable_affineExpandingAntiWickMask (A i) m)
      (abs_affineExpandingAntiWickMask_le (A i) m) (u i)) ∈ closure D) :
    let snapshot (i : ι) := Q (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
      (measurable_affineExpandingAntiWickMask (A i) m)
      (abs_affineExpandingAntiWickMask_le (A i) m) (u i))
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ P : Packet →L[ℝ] Packet, ∃ centers : Finset Packet,
      (∀ z ∈ centers, z ∈ D) ∧
      (∀ x : Packet, P x ∈ Submodule.span ℝ (↑centers : Set Packet)) ∧
      (∀ x : Packet, ‖P x‖ ≤ ‖x‖) ∧
    ∀ (a b S : ℝ), a ≤ b → 0 < S → b - a ≤ S → S ≤ SMax →
    ∀ (G : ℝ → C³ ≃L[ℂ] C³) (gInv : ℝ → C³ →L[ℂ] C³)
      (L : ℝ → Packet →L[ℝ] F) (y : ℝ → Packet),
      (∀ t ∈ Icc a b, ‖L t‖ * affineBesselConvectionL1Bound (G t) (gInv t) ≤ C) →
      (∀ t ∈ Icc a b, y t ∈ range snapshot) →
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
  intro snapshot
  have hK : IsCompact (closure (range snapshot)) :=
    isCompact_closure_projectedVectorAffineExpandingAntiWick ψ hψ A m u Q hframeBound hu hA hAi
  have hKD : closure (range snapshot) ⊆ closure D :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hpacket i) isClosed_closure
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers,
    hcenters, hspan, hcontract, hparent⟩ :=
    exists_uniform_finitePacket_bundle_parents (F := F) (closure (range snapshot)) D hK hKD
      hC hcap hdecay hfrontier hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, hcenters, hspan, hcontract, ?_⟩
  intro a b S hab hS hwidth hSle G gInv L y hboundB hy hfull hprojected hcharge gap
  have hcapSnapshot (i : ι) : ‖snapshot i‖ ≤ cap := by
    calc
      _ ≤ ‖vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i)‖ := by
          simpa only [one_mul] using Q.le_of_opNorm_le hQ _
      _ ≤ ‖u i‖ := by
        simpa only [one_mul] using
          (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
            (measurable_affineExpandingAntiWickMask (A i) m)
            (abs_affineExpandingAntiWickMask_le (A i) m)).le_of_opNorm_le
              (norm_vectorShortTimeAntiWick_le_one ψ hψ _ _ _) (u i)
      _ ≤ cap := hu i
  let B (t : ℝ) := affineCoreDetectedBilinear (G t) (gInv t) (L t)
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖B t‖ ≤ C :=
    (norm_affineCoreDetectedBilinear_le (G t) (gInv t) (L t)).trans (hboundB t ht)
  have hfull' : IntervalIntegrable (fun t => B t (y t) (y t)) volume a b := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hfull
  have hprojected' : IntervalIntegrable (fun t => B t (P (y t)) (P (y t))) volume a b := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hprojected
  have hcharge' : 2 * dMin ≤ ‖∫ t in a..b, B t (y t) (y t)‖ := by
    simpa only [B, affineCoreDetectedBilinear_apply] using hcharge
  obtain ⟨t, ht, _φ, _hφmem, _hφnorm, _hpair, hsize, hfloor, hwindow⟩ :=
    hparent a b S hab hS hwidth hSle B y hB
      (fun t ht => subset_closure (hy t ht))
      (fun t ht => by obtain ⟨i, hi⟩ := hy t ht; rw [← hi]; exact hcapSnapshot i)
      hfull' hprojected' hcharge'
  have hnorm : 0 < ‖P (y t)‖ :=
    (Real.sqrt_pos.mpr (div_pos hdMin.1 (by positivity))).trans_le hsize
  let φ : Packet := (‖P (y t)‖)⁻¹ • P (y t)
  have hφmem : φ ∈ Submodule.span ℝ (↑centers : Set Packet) :=
    Submodule.smul_mem _ _ (hspan (y t))
  have hφnorm : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
    exact inv_mul_cancel₀ hnorm.ne'
  exact ⟨t, ht, φ, hφmem, hφnorm, rfl, hsize, hfloor, hwindow⟩

end NavierStokes
