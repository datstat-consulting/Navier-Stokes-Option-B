import AffineTransportedAntiWickCompactSnapshots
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
/-- A single finite packet space supplies the whole-bundle parents for
    the transported Leray-sandwiched anti-Wick snapshot family. -/
theorem exists_transportedAntiWick_finitePacket_bundle_parents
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
    (Q : Packet →L[ℝ] Packet) (hQ : ‖Q‖ ≤ 1) (D : Set Packet)
    (hpacket : ∀ i, Q (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)) ∈ closure D) :
    let cap := 1 + (E * E) ^ 2 * inputCap
    let snapshot (i : ι) := Q (transportedAffineProjectedShortTimeAntiWick
      (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ P : Packet →L[ℝ] Packet, ∃ centers : Finset Packet,
      (∀ z ∈ centers, z ∈ D) ∧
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
  have hcap : 0 < cap := by dsimp only [cap]; positivity
  have hK : IsCompact (closure (range snapshot)) :=
    isCompact_closure_transportedAffineProjectedAntiWick A hdet hA G hG hGi hE hinputCap
      hGnorm hGinorm m ψ hψ index u hu Q
  have hKD : closure (range snapshot) ⊆ closure D :=
    closure_minimal (by rintro _ ⟨i, rfl⟩; exact hpacket i) isClosed_closure
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers,
    hcenters, hspan, hcontract, hparent⟩ :=
    exists_uniform_finitePacket_bundle_parents (F := F) (closure (range snapshot)) D hK hKD
      hC hcap hdecay hfrontier hdInitial hSInitial
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, hcenters, hspan, hcontract, ?_⟩
  intro a b S hab hS hwidth hSle H gInv L y hboundB hy hfull hprojected hcharge gap
  have hcapSnapshot (i : ι) : ‖snapshot i‖ ≤ cap := by
    have hframe : ‖(G (index i)).symm.toContinuousLinearMap‖ *
        ‖(G (index i)).toContinuousLinearMap‖ ≤ E * E :=
      mul_le_mul (hGinorm _) (hGnorm _) (norm_nonneg _) hE
    have hmask : ‖transportedAffineProjectedShortTimeAntiWick
        (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ‖ ≤ (E * E) ^ 2 := by
      exact (norm_affineProjectedShortTimeAntiWick_le _ _ _ _ _ _).trans
        (pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hframe 2)
    calc
      _ ≤ ‖transportedAffineProjectedShortTimeAntiWick
          (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i)‖ := by
        simpa only [one_mul] using Q.le_of_opNorm_le hQ _
      _ ≤ (E * E) ^ 2 * ‖u i‖ :=
        (transportedAffineProjectedShortTimeAntiWick _ _ _ _ _ _).le_of_opNorm_le hmask _
      _ ≤ (E * E) ^ 2 * inputCap := mul_le_mul_of_nonneg_left (hu i) (sq_nonneg _)
      _ ≤ cap := by dsimp only [cap]; linarith
  let B (t : ℝ) := affineCoreDetectedBilinear (H t) (gInv t) (L t)
  have hB (t : ℝ) (ht : t ∈ Icc a b) : ‖B t‖ ≤ C :=
    (norm_affineCoreDetectedBilinear_le (H t) (gInv t) (L t)).trans (hboundB t ht)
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
