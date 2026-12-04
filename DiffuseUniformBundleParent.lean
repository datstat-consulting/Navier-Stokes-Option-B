import DiffuseUniformFiniteRankCharge
import DiffuseWholeBundleRegeneration

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 4000000 in
/-- A single finite packet space preserves every admissible full-bundle
    charge and supplies a norming parent in that same space, with one
    invariant charge floor and detecting-window bound. -/
theorem exists_uniform_finitePacket_bundle_parents
    {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (K D : Set H) (hK : IsCompact K) (hD : K ⊆ closure D)
    {C cap decay frontier dInitial SInitial : ℝ}
    (hC : 0 < C) (hcap : 0 < cap) (hdecay : 0 < decay) (hfrontier : 0 < frontier)
    (hdInitial : 0 < dInitial) (hSInitial : 0 ≤ SInitial) :
    ∃ dMin ∈ Ioc 0 dInitial, ∃ SMax, 0 < SMax ∧ SInitial ≤ SMax ∧
    ∃ P : H →L[ℝ] H, ∃ centers : Finset H,
      (∀ z ∈ centers, z ∈ D) ∧
      (∀ x : H, P x ∈ Submodule.span ℝ (↑centers : Set H)) ∧
      (∀ x : H, ‖P x‖ ≤ ‖x‖) ∧
    ∀ (a b S : ℝ), a ≤ b → 0 < S → b - a ≤ S → S ≤ SMax →
    ∀ (B : ℝ → H →L[ℝ] H →L[ℝ] F) (y : ℝ → H),
      (∀ t ∈ Icc a b, ‖B t‖ ≤ C) → (∀ t ∈ Icc a b, y t ∈ K) →
      (∀ t ∈ Icc a b, ‖y t‖ ≤ cap) →
      IntervalIntegrable (fun t => B t (y t) (y t)) volume a b →
      IntervalIntegrable (fun t => B t (P (y t)) (P (y t))) volume a b →
      2 * dMin ≤ ‖∫ t in a..b, B t (y t) (y t)‖ →
      let gap := min (S / 4) (dMin / (8 * C * cap ^ 2))
      ∃ t ∈ Icc a (b - gap), ∃ φ : H,
        φ ∈ Submodule.span ℝ (↑centers : Set H) ∧ ‖φ‖ = 1 ∧
        ⟪P (y t), φ⟫_ℝ = ‖P (y t)‖ ∧
        Real.sqrt (dMin / (4 * C * S)) ≤ ‖P (y t)‖ ∧
        2 * dMin ≤ ‖P (y t)‖ / 8 ∧
        max 0 (Real.log (frontier / ‖P (y t)‖)) / decay ≤ SMax := by
  obtain ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, hparent⟩ :=
    exists_wholeBundle_uniform_parent_bounds (E := H) (F := F) hC hcap hdecay hfrontier hdInitial hSInitial
  obtain ⟨P, centers, hcenters, hspan, hcontract, _happrox, hpreserve⟩ :=
    exists_uniform_finiteRank_wholeBundle_projection (F := F) K D hK hD hSMax hdMin.1 hC hcap.le
  refine ⟨dMin, hdMin, SMax, hSMax, hSInitialMax, P, centers, hcenters, hspan, hcontract, ?_⟩
  intro a b S hab hS hwidth hSle B y hB hyK hyCap hfull hprojected hcharge gap
  have hprojectedCharge := hpreserve a b hab (hwidth.trans hSle) B y hB hyK hyCap hfull hprojected hcharge
  have hcharge' : dMin ≤ ‖∫ t in a..b, B t (P (y t)) (P (y t))‖ := by
    linarith only [hprojectedCharge, hdMin.1]
  have hbound (t : ℝ) (ht : t ∈ Icc a b) :
      ‖B t (P (y t)) (P (y t))‖ ≤ C * ‖P (y t)‖ ^ 2 := by
    calc
      _ ≤ ‖B t (P (y t))‖ * ‖P (y t)‖ := (B t (P (y t))).le_opNorm (P (y t))
      _ ≤ (‖B t‖ * ‖P (y t)‖) * ‖P (y t)‖ :=
        mul_le_mul_of_nonneg_right ((B t).le_opNorm (P (y t))) (norm_nonneg _)
      _ ≤ (C * ‖P (y t)‖) * ‖P (y t)‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)) (norm_nonneg _)
      _ = C * ‖P (y t)‖ ^ 2 := by ring
  have hcapProjected (t : ℝ) (ht : t ∈ Icc a b) : ‖P (y t)‖ ≤ cap :=
    (hcontract (y t)).trans (hyCap t ht)
  obtain ⟨t, ht, _φ, _hφ, _hpair, hA, hfloor, hwindow⟩ :=
    hparent a b dMin S hab hS hwidth le_rfl hSle (fun t => P (y t))
      (fun t => B t (P (y t)) (P (y t))) hprojected hbound hcapProjected hcharge'
  have hnorm : 0 < ‖P (y t)‖ :=
    (Real.sqrt_pos.mpr (div_pos hdMin.1 (by positivity))).trans_le hA
  let φ : H := (‖P (y t)‖)⁻¹ • P (y t)
  have hφmem : φ ∈ Submodule.span ℝ (↑centers : Set H) :=
    Submodule.smul_mem _ _ (hspan (y t))
  have hφnorm : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hnorm.le)]
    exact inv_mul_cancel₀ hnorm.ne'
  have hφpair : ⟪P (y t), φ⟫_ℝ = ‖P (y t)‖ := by
    rw [show φ = (‖P (y t)‖)⁻¹ • P (y t) from rfl, inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hnorm.ne']
  exact ⟨t, ht, φ, hφmem, hφnorm, hφpair, hA, hfloor, hwindow⟩

end NavierStokes
