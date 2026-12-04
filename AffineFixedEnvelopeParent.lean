import DiffuseFiniteRankCharge
import DiffuseWholeBundleParent
import AffineBesselLeray

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem real_normalized_inner_self {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x : H) (hx : 0 < ‖x‖) : ⟪x, (‖x‖)⁻¹ • x⟫_ℝ = ‖x‖ := by
  rw [inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp [hx.ne']

private theorem real_inner_sub_first {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y z : H) : ⟪x - y, z⟫_ℝ = ⟪x, z⟫_ℝ - ⟪y, z⟫_ℝ := by
  rw [inner_sub_left]

set_option maxHeartbeats 4000000 in
/-- A charged bundle with a sufficiently accurate approximation in one
    fixed envelope has an earlier unit detector in that envelope. If the
    approximant is metric-solenoidal, so is the selected detector. -/
theorem exists_fixedEnvelope_metric_parent_of_charged_approximation
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {a b S d C cap ε : ℝ} (hab : a ≤ b) (hS : 0 < S) (hwidth : b - a ≤ S)
    (hd : 0 < d) (hC : 0 < C) (hcap : 0 ≤ cap) (hε : 0 ≤ ε) (hεone : ε ≤ 1)
    (hεbudget : ε ≤ d / (8 * C * S * (2 * cap + 1)))
    (hεparent : ε ≤ Real.sqrt (d / (4 * C * S)) / 2)
    (envelope : Submodule ℝ Packet) (G : ℝ → C³ ≃L[ℂ] C³)
    (B : ℝ → Packet →L[ℝ] Packet →L[ℝ] F) (y projected : ℝ → Packet)
    (hB : ∀ t ∈ Icc a b, ‖B t‖ ≤ C) (hy : ∀ t ∈ Icc a b, ‖y t‖ ≤ cap)
    (happrox : ∀ t ∈ Icc a b, ‖y t - projected t‖ ≤ ε)
    (henvelope : ∀ t ∈ Icc a b, projected t ∈ envelope)
    (hsol : ∀ t ∈ Icc a b, affinePhysicalLeray (G t) (projected t) = projected t)
    (hfull : IntervalIntegrable (fun t => B t (y t) (y t)) volume a b)
    (hprojected : IntervalIntegrable (fun t => B t (projected t) (projected t)) volume a b)
    (hcharge : 2 * d ≤ ‖∫ t in a..b, B t (y t) (y t)‖) :
    let gap := min (S / 4) (d / (8 * C * (cap + 1) ^ 2))
    ∃ t ∈ Icc a (b - gap), ∃ φ : Packet,
      φ ∈ envelope ∧ ‖φ‖ = 1 ∧ affinePhysicalLeray (G t) φ = φ ∧
      Real.sqrt (d / (4 * C * S)) / 2 ≤ ⟪y t, φ⟫_ℝ := by
  intro gap
  have hprojectedCharge := finiteRank_preserves_wholeBundle_charge hab hS hwidth hd hC hcap
    hε hεone hεbudget B y projected hB hy happrox hfull hprojected hcharge
  have hcharge' : d ≤ ‖∫ t in a..b, B t (projected t) (projected t)‖ := by
    linarith only [hprojectedCharge, hd]
  have hcapProjected (t : ℝ) (ht : t ∈ Icc a b) : ‖projected t‖ ≤ cap + 1 := by
    calc
      ‖projected t‖ = ‖y t - (y t - projected t)‖ := by rw [sub_sub_cancel]
      _ ≤ ‖y t‖ + ‖y t - projected t‖ := norm_sub_le _ _
      _ ≤ cap + 1 := add_le_add (hy t ht) ((happrox t ht).trans hεone)
  have hpoint (t : ℝ) (ht : t ∈ Icc a b) :
      ‖B t (projected t) (projected t)‖ ≤ C * ‖projected t‖ ^ 2 := by
    calc
      _ ≤ ‖B t (projected t)‖ * ‖projected t‖ := (B t (projected t)).le_opNorm _
      _ ≤ (‖B t‖ * ‖projected t‖) * ‖projected t‖ :=
        mul_le_mul_of_nonneg_right ((B t).le_opNorm _) (norm_nonneg _)
      _ ≤ (C * ‖projected t‖) * ‖projected t‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB t ht) (norm_nonneg _)) (norm_nonneg _)
      _ = C * ‖projected t‖ ^ 2 := by ring
  have hgap : 0 < gap := by dsimp only [gap]; positivity
  have hgapCharge : gap ≤ d / (8 * C * (cap + 1) ^ 2) := min_le_right _ _
  obtain ⟨t, ht, _φ, _hφ, _hpair, hsize⟩ :=
    exists_wholeBundle_parent_before_terminal_gap hab hS hwidth hd hC (by positivity : 0 < cap + 1)
      hgap hgapCharge projected (fun t => B t (projected t) (projected t)) hprojected hpoint
      hcapProjected hcharge'
  have htI : t ∈ Icc a b := ⟨ht.1, by linarith [ht.2, hgap]⟩
  have hn : 0 < ‖projected t‖ :=
    (Real.sqrt_pos.mpr (div_pos hd (by positivity))).trans_le hsize
  let φ : Packet := (‖projected t‖)⁻¹ • projected t
  have hφmem : φ ∈ envelope := Submodule.smul_mem _ _ (henvelope t htI)
  have hφnorm : ‖φ‖ = 1 := by
    simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hn.le)]
    exact inv_mul_cancel₀ hn.ne'
  have hφsol : affinePhysicalLeray (G t) φ = φ := by
    dsimp only [φ]
    rw [map_smul, hsol t htI]
  have hφpair : ⟪projected t, φ⟫_ℝ = ‖projected t‖ := by
    exact real_normalized_inner_self (projected t) hn
  have hinner : |⟪y t, φ⟫_ℝ - ‖projected t‖| ≤ ε := by
    rw [← hφpair, ← real_inner_sub_first]
    calc
      _ = ‖⟪y t - projected t, φ⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖y t - projected t‖ * ‖φ‖ := norm_inner_le_norm _ _
      _ ≤ ε := by rw [hφnorm, mul_one]; exact happrox t htI
  have hlarge : Real.sqrt (d / (4 * C * S)) / 2 ≤ ⟪y t, φ⟫_ℝ := by
    have h := (abs_le.mp hinner).1
    linarith only [h, hsize, hεparent]
  exact ⟨t, ht, φ, hφmem, hφnorm, hφsol, hlarge⟩

end NavierStokes
