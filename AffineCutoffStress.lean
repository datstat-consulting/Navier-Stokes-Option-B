import AffineBoundaryFluxLp
import AffinePressureL2
import AffineSobolevEnergyTest
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
# Mixed stresses with a Fourier cutoff tail

The low spectrum gives a Bernstein bound. The remaining spectrum
contributes through its weighted `L²` norm, so the spatial cutoff and
anti-Wick synthesis can be used with their pseudolocal tail estimates.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)
local notation "C³" => EuclideanSpace ℂ (Fin 3)

theorem memLp_inverseBesselWeight_two :
    MemLp (annularSobolevWeight (-2)) 2 (volume : Measure V) := by
  apply (memLp_two_iff_integrable_sq_norm (continuous_annularSobolevWeight _).aestronglyMeasurable).2
  have hi := integrable_rpow_neg_one_add_norm_sq (E := V) (μ := (volume : Measure V)) (r := 4) (by
    norm_num [finrank_euclideanSpace])
  convert hi using 1
  ext ξ
  rw [Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le, pow_two, ← annularSobolevWeight_add]
  norm_num [annularSobolevWeight]

/-- The square-integrable inverse weight for two derivatives on the
    three-dimensional affine chart. -/
noncomputable def inverseBesselWeightTwoNorm : ℝ :=
  (eLpNorm (annularSobolevWeight (-2)) 2 (volume : Measure V)).toReal

section FourierBound

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem ae_norm_le_integral_norm_fourier (u : L² F)
    (hu : Integrable ((𝓕 u : L² F) : V → F)) :
    ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ ∫ ξ, ‖(𝓕 u) ξ‖ := by
  have hrep := ae_inverseFourierLp_eq_integral_of_integrable (𝓕 u) hu
  have hinv : (𝓕⁻ (𝓕 u) : L² F) = u := (Lp.fourierTransformₗᵢ V F).symm_apply_apply u
  rw [hinv] at hrep
  filter_upwards [hrep] with x hx
  rw [hx, Real.fourierInv_eq]
  let f (ξ : V) := 𝐞 ⟪ξ, x⟫_ℝ • (𝓕 u) ξ
  change ‖∫ ξ, f ξ‖ ≤ _
  refine (norm_integral_le_integral_norm f).trans_eq (integral_congr_ae (Eventually.of_forall fun ξ => ?_))
  change ‖(↑(𝐞 ⟪ξ, x⟫_ℝ) : ℂ) • (𝓕 u) ξ‖ = _
  rw [norm_smul, Circle.norm_coe, one_mul]

/-- Two weighted Fourier derivatives control the essential supremum. -/
theorem ae_norm_le_of_weighted_fourier_two (u : L² F)
    (hu : MemLp (fun ξ => (annularSobolevWeight 2 ξ : ℂ) • (𝓕 u) ξ) 2 volume) :
    ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ inverseBesselWeightTwoNorm *
      (eLpNorm (fun ξ => (annularSobolevWeight 2 ξ : ℂ) • (𝓕 u) ξ) 2 volume).toReal := by
  have h := integrable_and_integral_normProduct_le memLp_inverseBesselWeight_two hu
  have heq (ξ : V) :
      ‖annularSobolevWeight (-2) ξ‖ * ‖(annularSobolevWeight 2 ξ : ℂ) • (𝓕 u) ξ‖ = ‖(𝓕 u) ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le,
      Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le, ← mul_assoc, ← annularSobolevWeight_add]
    norm_num
  simp only [heq] at h
  have hi := (integrable_norm_iff (Lp.aestronglyMeasurable (𝓕 u))).1 h.1
  exact (ae_norm_le_integral_norm_fourier u hi).mono fun _ hx => hx.trans h.2

/-- The outer spectral cutoff gives a band term and a weighted remainder
    in the essential supremum of the actual spatially localized field. -/
theorem ae_norm_le_of_annular_fourier_tail
    {K : Set V} (hK : IsCompact K) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    (u : L² F)
    (hu : MemLp (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 u) ξ) 2 volume) :
    ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤
      (Real.sqrt ((volume : Measure V) K).toReal * SchwartzMap.seminorm ℂ 0 0 p) * ‖u‖ +
        inverseBesselWeightTwoNorm *
          (eLpNorm (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 u) ξ) 2 volume).toReal := by
  let f := schwartzCutoffL2 p (𝓕 u)
  let v : L² F := 𝓕⁻ f
  let r := u - v
  have hv : (𝓕 v : L² F) = f := FourierInvPair.fourier_fourierInv_eq f
  have hfξ : (f : V → F) =ᵐ[volume] fun ξ => p ξ • (𝓕 u) ξ :=
    coeFn_schwartzCutoffL2 p (𝓕 u)
  have hsupport : ∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 v) ξ = 0 := by
    rw [hv]
    filter_upwards [hfξ] with ξ hξ hout
    rw [hξ, hp ξ hout, zero_smul]
  have hvnorm : ‖v‖ ≤ SchwartzMap.seminorm ℂ 0 0 p * ‖u‖ := by
    change ‖(Lp.fourierTransformₗᵢ V F).symm f‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [Lp.norm_fourier_eq] using norm_schwartzCutoffL2_le p (𝓕 u)
  have hr : (𝓕 r : L² F) = 𝓕 u - f := by
    change (Lp.fourierTransformₗᵢ V F) (u - v) = _
    rw [map_sub, ← hv]
    rfl
  have he : (fun ξ => (annularSobolevWeight 2 ξ : ℂ) • (𝓕 r) ξ) =ᵐ[volume]
      fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 u) ξ := by
    rw [hr]
    filter_upwards [Lp.coeFn_sub (𝓕 u) f, hfξ] with ξ hsub hξ
    rw [hsub, Pi.sub_apply, hξ, ← smul_smul, sub_smul, one_smul]
  have hrbound := ae_norm_le_of_weighted_fourier_two r (hu.ae_eq he.symm)
  rw [eLpNorm_congr_ae he] at hrbound
  have hsum : r + v = u := sub_add_cancel u v
  filter_upwards [ae_norm_le_of_compact_fourier_support hK v hsupport, hrbound, Lp.coeFn_add r v] with
    x hxv hxr hx
  rw [hsum] at hx
  change u x = r x + v x at hx
  calc
    _ ≤ ‖r x‖ + ‖v x‖ := by rw [hx]; exact norm_add_le _ _
    _ ≤ _ := by
      rw [add_comm (‖r x‖) (‖v x‖), mul_assoc]
      exact add_le_add (hxv.trans (mul_le_mul_of_nonneg_left hvnorm (Real.sqrt_nonneg _))) hxr

/-- For a projected input followed by a spatial cutoff, the weighted
    term in the essential supremum estimate decays with the cutoff radius. -/
theorem ae_norm_le_annular_projected_spatial_cutoff [MeasurableSpace F] [BorelSpace F]
    {K Kouter : Set V} (hK : IsCompact K) (houter : IsCompact Kouter)
    (χ q p : 𝓢(V, ℂ)) (hq : ∀ ξ ∉ K, q ξ = 0) (hp : ∀ ξ ∉ Kouter, p ξ = 0)
    {B δ : ℝ} (hB : 0 ≤ B) (hδ : 0 < δ) (hb : ∀ ξ, ‖1 - p ξ‖ ≤ B)
    (hgap : ∀ ξ η, η ∈ K → 1 - p ξ ≠ 0 → δ ≤ ‖ξ - η‖) (N : ℕ) :
    ∃ D ≥ (0 : ℝ), ∀ (R : ℝ) (hR : 1 ≤ R) (f : L² F),
      let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne')
        (𝓕⁻ (schwartzCutoffL2 q (𝓕 f)))
      ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤
        (Real.sqrt ((volume : Measure V) Kouter).toReal * SchwartzMap.seminorm ℂ 0 0 p *
          (SchwartzMap.seminorm ℂ 0 0 χ * SchwartzMap.seminorm ℂ 0 0 q) + D * R⁻¹ ^ N) * ‖f‖ := by
  obtain ⟨C, hC, htail⟩ :=
    annularCutoff_projected_fourier_tail (F := F) hK χ q hq p.continuous hB hδ hb hgap N 2
  have hInv : 0 ≤ inverseBesselWeightTwoNorm := ENNReal.toReal_nonneg
  refine ⟨inverseBesselWeightTwoNorm * C, mul_nonneg hInv hC, fun R hR f => ?_⟩
  let v : L² F := 𝓕⁻ (schwartzCutoffL2 q (𝓕 f))
  let u := schwartzCutoffL2 (dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne') v
  have hv : ‖v‖ ≤ SchwartzMap.seminorm ℂ 0 0 q * ‖f‖ := by
    change ‖(Lp.fourierTransformₗᵢ V F).symm (schwartzCutoffL2 q (𝓕 f))‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    simpa only [Lp.norm_fourier_eq] using norm_schwartzCutoffL2_le q (𝓕 f)
  have hu : ‖u‖ ≤ (SchwartzMap.seminorm ℂ 0 0 χ * SchwartzMap.seminorm ℂ 0 0 q) * ‖f‖ := by
    rw [mul_assoc]
    exact (norm_dilatedSpatialCutoffL2_le χ R (zero_lt_one.trans_le hR).ne' v).trans
      (mul_le_mul_of_nonneg_left hv (apply_nonneg _ _))
  obtain ⟨ht, htnorm⟩ := htail R hR f
  let A := Real.sqrt ((volume : Measure V) Kouter).toReal * SchwartzMap.seminorm ℂ 0 0 p
  have hA : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)
  filter_upwards [ae_norm_le_of_annular_fourier_tail houter p hp u ht] with x hx
  refine hx.trans ((add_le_add (mul_le_mul_of_nonneg_left hu hA)
    (mul_le_mul_of_nonneg_left htnorm hInv)).trans_eq ?_)
  dsimp only [A]
  ring

end FourierBound

/-- The exterior field inherits the sum of the weighted tails of the
    input to synthesis and the synthesized field. -/
theorem memLp_and_eLpNorm_annular_fourier_tail_sub {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] (p : 𝓢(V, ℂ)) (U W : L² F) :
    let tail (u : L² F) (ξ : V) := ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 u) ξ
    MemLp (tail U) 2 volume → MemLp (tail W) 2 volume →
      MemLp (tail (U - W)) 2 volume ∧
        (eLpNorm (tail (U - W)) 2 volume).toReal ≤
          (eLpNorm (tail U) 2 volume).toReal + (eLpNorm (tail W) 2 volume).toReal := by
  intro tail hU hW
  have hmap : (𝓕 (U - W) : L² F) = 𝓕 U - 𝓕 W := (Lp.fourierTransformₗᵢ V F).map_sub U W
  have he : tail (U - W) =ᵐ[volume] tail U - tail W := by
    filter_upwards [Lp.coeFn_sub (𝓕 U) (𝓕 W)] with ξ hξ
    simp only [tail, hmap, hξ, Pi.sub_apply, smul_sub]
  refine ⟨(hU.sub hW).ae_eq he.symm, ?_⟩
  rw [eLpNorm_congr_ae he, ← ENNReal.toReal_add hU.eLpNorm_lt_top.ne hW.eLpNorm_lt_top.ne]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hU.eLpNorm_lt_top.ne, hW.eLpNorm_lt_top.ne⟩)
    (eLpNorm_sub_le hU.aestronglyMeasurable hW.aestronglyMeasurable (by norm_num))

/-- The three exterior stresses have bounds that retain the weighted
    tails of the input and the synthesized field. -/
theorem exists_mixed_stresses_of_annular_fourier_tails
    {K : Set V} (hK : IsCompact K) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ K, p ξ = 0)
    (U W : L² C³) {eU eW : ℝ}
    (hU : MemLp (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 U) ξ) 2 volume)
    (hW : MemLp (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 W) ξ) 2 volume)
    (htU : (eLpNorm (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 U) ξ) 2 volume).toReal ≤ eU)
    (htW : (eLpNorm (fun ξ => ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 W) ξ) 2 volume).toReal ≤ eW) :
    let Z := U - W
    let B := Real.sqrt ((volume : Measure V) K).toReal * SchwartzMap.seminorm ℂ 0 0 p
    ∃ SWZ SZW SZZ : L² ComplexPressureStress,
      (SWZ : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (W x) (Z x)) ∧
      (SZW : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (Z x) (W x)) ∧
      (SZZ : V → ComplexPressureStress) =ᵐ[volume] (fun x => velocityPressureStress (Z x) (Z x)) ∧
      ‖SWZ‖ ≤ (B * ‖W‖ + inverseBesselWeightTwoNorm * eW) * ‖Z‖ ∧
      ‖SZW‖ ≤ (B * ‖W‖ + inverseBesselWeightTwoNorm * eW) * ‖Z‖ ∧
      ‖SZZ‖ ≤ (B * ‖Z‖ + inverseBesselWeightTwoNorm * (eU + eW)) * ‖Z‖ := by
  intro Z B
  obtain ⟨hZ, htailZ⟩ := memLp_and_eLpNorm_annular_fourier_tail_sub p U W hU hW
  have htZ := htailZ.trans (add_le_add htU htW)
  have hB : 0 ≤ B := mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)
  have hC : 0 ≤ inverseBesselWeightTwoNorm := ENNReal.toReal_nonneg
  have hBW : 0 ≤ B * ‖W‖ + inverseBesselWeightTwoNorm * eW :=
    add_nonneg (mul_nonneg hB (norm_nonneg _)) (mul_nonneg hC (ENNReal.toReal_nonneg.trans htW))
  have hBZ : 0 ≤ B * ‖Z‖ + inverseBesselWeightTwoNorm * (eU + eW) :=
    add_nonneg (mul_nonneg hB (norm_nonneg _)) (mul_nonneg hC (ENNReal.toReal_nonneg.trans htZ))
  obtain ⟨SWZ, SZW, hWZ, hZW, hnWZ, hnZW⟩ :=
    exists_velocityPressureStress_of_bounded_factor (Lp.aestronglyMeasurable W) Z hBW
      ((ae_norm_le_of_annular_fourier_tail hK p hp W hW).mono fun _ hx =>
        hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htW hC)))
  obtain ⟨SZZ, _, hZZ, _, hnZZ, _⟩ :=
    exists_velocityPressureStress_of_bounded_factor (Lp.aestronglyMeasurable Z) Z hBZ
      ((ae_norm_le_of_annular_fourier_tail hK p hp Z hZ).mono fun _ hx =>
        hx.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left htZ hC)))
  exact ⟨SWZ, SZW, SZZ, hWZ, hZW, hZZ, hnWZ, hnZW, hnZZ⟩

end NavierStokes
