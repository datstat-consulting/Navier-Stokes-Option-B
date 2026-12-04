import AffineAnnularEnergyTest
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

/-- A compact spatial cutoff of a compact-band packet has a Schwartz representative. -/
theorem exists_schwartz_schwartzCutoffL2_of_packetFourierBand {K : Set V} (hK : IsCompact K)
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) {u : Packet}
    (hu : u ∈ packetFourierBand K) : ∃ f : 𝓢(V, C³), f.toLp 2 vol = schwartzCutoffL2 χ u := by
  obtain ⟨w, hw, hwEq⟩ := packetFourierBand_compact_exists_smoothRepresentative hK hu
  let g := (χ : V → ℂ) • w
  have hg : ContDiff ℝ ∞ g := by
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)
    have hχDiff : ContDiff ℝ ∞ (χ : V → ℂ) := χ.smooth ⊤
    have hew : ContDiff ℝ ∞ (fun x => e (w x)) := e.toContinuousLinearMap.contDiff.comp hw
    have hprod : ContDiff ℝ ∞ (fun x => fun i => χ x * e (w x) i) :=
      contDiff_pi.mpr fun i => hχDiff.mul (contDiff_pi.mp hew i)
    have heq : g = fun x => e.symm (fun i => χ x * e (w x) i) := by
      funext x
      apply e.injective
      rw [e.apply_symm_apply]
      rfl
    rw [heq]
    exact e.symm.toContinuousLinearMap.contDiff.comp hprod
  have hgCompact : HasCompactSupport g := hχ.smul_right
  let f : 𝓢(V, C³) := hgCompact.toSchwartzMap hg
  refine ⟨f, Lp.ext ?_⟩
  filter_upwards [f.coeFn_toLp 2 vol, coeFn_schwartzCutoffL2 χ u, hwEq] with x hx hcut hwx
  change f.toLp 2 vol x = f x at hx
  change schwartzCutoffL2 χ u x = χ x • u x at hcut
  rw [hx, hcut, ← hwx]
  rfl

/-- The same localized velocity supplies the raw and both positive Sobolev
coordinates for the linear momentum commutator. The constants are chosen
before the active window and the spatial cutoff radius. -/
theorem exists_localizedBandMomentumInputCoordinates {K : Set V} (hK : IsCompact K)
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) :
    ∃ C₁ ≥ (0 : ℝ), ∃ C₂ ≥ (0 : ℝ), ∀ R (hR : 1 ≤ R),
      ∃ L₁ L₂ : Packet →L[ℝ] Packet,
      let χR := dilatedSpatialCutoff χ R (zero_lt_one.trans_le hR).ne'
      ∀ {μ : Measure ℝ} {J : Set ℝ} (v : ℝ → Packet) {E : ℝ},
        AEStronglyMeasurable v (μ.restrict J) →
        (∀ᵐ t ∂μ.restrict J, v t ∈ packetFourierBand K) →
        (∀ᵐ t ∂μ.restrict J, ‖v t‖ ≤ E) →
        let u (t : ℝ) := schwartzCutoffL2 χR (v t)
        let z₁ (t : ℝ) := L₁ (v t)
        let z₂ (t : ℝ) := L₂ (v t)
        AEStronglyMeasurable u (μ.restrict J) ∧ AEStronglyMeasurable z₁ (μ.restrict J) ∧
        AEStronglyMeasurable z₂ (μ.restrict J) ∧
        (∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ SchwartzMap.seminorm ℂ 0 0 χ * E ∧
          ‖z₁ t‖ ≤ C₁ * E ∧ ‖z₂ t‖ ≤ C₂ * E) ∧
        (∀ᵐ t ∂μ.restrict J, RepresentsFourierSobolev 1 (u t) (z₁ t) ∧
          RepresentsFourierSobolev 2 (u t) (z₂ t)) ∧
        ∃ f : ℝ → 𝓢(V, C³), ∀ᵐ t ∂μ.restrict J, (f t).toLp 2 vol = u t := by
  obtain ⟨C₁, hC₁, hL₁⟩ := @exists_spatiallyLocalizedBand_fourierSobolevOperator
    C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK χ 1 zero_le_one
  obtain ⟨C₂, hC₂, hL₂⟩ := @exists_spatiallyLocalizedBand_fourierSobolevOperator
    C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) K hK χ 2 (by norm_num)
  refine ⟨C₁, hC₁, C₂, hC₂, fun R hR => ?_⟩
  obtain ⟨L₁, hL₁norm, hL₁rep⟩ := hL₁ R hR
  obtain ⟨L₂, hL₂norm, hL₂rep⟩ := hL₂ R hR
  refine ⟨L₁, L₂, ?_⟩
  intro χR μ J v E hv hBand hCap u z₁ z₂
  have hχR : HasCompactSupport (χR : V → ℂ) := by
    let D := (Units.mk0 R (zero_lt_one.trans_le hR).ne')⁻¹ • ContinuousLinearEquiv.refl ℝ V
    have h := hχ.comp_homeomorph D.toHomeomorph
    simpa only [χR, dilatedSpatialCutoff, SchwartzMap.compCLMOfContinuousLinearEquiv_apply, D] using h
  have hχ₀ : 0 ≤ SchwartzMap.seminorm ℂ 0 0 χ := apply_nonneg _ _
  refine ⟨(schwartzCutoffL2CLM χR).continuous.comp_aestronglyMeasurable hv,
    L₁.continuous.comp_aestronglyMeasurable hv, L₂.continuous.comp_aestronglyMeasurable hv, ?_, ?_, ?_⟩
  · filter_upwards [hCap] with t ht
    exact ⟨(norm_dilatedSpatialCutoffL2_le χ R (zero_lt_one.trans_le hR).ne' (v t)).trans
        (mul_le_mul_of_nonneg_left ht hχ₀),
      (L₁.le_of_opNorm_le hL₁norm (v t)).trans (mul_le_mul_of_nonneg_left ht hC₁),
      (L₂.le_of_opNorm_le hL₂norm (v t)).trans (mul_le_mul_of_nonneg_left ht hC₂)⟩
  · filter_upwards [hBand] with t ht
    exact ⟨hL₁rep (v t) ht, hL₂rep (v t) ht⟩
  · classical
    let f (t : ℝ) : 𝓢(V, C³) := if ht : ∃ w : 𝓢(V, C³), w.toLp 2 vol = u t then ht.choose else 0
    refine ⟨f, ?_⟩
    filter_upwards [hBand] with t ht
    have h : ∃ w : 𝓢(V, C³), w.toLp 2 vol = u t := exists_schwartz_schwartzCutoffL2_of_packetFourierBand hK χR hχR ht
    simpa only [f, dif_pos h] using h.choose_spec

end NavierStokes
