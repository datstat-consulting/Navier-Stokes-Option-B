import PeriodicCollarParentCenteredAtomDerivatives
import PeriodicCollarParentFourierSize
import PeriodicCollarParentCenteredAnchors

open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The normalized affine frequency read in a sampled input shell. -/
noncomputable def terminalAtomNormalizedFrequency (scale : ℝ) (F : Space ≃L[ℝ] Space)
    (z : GridPhase) : V →L[ℝ] Space :=
  (scale / periodicDyadicScale z.1) • (spatialTranspose F.symm.toContinuousLinearMap).comp chart.toContinuousLinearMap

private theorem norm_terminalAtomNormalizedFrequency_le {scale lo E : ℝ} (hscale : 0 < scale) (hlo : 0 < lo)
    (F : Space ≃L[ℝ] Space) (hF : ‖F.symm.toContinuousLinearMap‖ ≤ E) (z : GridPhase)
    (hz : lo * scale ≤ periodicDyadicScale z.1) :
    ‖terminalAtomNormalizedFrequency scale F z‖ ≤ ‖spatialTranspose‖ * E / lo := by
  have hR := periodicDyadicScale_pos z.1
  have hE := (norm_nonneg _).trans hF
  have hChart : ‖chart.toContinuousLinearMap‖ ≤ 1 := by
    apply chart.toContinuousLinearMap.opNorm_le_bound zero_le_one
    intro y
    rw [one_mul]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro i
    change ‖y i‖ ≤ ‖y‖
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun j _ => sq_nonneg ‖y j‖) (Finset.mem_univ i)
  have hNorm : ‖spatialTranspose F.symm.toContinuousLinearMap‖ ≤ ‖spatialTranspose‖ * E :=
    (spatialTranspose.le_opNorm _).trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  have hRatio : scale / periodicDyadicScale z.1 ≤ lo⁻¹ := by
    rw [le_inv_comm₀ (div_pos hscale hR) hlo, inv_div]
    exact (le_div_iff₀ hscale).mpr hz
  unfold terminalAtomNormalizedFrequency
  rw [norm_smul, Real.norm_of_nonneg (div_nonneg hscale.le hR.le)]
  calc
    _ ≤ (scale / periodicDyadicScale z.1) * (‖spatialTranspose F.symm.toContinuousLinearMap‖ * ‖chart.toContinuousLinearMap‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (div_nonneg hscale.le hR.le)
    _ ≤ lo⁻¹ * ((‖spatialTranspose‖ * E) * 1) :=
      mul_le_mul hRatio (mul_le_mul hNorm hChart (norm_nonneg _) (mul_nonneg (norm_nonneg spatialTranspose) hE))
        (by positivity) (inv_nonneg.mpr hlo.le)
    _ = _ := by ring

/-- The assembled normalized Fourier profile of the actual sampled
    collar, with the phase of the physical chart center removed from each
    Gaussian atom before differentiation. -/
noncomputable def periodicCollarParentNormalizedContinuumFourierProfile
    (scale : ℝ) (F : Space ≃L[ℝ] Space) (center : Space)
    (H : Finset GridPhase) (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) (ξ : V) : ℂ :=
  (↑(scale * Real.sqrt scale) : ℂ) * ∑ z ∈ H, ∑ j : Fin 3, a (Sum.inr z, j) *
    terminalCenteredAtomFourierProfile z (centeredTorusPointLift center (periodicPacketGridPoint z.2.1)) center i j
      (terminalAtomNormalizedFrequency scale F z ξ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- The derivatives of the normalized continuum profile are uniformly
    controlled by scale times the sampled coefficient power's square
    root. Capping the detector fixes that product at the parent scale. -/
theorem exists_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le
    (m : ℕ) {lo hi L E : ℝ} (hlo : 0 < lo) (hhi : 0 < hi) (hL : 0 ≤ L) (hE : 0 ≤ E) :
    ∃ C ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ (F : Space ≃L[ℝ] Space), ‖F.symm.toContinuousLinearMap‖ ≤ E →
      ∀ (H : Finset GridPhase),
      (∀ z ∈ H, 0 ≤ z.1 ∧ lo * scale ≤ periodicDyadicScale z.1 ∧ periodicDyadicScale z.1 ≤ hi * scale) →
      ∀ (center : Space), (∀ z ∈ H, scale * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ L) →
      ∀ (a : OwnershipInputPacketIndex → ℂ) (i : Fin 3) (ξ : V),
      ‖iteratedFDeriv ℝ m (periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i) ξ‖ ≤
        C * scale * Real.sqrt (∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2) := by
  classical
  obtain ⟨A, hA, hAtom⟩ := exists_norm_iteratedFDeriv_terminalCenteredAtomFourierProfile_le m 4 (hi * L)
  obtain ⟨G, hG, hRow⟩ := periodicConvectionCollar_modulation_weighted_sum_le
  obtain ⟨N, hN⟩ := exists_card_bound_periodicDyadicScales_in_relative_window (hi := hi) hlo
  let D := (‖spatialTranspose‖ * E / lo) ^ m
  let B := A * D / Real.sqrt lo
  let C := B * (G * (1 + hi * L) ^ (4 : ℕ))
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C * Real.sqrt N, by positivity, ?_⟩
  intro scale hscale F hF H hH center hCenter a i ξ
  let anchor (z : GridPhase) := centeredTorusPointLift center (periodicPacketGridPoint z.2.1)
  let T := terminalAtomNormalizedFrequency scale F
  let σ (z : GridPhase) := periodicConvectionGridAmplitude z.1
  let R (z : GridPhase) := periodicDyadicScale z.1
  let μ (z : GridPhase) := σ z / (1 + frequencyMagnitude z.2.2 / R z) ^ (4 : ℕ)
  let amp := scale * Real.sqrt scale
  have hamp : 0 ≤ amp := by dsimp only [amp]; positivity
  let f (z : GridPhase) (j : Fin 3) := terminalCenteredAtomFourierProfile z (anchor z) center i j
  have hf (z : GridPhase) (j : Fin 3) : ContDiff ℝ ∞ (f z j) := contDiff_terminalCenteredAtomFourierProfile _ _ _ _ _
  let g (z : GridPhase) (j : Fin 3) := f z j ∘ T z
  have hg (z : GridPhase) (j : Fin 3) : ContDiff ℝ ∞ (g z j) := (hf z j).comp (T z).contDiff
  have hLocal (z : GridPhase) (hz : z ∈ H) : R z * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ hi * L := by
    refine (mul_le_mul_of_nonneg_right (hH z hz).2.2 (norm_nonneg _)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCenter z hz) hhi.le
  have hDeriv (z : GridPhase) (hz : z ∈ H) (j : Fin 3) :
      amp * ‖iteratedFDeriv ℝ m (g z j) ξ‖ ≤ (B * scale) * μ z := by
    have hShift : R z * ‖anchor z - center‖ ≤ hi * L := by
      simpa only [anchor, norm_centeredTorusPointLift_sub_center] using hLocal z hz
    have hr := periodicDyadicScale_pos z.1
    have hCld := hAtom z (anchor z) center i j (T z ξ) hShift
    have hμ : 0 ≤ μ z := by dsimp only [μ]; positivity [periodicConvectionGridAmplitude_nonneg z.1,
      frequencyMagnitude_nonneg z.2.2]
    have hT := norm_terminalAtomNormalizedFrequency_le hscale hlo F hF z (hH z hz).2.1
    have hComp : ‖iteratedFDeriv ℝ m (g z j) ξ‖ ≤ ‖iteratedFDeriv ℝ m (f z j) (T z ξ)‖ * D := by
      rw [show g z j = f z j ∘ T z from rfl, (T z).iteratedFDeriv_comp_right (hf z j) ξ (i := m)
        (by exact_mod_cast le_top)]
      have hh := (iteratedFDeriv ℝ m (f z j) (T z ξ)).norm_compContinuousLinearMap_le (fun _ : Fin m => T z)
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hT _) (norm_nonneg _))
    have hAmp : amp / Real.sqrt (R z) ≤ scale / Real.sqrt lo := by
      have hs := Real.sqrt_le_sqrt (hH z hz).2.1
      rw [Real.sqrt_mul hlo.le] at hs
      refine (div_le_div_of_nonneg_left hamp (by positivity) hs).trans_eq ?_
      dsimp only [amp]
      field_simp [(Real.sqrt_pos.mpr hscale).ne', (Real.sqrt_pos.mpr hlo).ne']
    refine (mul_le_mul_of_nonneg_left (hComp.trans (mul_le_mul_of_nonneg_right hCld hD)) hamp).trans ?_
    calc
      _ = (amp / Real.sqrt (R z)) * (A * D * μ z) := by
        change amp * (A * σ z / (Real.sqrt (R z) * (1 + frequencyMagnitude z.2.2 / R z) ^ (4 : ℕ)) * D) = _
        simp only [μ, div_eq_mul_inv, mul_inv_rev]; ring
      _ ≤ (scale / Real.sqrt lo) * (A * D * μ z) := mul_le_mul_of_nonneg_right hAmp (by positivity)
      _ = _ := by dsimp only [B]; ring
  let S := H.image Sigma.fst
  let P (k : ℤ) := periodicDiscreteConvectionShellLabels H k
  let Pow (k : ℤ) := ∑ z ∈ P k, ∑ j : Fin 3, ‖a (Sum.inr (⟨k, z⟩ : GridPhase), j)‖ ^ 2
  have hPow (k : ℤ) : 0 ≤ Pow k := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hPower : (∑ k ∈ S, Pow k) = ∑ z ∈ H, ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2 :=
    (sum_periodicDiscreteConvection_by_shell H (fun z => ∑ j : Fin 3, ‖a (Sum.inr z, j)‖ ^ 2)).symm
  have hCount : S.card ≤ N := hN hscale S (fun _ hk => by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hk
    exact (hH z hz).2)
  let W (z : GridPhase) (j : Fin 3) := (↑amp : ℂ) • a (Sum.inr z, j) • g z j
  have hW (z : GridPhase) (j : Fin 3) : ContDiff ℝ ∞ (W z j) := by
    change ContDiff ℝ ∞ ((↑amp : ℂ) • a (Sum.inr z, j) • g z j)
    exact ((hg z j).const_smul (a (Sum.inr z, j))).const_smul (↑amp : ℂ)
  have hWS (z : GridPhase) (j : Fin 3) : ContDiff ℝ (m : WithTop ℕ∞) (W z j) :=
    (hW z j).of_le (by exact_mod_cast le_top)
  have hAtomDeriv (z : GridPhase) (hz : z ∈ H) (j : Fin 3) :
      ‖iteratedFDeriv ℝ m (W z j) ξ‖ ≤ (B * scale) * (‖a (Sum.inr z, j)‖ * μ z) := by
    have hg' := ((hg z j).of_le (show (m : WithTop ℕ∞) ≤ ∞ from by exact_mod_cast le_top)).contDiffAt (x := ξ)
    have hFirst : iteratedFDeriv ℝ m (W z j) ξ = (↑amp : ℂ) • iteratedFDeriv ℝ m (a (Sum.inr z, j) • g z j) ξ :=
      iteratedFDeriv_const_smul_apply (hg'.const_smul (a (Sum.inr z, j)))
    have hSecond : iteratedFDeriv ℝ m (a (Sum.inr z, j) • g z j) ξ =
        a (Sum.inr z, j) • iteratedFDeriv ℝ m (g z j) ξ := iteratedFDeriv_const_smul_apply hg'
    rw [hFirst, hSecond, norm_smul,
      norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hamp, mul_left_comm amp]
    exact (mul_le_mul_of_nonneg_left (hDeriv z hz j) (norm_nonneg _)).trans_eq (by ring)
  have hEq : periodicCollarParentNormalizedContinuumFourierProfile scale F center H a i = fun ξ =>
      ∑ z ∈ H, ∑ j : Fin 3, W z j ξ := by
    funext v
    simp only [periodicCollarParentNormalizedContinuumFourierProfile, W, g, f, Function.comp_apply, Pi.smul_apply,
      smul_eq_mul, Finset.mul_sum]
    rfl
  rw [hEq, iteratedFDeriv_sum (fun z _ => ContDiff.sum fun j _ => hWS z j)]
  simp only [Finset.sum_apply]
  refine (norm_sum_le _ _).trans ?_
  have hSum (z : GridPhase) (hz : z ∈ H) :
      ‖iteratedFDeriv ℝ m (fun ξ => ∑ j : Fin 3, W z j ξ) ξ‖ ≤
        ∑ j : Fin 3, (B * scale) * (‖a (Sum.inr z, j)‖ * μ z) := by
    rw [iteratedFDeriv_sum (fun j _ => hWS z j)]
    simp only [Finset.sum_apply]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hAtomDeriv z hz j)
  refine (Finset.sum_le_sum (fun z hz => hSum z hz)).trans ?_
  rw [sum_periodicDiscreteConvection_by_shell H]
  have hPerShell (k : ℤ) (hk : k ∈ S) :
      (∑ z ∈ P k, ∑ j : Fin 3, (B * scale) * (‖a (Sum.inr (⟨k, z⟩ : GridPhase), j)‖ * μ ⟨k, z⟩)) ≤
        (C * scale) * Real.sqrt (Pow k) := by
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hk
    have hh := hRow (hH z₀ hz₀).1 (torusPoint center) (P z₀.1) (mul_nonneg hhi.le hL)
      (fun z hz => hLocal ⟨z₀.1, z⟩ ((mem_periodicDiscreteConvectionShellLabels H _ _).mp hz))
      (fun z j => a (Sum.inr (⟨z₀.1, z⟩ : GridPhase), j))
    calc
      _ = (B * scale) * (∑ z ∈ P z₀.1, ∑ j : Fin 3, ‖a (Sum.inr (⟨z₀.1, z⟩ : GridPhase), j)‖ * μ ⟨z₀.1, z⟩) := by
        simp only [Finset.mul_sum]
      _ ≤ (B * scale) * (G * (1 + hi * L) ^ (4 : ℕ) * Real.sqrt (Pow z₀.1)) := mul_le_mul_of_nonneg_left hh (by positivity)
      _ = _ := by dsimp only [C]; ring
  calc
    _ ≤ ∑ k ∈ S, (C * scale) * Real.sqrt (Pow k) := Finset.sum_le_sum fun k hk => hPerShell k hk
    _ = (C * scale) * ∑ k ∈ S, (1 : ℝ) * Real.sqrt (Pow k) := by simp only [Finset.mul_sum, one_mul]
    _ ≤ (C * scale) * (Real.sqrt N * Real.sqrt (∑ k ∈ S, Pow k)) := by
      have hh := Real.sum_mul_le_sqrt_mul_sqrt S (fun _ => (1 : ℝ)) (fun k => Real.sqrt (Pow k))
      simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, Real.sq_sqrt (hPow _)] at hh
      exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_right
        (Real.sqrt_le_sqrt (by exact_mod_cast hCount)) (Real.sqrt_nonneg _))) (by positivity)
    _ = _ := by rw [hPower]; ring

#print axioms exists_norm_iteratedFDeriv_periodicCollarParentNormalizedContinuumFourierProfile_le

end NavierStokes
