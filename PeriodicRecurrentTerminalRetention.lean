import PeriodicFloorMaskRetention
import PeriodicRecurrentHullFloor

/-!
# Terminal retention for the recurrent static hull

The terminal Fourier section supplies the detector. A complete shell cover
above the chosen floor allows the paired soft union to retain the detector
before the hull is extended. Self-adjointness transfers this control to the
quadratic form of the full padded Fourier section.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector

private noncomputable def meanZeroTerminalSection (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (w : Space → Space) (i : Fin 3) : PeriodicMeanZeroL2 :=
  ⟨periodicModeSynthesis E (fun n => velocityFourierCoeff w n i),
    (mem_periodicMeanZero _).mpr (by rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])⟩

private theorem inner_terminalSection_padded (S E : Finset WaveVector) (hSE : S ⊆ E)
    (hS₀ : (0 : WaveVector) ∉ S) (hE₀ : (0 : WaveVector) ∉ E) (w : Space → Space) (i : Fin 3) :
    ⟪meanZeroTerminalSection S hS₀ w i, meanZeroTerminalSection E hE₀ w i⟫_ℂ =
      ⟪meanZeroTerminalSection S hS₀ w i, meanZeroTerminalSection S hS₀ w i⟫_ℂ := by
  let c (n : WaveVector) := velocityFourierCoeff w n i
  change ⟪(∑ n ∈ S, c n • UnitAddTorus.mFourierBasis n), periodicModeSynthesis E c⟫_ℂ =
    ⟪(∑ n ∈ S, c n • UnitAddTorus.mFourierBasis n), periodicModeSynthesis S c⟫_ℂ
  simp only [sum_inner, inner_smul_left, ← mFourierCoeff_eq_inner_basis]
  apply Finset.sum_congr rfl
  intro n hn
  rw [mFourierCoeff_periodicModeSynthesis, mFourierCoeff_periodicModeSynthesis, if_pos (hSE hn), if_pos hn]

private theorem sum_terminalSection_norm_sq (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (w : Space → Space) :
    ∑ i : Fin 3, ‖meanZeroTerminalSection E hE₀ w i‖ ^ 2 = ∑ n ∈ E, velocityModeEnergy w n := by
  calc
    _ = ∑ i : Fin 3, ∑ n ∈ E, ‖velocityFourierCoeff w n i‖ ^ 2 :=
      Finset.sum_congr rfl (fun i _ => norm_sq_periodicModeSynthesis _ _)
    _ = _ := Finset.sum_comm

private theorem norm_terminalSection_le_cellEnergy {w : Space → Space}
    (hw : Continuous w) (hper : PeriodicField w) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (i : Fin 3) : ‖meanZeroTerminalSection E hE₀ w i‖ ≤ Real.sqrt (cellEnergy 0 w) := by
  apply Real.le_sqrt_of_sq_le
  calc
    _ ≤ ∑ j : Fin 3, ‖meanZeroTerminalSection E hE₀ w j‖ ^ 2 :=
      Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    _ = ∑ n ∈ E, velocityModeEnergy w n := sum_terminalSection_norm_sq E hE₀ w
    _ ≤ _ := ((velocityModeEnergy_hasSum hw hper 0).summable.sum_le_tsum E
      (fun n _ => velocityModeEnergy_nonneg w n)).trans_eq (velocityModeEnergy_hasSum hw hper 0).tsum_eq

private theorem periodicDyadicAmbientAntiWick_eq_frame_antiWick
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (f : PeriodicMeanZeroL2) :
    periodicDyadicAmbientAntiWick a ha ha₁ f =
      (@antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
        periodicDyadicGaussianIsometry a ha ha₁ f : PeriodicSignalL2) :=
  periodicAmbientAntiWick_apply_meanZero
    (fun k => periodicGaussianWindow (periodicDyadicScale k)) periodicDyadicBandModes periodicDyadicBand
    (fun k => lintegral_sq_periodicGaussianWindow (periodicDyadicScale_pos k))
    (fun _ h => tsum_periodicDyadicBandWeight_eq_one h) a ha ha₁ f

private theorem retained_mask_quadratic_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Q : H →L[ℂ] H) (hQ : Q.adjoint = Q) (g f : Fin 3 → H)
    (hpair : ∀ i, ⟪g i, f i⟫_ℂ = ⟪g i, g i⟫_ℂ)
    {B : ℝ} (hB : ∀ i, ‖f i‖ ≤ B)
    (hquad : ∀ i, ‖Q (f i)‖ ^ 2 ≤ (⟪Q (f i), f i⟫_ℂ).re)
    {τ scale η : ℝ} (hτ : 0 < τ) (hscale : 0 < scale) (hη : 0 ≤ η)
    (hcharge : τ ≤ scale * ∑ i : Fin 3, ‖g i‖ ^ 2)
    (herr : 3 * η * B ≤ τ / (2 * scale)) (hdef : ∀ i, ‖g i - Q (g i)‖ ≤ η) :
    τ / 4 ≤ scale * ∑ i : Fin 3, (⟪Q (f i), f i⟫_ℂ).re := by
  let G := ∑ i : Fin 3, ‖g i‖ ^ 2
  let Z := ∑ i : Fin 3, ‖Q (f i)‖ ^ 2
  have hG : τ / scale ≤ G := (div_le_iff₀ hscale).mpr (by rw [mul_comm]; exact hcharge)
  have hGpos : 0 < G := (div_pos hτ hscale).trans_le hG
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm (i : Fin 3) : ‖g i‖ ^ 2 ≤ ‖g i‖ * ‖Q (f i)‖ + η * B := by
    have hp : ⟪g i, Q (f i)⟫_ℂ = ⟪Q (g i), f i⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, hQ]
    have hs : ⟪g i, f i⟫_ℂ = ⟪g i, Q (f i)⟫_ℂ + ⟪g i - Q (g i), f i⟫_ℂ := by
      rw [hp, inner_sub_left]
      ring
    calc
      _ = (⟪g i, g i⟫_ℂ).re := by
        rw [inner_self_eq_norm_sq_to_K]
        change _ = (((‖g i‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
      _ = (⟪g i, f i⟫_ℂ).re := congrArg Complex.re (hpair i).symm
      _ = (⟪g i, Q (f i)⟫_ℂ).re + (⟪g i - Q (g i), f i⟫_ℂ).re := by rw [hs, Complex.add_re]
      _ ≤ ‖g i‖ * ‖Q (f i)‖ + η * B := add_le_add
        ((Complex.re_le_norm _).trans (norm_inner_le_norm _ _))
        (((Complex.re_le_norm _).trans (norm_inner_le_norm _ _)).trans
          (mul_le_mul (hdef i) (hB i) (norm_nonneg _) hη))
  have hcs : (∑ i : Fin 3, ‖g i‖ * ‖Q (f i)‖) ≤ Real.sqrt G * Real.sqrt Z := by
    rw [← Real.sqrt_mul hGpos.le]
    exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i : Fin 3 => ‖g i‖) (fun i : Fin 3 => ‖Q (f i)‖))
  have hsum : G ≤ Real.sqrt G * Real.sqrt Z + 3 * η * B := by
    calc
      _ ≤ ∑ i : Fin 3, (‖g i‖ * ‖Q (f i)‖ + η * B) :=
        Finset.sum_le_sum fun i _ => hterm i
      _ ≤ _ := by rw [Finset.sum_add_distrib]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat, mul_assoc]; exact add_le_add hcs le_rfl
  have half : G / 2 ≤ Real.sqrt G * Real.sqrt Z := by
    have hr : τ / (2 * scale) ≤ G / 2 := by rw [mul_comm 2 scale, ← div_div]; linarith only [hG]
    linarith only [hsum, herr.trans hr]
  have hroot : Real.sqrt G / 2 ≤ Real.sqrt Z := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 hGpos)
    calc
      _ = G / 2 := by rw [div_mul_eq_mul_div, ← sq, Real.sq_sqrt hGpos.le]
      _ ≤ _ := by simpa only [mul_comm (Real.sqrt Z)] using half
  have hGZ : G / 4 ≤ Z := by
    have he := pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hroot 2
    rw [div_pow, Real.sq_sqrt hGpos.le, Real.sq_sqrt hZ, show (2 : ℝ) ^ 2 = 4 by norm_num] at he
    exact he
  calc
    _ ≤ scale * (G / 4) := by
      have h := (div_le_iff₀ hscale).mp hG
      linarith only [h, show scale * (G / 4) = (G * scale) / 4 by ring]
    _ ≤ scale * Z := mul_le_mul_of_nonneg_left hGZ hscale.le
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hquad i) hscale.le

set_option maxHeartbeats 650000 in
private theorem terminalMaskEnergy_ge_of_detector_deficit {w : Space → Space}
    (hw : Continuous w) (hper : PeriodicField w) (S E : Finset WaveVector) (hSE : S ⊆ E)
    (hS₀ : (0 : WaveVector) ∉ S) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₀ : ∀ z, 0 ≤ a z) (ha₁ : ∀ z, |a z| ≤ 1)
    {τ scale η : ℝ} (hτ : 0 < τ) (hscale : 0 < scale) (hη : 0 ≤ η)
    (hcharge : τ ≤ scale * ∑ n ∈ S, velocityModeEnergy w n)
    (herr : 3 * η * Real.sqrt (cellEnergy 0 w) ≤ τ / (2 * scale))
    (hretain : ∀ i : Fin 3,
      ∫ z, (1 - a z) ^ 2 * ‖periodicDyadicGaussianIsometry (meanZeroTerminalSection S hS₀ w i) z‖ ^ 2
        ∂periodicMultiscaleMeasure ≤ η ^ 2) :
    τ / 4 ≤ scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁
      (periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)),
      periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)⟫_ℂ).re := by
  let g (i : Fin 3) := meanZeroTerminalSection S hS₀ w i
  let f (i : Fin 3) := meanZeroTerminalSection E hE₀ w i
  let V := periodicDyadicGaussianIsometry
  let Q := @antiWick PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁
  let Qstar := @ContinuousLinearMap.adjoint ℂ PeriodicMeanZeroL2 PeriodicMeanZeroL2 _ _ _ _ _
    periodicMeanZeroComplete periodicMeanZeroComplete Q
  have hQ : Qstar = Q := @antiWick_adjoint_eq PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁
  have hdef (i : Fin 3) : ‖g i - Q (g i)‖ ≤ η := by
    apply le_of_pow_le_pow_left₀ (by decide : (2 : ℕ) ≠ 0) hη
    have h := @norm_sq_antiWick_sub_apply_le PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      V (a := a) (b := fun _ => 1) ha measurable_const ha₁ (fun _ => by norm_num) (g i)
    rw [@antiWick_one PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V] at h
    change ‖g i - Q (g i)‖ ^ 2 ≤ _ at h
    exact h.trans (hretain i)
  have hquad (i : Fin 3) : ‖Q (f i)‖ ^ 2 ≤ (⟪Q (f i), f i⟫_ℂ).re :=
    @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _ V a ha ha₁ ha₀ (f i)
  have hG : τ ≤ scale * ∑ i : Fin 3, ‖g i‖ ^ 2 := by
    rw [show (∑ i : Fin 3, ‖g i‖ ^ 2) = _ from sum_terminalSection_norm_sq S hS₀ w]
    exact hcharge
  have hbound : τ / 4 ≤ scale * ∑ i : Fin 3, (⟪Q (f i), f i⟫_ℂ).re :=
    @retained_mask_quadratic_bound PeriodicMeanZeroL2 _ _ periodicMeanZeroComplete Q hQ g f
      (inner_terminalSection_padded S E hSE hS₀ hE₀ w) _ (norm_terminalSection_le_cellEnergy hw hper E hE₀)
      hquad τ scale η hτ hscale hη hG herr hdef
  refine hbound.trans_eq (congrArg (scale * ·) (Finset.sum_congr rfl fun i _ => ?_))
  change (⟪(Q (f i) : PeriodicSignalL2), (f i : PeriodicSignalL2)⟫_ℂ).re =
    (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), (f i : PeriodicSignalL2)⟫_ℂ).re
  rw [periodicDyadicAmbientAntiWick_eq_frame_antiWick a ha ha₁ (f i)]

set_option maxHeartbeats 650000 in
/-- On a complete cover, choose one amplitude that retains terminal Fourier
    energy through subsequent padding and enlargement of the hull. -/
theorem exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover {w : Space → Space}
    (hw : Continuous w) (hper : PeriodicField w) (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    {scale τ : ℝ} (hscale : 0 < scale) (hτ : 0 < τ) (hcharge : τ ≤ scale * ∑ n ∈ S, velocityModeEnergy w n)
    (K : Finset ℤ) (hcover : ∀ n ∈ S, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) :
    ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
        (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∀ (K' : Finset ℤ), K ⊆ K' →
        ∀ (H' : ℤ → Finset ι), (∀ k ∈ K, H k ⊆ H' k) →
        ∀ hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j),
        ∀ (A' : ℝ) (hA' : A ≤ A') (E : Finset WaveVector), S ⊆ E → (0 : WaveVector) ∉ E →
        let a := periodicPairedSoftUnionMask K' H' ρ A' L
        let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
        let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA.trans hA')
        let f (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
        τ / 4 ≤ scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re := by
  intro ι H ρ L hρ hH
  let η := τ / (6 * scale * (Real.sqrt (cellEnergy 0 w) + 1))
  have hη : 0 < η := by dsimp only [η]; positivity
  have herr : 3 * η * Real.sqrt (cellEnergy 0 w) ≤ τ / (2 * scale) := by
    have hd : 0 < 6 * scale * (Real.sqrt (cellEnergy 0 w) + 1) := by positivity
    dsimp only [η]
    apply (le_div_iff₀ (mul_pos (by norm_num) hscale)).mpr
    rw [show 3 * (τ / (6 * scale * (Real.sqrt (cellEnergy 0 w) + 1))) * Real.sqrt (cellEnergy 0 w) *
        (2 * scale) = τ * (Real.sqrt (cellEnergy 0 w) / (Real.sqrt (cellEnergy 0 w) + 1)) by
      field_simp [hd.ne', hscale.ne', (show 0 < Real.sqrt (cellEnergy 0 w) + 1 by positivity).ne']; ring]
    exact mul_le_of_le_one_right hτ.le ((div_le_one (by positivity)).mpr (le_add_of_nonneg_right zero_le_one))
  let g (i : Fin 3) := periodicDyadicGaussianIsometry (meanZeroTerminalSection S hS₀ w i)
  have hg (i : Fin 3) (_ : i ∈ Finset.univ) : ∀ᵐ z ∂periodicMultiscaleMeasure, z.1 ∉ K → g i z = 0 :=
    periodicDyadicGaussianIsometry_ae_eq_zero_off_cover K S hS₀ hcover (fun n => velocityFourierCoeff w n i)
  obtain ⟨A, hA, hretain⟩ := exists_pairedSoftUnion_amplitude_for_finite_supported_coefficients K H ρ L hρ hH
    Finset.univ g hg (ε := η ^ 2) (sq_pos_of_pos hη)
  refine ⟨A, hA, ?_⟩
  intro K' hKK H' hHH hρ' A' hA' E hSE hE₀ a ha ha₁ f
  exact terminalMaskEnergy_ge_of_detector_deficit hw hper S E hSE hS₀ hE₀ a ha
    (fun z => (periodicPairedSoftUnionMask_bounds K' H' ρ (L := L) (hA.trans hA') z).1)
    ha₁ hτ hscale hη.le hcharge herr
    (fun i => hretain K' hKK H' hHH hρ' A' hA' i (Finset.mem_univ i))

/-- A terminal Fourier section above the floor has a complete shell cover.
    Its static paired mask and every enlargement retain a quarter of the
    normalized detector energy. -/
theorem exists_pairedSoftUnion_retains_terminal_fourier_support {w : Space → Space}
    (hw : Continuous w) (hper : PeriodicField w) (S : Finset WaveVector) (hS₀ : (0 : WaveVector) ∉ S)
    {M scale τ : ℝ} (hscale : 0 < scale) (hτ : 0 < τ) (hS : ∀ n ∈ S, 4 * M ≤ frequencyMagnitude n)
    (hcharge : τ ≤ scale * ∑ n ∈ S, velocityModeEnergy w n) :
    ∃ K : Finset ℤ, (∀ k ∈ K, M ≤ periodicDyadicScale k) ∧
      (∀ n ∈ S, ∀ k, n ∈ periodicDyadicBandModes k → k ∈ K) ∧
      ∀ {ι : Type*} (H : ℤ → Finset ι) (ρ : ℤ → ι → PacketPoint → ℝ) (L : ℝ),
        (∀ k ∈ K, ∀ j ∈ H k, Measurable (ρ k j)) → (∀ k ∈ K, (H k).Nonempty) →
        ∃ A : ℝ, ∃ hA : 0 ≤ A, ∀ (K' : Finset ℤ), K ⊆ K' →
        ∀ (H' : ℤ → Finset ι), (∀ k ∈ K, H k ⊆ H' k) →
        ∀ hρ' : ∀ k ∈ K', ∀ j ∈ H' k, Measurable (ρ k j),
        ∀ (A' : ℝ) (hA' : A ≤ A') (E : Finset WaveVector), S ⊆ E → (0 : WaveVector) ∉ E →
        let a := periodicPairedSoftUnionMask K' H' ρ A' L
        let ha := periodicPairedSoftUnionMask_measurable K' H' ρ A' L hρ'
        let ha₁ := periodicPairedSoftUnionMask_abs_le_one K' H' ρ (L := L) (hA.trans hA')
        let f (i : Fin 3) := periodicModeSynthesis E (fun n => velocityFourierCoeff w n i)
        τ / 4 ≤ scale * ∑ i : Fin 3, (⟪periodicDyadicAmbientAntiWick a ha ha₁ (f i), f i⟫_ℂ).re := by
  obtain ⟨K, hK, hcover⟩ := exists_periodicDyadicScaleCover_above_floor S M hS
  exact ⟨K, hK, hcover,
    exists_pairedSoftUnion_retains_terminal_fourier_support_on_cover hw hper S hS₀ hscale hτ hcharge K hcover⟩

end NavierStokes
