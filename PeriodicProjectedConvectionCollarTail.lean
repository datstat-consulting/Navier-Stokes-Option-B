import PeriodicConvectionAnalysisBoxCollarTail
import PeriodicAffineHighReceiverEnergy

open MeasureTheory Set

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

private theorem sum_sqrt_component_le (B : Fin 3 → ℝ) (hB : ∀ i, 0 ≤ B i) :
    (∑ i, Real.sqrt (B i)) ≤ Real.sqrt 3 * Real.sqrt (∑ i, B i) := by
  have hsq (i : Fin 3) : Real.sqrt (B i) ^ 2 = B i := Real.sq_sqrt (hB i)
  simpa [hsq] using Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin 3))
    (fun _ => (1 : ℝ)) (fun i => Real.sqrt (B i))

/-- An input frequency floor bounds the summed shell norms of the actual
    projected section in terms of its original Fourier gradient energy. -/
theorem periodicDyadicConvectionShellNormSum_projected_input_le
    (S : Finset ℕ) (D : Finset WaveVector) (hD₀ : (0 : WaveVector) ∉ D)
    (c : WaveVector → ComplexVelocity) (cut : ℕ)
    (hFloor : ∀ n ∈ D, c n ≠ 0 → 4 * (2 : ℝ) ^ cut ≤ frequencyMagnitude n) :
    periodicDyadicConvectionShellNormSum S (periodicSolenoidalSectionSignal D hD₀ c) (fun _ => 1) ≤
      (2 * Real.sqrt 3) * ((2 : ℝ) ^ cut)⁻¹ *
        Real.sqrt (∑ n ∈ D, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) := by
  let v (n : WaveVector) (i : Fin 3) := lerayMode n (c n) i
  let B (i : Fin 3) := ∑ n ∈ D, (frequencyMagnitude n * ‖v n i‖) ^ 2
  let q := ((2 : ℝ) ^ cut)⁻¹
  have hB (i : Fin 3) : 0 ≤ B i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hTotal : (∑ i, B i) ≤ ∑ n ∈ D, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2 := by
    dsimp only [B]
    rw [Finset.sum_comm]
    apply Finset.sum_le_sum
    intro n _
    simp only [v, mul_pow, ← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_sq_norm_lerayMode_le n (c n)) (sq_nonneg _)
  calc
    _ ≤ ∑ i : Fin 3, (2 * q) * Real.sqrt (B i) := by
      simp only [periodicDyadicConvectionShellNormSum, one_mul]
      apply Finset.sum_le_sum
      intro i _
      exact sum_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_lower S D (fun n => v n i) cut
        (fun n hn hne => hFloor n hn (fun hzero => hne (by simp [v, hzero])))
    _ = (2 * q) * ∑ i, Real.sqrt (B i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * q) * (Real.sqrt 3 * Real.sqrt (∑ i, B i)) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_component_le B hB) (by dsimp only [q]; positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hTotal) (show 0 ≤ 2 * q * Real.sqrt 3 by
        dsimp only [q]; positivity)
      convert h using 1 <;> dsimp only [q] <;> ring

/-- An output frequency cap gives the `P² * sqrt P` weighted bound in
    terms of the energy of the projected section itself. -/
theorem periodicDyadicConvectionShellNormSum_projected_output_le
    (S : Finset ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) (c : WaveVector → ComplexVelocity)
    {P : ℝ} (hP : 0 ≤ P) (hCap : ∀ n ∈ E, frequencyMagnitude n ≤ P) :
    periodicDyadicConvectionShellNormSum S (periodicSolenoidalSectionSignal E hE₀ c)
      periodicDyadicConvectionOutputWeight ≤ (2 * Real.sqrt 3) * (P ^ 2 * Real.sqrt P) *
        Real.sqrt (∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ c i‖ ^ 2) := by
  let B (i : Fin 3) := ‖periodicSolenoidalSectionSignal E hE₀ c i‖ ^ 2
  have hB (i : Fin 3) : 0 ≤ B i := sq_nonneg _
  calc
    _ ≤ ∑ i : Fin 3, (2 * (P ^ 2 * Real.sqrt P)) * Real.sqrt (B i) := by
      unfold periodicDyadicConvectionShellNormSum
      apply Finset.sum_le_sum
      intro i _
      have h := sum_outputScale_mul_norm_periodicDyadicUnmaskedShellCoefficients_le_of_frequency_upper
        S E (fun n => lerayMode n (c n) i) hP (fun n hn _ => hCap n hn)
      have hB' : B i = ∑ n ∈ E, ‖lerayMode n (c n) i‖ ^ 2 := by
        change ‖periodicModeSynthesis E (fun n => lerayMode n (c n) i)‖ ^ 2 = _
        exact norm_sq_periodicModeSynthesis _ _
      rw [hB']
      simpa only [periodicDyadicConvectionOutputWeight, periodicDyadicScale, zpow_natCast] using h
    _ = (2 * (P ^ 2 * Real.sqrt P)) * ∑ i, Real.sqrt (B i) := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (P ^ 2 * Real.sqrt P)) * (Real.sqrt 3 * Real.sqrt (∑ i, B i)) :=
      mul_le_mul_of_nonneg_left (sum_sqrt_component_le B hB) (by positivity)
    _ = _ := by dsimp only [B]; ring

set_option maxHeartbeats 1700000 in
/-- The near restriction of the exact projected convection work pays one
    inverse frequency floor for each input and the output cap to power `5/2`.
    The receiver factor is its physical energy in the same affine cell. -/
theorem norm_sub_periodicAffineReceiverConvection_near_le
    (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (D₀ D₁ E : Finset WaveVector)
      (hD₀ : (0 : WaveVector) ∉ D₀) (hD₁ : (0 : WaveVector) ∉ D₁) (hE₀ : (0 : WaveVector) ∉ E)
      (c₀ c₁ : WaveVector → ComplexVelocity) (cut₀ cut₁ : ℕ)
      (hFloor₀ : ∀ n ∈ D₀, c₀ n ≠ 0 → 4 * (2 : ℝ) ^ cut₀ ≤ frequencyMagnitude n)
      (hFloor₁ : ∀ n ∈ D₁, c₁ n ≠ 0 → 4 * (2 : ℝ) ^ cut₁ ≤ frequencyMagnitude n)
      {P : ℝ}, 0 ≤ P → (∀ n ∈ E, frequencyMagnitude n ≤ P) →
      ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {Ψ : Space → Space},
      Continuous Ψ → tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ {L : ℝ}, 0 ≤ L → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c, Measurable (w a b c)) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      let receiver := affineHighOutputReceiver scale e center Ψ
      let f := ![periodicSolenoidalSectionSignal D₀ hD₀ c₀, periodicSolenoidalSectionSignal D₁ hD₁ c₁,
        periodicSolenoidalSectionSignal E hE₀ receiver]
      let full := periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f w
      let near := periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f (periodicDyadicConvectionNearSelector L w)
      let error := (C / (1 + L) ^ m) * (P ^ 2 * Real.sqrt P) * (((2 : ℝ) ^ cut₀)⁻¹ * ((2 : ℝ) ^ cut₁)⁻¹) *
        (Real.sqrt (∑ n ∈ D₀, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₀ n i‖) ^ 2) *
          Real.sqrt (∑ n ∈ D₁, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₁ n i‖) ^ 2) *
          Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2))
      ‖full - near‖ ≤ error ∧ |full.re - near.re| ≤ error := by
  obtain ⟨C, hC, hTail⟩ := norm_sub_periodicDyadicConvectionAnalysisBox_near_le_output_scale m
  let A := 2 * Real.sqrt 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C * A ^ 3, by positivity, ?_⟩
  intro S₀ S₁ S₂ D₀ D₁ E hD₀ hD₁ hE₀ c₀ c₁ cut₀ cut₁ hFloor₀ hFloor₁ P hP hCap
    scale hscale e hdet center corner Ψ hΨ hCell L hL w hw hw₁ receiver f full near error
  let B₀ := periodicDyadicConvectionShellNormSum S₀ (f 0) (fun _ => 1)
  let B₁ := periodicDyadicConvectionShellNormSum S₁ (f 1) (fun _ => 1)
  let B₂ := periodicDyadicConvectionShellNormSum S₂ (f 2) periodicDyadicConvectionOutputWeight
  let X₀ := Real.sqrt (∑ n ∈ D₀, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₀ n i‖) ^ 2)
  let X₁ := Real.sqrt (∑ n ∈ D₁, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₁ n i‖) ^ 2)
  let Y := Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2)
  let q₀ := ((2 : ℝ) ^ cut₀)⁻¹
  let q₁ := ((2 : ℝ) ^ cut₁)⁻¹
  let W := P ^ 2 * Real.sqrt P
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, periodicDyadicConvectionShellNormSum]; positivity
  have hB₂ : 0 ≤ B₂ := by
    unfold B₂ periodicDyadicConvectionShellNormSum
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have h₀ : B₀ ≤ A * q₀ * X₀ := periodicDyadicConvectionShellNormSum_projected_input_le S₀ D₀ hD₀ c₀ cut₀ hFloor₀
  have h₁ : B₁ ≤ A * q₁ * X₁ := periodicDyadicConvectionShellNormSum_projected_input_le S₁ D₁ hD₁ c₁ cut₁ hFloor₁
  have hReceiverEnergy : (∑ i : Fin 3, ‖periodicSolenoidalSectionSignal E hE₀ receiver i‖ ^ 2) ≤
      scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (Ψ y) i| ^ 2 :=
    sum_sq_norm_periodicSolenoidalSectionSignal_affineHighOutputReceiver_le E hE₀ hscale e hdet center corner hΨ hCell
  have h₂ : B₂ ≤ A * W * Y :=
    (periodicDyadicConvectionShellNormSum_projected_output_le S₂ E hE₀ receiver hP hCap).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hReceiverEnergy)
        (mul_nonneg hA (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _))))
  have hProd : B₀ * B₁ * B₂ ≤ (A * q₀ * X₀) * (A * q₁ * X₁) * (A * W * Y) := by
    have hPos₀ : 0 ≤ A * q₀ * X₀ := by dsimp only [q₀, X₀]; positivity
    have hPos₁ : 0 ≤ A * q₁ * X₁ := by dsimp only [q₁, X₁]; positivity
    exact mul_le_mul (mul_le_mul h₀ h₁ hB₁ hPos₀) h₂ hB₂ (mul_nonneg hPos₀ hPos₁)
  have hDiff : ‖full - near‖ ≤ error := calc
    _ ≤ (C / (1 + L) ^ m) * (B₀ * B₁ * B₂) := (hTail S₀ S₁ S₂ f hL w hw hw₁).1
    _ ≤ (C / (1 + L) ^ m) * ((A * q₀ * X₀) * (A * q₁ * X₁) * (A * W * Y)) :=
      mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by dsimp only [error, W, q₀, q₁, X₀, X₁, Y]; ring
  exact ⟨hDiff, by simpa only [Complex.sub_re] using (Complex.abs_re_le_norm (full - near)).trans hDiff⟩

end NavierStokes
