import PeriodicAffineWeightedReceiverEnergy
import PeriodicProjectedConvectionCollarTail

open MeasureTheory Set

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

set_option maxHeartbeats 3300000 in
/-- The phase-tail bound allows a contractive output gate on the exact
    same affine receiver. Its energy is still paid by the original cell. -/
theorem abs_sub_periodicAffineWeightedReceiverConvection_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (J : Finset ℕ) (D₀ D₁ E : Finset WaveVector)
      (hD₀ : (0 : WaveVector) ∉ D₀) (hD₁ : (0 : WaveVector) ∉ D₁) (hE₀ : (0 : WaveVector) ∉ E)
      (c₀ c₁ : WaveVector → ComplexVelocity) (cut₀ cut₁ : ℕ),
      (∀ n ∈ D₀, 4 * (2 : ℝ) ^ cut₀ ≤ frequencyMagnitude n) →
      (∀ n ∈ D₁, 4 * (2 : ℝ) ^ cut₁ ≤ frequencyMagnitude n) →
      ∀ {P : ℝ}, 0 ≤ P → (∀ n ∈ E, frequencyMagnitude n ≤ P) →
      ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 → ∀ (center corner : Space) {θ : Space → Space},
      Continuous θ → tsupport θ ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ (w : WaveVector → ℂ), (∀ q ∈ E, ‖w q‖ ≤ 1) →
      ∀ {L : ℝ}, 0 ≤ L →
      let v (q : WaveVector) := w q • affineHighOutputReceiver scale e center θ q
      let f := ![periodicSolenoidalSectionSignal D₀ hD₀ c₀, periodicSolenoidalSectionSignal D₁ hD₁ c₁,
        periodicSolenoidalSectionSignal E hE₀ v]
      let full := periodicDyadicConvectionAnalysisSum J f (fun _ _ _ _ => 1)
      let near := periodicDyadicConvectionAnalysisSum J f
        (periodicDyadicConvectionNearSelector L (fun _ _ _ _ => 1))
      |full.re - near.re| ≤ (C / (1 + L) ^ m) * (P ^ 2 * Real.sqrt P) *
        (((2 : ℝ) ^ cut₀)⁻¹ * ((2 : ℝ) ^ cut₁)⁻¹) *
        (Real.sqrt (∑ n ∈ D₀, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₀ n i‖) ^ 2) *
          Real.sqrt (∑ n ∈ D₁, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₁ n i‖) ^ 2) *
          Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2)) := by
  obtain ⟨C, hC, hTail⟩ := norm_sub_periodicDyadicConvectionAnalysisBox_near_le_output_scale m
  let A := 2 * Real.sqrt 3
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨C * A ^ 3, by positivity, ?_⟩
  intro J D₀ D₁ E hD₀ hD₁ hE₀ c₀ c₁ cut₀ cut₁ hFloor₀ hFloor₁ P hP hCap scale hscale
    e hdet center corner θ hθ hCell w hw L hL v f full near
  let B₀ := periodicDyadicConvectionShellNormSum J (f 0) (fun _ => 1)
  let B₁ := periodicDyadicConvectionShellNormSum J (f 1) (fun _ => 1)
  let B₂ := periodicDyadicConvectionShellNormSum J (f 2) periodicDyadicConvectionOutputWeight
  let X₀ := Real.sqrt (∑ n ∈ D₀, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₀ n i‖) ^ 2)
  let X₁ := Real.sqrt (∑ n ∈ D₁, ∑ i : Fin 3, (frequencyMagnitude n * ‖c₁ n i‖) ^ 2)
  let Y := Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2)
  let q₀ := ((2 : ℝ) ^ cut₀)⁻¹
  let q₁ := ((2 : ℝ) ^ cut₁)⁻¹
  let V := P ^ 2 * Real.sqrt P
  have hB₁ : 0 ≤ B₁ := by dsimp only [B₁, periodicDyadicConvectionShellNormSum]; positivity
  have hB₂ : 0 ≤ B₂ := by
    unfold B₂ periodicDyadicConvectionShellNormSum
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have h₀ : B₀ ≤ A * q₀ * X₀ :=
    periodicDyadicConvectionShellNormSum_projected_input_le J D₀ hD₀ c₀ cut₀ (fun n hn _ => hFloor₀ n hn)
  have h₁ : B₁ ≤ A * q₁ * X₁ :=
    periodicDyadicConvectionShellNormSum_projected_input_le J D₁ hD₁ c₁ cut₁ (fun n hn _ => hFloor₁ n hn)
  have hEnergy := sum_sq_norm_weighted_affineOutputSignal_le E hE₀ hscale e hdet center corner hθ hCell w hw
  have h₂ : B₂ ≤ A * V * Y :=
    (periodicDyadicConvectionShellNormSum_projected_output_le J E hE₀ v hP hCap).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEnergy) (by positivity))
  have hProd : B₀ * B₁ * B₂ ≤ (A * q₀ * X₀) * (A * q₁ * X₁) * (A * V * Y) := by
    have hPos₀ : 0 ≤ A * q₀ * X₀ := by dsimp only [q₀, X₀]; positivity
    have hPos₁ : 0 ≤ A * q₁ * X₁ := by dsimp only [q₁, X₁]; positivity
    exact mul_le_mul (mul_le_mul h₀ h₁ hB₁ hPos₀) h₂ hB₂ (mul_nonneg hPos₀ hPos₁)
  calc
    _ ≤ ‖full - near‖ := by simpa only [Complex.sub_re] using Complex.abs_re_le_norm (full - near)
    _ ≤ (C / (1 + L) ^ m) * (B₀ * B₁ * B₂) :=
      (hTail J J J f hL (fun _ _ _ _ => 1) (fun _ _ _ => measurable_const) (fun _ _ _ _ => norm_one.le)).1
    _ ≤ (C / (1 + L) ^ m) * ((A * q₀ * X₀) * (A * q₁ * X₁) * (A * V * Y)) :=
      mul_le_mul_of_nonneg_left hProd (by positivity)
    _ = _ := by dsimp only [V, q₀, q₁, Y, X₀, X₁]; ring

#print axioms abs_sub_periodicAffineWeightedReceiverConvection_near_le

end NavierStokes
