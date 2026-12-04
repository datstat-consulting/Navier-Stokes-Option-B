import PeriodicAffineOwnedProjectedAdjointPressureTime
import PeriodicProjectedConvectionCollarTail

open MeasureTheory Set
open scoped Classical

namespace NavierStokes

theorem frequencyMagnitude_le_of_mem_affineRetainedConvectionModes
    {M R : ℝ} (hR : 0 ≤ R) {n : WaveVector} (hn : n ∈ affineRetainedConvectionModes M R) :
    frequencyMagnitude n ≤ 2 * R := by
  have hInput (n : WaveVector) (hn : n ∈ affineRetainedInputModes M R) :
      frequencyMagnitude n ≤ R := (Finset.mem_filter.mp hn).2.2.le
  rcases Finset.mem_union.mp hn with hn | hn
  · exact (hInput n hn).trans (by linarith)
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hn).2
    obtain ⟨hp₁, hp₂⟩ := Finset.mem_product.mp hp
    exact (frequencyMagnitude_add_le _ _).trans
      ((add_le_add (hInput _ hp₁) (hInput _ hp₂)).trans_eq (by ring))

set_option maxHeartbeats 4200000 in
/-- The phase-tail debit applies to the exact finite signals of the
    pressure-corrected retained source. The original input cutoffs determine
    the output frequency cap. -/
theorem abs_sub_retained_projectedConvection_near_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (J : Finset ℕ) {M R : ℝ} (hM : 0 ≤ M), 0 ≤ R →
      ∀ (S : Set WaveVector) (c : WaveVector → ComplexVelocity) (cut₀ cut₁ : ℕ),
      (∀ n ∈ S, 4 * (2 : ℝ) ^ cut₀ ≤ frequencyMagnitude n) →
      4 * (2 : ℝ) ^ cut₁ ≤ M →
      ∀ {scale : ℝ}, 0 < scale → ∀ (e : Space ≃L[ℝ] Space),
      LinearMap.det e.toLinearEquiv.toLinearMap = 1 →
      ∀ (center corner : Space) {θ : Space → Space}, Continuous θ →
      tsupport θ ⊆ affinePosition scale center e ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ {L : ℝ}, 0 ≤ L →
      let K := affineRetainedInputModes M R
      let N := K.filter (fun n => n ∈ S)
      let E := affineRetainedConvectionModes M R
      let a (n : WaveVector) := if n ∈ N then c n else 0
      let b (n : WaveVector) := if n ∈ K then c n else 0
      let v := affineHighOutputReceiver scale e center θ
      let vP (q : WaveVector) := if q ∈ E then lerayMode q (v q) else 0
      let F (r : Fin 3) := periodicSolenoidalSectionSignal E
        (zero_notMem_affineRetainedConvectionModes (M := M) (R := R) hM) (![a, b, vP] r)
      let full := periodicDyadicConvectionAnalysisSum J F (fun _ _ _ _ => 1)
      let near := periodicDyadicConvectionAnalysisSum J F
        (periodicDyadicConvectionNearSelector L (fun _ _ _ _ => 1))
      |full.re - near.re| ≤
        (C / (1 + L) ^ m) * ((2 * R) ^ 2 * Real.sqrt (2 * R)) *
          (((2 : ℝ) ^ cut₀)⁻¹ * ((2 : ℝ) ^ cut₁)⁻¹) *
          (Real.sqrt (∑ n ∈ N, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) *
            Real.sqrt (∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) *
            Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e (θ y) i| ^ 2)) := by
  obtain ⟨C, hC, hTail⟩ := norm_sub_periodicAffineReceiverConvection_near_le m
  refine ⟨C, hC, ?_⟩
  intro J M R hM hR S c cut₀ cut₁ hFloor₀ hFloor₁ scale hscale e hdet center corner θ hθ hCell L hL
    K N E a b v vP F full near
  have hE₀ : (0 : WaveVector) ∉ E := zero_notMem_affineRetainedConvectionModes hM
  have hKE : K ⊆ E := affineRetainedInputModes_subset_convectionModes M R
  have hNE : N ⊆ E := (Finset.filter_subset _ _).trans hKE
  have hN₀ : (0 : WaveVector) ∉ N := fun h => hE₀ (hNE h)
  have hK₀ : (0 : WaveVector) ∉ K := fun h => hE₀ (hKE h)
  let H : Fin 3 → Fin 3 → PeriodicMeanZeroL2 :=
    ![periodicSolenoidalSectionSignal N hN₀ a, periodicSolenoidalSectionSignal K hK₀ b,
      periodicSolenoidalSectionSignal E hE₀ v]
  have hF : F = H := by
    funext r i
    fin_cases r
    · exact periodicSolenoidalSectionSignal_eq_on_support hN₀ hE₀ hNE a
        (fun _ hn => if_neg hn) i
    · exact periodicSolenoidalSectionSignal_eq_on_support hK₀ hE₀ hKE b
        (fun _ hn => if_neg hn) i
    · apply Subtype.ext
      change periodicModeSynthesis E (fun q => lerayMode q (vP q) i) =
        periodicModeSynthesis E (fun q => lerayMode q (v q) i)
      unfold periodicModeSynthesis
      refine Finset.sum_congr rfl fun q hq => ?_
      simp only [vP, if_pos hq, lerayMode_idem]
  have ha (n : WaveVector) (hn : n ∈ N) : a n = c n := if_pos hn
  have hb (n : WaveVector) (hn : n ∈ K) : b n = c n := if_pos hn
  have hEnergy₀ : (∑ n ∈ N, ∑ i : Fin 3, (frequencyMagnitude n * ‖a n i‖) ^ 2) =
      (∑ n ∈ N, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) :=
    Finset.sum_congr rfl fun n hn => by rw [ha n hn]
  have hEnergy₁ : (∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖b n i‖) ^ 2) =
      (∑ n ∈ K, ∑ i : Fin 3, (frequencyMagnitude n * ‖c n i‖) ^ 2) :=
    Finset.sum_congr rfl fun n hn => by rw [hb n hn]
  have hnear := (hTail J J J N K E hN₀ hK₀ hE₀ a b cut₀ cut₁
    (fun n hn _ => hFloor₀ n (Finset.mem_filter.mp hn).2)
    (fun _ hn _ => hFloor₁.trans (Finset.mem_filter.mp hn).2.1.le)
    (P := 2 * R) (by positivity) (fun _ hn => frequencyMagnitude_le_of_mem_affineRetainedConvectionModes hR hn)
    hscale e hdet center corner hθ hCell hL (fun _ _ _ _ => 1)
    (fun _ _ _ => measurable_const) (fun _ _ _ _ => norm_one.le)).2
  change |(periodicDyadicConvectionAnalysisSum J F (fun _ _ _ _ => 1)).re -
    (periodicDyadicConvectionAnalysisSum J F (periodicDyadicConvectionNearSelector L
      (fun _ _ _ _ => 1))).re| ≤ _
  rw [hF]
  simpa only [hEnergy₀, hEnergy₁] using hnear

#print axioms abs_sub_retained_projectedConvection_near_le

end NavierStokes
