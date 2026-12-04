import PeriodicHighInputCollarTail

open MeasureTheory Set

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

/-- The sum of coefficient norms over the components and shells of one slot. -/
noncomputable def periodicDyadicConvectionShellNormSum (S : Finset ℕ)
    (f : Fin 3 → PeriodicMeanZeroL2) (weight : ℕ → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ a ∈ S, weight a * ‖periodicDyadicUnmaskedShellCoefficients a (f i)‖

/-- The factor on the output shell of the selected convection bound. -/
noncomputable def periodicDyadicConvectionOutputWeight (c : ℕ) : ℝ :=
  let R := periodicDyadicScale (c : ℤ)
  R ^ 2 * Real.sqrt R

/-- The phase cutoff restricts the given signed selector on each shell triple. -/
noncomputable def periodicDyadicConvectionNearSelector (L : ℝ)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (a b c : ℕ) : PacketTriple → ℂ :=
  {z : PacketTriple | periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ) z.1 z.2.1 z.2.2 < L}.indicator
    (w a b c)

/-- A measurable region and its complement partition the signed analysis box
    on arbitrary, separate shell lists. -/
theorem periodicDyadicConvectionAnalysisBox_eq_region_add_compl (S₀ S₁ S₂ : Finset ℕ)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : ℕ → ℕ → ℕ → PacketTriple → ℂ)
    (hw : ∀ a b c, Measurable (w a b c)) (hw₁ : ∀ a b c z, ‖w a b c z‖ ≤ 1)
    (U : ℕ → ℕ → ℕ → Set PacketTriple) (hU : ∀ a b c, MeasurableSet (U a b c)) :
    periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f w =
      periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f (fun a b c => (U a b c).indicator (w a b c)) +
      periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f (fun a b c => (U a b c)ᶜ.indicator (w a b c)) := by
  simp only [periodicDyadicConvectionAnalysisBox, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  exact periodicDyadicSelectedConvectionForm_eq_region_add_compl _ _ _ _ (hw a b c) (hw₁ a b c) _ (hU a b c)

private theorem sum_convectionSlot_product {α β γ : Type*} (S : Finset α) (T : Finset β) (U : Finset γ)
    (A : α → ℝ) (B : β → ℝ) (D : γ → ℝ) (G : ℝ) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, G * (A a * B b * D c)) =
      G * ((∑ a ∈ S, A a) * (∑ b ∈ T, B b) * (∑ c ∈ U, D c)) := by
  calc
    _ = ∑ a ∈ S, ∑ b ∈ T, (G * (A a * B b)) * (∑ c ∈ U, D c) := by
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
    _ = ∑ a ∈ S, G * (A a * (∑ b ∈ T, B b) * (∑ c ∈ U, D c)) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show G * (A a * (∑ b ∈ T, B b) * (∑ c ∈ U, D c)) =
        (G * A a * (∑ c ∈ U, D c)) * (∑ b ∈ T, B b) by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun b _ => by ring
    _ = _ := by
      rw [show G * ((∑ a ∈ S, A a) * (∑ b ∈ T, B b) * (∑ c ∈ U, D c)) =
        (G * (∑ b ∈ T, B b) * (∑ c ∈ U, D c)) * (∑ a ∈ S, A a) by ring, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

set_option maxHeartbeats 1500000 in
/-- Finite shell summation preserves the phase-tail decay and places the
    `R² * sqrt R` weight on each output shell. -/
theorem norm_periodicDyadicConvectionAnalysisBox_tail_le_output_scale (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      {L : ℝ}, 0 ≤ L → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      (∀ (a b c : ℕ) (z : PacketTriple), periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ)
        z.1 z.2.1 z.2.2 < L → w a b c z = 0) →
      ‖periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f w‖ ≤ (C / (1 + L) ^ m) *
        (periodicDyadicConvectionShellNormSum S₀ (f 0) (fun _ => 1) *
          periodicDyadicConvectionShellNormSum S₁ (f 1) (fun _ => 1) *
          periodicDyadicConvectionShellNormSum S₂ (f 2) periodicDyadicConvectionOutputWeight) := by
  obtain ⟨C, hC, hTriple⟩ := norm_periodicDyadicSelectedConvectionForm_tail_le_output_scale m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ f L hL w hw hTail
  let normSlot (slot i : Fin 3) (k : ℕ) := ‖periodicDyadicUnmaskedShellCoefficients k (f slot i)‖
  let G := C / (1 + L) ^ m
  let T (i j l : Fin 3) (a b c : ℕ) :=
    periodicDyadicSelectedConvectionForm ![(a : ℤ), (b : ℤ), (c : ℤ)]
      ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
      ![periodicDyadicUnmaskedShellCoefficients a (f 0 i), periodicDyadicUnmaskedShellCoefficients b (f 1 j),
        periodicDyadicUnmaskedShellCoefficients c (f 2 l)] (w a b c)
  have hTerm (i j l : Fin 3) (a b c : ℕ) : ‖T i j l a b c‖ ≤ G *
      (normSlot 0 i a * normSlot 1 j b * (periodicDyadicConvectionOutputWeight c * normSlot 2 l c)) := by
    let k : Fin 3 → ℤ := ![(a : ℤ), (b : ℤ), (c : ℤ)]
    let e : Fin 3 → ComplexVelocity := ![Pi.single i (1 : ℂ), Pi.single j (1 : ℂ), Pi.single l (1 : ℂ)]
    let F : Fin 3 → PeriodicPhaseL2 := ![periodicDyadicUnmaskedShellCoefficients a (f 0 i),
      periodicDyadicUnmaskedShellCoefficients b (f 1 j), periodicDyadicUnmaskedShellCoefficients c (f 2 l)]
    have hk (r : Fin 3) : 0 ≤ k r := by
      fin_cases r <;> exact Int.natCast_nonneg _
    have hsingle (r : Fin 3) : ‖(Pi.single r (1 : ℂ) : ComplexVelocity)‖ = 1 := by
      rw [Pi.norm_single, norm_one]
    have he₀ : ‖e 0‖ = 1 := hsingle i
    have he₁ : ‖e 1‖ = 1 := hsingle j
    have he₂ : ‖e 2‖ = 1 := hsingle l
    have h := hTriple k hk e F hL (w a b c) (hw a b c) (hTail a b c)
    have h' : ‖T i j l a b c‖ ≤ G * periodicDyadicConvectionOutputWeight c *
        (normSlot 0 i a * normSlot 1 j b * normSlot 2 l c) := by
      simpa only [he₀, he₁, he₂, mul_one, one_mul] using h
    exact h'.trans_eq (by ring)
  change ‖∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, T i j l a b c‖ ≤ _
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, ‖T i j l a b c‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun l _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun b _ => norm_sum_le _ _)))))
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ a ∈ S₀, ∑ b ∈ S₁, ∑ c ∈ S₂, G *
        (normSlot 0 i a * normSlot 1 j b * (periodicDyadicConvectionOutputWeight c * normSlot 2 l c)) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun l _ =>
        Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun c _ => hTerm i j l a b c
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, G *
        ((∑ a ∈ S₀, normSlot 0 i a) * (∑ b ∈ S₁, normSlot 1 j b) *
          (∑ c ∈ S₂, periodicDyadicConvectionOutputWeight c * normSlot 2 l c)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
      exact sum_convectionSlot_product S₀ S₁ S₂ (normSlot 0 i) (normSlot 1 j)
        (fun c => periodicDyadicConvectionOutputWeight c * normSlot 2 l c) G
    _ = _ := by
      simpa only [periodicDyadicConvectionShellNormSum, one_mul] using
        sum_convectionSlot_product Finset.univ Finset.univ Finset.univ
          (fun i => ∑ a ∈ S₀, normSlot 0 i a) (fun j => ∑ b ∈ S₁, normSlot 1 j b)
          (fun l => ∑ c ∈ S₂, periodicDyadicConvectionOutputWeight c * normSlot 2 l c) G

set_option maxHeartbeats 1500000 in
/-- Restricting the signed selector to the near region changes the analysis
    box by the off-collar tail. The same bound controls its norm charge. -/
theorem norm_sub_periodicDyadicConvectionAnalysisBox_near_le_output_scale (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (S₀ S₁ S₂ : Finset ℕ) (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
      {L : ℝ}, 0 ≤ L → ∀ (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
      (∀ a b c, Measurable (w a b c)) → (∀ a b c z, ‖w a b c z‖ ≤ 1) →
      let full := periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f w
      let near := periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f (periodicDyadicConvectionNearSelector L w)
      let E := (C / (1 + L) ^ m) *
        (periodicDyadicConvectionShellNormSum S₀ (f 0) (fun _ => 1) *
          periodicDyadicConvectionShellNormSum S₁ (f 1) (fun _ => 1) *
          periodicDyadicConvectionShellNormSum S₂ (f 2) periodicDyadicConvectionOutputWeight)
      ‖full - near‖ ≤ E ∧ |‖full‖ - ‖near‖| ≤ E := by
  obtain ⟨C, hC, hTail⟩ := norm_periodicDyadicConvectionAnalysisBox_tail_le_output_scale m
  refine ⟨C, hC, ?_⟩
  intro S₀ S₁ S₂ f L hL w hw hw₁ full near E
  let U (a b c : ℕ) := {z : PacketTriple | periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ)
    z.1 z.2.1 z.2.2 < L}
  have hU (a b c : ℕ) : MeasurableSet (U a b c) := by
    simpa only [Set.compl_setOf, not_le] using
      (measurableSet_periodicDyadicConvectionPhaseTail ![(a : ℤ), (b : ℤ), (c : ℤ)] L).compl
  let far (a b c : ℕ) := (U a b c)ᶜ.indicator (w a b c)
  have hSplit : full = near + periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f far :=
    periodicDyadicConvectionAnalysisBox_eq_region_add_compl S₀ S₁ S₂ f w hw hw₁ U hU
  have hFarBound (a b c : ℕ) (z : PacketTriple) : ‖far a b c z‖ ≤ 1 := by
    by_cases hz : z ∈ (U a b c)ᶜ
    · simpa only [far, indicator_of_mem hz] using hw₁ a b c z
    · simp only [far, indicator_of_notMem hz, norm_zero, zero_le_one]
  have hFarZero (a b c : ℕ) (z : PacketTriple) (hz : z ∈ U a b c) : far a b c z = 0 :=
    indicator_of_notMem (fun hc : z ∈ (U a b c)ᶜ => hc hz) _
  have hEq : full - near = periodicDyadicConvectionAnalysisBox S₀ S₁ S₂ f far := by
    rw [hSplit]
    abel
  have hBound : ‖full - near‖ ≤ E := by
    rw [hEq]
    exact hTail S₀ S₁ S₂ f hL far hFarBound hFarZero
  exact ⟨hBound, (abs_norm_sub_norm_le full near).trans hBound⟩

end NavierStokes
