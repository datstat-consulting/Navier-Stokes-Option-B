import PeriodicDiscreteConvectionLabelTail

open scoped ComplexConjugate

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- The sampled coefficient product of the three analyzed physical signals. -/
noncomputable def periodicDiscreteConvectionRegistryProduct (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2)
    (i j l : Fin 3) (x y z : GridPhase) : ℂ :=
  periodicDyadicDiscreteGaussianIsometry (f 0 i) x * periodicDyadicDiscreteGaussianIsometry (f 1 j) y *
    conj (periodicDyadicDiscreteGaussianIsometry (f 2 l) z)

/-- The signed, Fourier-multiplied finite work selected on the actual
    ownership labels and registry amplitudes. -/
noncomputable def periodicDiscreteWeightedConvectionSelected (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) : ℂ :=
  ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂,
    w x y z * periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) *
      periodicDiscreteConvectionRegistryProduct f i j l x y z

/-- The full selector gives the exact finite Fourier-multiplied work. -/
theorem periodicDiscreteWeightedConvectionSelected_one (E : Finset WaveVector)
    (p : Fin 3 → WaveVector → ℂ) (hp : ∀ n ∉ E, p 0 n = 0) (J : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) :
    periodicDiscreteWeightedConvectionSelected E p J J J f (fun _ _ _ => 1) =
      periodicConvectionWork E (fun n => p 0 n • periodicDiscreteReconstructedModes J (f 0) n)
        (fun n => p 1 n • periodicDiscreteReconstructedModes J (f 1) n)
        (fun n => p 2 n • periodicDiscreteReconstructedModes J (f 2) n) := by
  rw [periodicConvectionWork_weighted_discrete_reconstruction_eq_analysisSum J E p hp f]
  let T (i j l : Fin 3) (x y z : GridPhase) :=
    periodicDiscreteConvectionRegistryProduct f i j l x y z *
      periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l)
  calc
    _ = ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ x ∈ J, ∑ y ∈ J, ∑ z ∈ J, T i j l x y z := by
      unfold periodicDiscreteWeightedConvectionSelected
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ =>
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
      rw [one_mul]
      exact mul_comm _ _
    _ = ∑ x ∈ J, ∑ i : Fin 3, ∑ y ∈ J, ∑ j : Fin 3, ∑ z ∈ J, ∑ l : Fin 3, T i j l x y z := by
      simp only [Finset.sum_comm (s := J) (t := (Finset.univ : Finset (Fin 3)))]
    _ = _ := by
      simp only [Finset.sum_product]
      rfl

/-- The exact input labels in the spatial collar of an output label. -/
noncomputable def periodicDiscreteConvectionInputCollar (L : ℝ) (z : GridPhase) (J : Finset GridPhase) :
    Finset GridPhase :=
  J.filter fun x => ‖(periodicConvectionGridPhase x).1 - (periodicConvectionGridPhase z).1‖ ≤
    L * ((periodicDyadicScale x.1)⁻¹ + (periodicDyadicScale z.1)⁻¹)

theorem mem_periodicDiscreteConvectionInputCollar_of_near (L : ℝ) (x y z : GridPhase)
    (hNear : periodicDiscreteConvectionPhaseDistance x y z < L)
    (J₀ J₁ : Finset GridPhase) (hx : x ∈ J₀) (hy : y ∈ J₁) :
    x ∈ periodicDiscreteConvectionInputCollar L z J₀ ∧ y ∈ periodicDiscreteConvectionInputCollar L z J₁ := by
  let k : Fin 3 → ℤ := ![x.1, y.1, z.1]
  let t : Fin 3 → PacketTorus × WaveVector :=
    ![periodicConvectionGridPhase x, periodicConvectionGridPhase y, periodicConvectionGridPhase z]
  have h : periodicDyadicConvectionPhaseDistance (k 0) (k 1) (k 2) (t 0) (t 1) (t 2) ≤ L := hNear.le
  constructor
  · exact Finset.mem_filter.mpr ⟨hx, norm_sub_packetCenter_le_of_convectionPhaseDistance k t
      (i := 0) (j := 2) (by decide) h⟩
  · exact Finset.mem_filter.mpr ⟨hy, norm_sub_packetCenter_le_of_convectionPhaseDistance k t
      (i := 1) (j := 2) (by decide) h⟩

/-- Every near interaction uses both input labels inside the spatial
    collar of its actual output anchor. -/
theorem periodicDiscreteWeightedConvectionSelected_near_eq_sum_inputCollar
    (E : Finset WaveVector) (p : Fin 3 → WaveVector → ℂ) (J₀ J₁ J₂ : Finset GridPhase)
    (f : Fin 3 → Fin 3 → PeriodicMeanZeroL2) (w : GridPhase → GridPhase → GridPhase → ℂ) (L : ℝ) :
    periodicDiscreteWeightedConvectionSelected E p J₀ J₁ J₂ f
        (fun x y z => if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) =
      ∑ i : Fin 3, ∑ j : Fin 3, ∑ l : Fin 3, ∑ z ∈ J₂,
        ∑ x ∈ periodicDiscreteConvectionInputCollar L z J₀,
        ∑ y ∈ periodicDiscreteConvectionInputCollar L z J₁,
          (if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) *
            periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) *
            periodicDiscreteConvectionRegistryProduct f i j l x y z := by
  unfold periodicDiscreteWeightedConvectionSelected
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  let T (x y z : GridPhase) :=
    (if periodicDiscreteConvectionPhaseDistance x y z < L then w x y z else 0) *
      periodicDiscreteWeightedConvectionKernel E p (x, i) (y, j) (z, l) *
      periodicDiscreteConvectionRegistryProduct f i j l x y z
  change (∑ x ∈ J₀, ∑ y ∈ J₁, ∑ z ∈ J₂, T x y z) =
    ∑ z ∈ J₂, ∑ x ∈ periodicDiscreteConvectionInputCollar L z J₀,
      ∑ y ∈ periodicDiscreteConvectionInputCollar L z J₁, T x y z
  calc
    _ = ∑ x ∈ J₀, ∑ z ∈ J₂, ∑ y ∈ J₁, T x y z :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ z ∈ J₂, ∑ x ∈ J₀, ∑ y ∈ J₁, T x y z := Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl fun z _ => ?_
      have h₀ : periodicDiscreteConvectionInputCollar L z J₀ ⊆ J₀ := Finset.filter_subset _ _
      have h₁ : periodicDiscreteConvectionInputCollar L z J₁ ⊆ J₁ := Finset.filter_subset _ _
      calc
        _ = ∑ x ∈ periodicDiscreteConvectionInputCollar L z J₀, ∑ y ∈ J₁, T x y z := by
          symm
          apply Finset.sum_subset h₀
          intro x hx hxOut
          apply Finset.sum_eq_zero
          intro y hy
          have hNot : ¬ periodicDiscreteConvectionPhaseDistance x y z < L := fun h =>
            hxOut (mem_periodicDiscreteConvectionInputCollar_of_near L x y z h J₀ J₁ hx hy).1
          simp only [T, if_neg hNot, zero_mul]
        _ = _ := by
          refine Finset.sum_congr rfl fun x hx => ?_
          symm
          apply Finset.sum_subset h₁
          intro y hy hyOut
          have hNot : ¬ periodicDiscreteConvectionPhaseDistance x y z < L := fun h =>
            hyOut (mem_periodicDiscreteConvectionInputCollar_of_near L x y z h J₀ J₁ (h₀ hx) hy).2
          simp only [T, if_neg hNot, zero_mul]

end NavierStokes
