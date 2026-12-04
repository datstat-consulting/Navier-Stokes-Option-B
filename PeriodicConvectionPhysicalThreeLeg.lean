import PeriodicAffineHighReceiverWork
import PeriodicConvectionPhysicalModes
import PeriodicPacketGridSchur

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace NavierStokes

attribute [local instance] instMeasureSpaceUnitAddCircle
attribute [local instance] instIsProbabilityMeasureUnitAddCircleVolume

private theorem integral_periodicCharacters_three (q n m : WaveVector) :
    (∫ x : PacketTorus, UnitAddTorus.mFourier (-q) x *
      (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x) ∂periodicTorusMeasure) =
      if q = n + m then 1 else 0 := by
  classical
  have hc (x : PacketTorus) : UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x =
      UnitAddTorus.mFourier (n + m) x := by simp [UnitAddTorus.mFourier_add]
  simp_rw [hc]
  change UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier (n + m)) q = _
  rw [← UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier (n + m)),
    ← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_apply_apply]
  change ⟪UnitAddTorus.mFourierBasis q, UnitAddTorus.mFourierLp 2 (n + m)⟫_ℂ = _
  rw [UnitAddTorus.coe_mFourierBasis]
  exact orthonormal_iff_ite.mp UnitAddTorus.orthonormal_mFourier q (n + m)

private theorem integral_periodicCharacters_input_sum (K : Finset WaveVector)
    (b : WaveVector → ComplexVelocity) (hb : ∀ n ∉ K, b n = 0)
    (q n : WaveVector) (i : Fin 3) :
    (∫ x : PacketTorus, UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x *
      periodicComplexVelocityModeSum K b x i) ∂periodicTorusMeasure) = b (q - n) i := by
  classical
  unfold periodicComplexVelocityModeSum
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _]
  · have hterm (x : PacketTorus) (m : WaveVector) :
        UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x *
          (b m i * UnitAddTorus.mFourier m x)) = b m i *
            (UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x)) := by
      ring
    have hq (m : WaveVector) : q = n + m ↔ q - n = m := by
      constructor
      · intro hm
        rw [hm]
        abel
      · intro hm
        rw [← hm]
        abel
    have hmterm (m : WaveVector) : (∫ x : PacketTorus, UnitAddTorus.mFourier (-q) x *
        (UnitAddTorus.mFourier n x * (b m i * UnitAddTorus.mFourier m x)) ∂periodicTorusMeasure) =
        b m i * (if q - n = m then 1 else 0) := by
      simp_rw [hterm]
      calc
        _ = b m i * (∫ x : PacketTorus, UnitAddTorus.mFourier (-q) x *
          (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x) ∂periodicTorusMeasure) :=
          integral_const_mul (μ := periodicTorusMeasure) (b m i) (fun x : PacketTorus =>
            UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x * UnitAddTorus.mFourier m x))
        _ = _ := by
          rw [integral_periodicCharacters_three]
          simp only [hq]
    simp_rw [hmterm]
    by_cases hm : q - n ∈ K
    · rw [Finset.sum_eq_single (q - n)]
      · simp
      · intro m _ hne
        simp [Ne.symm hne]
      · exact fun hbad => (hbad hm).elim
    · rw [hb _ hm]
      exact Finset.sum_eq_zero fun m hmK => by simp [show q - n ≠ m from fun h => hm (h.symm ▸ hmK)]
  · intro m _
    have hcont : Continuous (fun x : PacketTorus => UnitAddTorus.mFourier (-q) x *
        (UnitAddTorus.mFourier n x * (b m i * UnitAddTorus.mFourier m x))) :=
      (UnitAddTorus.mFourier (-q)).continuous.mul
        ((UnitAddTorus.mFourier n).continuous.mul (continuous_const.mul (UnitAddTorus.mFourier m).continuous))
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem continuous_periodicComplexVelocityModeSum (S : Finset WaveVector)
    (a : WaveVector → ComplexVelocity) (i : Fin 3) :
    Continuous (fun x => periodicComplexVelocityModeSum S a x i) :=
  continuous_finset_sum _ fun q _ => continuous_const.mul (UnitAddTorus.mFourier q).continuous

theorem continuous_periodicComplexReceiverDerivativeModeSum (E : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) (j i : Fin 3) :
    Continuous (fun x => periodicComplexReceiverDerivativeModeSum E v x j i) :=
  continuous_finset_sum _ fun q _ => continuous_const.mul (UnitAddTorus.mFourier (-q)).continuous

private theorem integral_periodicComplexModeSum_mul_receiver (E N K : Finset WaveVector)
    (a b v : WaveVector → ComplexVelocity) (hb : ∀ n ∉ K, b n = 0) (j i : Fin 3) :
    (∫ x : PacketTorus, periodicComplexVelocityModeSum N a x j * periodicComplexVelocityModeSum K b x i *
      periodicComplexReceiverDerivativeModeSum E v x j i ∂periodicTorusMeasure) =
      ∑ q ∈ E, ∑ n ∈ N, (frequencyUnit * (q j : ℂ) * a n j) * (conj (v q i) * b (q - n) i) := by
  let d (q : WaveVector) := frequencyUnit * (q j : ℂ) * conj (v q i)
  let f (x : PacketTorus) := periodicComplexVelocityModeSum N a x j
  let g (x : PacketTorus) := periodicComplexVelocityModeSum K b x i
  have hf : Continuous f := continuous_periodicComplexVelocityModeSum N a j
  have hg : Continuous g := continuous_periodicComplexVelocityModeSum K b i
  have hInt (q : WaveVector) : Integrable (fun x : PacketTorus =>
      f x * g x * (d q * UnitAddTorus.mFourier (-q) x)) periodicTorusMeasure :=
    ((hf.mul hg).mul (continuous_const.mul (UnitAddTorus.mFourier (-q)).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change (∫ x : PacketTorus, f x * g x * (∑ q ∈ E, d q * UnitAddTorus.mFourier (-q) x) ∂periodicTorusMeasure) = _
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ (fun q _ => hInt q)]
  refine Finset.sum_congr rfl fun q _ => ?_
  have hx (x : PacketTorus) : f x * g x * (d q * UnitAddTorus.mFourier (-q) x) =
      ∑ n ∈ N, (d q * a n j) *
        (UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x * g x)) := by
    change ((∑ n ∈ N, a n j * UnitAddTorus.mFourier n x) * g x) *
      (d q * UnitAddTorus.mFourier (-q) x) = _
    simp only [Finset.sum_mul]
    exact Finset.sum_congr rfl fun n _ => by ring
  simp_rw [hx]
  rw [integral_finset_sum _]
  · refine Finset.sum_congr rfl fun n _ => ?_
    calc
      _ = d q * a n j * (∫ x : PacketTorus, UnitAddTorus.mFourier (-q) x *
        (UnitAddTorus.mFourier n x * periodicComplexVelocityModeSum K b x i) ∂periodicTorusMeasure) :=
        integral_const_mul (μ := periodicTorusMeasure) (d q * a n j) (fun x : PacketTorus =>
          UnitAddTorus.mFourier (-q) x * (UnitAddTorus.mFourier n x * g x))
      _ = _ := by
        rw [integral_periodicCharacters_input_sum K b hb q n i]
        dsimp only [d]
        ring
  · intro n _
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact continuous_const.mul ((UnitAddTorus.mFourier (-q)).continuous.mul
      ((UnitAddTorus.mFourier n).continuous.mul hg))

set_option maxHeartbeats 3600000 in
/-- The finite physical product of the two velocity factors and the
    differentiated test is the signed convolution work. This applies to
    arbitrary Fourier gates on the three finite sections. -/
theorem integral_periodicComplexThreeLeg_eq_rawConvectionWork
    (E N K : Finset WaveVector) (a b v : WaveVector → ComplexVelocity)
    (hb : ∀ n ∉ K, b n = 0) :
    (∫ x : PacketTorus, (∑ j : Fin 3, ∑ i : Fin 3,
      periodicComplexVelocityModeSum N a x j * periodicComplexVelocityModeSum K b x i *
        periodicComplexReceiverDerivativeModeSum E v x j i) ∂periodicTorusMeasure) =
      periodicRawConvectionWork E N a b v := by
  let F (j i : Fin 3) (q n : WaveVector) :=
    (frequencyUnit * (q j : ℂ) * a n j) * (conj (v q i) * b (q - n) i)
  have hcont (j i : Fin 3) : Continuous (fun x : PacketTorus =>
      periodicComplexVelocityModeSum N a x j * periodicComplexVelocityModeSum K b x i *
        periodicComplexReceiverDerivativeModeSum E v x j i) :=
    ((continuous_periodicComplexVelocityModeSum N a j).mul
      (continuous_periodicComplexVelocityModeSum K b i)).mul
        (continuous_periodicComplexReceiverDerivativeModeSum E v j i)
  have hInt (j i : Fin 3) : Integrable (fun x : PacketTorus =>
      periodicComplexVelocityModeSum N a x j * periodicComplexVelocityModeSum K b x i *
        periodicComplexReceiverDerivativeModeSum E v x j i) periodicTorusMeasure :=
    (hcont j i).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun i _ => hInt j i)]
  calc
    _ = ∑ j : Fin 3, ∑ i : Fin 3, ∑ q ∈ E, ∑ n ∈ N, F j i q n := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_finset_sum _ (fun i _ => hInt j i)]
      exact Finset.sum_congr rfl fun i _ => integral_periodicComplexModeSum_mul_receiver E N K a b v hb j i
    _ = ∑ j : Fin 3, ∑ q ∈ E, ∑ n ∈ N, ∑ i : Fin 3, F j i q n := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ q ∈ E, ∑ n ∈ N, ∑ j : Fin 3, ∑ i : Fin 3, F j i q n := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      unfold periodicRawConvectionWork
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun n _ => ?_
      let F₀ (j : Fin 3) := frequencyUnit * (q j : ℂ) * a n j
      let F₁ (i : Fin 3) := conj (v q i) * b (q - n) i
      have h₀ : (∑ j, F₀ j) = frequencyUnit * waveDot q (a n) := by
        rw [waveDot, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
      change (∑ j : Fin 3, ∑ i : Fin 3, F₀ j * F₁ i) =
        (frequencyUnit * waveDot q (a n)) * ∑ i : Fin 3, F₁ i
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, h₀]

end NavierStokes
