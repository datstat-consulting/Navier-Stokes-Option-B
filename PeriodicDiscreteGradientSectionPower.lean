import PeriodicDiscreteUniformReconstruction
import GradientPlancherel

open scoped ContDiff

namespace NavierStokes

/-- The projected Fourier canvas of the physical gradient-amplitude
    signal used by the two inverse-gradient registry inputs. -/
noncomputable def periodicDiscreteGradientSectionSignal (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (u : Space → Space) (i : Fin 3) : PeriodicMeanZeroL2 :=
  periodicDiscreteFiniteSectionSignal E hE₀ (fun n => gradientAmplitude u (n, i))

/-- The physical gradient energy pays the two equal input signal norms
    of the exact finite registry work. -/
theorem sq_sum_norm_periodicDiscreteGradientSectionSignal_le
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E) {u : Space → Space}
    (hu : ContDiff ℝ ∞ u) (hper : PeriodicField u) (cell : Space) :
    (∑ i : Fin 3, ‖periodicDiscreteGradientSectionSignal E hE₀ u i‖) ^ 2 ≤
      3 * cellIntegral cell (gradientSquared u) := by
  let f := periodicDiscreteGradientSectionSignal E hE₀ u
  have hPlancherel := gradientAmplitude_hasSum_sq hu hper cell
  have hMode (i : Fin 3) :
      ‖f i‖ ^ 2 = ∑ n ∈ E, ‖gradientAmplitude u (n, i)‖ ^ 2 := by
    change ‖periodicModeSynthesis E (fun n => gradientAmplitude u (n, i))‖ ^ 2 = _
    exact norm_sq_periodicModeSynthesis _ _
  have hEnergy : (∑ i : Fin 3, ‖f i‖ ^ 2) ≤ cellIntegral cell (gradientSquared u) := by
    calc
      _ = ∑ n ∈ E, ∑ i : Fin 3, ‖gradientAmplitude u (n, i)‖ ^ 2 := by
        simp only [hMode]
        exact Finset.sum_comm
      _ = ∑ z ∈ E ×ˢ (Finset.univ : Finset (Fin 3)), ‖gradientAmplitude u z‖ ^ 2 := by
        rw [Finset.sum_product]
      _ ≤ _ := (hPlancherel.summable.sum_le_tsum _ (fun z _ => sq_nonneg ‖gradientAmplitude u z‖)).trans_eq
        hPlancherel.tsum_eq
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
    (fun i => ‖f i‖) (fun _ => (1 : ℝ))
  have hFinite : (∑ i : Fin 3, ‖f i‖) ^ 2 ≤ 3 * (∑ i : Fin 3, ‖f i‖ ^ 2) := by
    simpa only [mul_one, one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat, mul_comm] using hCS
  exact hFinite.trans (mul_le_mul_of_nonneg_left hEnergy (by norm_num))

end NavierStokes
