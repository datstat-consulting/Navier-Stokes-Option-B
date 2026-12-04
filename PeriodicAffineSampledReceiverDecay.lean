import PeriodicAffineSampledReceiverKernel

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal

namespace NavierStokes

theorem periodicAffineReceiverKernelAmplitude_zero_of_notMem (k : ℤ) (gate : WaveVector → ℂ)
    (q : WaveVector) (i j : Fin 3) {n : WaveVector} (hn : n ∉ periodicDyadicBandModes k) :
    periodicAffineReceiverKernelAmplitude k gate q i j n = 0 := by
  simp only [periodicAffineReceiverKernelAmplitude, periodicAnnularLeraySymbol_eq,
    periodicDyadicBand_eq_zero_of_notMem hn, zero_mul, Complex.ofReal_zero, mul_zero]

private theorem periodicAffineReceiverKernelAmplitude_finiteSupport (k : ℤ) (gate : WaveVector → ℂ)
    (q : WaveVector) (i j : Fin 3) : (periodicAffineReceiverKernelAmplitude k gate q i j).HasFiniteSupport :=
  (periodicDyadicBandModes k).finite_toSet.subset fun _ hn =>
    by_contra fun h => hn (periodicAffineReceiverKernelAmplitude_zero_of_notMem k gate q i j h)

private theorem periodicAffineReceiverFourierKernel_eq_tsum_of_gate_support
    (k : ℤ) (E : Finset WaveVector) (gate : WaveVector → ℂ)
    (hg : ∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0)
    (q : WaveVector) (i j : Fin 3) (x : PacketTorus) :
    periodicAffineReceiverFourierKernel k E gate q i j x =
      ∑' n, UnitAddTorus.mFourier n x * periodicAffineReceiverKernelAmplitude k gate q i j n := by
  rw [periodicAffineReceiverFourierKernel_eq_fullBand_of_gate_support k E gate hg,
    periodicAffineReceiverFourierKernel, Finset.inter_self]
  rw [tsum_eq_sum (s := periodicDyadicBandModes k) fun n hn => by
    rw [periodicAffineReceiverKernelAmplitude_zero_of_notMem k gate q i j hn, mul_zero]]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Absolute spatial decay of the exact gated receiver kernel follows from
    the absolute lattice difference bounds for its smooth Fourier amplitude. -/
theorem norm_periodicAffineReceiverFourierKernel_le_of_difference_bounds
    (k : ℤ) (E : Finset WaveVector) (gate : WaveVector → ℂ)
    (hg : ∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0)
    (q : WaveVector) (i j : Fin 3) (m : ℕ) {R C : ℝ} (hR : 0 < R)
    (hzero : (∑' n, ‖periodicAffineReceiverKernelAmplitude k gate q i j n‖) ≤ C)
    (hdiff : ∀ l : Fin 3, (∑' n, ‖((fwdDiff (Pi.single l (1 : ℤ)))^[m]
      (periodicAffineReceiverKernelAmplitude k gate q i j)) n‖) ≤ C / R ^ m)
    (x : PacketTorus) :
    ‖periodicAffineReceiverFourierKernel k E gate q i j x‖ ≤ (2 : ℝ) ^ m * C / (1 + R * ‖x‖) ^ m := by
  let a := periodicAffineReceiverKernelAmplitude k gate q i j
  let H := periodicAffineReceiverFourierKernel k E gate q i j x
  have ha : a.HasFiniteSupport := periodicAffineReceiverKernelAmplitude_finiteSupport k gate q i j
  have hH : H = ∑' n, UnitAddTorus.mFourier n x * a n :=
    periodicAffineReceiverFourierKernel_eq_tsum_of_gate_support k E gate hg q i j x
  have hBase : ‖H‖ ≤ C := (congrArg norm hH).le.trans ((norm_tsum_periodicCharacter_mul_le ha x).trans hzero)
  obtain ⟨l, _, hl⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun l => ‖x l‖) Finset.univ_nonempty
  have hx : ‖x‖ = ‖x l‖ := le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg (x l))).mpr (fun j => hl j (Finset.mem_univ j))) (norm_le_pi_norm x l)
  let d : WaveVector := Pi.single l 1
  have hFourier : (UnitAddTorus.mFourier (-d) x - 1) ^ m * H =
      ∑' n, UnitAddTorus.mFourier n x * ((fwdDiff d)^[m] a) n := by
    rw [hH]
    exact (tsum_periodicCharacter_mul_iterate_forwardDiff ha d x m).symm
  have hsmall : ‖x‖ ^ m * ‖H‖ ≤ C / R ^ m := by
    calc
      _ ≤ ‖UnitAddTorus.mFourier (-d) x - 1‖ ^ m * ‖H‖ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg H)
        apply pow_le_pow_left₀ (norm_nonneg _)
        rw [hx]
        exact (by linarith only [norm_nonneg (x l)] : ‖x l‖ ≤ 4 * ‖x l‖).trans
          (norm_periodicCoordinate_mul_four_le_character_sub_one x l)
      _ = ‖∑' n, UnitAddTorus.mFourier n x * ((fwdDiff d)^[m] a) n‖ := by
        rw [← norm_pow, ← norm_mul, hFourier]
      _ ≤ _ := (norm_tsum_periodicCharacter_mul_le (hasFiniteSupport_iterate_fwdDiff ha d m) x).trans (hdiff l)
  have hscaled : (R * ‖x‖) ^ m * ‖H‖ ≤ C := by
    simpa only [mul_pow, mul_assoc, mul_left_comm, mul_comm] using (le_div_iff₀ (pow_pos hR _)).mp hsmall
  exact le_two_pow_mul_div_one_add_pow_of_le m (norm_nonneg H) (mul_nonneg hR.le (norm_nonneg x)) hBase hscaled

end NavierStokes
