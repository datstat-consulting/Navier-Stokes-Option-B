import PeriodicDyadicBands
import PeriodicDyadicKernel
import PeriodicAnnularBoundaryLayer

open scoped ContDiff

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A fixed compact profile normalized at `scale` has uniform lattice
    differences at every analysis scale at most `D * scale`. -/
theorem exists_waveRescaled_shell_difference_bounds {p : V → ℝ}
    (hp : ContDiff ℝ ∞ p) (hpC : HasCompactSupport p) {D : ℝ} (hD : 0 ≤ D) (m : ℕ) :
    ∃ G ≥ (0 : ℝ), ∀ {scale : ℝ}, 0 < scale → ∀ {k : ℤ}, periodicDyadicScale k ≤ D * scale →
      ∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r]
          (fun q : WaveVector => (p (scale⁻¹ • euclideanWaveVector q) : ℂ))) n‖ ≤
          G / periodicDyadicScale k ^ r := by
  let f : Space → ℝ := p ∘ chart.symm
  have hf : ContDiff ℝ ∞ f := hp.comp chart.symm.contDiff
  have hfc : HasCompactSupport f := hpC.comp_homeomorph chart.symm.toHomeomorph
  have h (r : ℕ) := norm_waveRescaled_iterate_axis_fwdDiff_le hfc hf
    (fun x hx => image_eq_zero_of_notMem_tsupport hx) r
  choose C hC hDiff using h
  let G := ∑ r ∈ Finset.range (m + 1), C r * D ^ r
  refine ⟨G, Finset.sum_nonneg (fun r _ => mul_nonneg (hC r) (pow_nonneg hD _)), ?_⟩
  intro scale hs k hk r hr l n
  let R := periodicDyadicScale k
  let w (q : WaveVector) := p (scale⁻¹ • euclideanWaveVector q)
  have hMap : (fun q : WaveVector => f (fun j => (q j : ℝ) / scale)) = w := by
    funext q
    change p (chart.symm (fun j => (q j : ℝ) / scale)) = p (scale⁻¹ • euclideanWaveVector q)
    congr 1
    ext j
    simp [euclideanWaveVector, div_eq_mul_inv, mul_comm]
  rw [show ((fwdDiff (Pi.single l (1 : ℤ)))^[r] (fun q : WaveVector => (w q : ℂ))) n =
      (↑(((fwdDiff (Pi.single l (1 : ℤ)))^[r] w) n) : ℂ) from
    map_iterate_fwdDiff Complex.ofRealHom.toAddMonoidHom (Pi.single l (1 : ℤ)) w r n, Complex.norm_real, ← hMap]
  refine (hDiff r l hs n).trans ?_
  have hR := periodicDyadicScale_pos k
  change C r / scale ^ r ≤ G / R ^ r
  apply (le_div_iff₀ (pow_pos hR r)).2
  calc
    C r / scale ^ r * R ^ r = C r * (R / scale) ^ r := by rw [div_pow]; ring
    _ ≤ C r * D ^ r := by
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_nonneg hR.le hs.le)
        ((div_le_iff₀ hs).2 hk) r) (hC r)
    _ ≤ G := Finset.single_le_sum (fun j _ => mul_nonneg (hC j) (pow_nonneg hD j))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))

#print axioms exists_waveRescaled_shell_difference_bounds

end NavierStokes
