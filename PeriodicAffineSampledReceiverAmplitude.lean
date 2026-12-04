import PeriodicAffineSampledReceiverDecay

open Set
open scoped ComplexConjugate

namespace NavierStokes

/-- The gated matrix amplitude is the conjugate of the actual polarized
    Gaussian/Leray atom at the spatial origin, multiplied by the gate. -/
theorem periodicAffineReceiverKernelAmplitude_eq_conj_atom
    (k : ℤ) (gate : WaveVector → ℂ) (q : WaveVector) (i j : Fin 3) (n : WaveVector) :
    periodicAffineReceiverKernelAmplitude k gate q i j n =
      gate n * conj (periodicSolenoidalPacketModes (periodicGaussianWindow (periodicDyadicScale k))
        (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q) (Pi.single j (1 : ℂ)) n i) := by
  have hproj : (periodicAnnularLeraySymbol i j k n : ℂ) =
      (periodicDyadicBand k n : ℂ) * lerayMode n (Pi.single j (1 : ℂ)) i := by
    simpa [Pi.single_apply, mul_ite] using periodicAnnularLeraySymbol_apply i k n (Pi.single j (1 : ℂ))
  have hchar : UnitAddTorus.mFourier (-n) (0 : PacketTorus) = 1 := by
    have h : torusPoint (0 : Space) = (0 : PacketTorus) := by funext l; simp [torusPoint]
    rw [← h, ← show modeCharacter (-n) (0 : Space) = UnitAddTorus.mFourier (-n)
      (torusPoint (0 : Space)) from modeCharacter_eq_mFourier (-n) 0]
    simp [modeCharacter]
  by_cases hn : n ∈ periodicDyadicBandModes k
  · rw [periodicSolenoidalPacketModes_eq, if_pos hn]
    simp only [hchar, mul_one, Pi.smul_apply, smul_eq_mul]
    rw [periodicAffineReceiverKernelAmplitude, ← mul_right_comm (↑(periodicDyadicBand k n) : ℂ),
      ← hproj, map_mul, Complex.conj_ofReal]
    ring
  · rw [periodicAffineReceiverKernelAmplitude_zero_of_notMem k gate q i j hn,
      periodicSolenoidalPacketModes_eq, if_neg hn]
    simp

private theorem iterate_forwardDiff_eq_zero_of_window (a : WaveVector → ℂ) (d : WaveVector)
    (m : ℕ) (n : WaveVector) (h : ∀ s ≤ m, a (n + s • d) = 0) : ((fwdDiff d)^[m] a) n = 0 := by
  induction m generalizing n with
  | zero => simpa using h 0 le_rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    change ((fwdDiff d)^[m] a) (n + d) - ((fwdDiff d)^[m] a) n = 0
    have h₀ := ih n fun s hs => h s (hs.trans (Nat.le_succ m))
    have h₁ := ih (n + d) fun s hs => by
      rw [show (n + d) + s • d = n + (s + 1) • d by
        rw [succ_nsmul, add_assoc, add_comm d (s • d)]]
      exact h (s + 1) (Nat.succ_le_succ hs)
    rw [h₁, h₀, sub_zero]

/-- The sampled receiver amplitude has the required absolute lattice
    difference bounds once its gate has uniform rescaled differences. -/
theorem periodicAffineReceiverKernelAmplitude_iterate_axis_fwdDiff_l1_le (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (gate : WaveVector → ℂ) {G : ℝ}, 0 ≤ G →
      let R := periodicDyadicScale k
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / R ^ r) →
      ∀ (q : WaveVector) (i j l : Fin 3),
        (∑' n, ‖((fwdDiff (Pi.single l (1 : ℤ)))^[m]
          (periodicAffineReceiverKernelAmplitude k gate q i j)) n‖) ≤
          C * G * (R * Real.sqrt R) / R ^ m := by
  classical
  choose D hD hAtom using norm_periodicDyadicSolenoidalPacketModes_origin_iterate_axis_fwdDiff_le
  let M := ∑ r ∈ Finset.range (m + 1), D r
  have hM : 0 ≤ M := Finset.sum_nonneg fun r _ => hD r
  have hDM {r : ℕ} (hr : r ≤ m) : D r ≤ M :=
    Finset.single_le_sum (fun t _ => hD t) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  let V := (8 / (2 * Real.pi) + 3) ^ 3
  refine ⟨(m + 1 : ℕ) * V * (2 : ℝ) ^ m * M, by dsimp only [V]; positivity, ?_⟩
  intro k hk gate G hG R hGate q i j l
  have hR : 0 < R := periodicDyadicScale_pos k
  have hR₁ : 1 ≤ R := by simpa only [periodicDyadicScale, zpow_zero] using periodicDyadicScale_mono hk
  let d : WaveVector := Pi.single l 1
  let a := periodicAffineReceiverKernelAmplitude k gate q i j
  let e : ComplexVelocity := Pi.single j 1
  let u (n : WaveVector) := periodicSolenoidalPacketModes (periodicGaussianWindow R)
    (periodicDyadicBandModes k) (periodicDyadicBand k) (0, q) e n i
  let U := (starRingEnd ℂ).toAddMonoidHom ∘ u
  have he : ‖e‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro t
    by_cases ht : t = j <;> simp [e, ht]
  have hU (r : ℕ) (hr : r ≤ m) (n : WaveVector) :
      ‖((fwdDiff d)^[r] U) n‖ ≤ (M / (R * Real.sqrt R)) * R⁻¹ ^ r := by
    have h := hAtom r hk q e i l n
    rw [show ((fwdDiff d)^[r] U) n = conj (((fwdDiff d)^[r] u) n) from
      map_iterate_fwdDiff (starRingEnd ℂ).toAddMonoidHom d u r n, Complex.norm_conj]
    calc
      _ ≤ D r * ‖e‖ / ((R * Real.sqrt R) * R ^ r) := h
      _ ≤ M / ((R * Real.sqrt R) * R ^ r) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (mul_le_of_le_one_right (hD r) he).trans (hDM hr)
      _ = _ := by simp only [div_eq_mul_inv, mul_inv_rev, inv_pow, mul_left_comm, mul_comm]
  have ha : a = gate * U := funext fun n => periodicAffineReceiverKernelAmplitude_eq_conj_atom k gate q i j n
  have hpoint (n : WaveVector) : ‖((fwdDiff d)^[m] a) n‖ ≤
      (2 : ℝ) ^ m * G * (M / (R * Real.sqrt R)) * R⁻¹ ^ m := by
    rw [ha]
    apply norm_iterate_fwdDiff_mul_le d (inv_nonneg.mpr hR.le) hG (div_nonneg hM (by positivity)) _ hU
    intro r hr n
    simpa only [div_eq_mul_inv, inv_pow] using hGate r hr l n
  let B := periodicDyadicBandModes k
  let F := (Finset.range (m + 1)).biUnion (fun s => B.map (Equiv.addRight (-(s • d))).toEmbedding)
  have hoff (n : WaveVector) (hn : n ∉ F) : ((fwdDiff d)^[m] a) n = 0 := by
    apply iterate_forwardDiff_eq_zero_of_window
    intro s hs
    apply periodicAffineReceiverKernelAmplitude_zero_of_notMem
    intro h
    apply hn
    exact Finset.mem_biUnion.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_succ_of_le hs),
      Finset.mem_map.mpr ⟨n + s • d, h, by simp⟩⟩
  have hCard : (F.card : ℝ) ≤ (m + 1 : ℕ) * (V * R ^ 3) := by
    have hn : F.card ≤ (m + 1) * B.card := by
      dsimp only [F]
      refine Finset.card_biUnion_le.trans_eq ?_
      simp [Finset.card_map]
    exact (by exact_mod_cast hn : (F.card : ℝ) ≤ (m + 1 : ℕ) * (B.card : ℝ)).trans
      (mul_le_mul_of_nonneg_left (card_periodicDyadicBandModes_le hR₁) (by positivity))
  rw [tsum_eq_sum (s := F) fun n hn => by rw [hoff n hn, norm_zero]]
  calc
    _ ≤ ∑ _n ∈ F, (2 : ℝ) ^ m * G * (M / (R * Real.sqrt R)) * R⁻¹ ^ m :=
      Finset.sum_le_sum fun n _ => hpoint n
    _ = (F.card : ℝ) * ((2 : ℝ) ^ m * G * (M / (R * Real.sqrt R)) * R⁻¹ ^ m) := by simp [nsmul_eq_mul]
    _ ≤ ((m + 1 : ℕ) * (V * R ^ 3)) * ((2 : ℝ) ^ m * G * (M / (R * Real.sqrt R)) * R⁻¹ ^ m) :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by
      have hScale : R ^ 3 / (R * Real.sqrt R) = R * Real.sqrt R := by
        apply (div_eq_iff (mul_ne_zero hR.ne' (Real.sqrt_pos.2 hR).ne')).2
        have hSqrt : Real.sqrt R * Real.sqrt R = R := by simpa only [pow_two] using Real.sq_sqrt hR.le
        rw [mul_mul_mul_comm, hSqrt]
        ring
      calc
        _ = ((m + 1 : ℕ) * V * (2 : ℝ) ^ m * M) * G * (R ^ 3 / (R * Real.sqrt R)) / R ^ m := by
          rw [inv_pow]
          ring
        _ = _ := by rw [hScale]

/-- A smooth gate with shell-scale difference bounds gives absolute spatial
    decay of the exact matrix kernel on the receiver's finite section. -/
theorem norm_periodicAffineReceiverFourierKernel_le_of_gate_differences (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {k : ℤ}, 0 ≤ k → ∀ (E : Finset WaveVector) (gate : WaveVector → ℂ) {G : ℝ}, 0 ≤ G →
      (∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0) →
      let R := periodicDyadicScale k
      (∀ r ≤ m, ∀ (l : Fin 3) (n : WaveVector),
        ‖((fwdDiff (Pi.single l (1 : ℤ)))^[r] gate) n‖ ≤ G / R ^ r) →
      ∀ (q : WaveVector) (i j : Fin 3) (x : PacketTorus),
        ‖periodicAffineReceiverFourierKernel k E gate q i j x‖ ≤
          C * G * (R * Real.sqrt R) / (1 + R * ‖x‖) ^ m := by
  obtain ⟨A₀, hA₀, h₀⟩ := periodicAffineReceiverKernelAmplitude_iterate_axis_fwdDiff_l1_le 0
  obtain ⟨Aₘ, _, hₘ⟩ := periodicAffineReceiverKernelAmplitude_iterate_axis_fwdDiff_l1_le m
  let A := max A₀ Aₘ
  have hA : 0 ≤ A := hA₀.trans (le_max_left _ _)
  refine ⟨(2 : ℝ) ^ m * A, by positivity, ?_⟩
  intro k hk E gate G hG hg R hgate q i j x
  have hR : 0 < R := periodicDyadicScale_pos k
  have hb (a b : ℝ) (hab : a ≤ b) : a * G * (R * Real.sqrt R) ≤ b * G * (R * Real.sqrt R) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hab hG) (by positivity)
  have hbase : (∑' n, ‖periodicAffineReceiverKernelAmplitude k gate q i j n‖) ≤ A * G * (R * Real.sqrt R) := by
    have h := h₀ hk gate hG (fun r hr l n => hgate r (hr.trans (Nat.zero_le m)) l n) q i j 0
    exact (by simpa only [Function.iterate_zero_apply, pow_zero, div_one] using h :
      (∑' n, ‖periodicAffineReceiverKernelAmplitude k gate q i j n‖) ≤ A₀ * G * (R * Real.sqrt R)).trans
        (hb _ _ (le_max_left _ _))
  have hdiff (l : Fin 3) : (∑' n, ‖((fwdDiff (Pi.single l (1 : ℤ)))^[m]
      (periodicAffineReceiverKernelAmplitude k gate q i j)) n‖) ≤ A * G * (R * Real.sqrt R) / R ^ m :=
    (hₘ hk gate hG hgate q i j l).trans (div_le_div_of_nonneg_right (hb _ _ (le_max_right _ _)) (by positivity))
  simpa only [mul_assoc] using
    norm_periodicAffineReceiverFourierKernel_le_of_difference_bounds k E gate hg q i j m hR hbase hdiff x

end NavierStokes
