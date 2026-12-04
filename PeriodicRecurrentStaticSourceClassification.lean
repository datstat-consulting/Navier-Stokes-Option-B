import PeriodicRecurrentStaticMarkedRetest

open MeasureTheory Set

namespace NavierStokes

open RecurrentBlockBandExit

/-- The reset-floor receiver work coefficient in root-normalized units. -/
theorem resetFloor_static_debit_coefficient {scale floor : ℝ} (hscale : 0 < scale)
    (hfloor : heatInputFloor scale / 4 ≤ floor) :
    let M := min floor (heatInputFloor scale / 4) / 2
    scale * (M ^ 3 * Real.sqrt M) * (M ^ 6)⁻¹ =
      (2048 : ℝ) ^ (5 / 2 : ℝ) * scale ^ (-(1 / 4 : ℝ)) := by
  intro M
  have hM : M = Real.sqrt scale / 2048 := by
    dsimp only [M]
    rw [min_eq_right hfloor]
    unfold heatInputFloor
    ring
  have hMpos : 0 < M := hM.symm ▸ div_pos (Real.sqrt_pos.mpr hscale) (by norm_num)
  have hpow : (M ^ 3 * Real.sqrt M) * (M ^ 6)⁻¹ = M ^ (-(5 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast M 3, Real.sqrt_eq_rpow, ← Real.rpow_natCast M 6,
      ← Real.rpow_neg hMpos.le, ← Real.rpow_add hMpos, ← Real.rpow_add hMpos]
    norm_num
  rw [mul_assoc, hpow, hM, Real.div_rpow (Real.sqrt_nonneg _) (by norm_num),
    Real.sqrt_eq_rpow, ← Real.rpow_mul hscale.le,
    Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2048), div_inv_eq_mul]
  calc
    _ = (2048 : ℝ) ^ (5 / 2 : ℝ) * (scale ^ (1 : ℝ) * scale ^ (-(5 / 4 : ℝ))) := by
      rw [Real.rpow_one, show (1 / 2 : ℝ) * -(5 / 2) = -(5 / 4) by norm_num]
      ring
    _ = _ := by rw [← Real.rpow_add hscale, show (1 : ℝ) + -(5 / 4) = -(1 / 4) by norm_num]

set_option maxHeartbeats 2100000 in
/-- On the prefix ending at the signed crossing, all widened masks share
    either the physical annulus cap and its marked work bound or the same
    earlier floor-receiver heat hit. The work bound uses the actual reset floor. -/
theorem SolvesOn.exists_resetFloor_static_marked_debit_or_heat
    {T ν r ledger payment : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : 0 ≤ r) (hrLedger : r ≤ ledger) (hledger : ledger < T) (hpayment : 0 < payment) :
    ∃ C > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ {scale floor q : ℝ},
      Λ ≤ scale → heatInputFloor scale / 4 ≤ floor → r ≤ q → q < T →
      let M := min floor (heatInputFloor scale / 4) / 2
      let η := (M ^ 6)⁻¹
      ((∀ t ∈ Icc r q, periodicFloorReceiverEnergy M u t ≤ η ^ 2) ∧
        ∀ {K : Finset ℤ} {N : ℕ} {E : Finset WaveVector} {L : ℝ}
          (G : PeriodicRetainedTransitionTest K N E L),
          (∀ k ∈ K, M ≤ periodicDyadicScale k) →
          ∀ (J : Finset OwnershipSpatialSourceIndex) (marked : Finset OwnershipInputPacketIndex),
          let debit := C * scale ^ (-(1 / 4 : ℝ)) * (dissipationMeasure T ν 0 u (Ioc r q)).toReal
          scale * (ν * |G.floorLowLowMarkedWork hu M J marked r q|) ≤ debit ∧
          scale * (ν * |G.floorLowLowWork hu M r q|) ≤ debit) ∨
      ∃ t ∈ Ioo ledger q, periodicFloorReceiverEnergy M u t = η ^ 2 ∧
        (∀ v ∈ Ico r t, periodicFloorReceiverEnergy M u v < η ^ 2) ∧
        let a := ownershipHeatWindowStart ν 1 (Real.sqrt M * η) (Real.sqrt M * η) M r t
        ledger < a ∧ hu.HasFloorReceiverHeatPackets M η r t ∧
          (payment ≤ (dissipationMeasure T ν 0 u (Ioc a t)).toReal ∨
            ∀ K : Finset ℤ, hu.HasFloorReceiverQueueParent M η r t payment K) := by
  obtain ⟨C, hC, hwork⟩ := hu.exists_floorLowLowWork_dissipation_bound hν
  obtain ⟨Q, _, hannulus⟩ := hu.exists_floorReceiver_cap_or_late_heat hν hmean hr hrLedger hledger hpayment
  let Λ := max ((2048 : ℝ) ^ 2) (Q * (2048 : ℝ) ^ 2)
  refine ⟨C * (2048 : ℝ) ^ (5 / 2 : ℝ), by positivity, Λ,
    (show (1 : ℝ) ≤ 2048 ^ 2 by norm_num).trans (le_max_left _ _), ?_⟩
  intro scale floor q hΛ hfloor hrq hq M η
  have hscale : (1 : ℝ) ≤ scale := (by norm_num : (1 : ℝ) ≤ 2048 ^ 2).trans ((le_max_left _ _).trans hΛ)
  have hMscale : M = Real.sqrt scale / 2048 := by
    dsimp only [M]
    rw [min_eq_right hfloor]
    unfold heatInputFloor
    ring
  have hM : 1 ≤ M := by
    rw [hMscale, le_div_iff₀ (by norm_num : (0 : ℝ) < 2048), one_mul]
    exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 2048) (zero_le_one.trans hscale)).mpr
      ((le_max_left _ _).trans hΛ)
  have hMpos := zero_lt_one.trans_le hM
  have hη : 0 < η := inv_pos.mpr (pow_pos hMpos 6)
  have hQ : Q ≤ M ^ 2 := by
    rw [hMscale, div_pow, Real.sq_sqrt (zero_le_one.trans hscale)]
    exact (le_div_iff₀ (by norm_num)).mpr ((le_max_right _ _).trans hΛ)
  rcases hannulus hM hQ hq with hcap | ⟨t, ht, hhit, hfirst, hfresh, hpackets, hpay | hinput⟩
  · refine Or.inl ⟨hcap, ?_⟩
    intro K N E L G hKM J marked debit
    have henergy (t : ℝ) (ht : t ∈ Icc r q) : G.floorReceiverEnergy M u t ≤ η ^ 2 :=
      (G.floorReceiverEnergy_le_physical u t).trans (hcap t ht)
    obtain ⟨hmarked, hlow⟩ := hwork G hM hKM J marked hr hrq hq hη henergy
    rw [G.floorLowLowMarkedWork_eq_band hu hKM J marked]
    have hdebit (x : ℝ)
        (hx : x ≤ C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r q)).toReal) :
        scale * x ≤ debit := calc
      _ ≤ scale * (C * (M ^ 3 * Real.sqrt M) * η * (dissipationMeasure T ν 0 u (Ioc r q)).toReal) :=
        mul_le_mul_of_nonneg_left hx (zero_le_one.trans hscale)
      _ = C * (scale * (M ^ 3 * Real.sqrt M) * η) *
          (dissipationMeasure T ν 0 u (Ioc r q)).toReal := by ring
      _ = _ := by
        rw [resetFloor_static_debit_coefficient (zero_lt_one.trans_le hscale) hfloor]
        dsimp only [debit]
        ring
    exact ⟨hdebit _ hmarked, hdebit _ hlow⟩
  · exact Or.inr ⟨t, ht, hhit, hfirst, hfresh, hpackets, Or.inl hpay⟩
  · exact Or.inr ⟨t, ht, hhit, hfirst, hfresh, hpackets, Or.inr fun K =>
      hinput.exists_queueParentBefore hν hMpos hη hr (hrLedger.trans_lt ht.1) (ht.2.trans hq) K⟩

#print axioms SolvesOn.exists_resetFloor_static_marked_debit_or_heat

end NavierStokes
