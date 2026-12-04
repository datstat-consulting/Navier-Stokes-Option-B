import PeriodicRegisteredHighLowSplit
import OwnershipResidualInputPower

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical Topology

namespace NavierStokes

set_option maxHeartbeats 8000000 in
/-- A charged high-first bundle on a short physical prefix forces power
    at the chart scale on one above-floor input side of a charged subset. -/
theorem SolvesOn.exists_scaled_activity_of_short_highFirst_bundle
    {T ν d duration ratio : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hd : 0 < d) (hduration : 0 < duration) (hratio : 0 ≤ ratio) :
    ∃ frontier > (0 : ℝ), ∀ {scale rootScale start finish : ℝ},
      0 < scale → 0 < rootScale → rootScale ≤ ratio * scale →
      0 ≤ start → start < finish → finish < T → scale ^ 2 * (finish - start) ≤ duration →
      ∀ P : Finset OwnershipInteractionPacketIndex,
      (∀ j ∈ P, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale) j.2.1) →
      d ^ 2 ≤ affineBundleChargeSq hu start finish P →
      ∃ second : Bool, ∃ Q ⊆ P,
        d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish Q ∧
        (∀ j ∈ Q, ownershipInputPacketAboveFloor (RecurrentBlockBandExit.heatInputFloor rootScale)
          (if second then j.2.2 else j.2.1)) ∧
        ∃ t ∈ Ioo start finish,
          scale * frontier ≤ hu.ownershipInputClusterPower
            (Q.image (fun j => if second then j.2.2 else j.2.1)) t := by
  classical
  let B := 1 + ratio * cellEnergy 0 u₀ / 4096
  have henergy : 0 ≤ cellEnergy 0 u₀ := cellEnergy_nonneg 0 u₀
  have hB₁ : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  have hB : 0 < B := zero_lt_one.trans_le hB₁
  let slope := d ^ 2 / (4 * duration * B)
  have hslope : 0 < slope := div_pos (sq_pos_of_pos hd) (by positivity)
  let frontier := min 1 slope
  have hfrontier : 0 < frontier := lt_min zero_lt_one hslope
  refine ⟨frontier, hfrontier, ?_⟩
  intro scale rootScale start finish hscale hroot hratioScale hstart hinterval hfinish hwindow P hFirst hMass
  let floor := RecurrentBlockBandExit.heatInputFloor rootScale
  have hfloor : 0 < floor := by dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]; positivity
  have hfloorSq : (4 * floor) ^ 2 = rootScale / 4096 := by
    have hsqrt := Real.sq_sqrt hroot.le
    dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
    nlinarith only [hsqrt]
  let first (j : OwnershipInteractionPacketIndex) := j.2.1
  let second (j : OwnershipInteractionPacketIndex) := j.2.2
  let high (j : OwnershipInteractionPacketIndex) := ownershipInputPacketAboveFloor floor (second j)
  let highPairs := P.filter high
  let lowPairs := P.filter (fun j => ¬ high j)
  have hsplit : affineBundleChargeSq hu start finish highPairs + affineBundleChargeSq hu start finish lowPairs =
      affineBundleChargeSq hu start finish P := Finset.sum_filter_add_sum_filter_not P high _
  let small := d / Real.sqrt 2
  have hsmall : 0 < small := div_pos hd (by positivity)
  have hsq : small ^ 2 = d ^ 2 / 2 := by
    dsimp only [small]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  let W := duration * B / scale
  have hW : 0 < W := div_pos (mul_pos hduration hB) hscale
  have hwidth : finish - start ≤ duration / scale ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hscale)).mpr (by simpa only [mul_comm] using hwindow)
  have hforce (Q : Finset OwnershipInteractionPacketIndex)
      (hmass : d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish Q)
      (hcap : ∀ t ∈ Ioo start finish, hu.ownershipInputClusterPower (Q.image second) t ≤ scale * B) :
      ∃ t ∈ Ioo start finish, scale * frontier ≤ hu.ownershipInputClusterPower (Q.image first) t := by
    let L := Q.image second
    let H := Q.image first
    have hLi : IntegrableOn (hu.ownershipInputClusterPower L) (Ioo start finish) :=
      (hu.continuousOn_ownershipInputClusterPower hfinish L).integrableOn_compact isCompact_Icc
        |>.mono_set (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hstart))
    have hbudget : (∫ t in Ioc start finish, hu.ownershipInputClusterPower L t) ≤ W := by
      rw [integral_Ioc_eq_integral_Ioo]
      calc
        _ ≤ ∫ _ : ℝ in Ioo start finish, scale * B :=
          setIntegral_mono_on hLi (integrable_const _) measurableSet_Ioo hcap
        _ = (scale * B) * (finish - start) := by
          rw [← integral_Ioc_eq_integral_Ioo, setIntegral_const, measureReal_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hinterval.le), smul_eq_mul, mul_comm]
        _ ≤ (scale * B) * (duration / scale ^ 2) :=
          mul_le_mul_of_nonneg_left hwidth (mul_nonneg hscale.le hB.le)
        _ = W := by
          dsimp only [W]
          field_simp [hscale.ne']
    have hcharge : small ^ 2 ≤ ∑ j ∈ Q, ‖∫ t in Ioc start finish,
        ⟪ownershipInteractionPacketAtom (r := start) (s := finish) j t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
      rw [hsq]
      exact hmass
    obtain ⟨t, ht, hp⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
      hstart hinterval hfinish hsmall hW Q L H false
      (fun j hj => Finset.mem_image_of_mem second hj) (fun j hj => Finset.mem_image_of_mem first hj)
      hbudget hcharge
    have hlevel : small ^ 2 / (2 * W) = scale * slope := by
      rw [hsq]
      dsimp only [W, slope]
      field_simp [hscale.ne', hduration.ne', hB.ne']
      <;> ring
    refine ⟨t, ht, ?_⟩
    have hfrontier' : frontier ≤ slope := min_le_right _ _
    exact (mul_le_mul_of_nonneg_left hfrontier' hscale.le).trans (hlevel ▸ hp)
  by_cases hHighMass : d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish highPairs
  · by_cases hOther : ∃ t ∈ Ioo start finish,
        scale * frontier ≤ hu.ownershipInputClusterPower (highPairs.image second) t
    · exact ⟨true, highPairs, Finset.filter_subset _ _, hHighMass,
        fun j hj => (Finset.mem_filter.mp hj).2, hOther⟩
    · have hcap (t : ℝ) (ht : t ∈ Ioo start finish) :
          hu.ownershipInputClusterPower (highPairs.image second) t ≤ scale * B := by
        have hbelow : hu.ownershipInputClusterPower (highPairs.image second) t < scale * frontier :=
          lt_of_not_ge fun h => hOther ⟨t, ht, h⟩
        exact hbelow.le.trans (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hB₁) hscale.le)
      exact ⟨false, highPairs, Finset.filter_subset _ _, hHighMass,
        fun j hj => hFirst j (Finset.filter_subset _ _ hj), hforce highPairs hHighMass hcap⟩
  · have hLowMass : d ^ 2 / 2 ≤ affineBundleChargeSq hu start finish lowPairs := by
      linarith only [hMass, hsplit, lt_of_not_ge hHighMass]
    have hband (k : WaveVector) (hk : k ∈ ownershipInputClusterModes (lowPairs.image second)) :
        frequencyMagnitude k ≤ 4 * floor := by
      obtain ⟨j, hj, hk⟩ := Finset.mem_biUnion.mp hk
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hj
      exact (ownershipInputPacket_modes_lt_four_floor_of_not_above hfloor (second p)
        (Finset.mem_filter.mp hp).2 k hk).le
    have hcap (t : ℝ) (ht : t ∈ Ioo start finish) :
        hu.ownershipInputClusterPower (lowPairs.image second) t ≤ scale * B := by
      calc
        _ ≤ (4 * floor) ^ 2 * cellEnergy 0 u₀ :=
          hu.ownershipInputClusterPower_le_initialEnergy_cutoff hν ⟨hstart.trans ht.1.le, ht.2.trans hfinish⟩
            (by positivity) (lowPairs.image second) hband
        _ = rootScale * (cellEnergy 0 u₀ / 4096) := by rw [hfloorSq]; ring
        _ ≤ (ratio * scale) * (cellEnergy 0 u₀ / 4096) :=
          mul_le_mul_of_nonneg_right hratioScale (by positivity)
        _ = scale * (ratio * cellEnergy 0 u₀ / 4096) := by ring
        _ ≤ scale * B := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hscale.le
    exact ⟨false, lowPairs, Finset.filter_subset _ _, hLowMass,
      fun j hj => hFirst j (Finset.filter_subset _ _ hj), hforce lowPairs hLowMass hcap⟩

#print axioms SolvesOn.exists_scaled_activity_of_short_highFirst_bundle

end NavierStokes
