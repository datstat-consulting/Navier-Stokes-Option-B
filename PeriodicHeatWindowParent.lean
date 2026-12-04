import OwnershipHeatWindow
import AnnularRecurrentParent
import PeriodicLowFrequencyAffine
import PeriodicFiniteClusterRegistry
import OwnershipResidualInputPower

/-!
# Input-scale reduction of the annular heat test

The exact high-input contribution of the backward heat detector either
pays at the squared frequency ratio or leaves a charged finite input
cutoff. On a short window that cutoff produces an earlier velocity test.
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

/-- The cutoff charge sets the normalized gradient threshold at its first
    input-cluster crossing. -/
noncomputable def annularHeatInputFrontier (d duration : ℝ) : ℝ :=
  (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) / (4 * Real.sqrt duration)

/-- Full and cutoff work of the same backward heat detector in the
    normalized time window, evaluated with one common phase. -/
def AnnularHeatSignedCutoffWork (ν : ℝ) (u : Velocity) (D : Finset WaveVector)
    (v : WaveVector → ComplexVelocity) (scale a s ratio d : ℝ) : Prop :=
  let I := Ioc (normalizedTime scale s a) (normalizedTime scale s s)
  let G (τ : ℝ) (k : WaveVector) := heatFactor ν (s - physicalTime scale s τ) k • v k
  let full := ∫ τ in I, normalizedConvectionPairing D scale s u G τ
  let low := ∫ τ in I, normalizedLowInputPairing D scale s ratio u G τ
  ∃ phase : ℂ, ‖phase‖ = 1 ∧ (phase * full).re = ‖full‖ ∧ d / 2 ≤ (phase * low).re

set_option maxHeartbeats 1600000 in
/-- A backward heat charge either pays at the squared input ratio or
    survives in a finite pair of input cutoffs on the same window. -/
theorem SolvesOn.annular_heat_charge_amplified_payment_or_signedLowInput_packets_in_registry
    {T ν scale a s R ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (ha : 0 ≤ a) (has : a < s) (hs : s < T)
    (hR : 1 ≤ R) (hratio : 2 * R ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : hu.HasSpatialChargeRegistry a s (d / 2) (Real.sqrt (360 * R) * Real.sqrt duration)
      (annularCutoffInputPairs (ratio * scale)) labels) :
    let K := Real.sqrt ((5 * R) ^ 3)
    (ν * d * ratio ^ 2 / (288 * R * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      AnnularHeatSignedCutoffWork ν u D v scale a s ratio d ∧
        ∃ Q : Finset OwnershipInteractionPacketIndex,
          (∀ z ∈ Q, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
          (d / 2 / (2 * (Real.sqrt (360 * R) * Real.sqrt duration))) ^ 2 ≤
            ∑ z ∈ Q, ‖∫ t in Ioc a s, ⟪ownershipInteractionPacketAtom (r := a) (s := s) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  intro K
  let a' := normalizedTime scale s a
  let s' := normalizedTime scale s s
  let clock := physicalTime scale s
  let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
  let G (τ : ℝ) := z (clock τ)
  let F := normalizedConvectionPairing D scale s u G
  let I := Ioc a' s'
  have hpos := zero_lt_one.trans_le hscale
  have hR₀ := zero_lt_one.trans_le hR
  have hratioPos : 0 < ratio := (by positivity : 0 < 2 * R).trans_le hratio
  have hK : 0 < K := by dsimp only [K]; positivity
  have hmap : MapsTo clock (Icc a' s') (Icc a s) := fun τ hτ =>
    ⟨(physicalTime_normalizedTime hpos.ne' s a).symm.trans_le (physicalTime_monotone scale s hτ.1),
      (physicalTime_monotone scale s hτ.2).trans_eq (physicalTime_normalizedTime hpos.ne' s s)⟩
  have htime : Continuous clock := by unfold clock physicalTime; fun_prop
  have hz (k : WaveVector) : ContinuousOn (fun t => z t k) (Icc a s) :=
    continuousOn_heat_weighted k continuousOn_const
  have hG (k : WaveVector) : ContinuousOn (fun τ => G τ k) (Icc a' s') :=
    (hz k).comp htime.continuousOn hmap
  have hzsol (t : ℝ) (k : WaveVector) (hk : k ∈ D) : waveDot k (z t k) = 0 := by
    change waveDot k (heatFactor ν (s - t) k • v k) = 0
    rw [show heatFactor ν (s - t) k • v k = (heatFactor ν (s - t) k : ℂ) • v k from
      funext fun _ => Complex.real_smul.symm, waveDot_smul, hsol k hk, mul_zero]
  have hzpower (t : ℝ) (ht : t ≤ s) : scale ^ 3 * (∑ k ∈ D, ‖z t k‖ ^ 2) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (pow_nonneg hpos.le 3)).trans hv
    have hheat : 0 ≤ heatFactor ν (s - t) k := Real.exp_nonneg _
    have hheat₁ : heatFactor ν (s - t) k ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (viscousRate_nonneg hν.le k)) (sub_nonneg.mpr ht))
    apply pow_le_pow_left₀ (norm_nonneg _)
    dsimp only [z]
    rw [norm_real_smul_complexVelocity, abs_of_nonneg hheat]
    exact mul_le_of_le_one_left (norm_nonneg _) hheat₁
  have hDsub : D ⊆ annularCutoffModes (R * scale) :=
    fun k hk => mem_annularCutoffModes.mpr ⟨fun he => hD₀ (he ▸ hk), hband k hk⟩
  have hcard : (D.card : ℝ) ≤ (5 * (R * scale)) ^ 3 :=
    (show (D.card : ℝ) ≤ (annularCutoffModes (R * scale)).card from
      by exact_mod_cast Finset.card_le_card hDsub).trans (annularCutoffModes_card_le (one_le_mul_of_one_le_of_one_le hR hscale))
  have hmass : ∀ᵐ τ ∂volume.restrict I, (∑ k ∈ D, ‖G τ k‖) ≤ K := by
    filter_upwards [ae_restrict_mem (show MeasurableSet I from measurableSet_Ioc)] with τ hτ
    have hpower := hzpower (clock τ) (hmap (Ioc_subset_Icc_self hτ)).2
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    calc
      _ ≤ (D.card : ℝ) * (∑ k ∈ D, ‖G τ k‖ ^ 2) := by
        simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq D (fun k => ‖G τ k‖) (fun _ => (1 : ℝ))
      _ ≤ (5 * (R * scale)) ^ 3 * (∑ k ∈ D, ‖G τ k‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      _ = (5 * R) ^ 3 * (scale ^ 3 * ∑ k ∈ D, ‖G τ k‖ ^ 2) := by ring
      _ ≤ (5 * R) ^ 3 * 1 := mul_le_mul_of_nonneg_left hpower (by positivity)
      _ = K ^ 2 := by rw [mul_one, Real.sq_sqrt (by positivity)]
  have hpair (v w : WaveVector → ComplexVelocity) : fourierOutputPairing D w v = periodicBandPairing D v w := by
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hPoint (t : ℝ) : F (normalizedTime scale s t) = periodicBandPairing D (z t)
      (fullProjectedConvection (velocityFourierCoeff (fun x => u (x, t))) (velocityFourierCoeff (fun x => u (x, t)))) := by
    simp only [F, G, clock, normalizedConvectionPairing, physicalTime_normalizedTime hpos.ne', hpair]
  have hpull := integral_normalizedTime_pullback hpos has.le (origin := s) F
  have hweighted := (integral_const_mul (μ := volume.restrict (Ioc a s))
    ((scale : ℂ) ^ 2) (fun t => F (normalizedTime scale s t))).symm.trans hpull
  have hfull : d ≤ ‖∫ τ in I, F τ‖ := by
    rw [show I = Ioc (normalizedTime scale s a) (normalizedTime scale s s) from rfl,
      ← hweighted, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simpa only [hPoint] using hcharge
  let payment := (ν * d * ratio ^ 2 / (288 * R * K)) * scale⁻¹
  let P := (dissipationMeasure T ν base u (Ioc a s)).toReal
  by_cases hpay : payment ≤ P
  · exact Or.inl hpay
  right
  have hfactor : (144 * R * K / ratio ^ 2) * scale * (payment / ν) = d / 2 := by
    dsimp only [payment]
    field_simp [hK.ne', hR₀.ne', hν.ne', hratioPos.ne', hpos.ne']
    ring
  have hsmall : (144 * R * K / ratio ^ 2) * scale * (P / ν) ≤ d / 2 :=
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (le_of_not_ge hpay) hν.le)
      (by positivity)).trans_eq hfactor
  obtain ⟨phase, hphase, hnorming, hlowSigned, _⟩ := signedLowInputCharge_of_small_shell_payment
    (origin := s) hu hν hpos hratioPos hR₀.le hratio ha has.le hs base D hband G
    (fun k _ => hG k) hmass hd hfull hsmall
  refine ⟨⟨phase, hphase, hnorming, hlowSigned⟩, ?_⟩
  have hlow : d / 2 ≤ ‖∫ τ in I, normalizedLowInputPairing D scale s ratio u G τ‖ := by
    refine hlowSigned.trans ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq ?_))
    rw [norm_mul, hphase, one_mul]
  let w (t : ℝ) (k : WaveVector) := (scale : ℂ) • z t k
  have htest : (fun τ k => ((scale : ℂ)⁻¹) • w (clock τ) k) = G := by
    funext τ k
    have hsc : (scale : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [show w (clock τ) k = (scale : ℂ) • G τ k from rfl, smul_smul, inv_mul_cancel₀ hsc, one_smul]
  have hwpower (t : ℝ) (ht : t ∈ Icc a s) : scale * (∑ k ∈ D, ‖w t k‖ ^ 2) ≤ (1 : ℝ) ^ 2 := by
    simp only [w, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, mul_pow, ← Finset.mul_sum]
    rw [← mul_assoc, show scale * scale ^ 2 = scale ^ 3 by ring, one_pow]
    exact hzpower t ht.2
  have hwsol (t : ℝ) (_ : t ∈ Icc a s) (k : WaveVector) (hk : k ∈ D) : waveDot k (w t k) = 0 := by
    change waveDot k ((scale : ℂ) • z t k) = 0
    rw [waveDot_smul, hzsol t k hk, mul_zero]
  have hlow' : d / 2 ≤ ‖∫ τ in I, normalizedLowInputPairing D scale s ratio u
       (fun q k => ((scale : ℂ)⁻¹) • w (clock q) k) τ‖ := by
    rw [htest]
    exact hlow
  simpa only [one_pow, mul_one] using
    hu.short_lowInput_ownership_packets_in_registry (origin := s) (ratio := ratio) hν hmean hpos ha has hs
      hR₀ zero_lt_one (half_pos hd) hduration D hD₀ hband hlen w
      (fun k _ => (hz k).const_smul _) hwsol hwpower hlow'
      (by simpa only [one_pow, mul_one] using hregistry)

theorem SolvesOn.annular_heat_charge_amplified_payment_or_lowInput_packets_in_registry
    {T ν scale a s R ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (ha : 0 ≤ a) (has : a < s) (hs : s < T)
    (hR : 1 ≤ R) (hratio : 2 * R ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖)
    {labels : Set OwnershipSpatialSourceIndex}
    (hregistry : hu.HasSpatialChargeRegistry a s (d / 2) (Real.sqrt (360 * R) * Real.sqrt duration)
      (annularCutoffInputPairs (ratio * scale)) labels) :
    let K := Real.sqrt ((5 * R) ^ 3)
    (ν * d * ratio ^ 2 / (288 * R * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2 ∈ labels ∧ z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
        (d / 2 / (2 * (Real.sqrt (360 * R) * Real.sqrt duration))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc a s, ⟪ownershipInteractionPacketAtom (r := a) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  rcases hu.annular_heat_charge_amplified_payment_or_signedLowInput_packets_in_registry hν hmean hscale
    ha has hs hR hratio hd hduration hlen base D hD₀ v hband hsol hv hcharge hregistry with hpay | ⟨_, hQ⟩
  · exact Or.inl hpay
  · exact Or.inr hQ

theorem SolvesOn.annular_heat_charge_amplified_payment_or_lowInput_packets_with_output_support
    {T ν scale a s R ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (ha : 0 ≤ a) (has : a < s) (hs : s < T)
    (hR : 1 ≤ R) (hratio : 2 * R ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖) :
    let K := Real.sqrt ((5 * R) ^ 3)
    (ν * d * ratio ^ 2 / (288 * R * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
        (d / 2 / (2 * (Real.sqrt (360 * R) * Real.sqrt duration))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc a s, ⟪ownershipInteractionPacketAtom (r := a) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  have hR₀ := zero_lt_one.trans_le hR
  have hbound : 0 < Real.sqrt (360 * R) * Real.sqrt duration := by positivity
  rcases hu.annular_heat_charge_amplified_payment_or_lowInput_packets_in_registry hν hmean hscale
    ha has hs hR hratio hd hduration hlen base D hD₀ v hband hsol hv hcharge
    (hu.hasSpatialChargeRegistry_univ ha has hs (half_pos hd) hbound _) with hpay | ⟨Q, hQ, hmass⟩
  · exact Or.inl hpay
  · exact Or.inr ⟨Q, fun z hz => (hQ z hz).2, hmass⟩

theorem SolvesOn.annular_heat_charge_amplified_payment_or_lowInput_packets
    {T ν scale a s R ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (ha : 0 ≤ a) (has : a < s) (hs : s < T)
    (hR : 1 ≤ R) (hratio : 2 * R ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ R * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖) :
    let K := Real.sqrt ((5 * R) ^ 3)
    (ν * d * ratio ^ 2 / (288 * R * K)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      ∃ Q : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ Q, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes (ratio * scale)).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ annularCutoffModes (ratio * scale)).Nonempty) ∧
        (d / 2 / (2 * (Real.sqrt (360 * R) * Real.sqrt duration))) ^ 2 ≤
          ∑ z ∈ Q, ‖∫ t in Ioc a s, ⟪ownershipInteractionPacketAtom (r := a) (s := s) z t,
            normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  rcases hu.annular_heat_charge_amplified_payment_or_lowInput_packets_with_output_support hν hmean hscale
    ha has hs hR hratio hd hduration hlen base D hD₀ v hband hsol hv hcharge with hpay | ⟨Q, hQ, hmass⟩
  · exact Or.inl hpay
  · exact Or.inr ⟨Q, fun z hz => (hQ z hz).meets_both_inputs, hmass⟩

/-- The common packet list and its first crossings are fixed on the regular
    prefix before a heat detector or a detecting window is selected. -/
structure AnnularHeatInputRegistry
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (r endTime scale ratio d duration : ℝ) where
  packets : Finset OwnershipSpatialSourceIndex
  extracts : ∀ {a q : ℝ}, r ≤ a → a < q → q ≤ endTime →
    hu.HasSpatialChargeRegistry a q (d / 2) (Real.sqrt 1440 * Real.sqrt duration)
      (annularCutoffInputPairs (ratio * scale)) (packets : Set OwnershipSpatialSourceIndex)
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_card : records.card ≤ 2 ^ (ownershipRegistryInputLabels packets).card
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels packets ∧ e.2 ∈ Ioc r endTime ∧
    hu.ownershipInputClusterPower e.1 e.2 = scale * annularHeatInputFrontier d duration ∧
    ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < scale * annularHeatInputFrontier d duration
  record_of : ∀ P ⊆ ownershipRegistryInputLabels packets, ∀ t ∈ Ioc r endTime,
    hu.ownershipInputClusterPower P r < scale * annularHeatInputFrontier d duration →
    scale * annularHeatInputFrontier d duration ≤ hu.ownershipInputClusterPower P t →
    ∃ q ∈ Ioc r t, (P, q) ∈ records

theorem SolvesOn.exists_annularHeatInputRegistry {T ν r endTime scale ratio d duration : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hprefix : endTime < T) (hd : 0 < d) (hduration : 0 < duration) :
    Nonempty (AnnularHeatInputRegistry hu r endTime scale ratio d duration) := by
  have hbound : 0 < Real.sqrt 1440 * Real.sqrt duration := by positivity
  obtain ⟨J, hJ⟩ := hu.exists_spatialChargeRegistry_on_prefix hprefix (half_pos hd) hbound
    (annularCutoffInputPairs (ratio * scale))
  obtain ⟨records, hcard, hfirst, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := scale * annularHeatInputFrontier d duration) hr hprefix (ownershipRegistryInputLabels J)
  exact ⟨⟨J, fun ha haq hq => hJ (hr.trans ha) haq hq, records, hcard, hfirst, hfind⟩⟩

/-- Keep the charged packet bundle, its registry record, and the velocity
    test of exactly those input modes at the recorded time. -/
def AnnularRecordedHeatInput
    {T ν r endTime scale ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (registry : AnnularHeatInputRegistry hu r endTime scale ratio d duration)
    (a q : ℝ) (D : Finset WaveVector) (v : WaveVector → ComplexVelocity) : Prop :=
  AnnularHeatSignedCutoffWork ν u D v scale a q ratio d ∧
    ∃ Q : Finset OwnershipInteractionPacketIndex,
      (∀ z ∈ Q, z.2 ∈ registry.packets ∧ z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D) ∧
      (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 ≤
        (∑ z ∈ Q, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
      ∃ t ∈ Ioo r q, (recurrentOwnershipInputs Q, t) ∈ registry.records ∧
        AnnularVelocityTestAt u (ownershipInputClusterModes (recurrentOwnershipInputs Q)) r t scale ratio
          (Real.sqrt (annularHeatInputFrontier d duration) / (4 * ratio)) (annularHeatInputFrontier d duration)

theorem AnnularRecordedHeatInput.to_signed_velocity_parent
    {T ν r endTime scale ratio d duration a q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {registry : AnnularHeatInputRegistry hu r endTime scale ratio d duration}
    {D : Finset WaveVector} {v : WaveVector → ComplexVelocity} (h : AnnularRecordedHeatInput registry a q D v) :
    AnnularHeatSignedCutoffWork ν u D v scale a q ratio d ∧
      AnnularVelocityParent u r q scale ratio (Real.sqrt (annularHeatInputFrontier d duration) / (4 * ratio))
        (annularHeatInputFrontier d duration) := by
  obtain ⟨hsigned, Q, _, _, t, ht, _, htest⟩ := h
  exact ⟨hsigned, t, ht, ownershipInputClusterModes (recurrentOwnershipInputs Q), htest⟩

/-- The high input slot keeps half the squared packet charge. The opposite
    slot is controlled by the integrated gradient budget. -/
noncomputable def annularHeatHighInputLevel (d duration W : ℝ) : ℝ :=
  ((d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 / 2) / (2 * W)

/-- The high-slot first crossings use the packet list already assigned to
    the annular heat detector and a frontier fixed by its budget. -/
structure AnnularHeatHighInputRegistry
    {T ν r endTime scale ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration)
    (W : ℝ) where
  records : Finset (Finset OwnershipInputPacketIndex × ℝ)
  records_first : ∀ e ∈ records, e.1 ⊆ ownershipRegistryInputLabels stage.packets ∧ e.2 ∈ Ioc r endTime ∧
    hu.ownershipInputClusterPower e.1 e.2 = annularHeatHighInputLevel d duration W ∧
    ∀ t ∈ Ico r e.2, hu.ownershipInputClusterPower e.1 t < annularHeatHighInputLevel d duration W
  record_of : ∀ P ⊆ ownershipRegistryInputLabels stage.packets, ∀ t ∈ Ioc r endTime,
    hu.ownershipInputClusterPower P r < annularHeatHighInputLevel d duration W →
    annularHeatHighInputLevel d duration W ≤ hu.ownershipInputClusterPower P t →
    ∃ q ∈ Ioc r t, (P, q) ∈ records

theorem AnnularHeatInputRegistry.exists_highInputRegistry
    {T ν r endTime scale ratio d duration W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration)
    (hr : 0 ≤ r) (hend : endTime < T) : Nonempty (AnnularHeatHighInputRegistry stage W) := by
  obtain ⟨records, _, hfirst, hfind⟩ := hu.exists_finite_input_cluster_crossing_registry
    (frontier := annularHeatHighInputLevel d duration W) hr hend (ownershipRegistryInputLabels stage.packets)
  exact ⟨⟨records, hfirst, hfind⟩⟩

/-- The record is the cluster of the chosen input slot of the charged
    subbundle. Each mode of that cluster satisfies the frequency bounds. -/
def AnnularHeatHighInputRecord
    {T ν r endTime scale ratio d duration W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration}
    (registry : AnnularHeatHighInputRegistry stage W) (a q : ℝ) (D : Finset WaveVector)
    (e : Finset OwnershipInputPacketIndex × ℝ) : Prop := by
  classical
  exact e ∈ registry.records ∧ e.1.Nonempty ∧ e.2 ∈ Ioo r q ∧
    (∀ n ∈ ownershipInputClusterModes e.1, scale / 16 ≤ frequencyMagnitude n ∧
      frequencyMagnitude n ≤ 4 * ratio * scale) ∧
    (∃ second : Bool, ∃ P : Finset OwnershipInteractionPacketIndex,
      let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
      e.1 = P.image high ∧
      (∀ z ∈ P, z.2 ∈ stage.packets ∧ z.2.MeetsConvectionSupport (annularCutoffModes (ratio * scale)) D ∧
        ∃ k ∈ ownershipInputPacketModes (high z) ∩ annularCutoffModes (ratio * scale), scale / 4 < frequencyMagnitude k) ∧
      (d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))) ^ 2 / 2 ≤
        ∑ z ∈ P, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
          normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2) ∧
    AnnularVelocityTestAt u (ownershipInputClusterModes e.1) r e.2 scale ratio
      (Real.sqrt (annularHeatHighInputLevel d duration W / scale) / (4 * ratio))
      (annularHeatHighInputLevel d duration W / scale)

set_option maxHeartbeats 1600000 in
theorem AnnularRecordedHeatInput.exists_highInputRecord
    {T ν r endTime scale ratio d duration W a q : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} {stage : AnnularHeatInputRegistry hu r endTime scale ratio d duration}
    {D : Finset WaveVector} {v : WaveVector → ComplexVelocity}
    (h : AnnularRecordedHeatInput stage a q D v) (registry : AnnularHeatHighInputRegistry stage W)
    (hscale : 0 < scale) (hratio : 0 < ratio) (hd : 0 < d) (hduration : 0 < duration) (hW : 0 < W)
    (hr : 0 ≤ r) (hra : r ≤ a) (haq : a < q) (hq : q < T) (hend : q ≤ endTime)
    (hband : ∀ k ∈ D, scale ≤ frequencyMagnitude k)
    (hbudget : (∫ t in Ioc a q, cellIntegral 0 (gradientSquared (fun x => u (x, t)))) ≤ W)
    (hreset : ∀ P : Finset OwnershipInputPacketIndex,
      (∀ n ∈ ownershipInputClusterModes P, scale / 16 ≤ frequencyMagnitude n) →
      hu.ownershipInputClusterPower P r < annularHeatHighInputLevel d duration W) :
    ∃ e, AnnularHeatHighInputRecord registry a q D e := by
  classical
  obtain ⟨_, Q, hQ, hmass, _⟩ := h
  let cutoff := ratio * scale
  let mass (z : OwnershipInteractionPacketIndex) := ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
    normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2
  let contact (j : OwnershipInputPacketIndex) :=
    ∃ k ∈ ownershipInputPacketModes j ∩ annularCutoffModes cutoff, scale / 4 < frequencyMagnitude k
  have hone (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : contact z.2.1 ∨ contact z.2.2 := by
    obtain ⟨l, hl, m, hm, hD⟩ := (hQ z hz).2
    have hsum := (hband (l + m) hD).trans (frequencyMagnitude_add_le l m)
    by_cases hleft : scale / 4 < frequencyMagnitude l
    · exact Or.inl ⟨l, hl, hleft⟩
    · exact Or.inr ⟨m, hm, by linarith only [hscale, hsum, le_of_not_gt hleft]⟩
  let Q₀ := Q.filter (fun z => contact z.2.1)
  let Q₁ := Q \ Q₀
  let charge := d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))
  let small := charge / Real.sqrt 2
  have hsmall : 0 < small := by dsimp only [small, charge]; positivity
  have hhalf : small ^ 2 = charge ^ 2 / 2 := by dsimp only [small]; rw [div_pow, Real.sq_sqrt (by norm_num)]
  change charge ^ 2 ≤ ∑ z ∈ Q, mass z at hmass
  have hselect : ∃ second : Bool, ∃ P ⊆ Q, small ^ 2 ≤ (∑ z ∈ P, mass z) ∧
      ∀ z ∈ P, contact (if second then z.2.2 else z.2.1) := by
    by_cases hleft : small ^ 2 ≤ ∑ z ∈ Q₀, mass z
    · exact ⟨false, Q₀, Finset.filter_subset _ _, hleft, fun z hz => (Finset.mem_filter.mp hz).2⟩
    · have hsplit : (∑ z ∈ Q₁, mass z) + ∑ z ∈ Q₀, mass z = ∑ z ∈ Q, mass z :=
        Finset.sum_sdiff (Finset.filter_subset _ _)
      refine ⟨true, Q₁, Finset.sdiff_subset, by linarith only [hhalf, hsplit, hmass, lt_of_not_ge hleft], ?_⟩
      intro z hz
      obtain ⟨hzQ, hz₀⟩ := Finset.mem_sdiff.mp hz
      exact (hone z hzQ).resolve_left fun h => hz₀ (Finset.mem_filter.mpr ⟨hzQ, h⟩)
  obtain ⟨second, P, hP, hPmass, hcontact⟩ := hselect
  let high (z : OwnershipInteractionPacketIndex) := if second then z.2.2 else z.2.1
  let opp (z : OwnershipInteractionPacketIndex) := if second then z.2.1 else z.2.2
  let S := P.image high
  let L := P.image opp
  have hS : S ⊆ ownershipRegistryInputLabels stage.packets := by
    intro j hj
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    change high z ∈ stage.packets.image Prod.fst ∪ stage.packets.image Prod.snd
    cases second
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hQ z (hP hz)).1)
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hQ z (hP hz)).1)
  have hbands (n : WaveVector) (hn : n ∈ ownershipInputClusterModes S) :
      scale / 16 ≤ frequencyMagnitude n ∧ frequencyMagnitude n ≤ 4 * ratio * scale := by
    obtain ⟨j, hj, hn'⟩ := Finset.mem_biUnion.mp hn
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨k, hk, hfreq⟩ := hcontact z hz
    have hbound := ownershipInputPacket_frequency_le_of_cutoff_overlap ⟨k, hk⟩ hn'
    refine ⟨?_, by simpa only [cutoff, mul_assoc] using hbound⟩
    have hkPacket : k ∈ ownershipInputPacketModes (high z) := (Finset.mem_inter.mp hk).1
    generalize high z = j at hkPacket hn'
    obtain ⟨j₀ | j₁, i⟩ := j
    · have hk₀ : k = 0 := by simpa [ownershipInputPacketModes] using hkPacket
      rw [hk₀, frequencyMagnitude, waveLengthSq_zero, Real.sqrt_zero, mul_zero] at hfreq
      linarith only [hfreq, hscale]
    · have hk' : k ∈ periodicDyadicBandModes (j₁.1 : ℤ) := hkPacket
      change n ∈ periodicDyadicBandModes (j₁.1 : ℤ) at hn'
      linarith only [hfreq, (mem_periodicDyadicBandModes.mp hk').2, (mem_periodicDyadicBandModes.mp hn').1]
  have hcap := (hu.integral_ownershipInputClusterPower_le_gradient (hr.trans hra) hq L 0).trans hbudget
  obtain ⟨w, hw, hwval⟩ := hu.exists_earlier_ownership_residual_input_power_of_integral
    (hr.trans hra) haq hq hsmall hW P L S second
    (fun z hz => Finset.mem_image_of_mem opp hz) (fun z hz => Finset.mem_image_of_mem high hz) hcap hPmass
  let level := annularHeatHighInputLevel d duration W
  have hlevel : 0 < level := by dsimp only [level, annularHeatHighInputLevel]; positivity
  have hwval' : level ≤ hu.ownershipInputClusterPower S w := by
    simpa only [hhalf] using hwval
  obtain ⟨t, ht, hrecord⟩ := registry.record_of S hS w ⟨hra.trans_lt hw.1, hw.2.le.trans hend⟩
    (hreset S (fun n hn => (hbands n hn).1)) hwval'
  have htq := ht.2.trans_lt hw.2
  obtain ⟨_, _, hval, hfirst⟩ := registry.records_first _ hrecord
  have hne : S.Nonempty := by
    by_contra! h
    rw [h, SolvesOn.ownershipInputClusterPower, Finset.sum_empty] at hval
    exact hlevel.ne' hval.symm
  have hfrontier : 0 < level / scale := div_pos hlevel hscale
  have hscaleLevel : scale * (level / scale) = level := by field_simp [hscale.ne']
  have htest := hu.annularVelocityTestAt_of_inputClusterFirstCrossing hscale hratio hfrontier hr ht.1.le
    (htq.trans hq) S (fun n hn => (hbands n hn).2) (hval.trans hscaleLevel.symm)
    (fun s hs => (hfirst s hs).trans_eq hscaleLevel.symm)
  exact ⟨(S, t), hrecord, hne, ⟨ht.1, htq⟩, hbands,
    ⟨second, P, rfl, fun z hz => ⟨(hQ z (hP hz)).1, (hQ z (hP hz)).2, hcontact z hz⟩,
      by simpa only [hhalf] using hPmass⟩, htest⟩

set_option maxHeartbeats 1600000 in
theorem SolvesOn.annular_heat_charge_amplified_payment_or_recorded_input
    {T ν scale r a q endTime ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (hr : 0 ≤ r) (hra : r ≤ a) (haq : a < q) (hq : q < T) (hqp : q ≤ endTime)
    (hratio : 8 ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (q - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ 4 * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (q - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a q, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖)
    (hreset : cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * annularHeatInputFrontier d duration)
    (registry : AnnularHeatInputRegistry hu r endTime scale ratio d duration) :
    (ν * d * ratio ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
      AnnularRecordedHeatInput registry a q D v := by
  classical
  obtain hpay | ⟨hsigned, Q, hQ, hpacket⟩ :=
    hu.annular_heat_charge_amplified_payment_or_signedLowInput_packets_in_registry hν hmean hscale
      (hr.trans hra) haq hq (R := 4) (ratio := ratio) (by norm_num)
      (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hratio) hd hduration hlen base D hD₀
      v hband hsol hv hcharge (by norm_num; exact registry.extracts hra haq hqp)
  · exact Or.inl (by norm_num at hpay ⊢; exact hpay)
  · let P := recurrentOwnershipInputs Q
    let charge := d / 2 / (2 * (Real.sqrt 1440 * Real.sqrt duration))
    let frontier := annularHeatInputFrontier d duration
    have hmass : charge ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc a q, ⟪ownershipInteractionPacketAtom (r := a) (s := q) z t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
      dsimp only [charge]
      norm_num at hpacket ⊢
      exact hpacket
    have hsubset : P ⊆ ownershipRegistryInputLabels registry.packets := by
      intro j hj
      change j ∈ (Q.image fun z => z.2.1) ∪ (Q.image fun z => z.2.2) at hj
      change j ∈ registry.packets.image Prod.fst ∪ registry.packets.image Prod.snd
      rcases Finset.mem_union.mp hj with hj | hj
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_union_left _ (Finset.mem_image_of_mem Prod.fst (hQ z hz).1)
      · obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hj
        exact Finset.mem_union_right _ (Finset.mem_image_of_mem Prod.snd (hQ z hz).1)
    have hscale₀ := zero_lt_one.trans_le hscale
    have hcharge₀ : 0 < charge := by dsimp only [charge]; positivity
    obtain ⟨w, hw, hpower⟩ := hu.earlier_inputCluster_of_short_ownership_charge (C := 1)
      (hr.trans hra) haq hq hcharge₀ zero_lt_one hscale₀ hduration hlen Q
      (by simpa only [Complex.ofReal_one, one_smul] using hmass)
    have hhit : scale * frontier ≤ hu.ownershipInputClusterPower P w := by
      simpa only [div_one] using hpower
    have hresetP := (hu.ownershipInputClusterPower_le_gradientSquared ⟨hr, hra.trans_lt (haq.trans hq)⟩ P 0).trans_lt hreset
    obtain ⟨t, ht, hrecord⟩ := registry.record_of P hsubset w ⟨hra.trans_lt hw.1, hw.2.le.trans hqp⟩ hresetP hhit
    have htq := ht.2.trans_lt hw.2
    obtain ⟨_, _, hval, hfirst⟩ := registry.records_first _ hrecord
    have hfrontier : 0 < frontier := by dsimp only [frontier, annularHeatInputFrontier]; positivity
    have htest := hu.annularVelocityTestAt_of_inputClusterFirstCrossing hscale₀
      ((by norm_num : (0 : ℝ) < 8).trans_le hratio) hfrontier hr ht.1.le (htq.trans hq) P
      (fun n hn => by
        simpa only [mul_assoc] using frequencyMagnitude_le_of_mem_recurrentOwnershipInputModes
          (fun z hz => (hQ z hz).2.meets_both_inputs) hn) hval hfirst
    exact Or.inr ⟨hsigned, Q, hQ, hmass, t, ⟨ht.1, htq⟩, hrecord, htest⟩

/-- Apply the high-ratio estimate to the actual backward heat detector.
    The frequency-cutoff alternative uses the same time window and output
    test before transposition to the two input slots. -/
theorem SolvesOn.annular_heat_charge_amplified_payment_or_signed_velocity_parent
    {T ν scale r a s ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (hr : 0 ≤ r) (hra : r ≤ a) (has : a < s) (hs : s < T)
    (hratio : 8 ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ 4 * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖)
    (hreset : cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * annularHeatInputFrontier d duration) :
    (ν * d * ratio ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      AnnularHeatSignedCutoffWork ν u D v scale a s ratio d ∧
        AnnularVelocityParent u r s scale ratio (Real.sqrt (annularHeatInputFrontier d duration) / (4 * ratio))
          (annularHeatInputFrontier d duration) := by
  obtain hpay | ⟨hsigned, Q, hQ, hpacket⟩ :=
    hu.annular_heat_charge_amplified_payment_or_signedLowInput_packets_in_registry hν hmean hscale
      (hr.trans hra) has hs (R := 4) (ratio := ratio) (by norm_num)
      (by simpa only [show (2 : ℝ) * 4 = 8 by norm_num] using hratio) hd hduration hlen base D hD₀
      v hband hsol hv hcharge (hu.hasSpatialChargeRegistry_univ (hr.trans hra) has hs (half_pos hd) (by positivity) _)
  · exact Or.inl (by norm_num at hpay ⊢; exact hpay)
  · refine Or.inr ⟨hsigned, ?_⟩
    have hratio₀ := (by norm_num : (0 : ℝ) < 8).trans_le hratio
    exact hu.earlier_velocity_parent_of_short_band_packets (zero_lt_one.trans_le hscale)
      hratio₀ hr hra has hs (by positivity) hduration hlen Q (fun z hz => (hQ z hz).2.meets_both_inputs)
      (by norm_num at hpacket ⊢; exact hpacket) hreset

theorem SolvesOn.annular_heat_charge_amplified_payment_or_velocity_parent
    {T ν scale r a s ratio d duration : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 1 ≤ scale) (hr : 0 ≤ r) (hra : r ≤ a) (has : a < s) (hs : s < T)
    (hratio : 8 ≤ ratio) (hd : 0 < d) (hduration : 0 < duration)
    (hlen : scale ^ 2 * (s - a) ≤ duration) (base : Space)
    (D : Finset WaveVector) (hD₀ : 0 ∉ D) (v : WaveVector → ComplexVelocity)
    (hband : ∀ k ∈ D, frequencyMagnitude k ≤ 4 * scale)
    (hsol : ∀ k ∈ D, waveDot k (v k) = 0)
    (hv : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1)
    (hcharge : let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
      let z (t : ℝ) (k : WaveVector) := heatFactor ν (s - t) k • v k
      d ≤ scale ^ 2 * ‖∫ t in Ioc a s, periodicBandPairing D (z t) (fullProjectedConvection (c t) (c t))‖)
    (hreset : cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * annularHeatInputFrontier d duration) :
    (ν * d * ratio ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal ∨
      AnnularVelocityParent u r s scale ratio (Real.sqrt (annularHeatInputFrontier d duration) / (4 * ratio))
        (annularHeatInputFrontier d duration) := by
  rcases hu.annular_heat_charge_amplified_payment_or_signed_velocity_parent hν hmean hscale hr hra has hs
    hratio hd hduration hlen base D hD₀ v hband hsol hv hcharge hreset with hpay | ⟨_, hparent⟩
  · exact Or.inl hpay
  · exact Or.inr hparent

/-- A ratio proportional to the square root of the output scale makes
    the amplified payment at least the prescribed physical threshold.
    The other case bounds the input frequencies by a multiple of
    `scale * Real.sqrt scale`. -/
theorem exists_annularHeat_power_cutoff {ν d ε : ℝ} (hν : 0 < ν) (hd : 0 < d) (hε : 0 < ε) :
    ∃ C ≥ (8 : ℝ), ∀ scale ≥ (1 : ℝ),
      8 ≤ C * Real.sqrt scale ∧
      ε ≤ (ν * d * (C * Real.sqrt scale) ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ := by
  let M := 1152 * Real.sqrt (8000 : ℝ)
  let target := ε * M / (ν * d)
  let C := max 8 (Real.sqrt target)
  have hM : 0 < M := by dsimp only [M]; positivity
  have htarget : 0 ≤ target := by dsimp only [target]; positivity
  have hC : 8 ≤ C := le_max_left _ _
  refine ⟨C, hC, fun scale hscale => ?_⟩
  have hpos := zero_lt_one.trans_le hscale
  have hroot : 1 ≤ Real.sqrt scale := (Real.le_sqrt zero_le_one hpos.le).mpr (by simpa using hscale)
  refine ⟨hC.trans (le_mul_of_one_le_right (by linarith) hroot), ?_⟩
  have hC₂ : target ≤ C ^ 2 := (Real.sq_sqrt htarget).symm.le.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) 2)
  have hεpay : ε ≤ ν * d * C ^ 2 / M := by
    apply (le_div_iff₀ hM).mpr
    simpa only [target, mul_comm (C ^ 2) (ν * d)] using (div_le_iff₀ (mul_pos hν hd)).mp hC₂
  refine hεpay.trans_eq ?_
  change _ = (ν * d * (C * Real.sqrt scale) ^ 2 / M) * scale⁻¹
  rw [mul_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', hM.ne']

end NavierStokes
