import LocalExistence
import Restart
import EnergyBudget
import GalerkinTails
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Fourier mass at a finite terminal time

The uniform lifespan applies to every regular time slice. A finite terminal
time therefore forces the Fourier mass to diverge. The energy identity bounds
each coefficient, so the growth occurs beyond every fixed finite cutoff.
-/

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

private theorem eventually_lt_time {r T : ℝ} (hr : r < T) : ∀ᶠ t in 𝓝[<] T, r < t :=
  nhdsWithin_le_nhds (Ioi_mem_nhds hr)

theorem FiniteTerminalTime.fourier_lifespan_le {T r ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T) :
    periodicFourierLifespan ν (fourierMass (velocityFourierCoeff (fun x => u (x, r)))) ≤ T - r :=
  hT.restart_lifespan_le hu hν hr
    (periodic_local_existence_of_fourierMass_le hν (hu.smoothPeriodicSolenoidal_slice hr) le_rfl)

theorem FiniteTerminalTime.tendsto_fourierMass {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) :
    Tendsto (fun r => fourierMass (velocityFourierCoeff (fun x => u (x, r)))) (𝓝[<] T) atTop := by
  apply tendsto_atTop.2
  intro b
  let M := max 0 b
  let L := periodicFourierLifespan ν M
  have hL : 0 < L := periodicFourierLifespan_pos hν (le_max_left _ _)
  filter_upwards [eventually_lt_time (sub_lt_self T hL), eventually_lt_time hT.1,
    self_mem_nhdsWithin] with r hrl hr₀ hrT
  have hr : r ∈ Ico 0 T := ⟨hr₀.le, hrT⟩
  refine (le_max_right 0 b).trans ?_
  by_contra! hmass
  have hnew := periodic_local_existence_of_fourierMass_le hν (hu.smoothPeriodicSolenoidal_slice hr) hmass.le
  have hlimit : L ≤ T - r := hT.restart_lifespan_le hu hν hr hnew
  exact (not_lt_of_ge hlimit) (sub_lt_comm.mp hrl)

theorem norm_velocityFourierCoeff_le_energy {w : Space → Space}
    (hw : Continuous w) (hper : PeriodicField w) (k : WaveVector) :
    ‖velocityFourierCoeff w k‖ ≤ 1 + cellEnergy 0 w := by
  have hvol : volume.real unitCell = 1 := by
    simp [unitCell, Measure.real, Real.volume_Icc_pi]
  have hc : Continuous (fun x => ‖complexifyVelocity (w x)‖) :=
    (complexifyVelocity.continuous.comp hw).norm
  have he : Continuous (fun x => squaredSpeed (w x)) := smooth_squaredSpeed.continuous.comp hw
  have hpoint (x : Space) : ‖complexifyVelocity (w x)‖ ≤ 1 + squaredSpeed (w x) := by
    refine (pi_norm_le_iff_of_nonneg (by linarith [squaredSpeed_nonneg (w x)])).mpr fun i => ?_
    rw [complexifyVelocity_apply, Complex.norm_real, Real.norm_eq_abs]
    have hs : (w x i) ^ 2 ≤ squaredSpeed (w x) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (w x j)) (Finset.mem_univ i)
    nlinarith [sq_nonneg (|w x i| - 1), sq_abs (w x i)]
  calc
    ‖velocityFourierCoeff w k‖ ≤ ∫ x in unitCell, ‖complexifyVelocity (w x)‖ :=
      norm_periodicFourierCoeff_le (f := fun x => complexifyVelocity (w x))
        (fun x j => congrArg complexifyVelocity (hper x j)) k
    _ ≤ ∫ x in unitCell, (1 + squaredSpeed (w x)) :=
      setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
        ((continuous_const.add he).continuousOn.integrableOn_compact isCompact_Icc)
        measurableSet_Icc (fun x _ => hpoint x)
    _ = 1 + cellEnergy 0 w := by
      have h₁ : IntegrableOn (fun _ : Space => (1 : ℝ)) unitCell :=
        continuous_const.continuousOn.integrableOn_compact isCompact_Icc
      have hE : IntegrableOn (fun x => squaredSpeed (w x)) unitCell :=
        he.continuousOn.integrableOn_compact isCompact_Icc
      rw [integral_add h₁ hE, setIntegral_const, hvol, one_smul]
      simp [cellEnergy, cellIntegral, periodicCell, unitCell]

theorem FiniteTerminalTime.tendsto_fourierTailMass {T ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (S : Finset WaveVector) :
    Tendsto (fun r => ∑' k : {k // k ∉ S}, ‖velocityFourierCoeff (fun x => u (x, r)) k‖)
      (𝓝[<] T) atTop := by
  apply tendsto_atTop.2
  intro b
  let K := 1 + cellEnergy 0 u₀
  filter_upwards [(tendsto_atTop.1 (hT.tendsto_fourierMass hu hν) (b + (S.card : ℝ) * K)),
    eventually_lt_time hT.1, self_mem_nhdsWithin] with r hmass hr₀ hrT
  have hr : r ∈ Ico 0 T := ⟨hr₀.le, hrT⟩
  let w : Space → Space := fun x => u (x, r)
  have hw : SmoothPeriodicSolenoidal w := hu.smoothPeriodicSolenoidal_slice hr
  have henergy : cellEnergy 0 w ≤ cellEnergy 0 u₀ := cellEnergy_le_initial hu hν.le hr 0
  have hcut : (∑ k ∈ S, ‖velocityFourierCoeff w k‖) ≤ (S.card : ℝ) * K := calc
    _ ≤ ∑ _ ∈ S, K := Finset.sum_le_sum fun k _ =>
      (norm_velocityFourierCoeff_le_energy hw.1.continuous hw.2.1 k).trans (add_le_add le_rfl henergy)
    _ = _ := by simp [nsmul_eq_mul]
  have hs : Summable (fun k => ‖velocityFourierCoeff w k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  have hsplit := hs.sum_add_tsum_subtype_compl S
  change (∑ k ∈ S, ‖velocityFourierCoeff w k‖) +
    (∑' k : {k // k ∉ S}, ‖velocityFourierCoeff w k‖) = fourierMass (velocityFourierCoeff w) at hsplit
  change b + (S.card : ℝ) * K ≤ fourierMass (velocityFourierCoeff w) at hmass
  linarith

/-- Past any regular reset there is a finite block outside the prescribed cutoff with
    arbitrarily large absolute Fourier mass. -/
theorem FiniteTerminalTime.exists_large_finite_frequency_block {T r ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (S : Finset WaveVector) (b : ℝ) :
    ∃ t ∈ Ioo r T, ∃ Q : Finset WaveVector, Disjoint Q S ∧
      b < ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, t)) k‖ := by
  have hlarge : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo r T ∧
      b + 1 ≤ ∑' k : {k // k ∉ S}, ‖velocityFourierCoeff (fun x => u (x, t)) k‖ := by
    filter_upwards [(tendsto_atTop.1 (hT.tendsto_fourierTailMass hu hν S) (b + 1)),
      eventually_lt_time hr.2, self_mem_nhdsWithin] with t ht hrt htT
    exact ⟨⟨hrt, htT⟩, ht⟩
  letI : (𝓝[<] T).NeBot := nhdsWithin_Iio_neBot le_rfl
  obtain ⟨t, ht, hmass⟩ := hlarge.exists
  have ht' : t ∈ Ico 0 T := ⟨hr.1.trans ht.1.le, ht.2⟩
  let a k := ‖velocityFourierCoeff (fun x => u (x, t)) k‖
  have ha : Summable a := by
    simpa only [a, waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice ht') 0
  have hs : Summable (fun k : {k // k ∉ S} => a k.1) := ha.comp_injective Subtype.val_injective
  have hlt : b < ∑' k : {k // k ∉ S}, a k.1 := (by linarith : b < b + 1).trans_le hmass
  obtain ⟨F, hF⟩ := ((tendsto_order.1 hs.hasSum).1 b hlt).exists
  let Q := F.image Subtype.val
  refine ⟨t, ht, Q, Finset.disjoint_left.mpr ?_, ?_⟩
  · intro k hk
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hk
    exact j.property
  · change b < ∑ k ∈ F.image Subtype.val, a k
    rwa [Finset.sum_image (fun _ _ _ _ hj => Subtype.ext hj)]

theorem SolvesOn.continuousOn_velocityFourierCoeff {T b ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (hb : b < T) (k : WaveVector) :
    ContinuousOn (fun r => velocityFourierCoeff (fun x => u (x, r)) k) (Icc 0 b) := by
  let F (r : ℝ) (x : Space) := modeCharacter (-k) x • complexifyVelocity (u (x, r))
  have hreg : Icc (0 : ℝ) b ⊆ Ico 0 T := fun _ hr => ⟨hr.1, hr.2.trans_lt hb⟩
  have hsub : unitCell ×ˢ Icc 0 b ⊆ before T := fun z hz => (mem_before z T).mpr (hreg hz.2)
  have hF : ContinuousOn (fun z : Spacetime => F z.2 z.1) (unitCell ×ˢ Icc 0 b) :=
    (((smooth_modeCharacter (-k)).continuous.comp continuous_fst).continuousOn).smul
      (complexifyVelocity.continuous.comp_continuousOn (hu.velocitySmooth.continuousOn.mono hsub))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF
  have hmap (x : Space) : MapsTo (fun t => (x, t)) (Icc 0 b) (before T) :=
    fun t ht => (mem_before (x, t) T).mpr (hreg ht)
  have hint : ContinuousOn (fun s => ∫ x in unitCell, F s x) (Icc 0 b) := by
    intro r hr
    have hnear : ∀ᶠ s in 𝓝[Icc 0 b] r, s ∈ Icc 0 b := self_mem_nhdsWithin
    have hconst : IntegrableOn (fun _ : Space => C) unitCell :=
      continuous_const.continuousOn.integrableOn_compact isCompact_Icc
    refine tendsto_integral_filter_of_dominated_convergence (l := 𝓝[Icc 0 b] r)
      (fun _ => C) ?_ ?_ hconst ?_
    · filter_upwards [hnear] with s hs
      exact ((smooth_modeCharacter (-k)).continuous.smul (complexifyVelocity.continuous.comp
        (smooth_space_slice hu.velocitySmooth (hreg hs)).continuous)).aestronglyMeasurable
    · filter_upwards [hnear] with s hs
      filter_upwards [ae_restrict_mem (show MeasurableSet unitCell from measurableSet_Icc)] with x hx
      exact hC (x, s) ⟨hx, hs⟩
    · exact Filter.Eventually.of_forall fun x =>
        ((continuousOn_const.smul (complexifyVelocity.continuous.comp_continuousOn
          (hu.velocitySmooth.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
            (hmap x)))) r hr).tendsto
  apply hint.congr
  intro r hr
  exact periodicFourierCoeff_eq_unitCell (f := fun x => complexifyVelocity (u (x, r)))
    (fun x i => congrArg complexifyVelocity (hu.velocityPeriodic (x, r)
      ((mem_before (x, r) T).mpr (hreg hr)) i)) k

theorem exists_first_crossing {f : ℝ → ℝ} {r s b : ℝ} (hrs : r ≤ s)
    (hf : ContinuousOn f (Icc r s)) (hr : f r < b) (hs : b ≤ f s) :
    ∃ t ∈ Ioc r s, f t = b ∧ ∀ q ∈ Ico r t, f q < b := by
  let hit := Icc r s ∩ f ⁻¹' ({b} : Set ℝ)
  have hhit : hit.Nonempty := by
    obtain ⟨t, ht, htb⟩ := isPreconnected_Icc.intermediate_value
      (left_mem_Icc.mpr hrs) (right_mem_Icc.mpr hrs) hf (show b ∈ Icc (f r) (f s) from ⟨hr.le, hs⟩)
    exact ⟨t, ht, htb⟩
  have hc : IsCompact hit := isCompact_Icc.of_isClosed_subset
    (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨t, ht, hmin⟩ := hc.exists_isMinOn hhit continuous_id.continuousOn
  have htb : f t = b := ht.2
  refine ⟨t, ⟨lt_of_le_of_ne ht.1.1 (fun he => hr.ne (he ▸ htb)), ht.1.2⟩, htb, ?_⟩
  intro q hq
  by_contra! hq'
  have hf' := hf.mono (Icc_subset_Icc_right (hq.2.le.trans ht.1.2))
  obtain ⟨q', hq', hq'b⟩ := isPreconnected_Icc.intermediate_value
    (left_mem_Icc.mpr hq.1) (right_mem_Icc.mpr hq.1) hf'
    (show b ∈ Icc (f r) (f q) from ⟨hr.le, hq'⟩)
  have hq'hit : q' ∈ hit := ⟨⟨hq'.1, hq'.2.trans (hq.2.le.trans ht.1.2)⟩, hq'b⟩
  exact (not_lt_of_ge (hmin hq'hit)) (hq'.2.trans_lt hq.2)

/-- A terminal solution has a first upward crossing in a finite frequency block above any
    fixed cutoff and strictly after any regular reset. -/
theorem FiniteTerminalTime.exists_first_fourierBlock_crossing {T r ν : ℝ} {u₀ : Space → Space}
    {u : Velocity} {p : Pressure} (hT : FiniteTerminalTime ν u₀ T)
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hr : r ∈ Ico 0 T)
    (S : Finset WaveVector) {b : ℝ} (hb : 0 < b) :
    ∃ t ∈ Ioo r T, ∃ Q : Finset WaveVector, Disjoint Q S ∧
      (∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, t)) k‖) = b ∧
      ∀ q ∈ Ico r t, (∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, q)) k‖) < b := by
  have hsum : Summable (fun k => ‖velocityFourierCoeff (fun x => u (x, r)) k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using
      summable_weighted_velocityFourierCoeff (hu.smoothPeriodicSolenoidal_slice hr) 0
  obtain ⟨S', hsmall⟩ := exists_finite_small_mass_tails hsum (by positivity : 0 < b / 2)
  obtain ⟨s, hs, Q, hdisj, hlarge⟩ := hT.exists_large_finite_frequency_block hu hν hr (S ∪ S') b
  let f (t : ℝ) := ∑ k ∈ Q, ‖velocityFourierCoeff (fun x => u (x, t)) k‖
  have hf : ContinuousOn f (Icc r s) := by
    apply continuousOn_finset_sum
    intro k _
    exact ((hu.continuousOn_velocityFourierCoeff hs.2 k).mono (Icc_subset_Icc_left hr.1)).norm
  have hf₀ : f r < b := (hsmall Q (Finset.disjoint_of_subset_right Finset.subset_union_right hdisj)).trans_lt
    (by linarith)
  obtain ⟨t, ht, htb, htb'⟩ := exists_first_crossing hs.1.le hf hf₀ hlarge.le
  exact ⟨t, ⟨ht.1, ht.2.trans_lt hs.2⟩, Q,
    Finset.disjoint_of_subset_right Finset.subset_union_left hdisj, htb, htb'⟩

end NavierStokes
