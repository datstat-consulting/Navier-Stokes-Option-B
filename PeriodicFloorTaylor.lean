import PeriodicFloorDescendants
import PeriodicLowFrequencyTransport
import FourierRecovery
import AffineFrameFrontier

/-!
# Physical tests for the two-low registry term

Transposing one input of the selected interaction gives a smooth periodic
receiver. The physical low velocity can be expanded around the chart
center inside that pairing, with the exterior term kept explicitly.
-/

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => PacketPoint × PacketPoint × PacketPoint

/-- Synthesis of the physical low velocity preserves its retained
    coefficients, including the reality constraint. -/
theorem velocityFourierCoeff_periodicLowFrequencyVelocity
    {u : Space → Space} (hu : SmoothPeriodicSolenoidal u) (M : ℝ) (n : WaveVector) :
    velocityFourierCoeff (periodicLowFrequencyVelocity M u) n =
      if n ∈ annularCutoffModes M then velocityFourierCoeff u n else 0 := by
  classical
  let D := annularCutoffModes M
  let c (k : WaveVector) := if k ∈ D then velocityFourierCoeff u k else 0
  have hzero (k : WaveVector) (hk : k ∉ D) : c k = 0 := if_neg hk
  have hsum : Summable (fun k => ‖c k‖) := summable_of_ne_finset_zero (s := D) (fun k hk => by
    rw [hzero k hk, norm_zero])
  have hD (k : WaveVector) : -k ∈ D ↔ k ∈ D := by
    simp only [D, mem_annularCutoffModes, neg_ne_zero, frequencyMagnitude_neg]
  have hreal (k : WaveVector) : c (-k) = conjugateVelocity (c k) := by
    by_cases hk : k ∈ D
    · simpa only [c, if_pos hk, if_pos ((hD k).mpr hk)] using velocityFourierCoeff_hermitian hu k
    · simp only [c, if_neg hk, if_neg (fun h => hk ((hD k).mp h)), conjugateVelocity_zero]
  have hsynth : (fun x i => (velocityFourierSeries c x i).re) = periodicLowFrequencyVelocity M u := by
    funext x i
    change (∑' k, c k i * modeCharacter k x).re =
      (∑ k ∈ D, velocityFourierCoeff u k i * modeCharacter k x).re
    congr 1
    rw [tsum_eq_sum (s := D) fun k hk => by simp only [hzero k hk, Pi.zero_apply, zero_mul]]
    exact Finset.sum_congr rfl fun k hk => by rw [show c k = velocityFourierCoeff u k from if_pos hk]
  rw [← hsynth]
  exact velocityFourierCoeff_real_synthesis hsum hreal n

/-- Fix the second low input and localized output of the selected
    interaction and transpose the first input to a physical receiver. -/
noncomputable def periodicFloorLowLowReceiver (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) : Space → Space :=
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  realFourierPacket low (fun n i => ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)),
    c z.1 z.2 * periodicSectionSourceKernel S F F v w ((n, i), z))

theorem smooth_periodicFloorLowLowReceiver (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (c : WaveVector → ComplexVelocity) :
    ContDiff ℝ ∞ (periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c) :=
  smooth_realFourierPacket _ _

/-- A fixed hull and its selectors give a jointly continuous receiver on
    the regular time window. -/
theorem continuousOn_periodicFloorLowLowReceiver {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun tx : ℝ × Space => periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (c tx.1) tx.2)
      (I ×ˢ (univ : Set Space)) := by
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
  let F := periodicSolenoidalSectionLinear E hE₀
  let H (t : ℝ) := periodicSectionSourceKernel S F F (v t) w
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  have hcoeff (n : WaveVector) (i : Fin 3) : ContinuousOn
      (fun t => ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), c t z.1 z.2 * H t ((n, i), z)) I := by
    refine continuousOn_finset_sum _ fun z _ => ?_
    exact ((continuous_apply z.2).comp_continuousOn (hc z.1)).mul
      (continuousOn_periodicSectionSourceKernel S F F v hv w hw hw₁ ((n, i), z))
  apply continuousOn_pi.mpr
  intro i
  change ContinuousOn (fun tx : ℝ × Space => (∑ n ∈ low,
    (∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), c tx.1 z.1 z.2 * H tx.1 ((n, i), z)) *
      modeCharacter (-n) tx.2).re) (I ×ˢ univ)
  apply Complex.continuous_re.comp_continuousOn
  refine continuousOn_finset_sum _ fun n _ => ?_
  exact ((hcoeff n i).comp continuous_fst.continuousOn (fun _ h => h.1)).mul
    ((smooth_modeCharacter (-n)).continuous.comp continuous_snd).continuousOn

set_option maxHeartbeats 1000000 in
/-- The actual signed two-low source charge is the physical low velocity
    tested by the receiver obtained from the original selectors. -/
theorem SolvesOn.floorLowLowSourceTest_pairing_eq_receiver
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) :
    let f (x : Space) := u (x, t)
    let c := velocityFourierCoeff f
    let U := periodicLowFrequencyVelocity M f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c
    (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      cellIntegral 0 (fun x => dotVelocity (Ψ x) (U x)) := by
  intro f c U Ψ
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let J := low.product (Finset.univ : Finset (Fin 3))
  let d (n : WaveVector) := if n ∈ D then c n else 0
  let v := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d
  let F := periodicSolenoidalSectionLinear E hE₀
  let H := periodicSectionSourceKernel S F F v w
  let receiver (n : WaveVector) (i : Fin 3) := ∑ z ∈ J, c z.1 z.2 * H ((n, i), z)
  have hlow (n : WaveVector) (hn : n ∈ low) : n ∈ annularCutoffModes M :=
    mem_annularCutoffModes.mpr ⟨fun h => hE₀ (h ▸ Finset.filter_subset _ _ (Finset.filter_subset _ _ hn)),
      (Finset.mem_filter.mp hn).2⟩
  have hnonzero (z : PeriodicSourceIndex) (hz : z ∈ J.product J) : z.1.1 ≠ 0 ∧ z.2.1 ≠ 0 := by
    obtain ⟨hz₀, hz₁⟩ := Finset.mem_product.mp hz
    exact ⟨(mem_annularCutoffModes.mp (hlow _ (Finset.mem_product.mp hz₀).1)).1,
      (mem_annularCutoffModes.mp (hlow _ (Finset.mem_product.mp hz₁).1)).1⟩
  have hper : PeriodicField U := by
    intro x i
    funext j
    simp only [U, periodicLowFrequencyVelocity, scalarPolynomial, modeCharacter_periodic]
  have hrecover (n : WaveVector) (hn : n ∈ low) : velocityFourierCoeff U n = c n := by
    rw [show U = periodicLowFrequencyVelocity M f from rfl,
      velocityFourierCoeff_periodicLowFrequencyVelocity (hu.smoothPeriodicSolenoidal_slice ht), if_pos (hlow n hn)]
  have hclock : physicalTime 1 0 t = t := by simp [physicalTime]
  have ht' : physicalTime 1 0 t ∈ Ico 0 T := by rwa [hclock]
  change (⟪finitePeriodicSourceTest 1 (J.product J) H, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
    cellIntegral 0 (fun x => dotVelocity (realFourierPacket low receiver x) (U x))
  rw [hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' _ hnonzero _, hclock,
    cellIntegral_realFourierPacket_pair (smooth_periodicLowFrequencyVelocity M f).continuous hper]
  change (∑ z ∈ J.product J, c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z).re =
    ∑ i : Fin 3, (∑ n ∈ low, receiver n i * velocityFourierCoeff U n i).re
  have hswap : (∑ i : Fin 3, ∑ n ∈ low, receiver n i * velocityFourierCoeff U n i) =
      ∑ n ∈ low, ∑ i : Fin 3, receiver n i * velocityFourierCoeff U n i := Finset.sum_comm
  calc
    _ = (∑ z ∈ J, ∑ z' ∈ J, c z.1 z.2 * c z'.1 z'.2 * H (z, z')).re :=
      congrArg Complex.re (Finset.sum_product J J (fun z => c z.1.1 z.1.2 * c z.2.1 z.2.2 * H z))
    _ = (∑ n ∈ low, ∑ i : Fin 3, ∑ z ∈ J, c n i * c z.1 z.2 * H ((n, i), z)).re :=
      congrArg Complex.re (Finset.sum_product low (Finset.univ : Finset (Fin 3))
        (fun z => ∑ z' ∈ J, c z.1 z.2 * c z'.1 z'.2 * H (z, z')))
    _ = _ := by
      rw [← Complex.re_sum, hswap]
      congr 1
      refine Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun i _ => ?_
      rw [hrecover n hn]
      simp only [receiver, Finset.sum_mul]
      exact Finset.sum_congr rfl fun z _ => by ring

private theorem velocityFourierCoeff_const_eq_zero {n : WaveVector} (hn : n ≠ 0) (b : Space) :
    velocityFourierCoeff (fun _ => b) n = 0 := by
  let c (k : WaveVector) := if k = 0 then complexifyVelocity b else 0
  have hsum : Summable (fun k => ‖c k‖) := summable_of_ne_finset_zero (s := {0}) (fun k hk => by
    simp [c, Finset.notMem_singleton.mp hk])
  have hreal (k : WaveVector) : c (-k) = conjugateVelocity (c k) := by
    by_cases hk : k = 0
    · subst k
      funext i
      simp [c, conjugateVelocity]
    · simp [c, hk, conjugateVelocity_zero]
  have hconst : (fun x i => (velocityFourierSeries c x i).re) = (fun _ => b) := by
    funext x i
    change (∑' k, c k i * modeCharacter k x).re = b i
    rw [tsum_eq_single 0]
    · simp [c, modeCharacter, modePhase_apply]
    · intro k hk
      simp [c, hk]
  rw [← hconst, velocityFourierCoeff_real_synthesis hsum hreal n]
  exact if_neg hn

set_option maxHeartbeats 950000 in
/-- The constant part of the low velocity pairs to zero with the
    receiver. Splitting with a physical cutoff then separates its affine
    moment, its Taylor remainder on the core, and its exterior pairing. -/
theorem SolvesOn.floorLowLowSourceTest_pairing_eq_affine_add_taylor_add_exterior
    {T ν t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (center : Space)
    (χ : Space → ℝ) (hχ : Continuous χ) :
    let f (x : Space) := u (x, t)
    let c := velocityFourierCoeff f
    let U := periodicLowFrequencyVelocity M f
    let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c
    let A := fderiv ℝ U center
    (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w c, normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re =
      cellIntegral 0 (fun x => χ x * dotVelocity (Ψ x) (A (x - center))) +
      cellIntegral 0 (fun x => χ x * dotVelocity (Ψ x) (spatialAffineRemainder U center (x - center))) +
      cellIntegral 0 (fun x => (1 - χ x) * dotVelocity (Ψ x) (U x - U center)) := by
  intro f c U Ψ A
  have hΨ := (smooth_periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w c).continuous
  have hU := (smooth_periodicLowFrequencyVelocity M f).continuous
  have hdot {g : Space → Space} (hg : Continuous g) : Continuous (fun x => dotVelocity (Ψ x) (g x)) :=
    continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hΨ).mul ((continuous_apply j).comp hg)
  have hconst : cellIntegral 0 (fun x => dotVelocity (Ψ x) (U center)) = 0 := by
    let low := (retainedRegistryInputModes N E).filter (fun n => frequencyMagnitude n ≤ M)
    have hzero (n : WaveVector) (hn : n ∈ low) : n ≠ 0 := fun h =>
      hE₀ (h ▸ Finset.filter_subset _ _ (Finset.filter_subset _ _ hn))
    change cellIntegral 0 (fun x => dotVelocity (realFourierPacket low _ x) ((fun _ : Space => U center) x)) = 0
    rw [cellIntegral_realFourierPacket_pair continuous_const (fun _ _ => rfl)]
    apply Finset.sum_eq_zero
    intro j _
    rw [← Complex.zero_re]
    congr 1
    exact Finset.sum_eq_zero fun n hn => by rw [velocityFourierCoeff_const_eq_zero (hzero n hn), Pi.zero_apply, mul_zero]
  let affine (x : Space) := χ x * dotVelocity (Ψ x) (A (x - center))
  let taylor (x : Space) := χ x * dotVelocity (Ψ x) (spatialAffineRemainder U center (x - center))
  let outside (x : Space) := (1 - χ x) * dotVelocity (Ψ x) (U x - U center)
  have hA : Continuous (fun x => A (x - center)) := A.continuous.comp (continuous_id.sub continuous_const)
  have hrem (x : Space) : spatialAffineRemainder U center (x - center) = (U x - U center) - A (x - center) := by
    simp only [spatialAffineRemainder, add_sub_cancel, A]
  have haffine : Continuous affine := hχ.mul (hdot hA)
  have htaylor : Continuous taylor := by
    simp only [taylor, hrem]
    exact hχ.mul (hdot ((hU.sub continuous_const).sub hA))
  have houtside : Continuous outside := (continuous_const.sub hχ).mul (hdot (hU.sub continuous_const))
  rw [hu.floorLowLowSourceTest_pairing_eq_receiver ht M S N E hE₀ a ha ha₁ w]
  change cellIntegral 0 (fun x => dotVelocity (Ψ x) (U x)) =
    cellIntegral 0 affine + cellIntegral 0 taylor + cellIntegral 0 outside
  have hadd : cellIntegral 0 (fun x => affine x + taylor x + outside x) =
      cellIntegral 0 (fun x => affine x + taylor x) + cellIntegral 0 outside :=
    cellIntegral_add (haffine.add htaylor) houtside 0
  rw [← sub_zero (cellIntegral 0 (fun x => dotVelocity (Ψ x) (U x))), ← hconst,
    ← cellIntegral_sub (hdot hU) (hdot continuous_const),
    ← cellIntegral_add haffine htaylor, ← hadd]
  congr 1
  funext x
  simp only [affine, taylor, outside, hrem, dotVelocity, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  ring

/-- The core Taylor bound is a coefficient estimate on the receiver.
    Its coefficient is fixed before choosing the mask or the test. -/
theorem SolvesOn.exists_floorLowLow_taylorCore_bound
    {T ν t₀ θ R ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht₀ : t₀ ∈ Ico 0 T)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5) (hε : 0 < ε) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ,
      let M := scale ^ θ
      scale * highVelocityEnergy (fun x => u (x, t₀)) M ≤ ε ∧
        ∀ t ∈ Ico 0 T, ∀ (center : Space) (χ : Space → ℝ), Continuous χ →
          (∀ x ∈ periodicCell 0, χ x ≠ 0 → ‖x - center‖ ≤ R / scale) →
          ∀ (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
            (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
            (w : ℕ → ℕ → ℕ → PacketTriple → ℂ),
          let U := periodicLowFrequencyVelocity M (fun x => u (x, t))
          let Ψ := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (velocityFourierCoeff (fun x => u (x, t)))
          |cellIntegral 0 (fun x => χ x * dotVelocity (Ψ x) (spatialAffineRemainder U center (x - center)))| ≤
            (3 * ε * scale) * cellIntegral 0 (fun x => |χ x| * ‖Ψ x‖) := by
  obtain ⟨Λ, hΛ, hbound⟩ := hu.exists_recurrent_lowFrequency_affine_reset_scale (R := R) hν ht₀ hθ₁ hθ₂ hε
  refine ⟨Λ, hΛ, ?_⟩
  intro scale hscale M
  obtain ⟨hreset, hbounds⟩ := hbound scale hscale
  refine ⟨hreset, ?_⟩
  intro t ht center χ hχ hsupport S N E hE₀ a ha ha₁ w U Ψ
  let rem (x : Space) := spatialAffineRemainder U center (x - center)
  have hΨ : Continuous Ψ := (smooth_periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w
    (velocityFourierCoeff (fun x => u (x, t)))).continuous
  have hU := (smooth_periodicLowFrequencyVelocity M (fun x => u (x, t))).continuous
  have hrem : Continuous rem := by
    change Continuous (fun x => U (center + (x - center)) - U center - fderiv ℝ U center (x - center))
    simp only [add_sub_cancel]
    exact (hU.sub continuous_const).sub ((fderiv ℝ U center).continuous.comp (continuous_id.sub continuous_const))
  have hterm : Continuous (fun x => χ x * dotVelocity (Ψ x) (rem x)) :=
    hχ.mul (continuous_finset_sum _ fun j _ => ((continuous_apply j).comp hΨ).mul ((continuous_apply j).comp hrem))
  have hfactor : Continuous (fun x => |χ x| * ‖Ψ x‖) := hχ.abs.mul hΨ.norm
  have hpoint (x : Space) (hx : x ∈ periodicCell 0) :
      |χ x * dotVelocity (Ψ x) (rem x)| ≤ (3 * ε * scale) * (|χ x| * ‖Ψ x‖) := by
    by_cases hz : χ x = 0
    · simp [hz]
    have hrem' : ‖rem x‖ ≤ ε * scale := by
      simpa only [rem, spatialAffineRemainder, add_sub_cancel] using (hbounds t ht center).2.2 x (hsupport x hx hz)
    rw [abs_mul]
    calc
      _ ≤ |χ x| * (3 * (‖Ψ x‖ * ‖rem x‖)) := mul_le_mul_of_nonneg_left (abs_dotVelocity_le _ _) (abs_nonneg _)
      _ ≤ |χ x| * (3 * (‖Ψ x‖ * (ε * scale))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hrem' (norm_nonneg _)) (by norm_num)) (abs_nonneg _)
      _ = _ := by ring
  change ‖∫ x in periodicCell 0, χ x * dotVelocity (Ψ x) (rem x)‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← cellIntegral_mul_const]
  exact setIntegral_mono_on (cell_integrable hterm.norm 0) (cell_integrable (continuous_const.mul hfactor) 0)
    measurableSet_Icc (fun x hx => by simpa only [Real.norm_eq_abs] using hpoint x hx)

private theorem intervalIntegrable_cellIntegral_of_continuousOn {r s : ℝ} (hrs : r ≤ s)
    {g : ℝ × Space → ℝ} (hg : ContinuousOn g (Icc r s ×ˢ (univ : Set Space))) :
    IntervalIntegrable (fun t => cellIntegral 0 (fun x => g (t, x))) volume r s := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hrs]
  have hcompact : IsCompact (periodicCell (0 : Space)) := isCompact_Icc
  have hsubset : Ioc r s ×ˢ periodicCell (0 : Space) ⊆ Icc r s ×ˢ periodicCell (0 : Space) :=
    fun _ hz => ⟨⟨hz.1.1.le, hz.1.2⟩, hz.2⟩
  have hInt : IntegrableOn g (Ioc r s ×ˢ periodicCell (0 : Space)) ((volume : Measure ℝ).prod volume) :=
    ((hg.mono fun _ hz => ⟨hz.1, mem_univ _⟩).integrableOn_compact (isCompact_Icc.prod hcompact)).mono_set hsubset
  change Integrable g (((volume : Measure ℝ).prod volume).restrict (Ioc r s ×ˢ periodicCell 0)) at hInt
  rw [← Measure.prod_restrict] at hInt
  exact hInt.integral_prod_left

set_option maxHeartbeats 2400000 in
/-- The affine moment, core Taylor remainder and exterior work sum to the
    signed running charge at every endpoint. The Taylor charge is continuous
    along the moving center, so the finite registry can use its first hit. -/
theorem SolvesOn.floorLowLow_running_eq_affine_add_taylor_add_exterior
    {T ν r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (M : ℝ) (hM : 1 ≤ M) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s))
    (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (Icc r s ×ˢ univ)) :
    let f (t : ℝ) (x : Space) := u (x, t)
    let c (t : ℝ) := velocityFourierCoeff (f t)
    let U (t : ℝ) := periodicLowFrequencyVelocity M (f t)
    let Ψ (t : ℝ) := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (c t)
    let A (t : ℝ) := fderiv ℝ (U t) (center t)
    let affine (q : ℝ) := ∫ t in r..q, cellIntegral 0 (fun x => χ (t, x) * dotVelocity (Ψ t x) (A t (x - center t)))
    let taylor (q : ℝ) := ∫ t in r..q, cellIntegral 0 (fun x => χ (t, x) *
      dotVelocity (Ψ t x) (spatialAffineRemainder (U t) (center t) (x - center t)))
    let outside (q : ℝ) := ∫ t in r..q, cellIntegral 0 (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))
    ContinuousOn taylor (Icc r s) ∧ ∀ q ∈ Icc r s,
      (∫ t in r..q, (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) = affine q + taylor q + outside q := by
  intro f c U Ψ A affine taylor outside
  let I := Icc r s
  let J := I ×ˢ (univ : Set Space)
  have hlift {X : Type} [TopologicalSpace X] {g : ℝ → X} (hg : ContinuousOn g I) :
      ContinuousOn (fun z : ℝ × Space => g z.1) J :=
    hg.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hc' (n : WaveVector) : ContinuousOn (fun t => c t n) I :=
    (hu.continuousOn_velocityFourierCoeff hs n).mono (Icc_subset_Icc_left hr)
  have hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) J :=
    continuousOn_periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w hw hw₁ c hc'
  have hU : ContinuousOn (fun z : ℝ × Space => U z.1 z.2) J := by
    apply continuousOn_pi.mpr
    intro j
    change ContinuousOn (fun z : ℝ × Space => (∑ n ∈ annularCutoffModes M, c z.1 n j * modeCharacter n z.2).re) J
    refine Complex.continuous_re.comp_continuousOn (continuousOn_finset_sum _ fun n _ => ?_)
    have hcoef : ContinuousOn (fun t => c t n j) I := (continuous_apply j).comp_continuousOn (hc' n)
    exact (hlift hcoef).mul ((smooth_modeCharacter n).continuous.comp continuous_snd).continuousOn
  have hclock (t : ℝ) : physicalTime (↑(1 : ℝˣ)) 0 t = t := by simp [physicalTime]
  have hmap : MapsTo (physicalTime (↑(1 : ℝˣ)) 0) I (Ico 0 T) := by
    intro t ht
    simpa only [hclock] using (show t ∈ Ico 0 T from ⟨hr.trans ht.1, ht.2.trans_lt hs⟩)
  have hA : ContinuousOn A I := by
    have h := hu.continuousOn_periodicLowFrequencyStrain hν hM hrs 1 center hmap hc
    dsimp only at h
    simpa only [hclock] using h
  have hUc : ContinuousOn (fun z : ℝ × Space => U z.1 (center z.1)) J :=
    hU.comp (continuous_fst.continuousOn.prodMk (hlift hc)) (fun _ hz => ⟨hz.1, mem_univ _⟩)
  have hlin : ContinuousOn (fun z : ℝ × Space => A z.1 (z.2 - center z.1)) J :=
    (hlift hA).clm_apply (continuous_snd.continuousOn.sub (hlift hc))
  have hrem : ContinuousOn (fun z : ℝ × Space => spatialAffineRemainder (U z.1) (center z.1) (z.2 - center z.1)) J := by
    simpa only [spatialAffineRemainder, add_sub_cancel] using (hU.sub hUc).sub hlin
  have hp {g : ℝ × Space → Space} (hg : ContinuousOn g J) :
      ContinuousOn (fun z => dotVelocity (Ψ z.1 z.2) (g z)) J :=
    continuousOn_finset_sum _ fun i _ => ((continuous_apply i).comp_continuousOn hΨ).mul
      ((continuous_apply i).comp_continuousOn hg)
  let aWork (z : ℝ × Space) := χ z * dotVelocity (Ψ z.1 z.2) (A z.1 (z.2 - center z.1))
  let tWork (z : ℝ × Space) := χ z * dotVelocity (Ψ z.1 z.2)
    (spatialAffineRemainder (U z.1) (center z.1) (z.2 - center z.1))
  let oWork (z : ℝ × Space) := (1 - χ z) * dotVelocity (Ψ z.1 z.2) (U z.1 z.2 - U z.1 (center z.1))
  have haffine := intervalIntegrable_cellIntegral_of_continuousOn hrs (g := aWork) (hχ.mul (hp hlin))
  have htaylor := intervalIntegrable_cellIntegral_of_continuousOn hrs (g := tWork) (hχ.mul (hp hrem))
  have houtside := intervalIntegrable_cellIntegral_of_continuousOn hrs (g := oWork)
    ((continuousOn_const.sub hχ).mul (hp (hU.sub hUc)))
  have htcont : ContinuousOn taylor I := by
    simpa only [I, taylor, uIcc_of_le hrs] using
      intervalIntegral.continuousOn_primitive_interval' htaylor (left_mem_uIcc : r ∈ uIcc r s)
  refine ⟨htcont, ?_⟩
  intro q hq
  have hqsub : uIcc r q ⊆ uIcc r s := by
    rw [uIcc_of_le hq.1, uIcc_of_le hrs]
    exact Icc_subset_Icc_right hq.2
  have aInt := haffine.mono_set hqsub
  have tInt := htaylor.mono_set hqsub
  have oInt := houtside.mono_set hqsub
  change _ = (∫ t in r..q, cellIntegral 0 (fun x => aWork (t, x))) +
    (∫ t in r..q, cellIntegral 0 (fun x => tWork (t, x))) + (∫ t in r..q, cellIntegral 0 (fun x => oWork (t, x)))
  rw [← intervalIntegral.integral_add aInt tInt, ← intervalIntegral.integral_add (aInt.add tInt) oInt]
  refine intervalIntegral.integral_congr fun t ht => ?_
  rw [uIcc_of_le hq.1] at ht
  have htI : t ∈ I := ⟨ht.1, ht.2.trans hq.2⟩
  exact hu.floorLowLowSourceTest_pairing_eq_affine_add_taylor_add_exterior
    ⟨hr.trans htI.1, htI.2.trans_lt hs⟩ M S N E hE₀ a ha ha₁ w (center t) (fun x => χ (t, x))
    (continuousOn_univ.mp (hχ.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨htI, mem_univ _⟩)))

/-- A two-low charge beyond the affine and exterior allowances yields a
    strictly earlier first hit of the actual Taylor remainder. -/
theorem SolvesOn.exists_floorLowLow_taylor_first_crossing
    {T ν r s τ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (hτ : 0 < τ)
    (M : ℝ) (hM : 1 ≤ M) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1)
    (center : ℝ → Space) (hc : ContinuousOn center (Icc r s))
    (χ : ℝ × Space → ℝ) (hχ : ContinuousOn χ (Icc r s ×ˢ univ)) :
    let f (t : ℝ) (x : Space) := u (x, t)
    let c (t : ℝ) := velocityFourierCoeff (f t)
    let U (t : ℝ) := periodicLowFrequencyVelocity M (f t)
    let Ψ (t : ℝ) := periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (c t)
    let A (t : ℝ) := fderiv ℝ (U t) (center t)
    let affine := ∫ t in r..s, cellIntegral 0 (fun x => χ (t, x) * dotVelocity (Ψ t x) (A t (x - center t)))
    let taylor (q : ℝ) := ∫ t in r..q, cellIntegral 0 (fun x => χ (t, x) *
      dotVelocity (Ψ t x) (spatialAffineRemainder (U t) (center t) (x - center t)))
    let outside := ∫ t in r..s, cellIntegral 0 (fun x => (1 - χ (t, x)) * dotVelocity (Ψ t x) (U t x - U t (center t)))
    τ + |affine| + |outside| <
      |∫ t in r..s, (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t),
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re| →
    ∃ q ∈ Ioo r s, |taylor q| = τ ∧ ∀ t ∈ Ico r q, |taylor t| < τ := by
  intro f c U Ψ A affine taylor outside hexcess
  obtain ⟨hcont, hsum⟩ := hu.floorLowLow_running_eq_affine_add_taylor_add_exterior hν hr hrs hs
    M hM S N E hE₀ a ha ha₁ w hw hw₁ center hc χ hχ
  have heq : (∫ t in r..s, (⟪periodicFloorLowLowSourceTest M S N E hE₀ a ha ha₁ w (c t),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ).re) = affine + taylor s + outside :=
    hsum s ⟨hrs, le_rfl⟩
  rw [heq] at hexcess
  have htri := (abs_add_le (affine + taylor s) outside).trans
    (add_le_add (abs_add_le affine (taylor s)) le_rfl)
  have hterminal : τ < |taylor s| := by linarith only [hexcess, htri]
  have hreset : |taylor r| < τ := by simpa only [taylor, intervalIntegral.integral_same, abs_zero] using hτ
  obtain ⟨q, hq, hhit, hfirst⟩ := exists_first_crossing hrs hcont.abs hreset hterminal.le
  refine ⟨q, ⟨hq.1, lt_of_le_of_ne hq.2 ?_⟩, hhit, hfirst⟩
  intro h
  exact hterminal.ne (h ▸ hhit.symm)

end NavierStokes
