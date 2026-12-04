import FixedPacket
import RegularPrefixFourier
import Restart

/-!
# Packet tests supported in a finite Fourier band

Pairing a band-limited packet with a periodic velocity uses only the velocity
coefficients in that band. This relates the measured packet amplitude to the
weighted high-frequency tail on each regular prefix.
-/

open MeasureTheory Set
open Filter
open scoped ContDiff Topology

namespace NavierStokes

noncomputable def realFourierPacket (S : Finset WaveVector) (d : WaveVector → ComplexVelocity)
    (x : Space) (i : Fin 3) : ℝ := (∑ k ∈ S, d k i * modeCharacter (-k) x).re

private theorem smooth_packet_component (S : Finset WaveVector) (d : WaveVector → ComplexVelocity)
    (i : Fin 3) : ContDiff ℝ ∞ (fun x => ∑ k ∈ S, d k i * modeCharacter (-k) x) :=
  ContDiff.sum fun k _ => contDiff_const.mul (smooth_modeCharacter (-k))

theorem smooth_realFourierPacket (S : Finset WaveVector) (d : WaveVector → ComplexVelocity) :
    ContDiff ℝ ∞ (realFourierPacket S d) :=
  contDiff_pi.mpr fun i => Complex.reCLM.contDiff.comp (smooth_packet_component S d i)

theorem periodic_realFourierPacket (S : Finset WaveVector) (d : WaveVector → ComplexVelocity) :
    PeriodicField (realFourierPacket S d) := by
  intro x i
  funext j
  simp only [realFourierPacket, modeCharacter_periodic]

theorem solenoidal_realFourierPacket {S : Finset WaveVector} {d : WaveVector → ComplexVelocity}
    (hd : ∀ k ∈ S, waveDot k (d k) = 0) (x : Space) :
    spatialDivergence (realFourierPacket S d) x = 0 := by
  have hpartial (i : Fin 3) : coordinateDerivative i (fun y => realFourierPacket S d y i) x =
      (∑ k ∈ S, (frequencyUnit * ((-k) i : ℂ)) * d k i * modeCharacter (-k) x).re := by
    let f (y : Space) := ∑ k ∈ S, d k i * modeCharacter (-k) y
    have hdF : Differentiable ℝ f := (smooth_packet_component S d i).differentiable (by simp)
    have hf : HasFDerivAt (fun y => (f y).re) (Complex.reCLM.comp (fderiv ℝ f x)) x :=
      Complex.reCLM.hasFDerivAt.comp x (hdF x).hasFDerivAt
    change fderiv ℝ (fun y => (f y).re) x (basis i) = _
    rw [hf.fderiv]
    change (fderiv ℝ f x (basis i)).re = _
    have hs k : DifferentiableAt ℝ (fun y => d k i * modeCharacter (-k) y) x :=
      (contDiff_const.mul (smooth_modeCharacter (-k))).differentiable (by simp) x
    have hterm (k : WaveVector) : fderiv ℝ (fun y => d k i * modeCharacter (-k) y) x (basis i) =
        (frequencyUnit * ((-k) i : ℂ)) * d k i * modeCharacter (-k) x := by
      calc
        _ = d k i * fderiv ℝ (modeCharacter (-k)) x (basis i) :=
          congrArg (fun L : Space →L[ℝ] ℂ => L (basis i))
            (fderiv_const_mul ((smooth_modeCharacter (-k)).differentiable (by simp) x) (d k i))
        _ = _ := by rw [modeCharacter_fderiv]; ring
    simp only [f, fderiv_fun_sum (fun k _ => hs k), ContinuousLinearMap.sum_apply, hterm]
  unfold spatialDivergence
  simp_rw [hpartial]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hz (k : WaveVector) (hk : k ∈ S) :
      (∑ i : Fin 3, (frequencyUnit * ((-k) i : ℂ)) * d k i * modeCharacter (-k) x) = 0 := by
    calc
      _ = frequencyUnit * waveDot (-k) (d k) * modeCharacter (-k) x := by
        simp only [waveDot, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = 0 := by rw [waveDot_neg_mode, hd k hk]; simp
  rw [Finset.sum_eq_zero hz, Complex.zero_re]

theorem cellIntegral_realFourierPacket_pair {w : Space → Space} (hw : Continuous w)
    (hper : PeriodicField w) (S : Finset WaveVector) (d : WaveVector → ComplexVelocity) :
    cellIntegral 0 (fun x => dotVelocity (realFourierPacket S d x) (w x)) =
      ∑ i : Fin 3, (∑ k ∈ S, d k i * velocityFourierCoeff w k i).re := by
  have hpair (i : Fin 3) :
      cellIntegral 0 (fun x => realFourierPacket S d x i * w x i) =
        (∑ k ∈ S, d k i * velocityFourierCoeff w k i).re := by
    let f (k : WaveVector) (x : Space) := d k i * (modeCharacter (-k) x * (w x i : ℂ))
    have hf (k : WaveVector) : Continuous (f k) :=
      continuous_const.mul ((smooth_modeCharacter (-k)).continuous.mul
        (Complex.ofRealCLM.continuous.comp ((continuous_apply i).comp hw)))
    have hInt : IntegrableOn (fun x => ∑ k ∈ S, f k x) unitCell :=
      (continuous_finset_sum _ fun k _ => hf k).continuousOn.integrableOn_compact isCompact_Icc
    have hIntTerm (k : WaveVector) : IntegrableOn (f k) unitCell :=
      (hf k).continuousOn.integrableOn_compact isCompact_Icc
    have hp : (fun x => realFourierPacket S d x i * w x i) =
        fun x => Complex.reCLM (∑ k ∈ S, f k x) := by
      funext x
      change (∑ k ∈ S, d k i * modeCharacter (-k) x).re * w x i = (∑ k ∈ S, f k x).re
      simp only [Complex.re_sum, f, ← mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero, Finset.sum_mul]
    unfold cellIntegral
    rw [show periodicCell (0 : Space) = unitCell by simp [periodicCell, unitCell], hp,
      Complex.reCLM.integral_comp_comm hInt,
      integral_finset_sum (μ := volume.restrict unitCell) S (fun k _ => hIntTerm k)]
    change (∑ k ∈ S, ∫ x in unitCell, f k x).re = _
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    have hcoeff := periodicFourierCoeff_component (f := fun x => complexifyVelocity (w x))
      (complexifyVelocity.continuous.comp hw) (fun x j => congrArg complexifyVelocity (hper x j)) k i
    rw [periodicFourierCoeff_eq_unitCell (fun x j => congrArg (fun y => (y i : ℂ)) (hper x j))] at hcoeff
    change (∫ x in unitCell, d k i * (modeCharacter (-k) x * (w x i : ℂ))) = _
    calc
      _ = d k i * (∫ x in unitCell, modeCharacter (-k) x * (w x i : ℂ)) :=
        integral_const_mul (μ := volume.restrict unitCell) (d k i)
          (fun x => modeCharacter (-k) x * (w x i : ℂ))
      _ = _ := congrArg (fun z : ℂ => d k i * z) hcoeff
  unfold dotVelocity
  rw [cellIntegral_sum 0 (fun i x => realFourierPacket S d x i * w x i)
    (fun i => ((contDiff_apply ℝ ℝ i).comp (smooth_realFourierPacket S d)).continuous.mul
    ((continuous_apply i).comp hw))]
  exact Finset.sum_congr rfl fun i _ => hpair i

theorem abs_realFourierPacket_pair_le_tail {w : Space → Space} (hw : SmoothPeriodicSolenoidal w)
    {S Q : Finset WaveVector} (hdis : Disjoint S Q) (d : WaveVector → ComplexVelocity)
    (m : ℕ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ k ∈ S, ‖d k‖ ≤ C * waveWeight m k) :
    |cellIntegral 0 (fun x => dotVelocity (realFourierPacket S d x) (w x))| ≤
      (3 * C) * (∑' k : {k // k ∉ Q}, waveWeight m k * ‖velocityFourierCoeff w k‖) := by
  classical
  let c := velocityFourierCoeff w
  let a k := waveWeight m k * ‖c k‖
  have ha : Summable a := summable_weighted_velocityFourierCoeff hw m
  have han k : 0 ≤ a k := mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _)
  let embed (k : {k // k ∈ S}) : {k // k ∉ Q} :=
    ⟨k, Finset.disjoint_left.mp hdis k.2⟩
  have he : Function.Injective embed := fun _ _ heq => Subtype.ext (congrArg (fun k : {k // k ∉ Q} => k.1) heq)
  have hsum : (∑ k ∈ S, a k) ≤ ∑' k : {k // k ∉ Q}, a k := by
    have hle := (ha.comp_injective (i := (Subtype.val : {k // k ∉ Q} → WaveVector)) Subtype.val_injective).sum_le_tsum
      (S.attach.image embed) (fun k _ => han k)
    rwa [Finset.sum_image he.injOn, Finset.sum_attach] at hle
  have hcoord (i : Fin 3) : |(∑ k ∈ S, d k i * c k i).re| ≤ C * ∑ k ∈ S, a k := by
    calc
      _ ≤ ‖∑ k ∈ S, d k i * c k i‖ := Complex.abs_re_le_norm _
      _ ≤ ∑ k ∈ S, ‖d k i * c k i‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ S, C * a k := Finset.sum_le_sum fun k hk => by
        rw [norm_mul, show C * a k = (C * waveWeight m k) * ‖c k‖ by simp [a, mul_assoc]]
        exact mul_le_mul ((norm_le_pi_norm (d k) i).trans (hd k hk)) (norm_le_pi_norm (c k) i)
          (norm_nonneg _) (mul_nonneg hC (waveWeight_nonneg m k))
      _ = _ := (Finset.mul_sum _ _ _).symm
  rw [cellIntegral_realFourierPacket_pair hw.1.continuous hw.2.1]
  calc
    _ ≤ ∑ i : Fin 3, |(∑ k ∈ S, d k i * c k i).re| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 3, C * ∑ k ∈ S, a k := Finset.sum_le_sum fun i _ => hcoord i
    _ = (3 * C) * ∑ k ∈ S, a k := by simp [nsmul_eq_mul, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

/-- The frequency and time limits of an injective ray of band-limited packet hits. The lower
    resets give finite occupation below each frequency, and the Fourier tails give finite
    occupation below each regular time. -/
theorem SolvesOn.bandlimited_packet_ray_limits {V Label : Type*} {T ν floor C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 ≤ ν) (hfloor : 0 < floor) (hC : 0 < C) (m : ℕ)
    (S : Label → Finset WaveVector) (d : Label → WaveVector → ComplexVelocity)
    (frequency : Label → ℕ) (hfinite : ∀ N, {i | frequency i ≤ N}.Finite)
    (hband : ∀ i, Disjoint (S i) (waveBox (frequency i)))
    (hd : ∀ i k, k ∈ S i → ‖d i k‖ ≤ C * waveWeight m k)
    (hdiv : ∀ i k, k ∈ S i → waveDot k (d i k) = 0)
    {time : V → ℝ} {label : V → Label} {lower upper : Label → ℝ}
    (htime : ∀ v, time v ∈ Ico 0 T) (hgap : ∀ i, lower i < upper i) (hupper : ∀ i, floor ≤ upper i)
    (hhit : ∀ v, upper (label v) ≤
      |packetCoefficient 0 (realFourierPacket (S (label v)) (d (label v))) u (time v)|)
    (hreset : ∀ v w, v ≠ w → label v = label w →
      ∃ r ∈ Icc (min (time v) (time w)) (max (time v) (time w)),
        |packetCoefficient 0 (realFourierPacket (S (label v)) (d (label v))) u r| ≤ lower (label v))
    {ray : ℕ → V} (hray : Function.Injective ray) :
    Tendsto (frequency ∘ label ∘ ray) atTop atTop ∧ Tendsto (time ∘ ray) atTop (𝓝 T) := by
  let φ (i : Label) := realFourierPacket (S i) (d i)
  have hfiniteHits (N : ℕ) : {v | frequency (label v) ≤ N}.Finite :=
    hu.finite_packet_hits_below_frequency hν 0 φ (fun i => smooth_realFourierPacket (S i) (d i))
      (fun i => periodic_realFourierPacket (S i) (d i)) (fun i => solenoidal_realFourierPacket (hdiv i))
      htime hgap hhit hreset frequency N (hfinite N)
  have htail (v : V) : floor / (3 * C) ≤
      ∑' k : {k // k ∉ waveBox (frequency (label v))},
        waveWeight m k * ‖velocityFourierCoeff (fun x => u (x, time v)) k‖ := by
    apply (div_le_iff₀ (by positivity : 0 < 3 * C)).mpr
    rw [mul_comm]
    exact (hupper (label v)).trans ((hhit v).trans
      (abs_realFourierPacket_pair_le_tail (hu.smoothPeriodicSolenoidal_slice (htime v))
        (hband (label v)) (d (label v)) m hC.le (hd (label v))))
  have hprefix b (hb : b < T) : {v | time v ≤ b}.Finite :=
    hu.finite_event_prefix_of_tail_floor hb (by positivity : 0 < floor / (3 * C)) m
      time (frequency ∘ label) (fun v => (htime v).1) hfiniteHits htail
  exact ⟨tendsto_frequency_of_finite_sublevels (frequency ∘ label) hfiniteHits hray,
    tendsto_eventTime_of_finite_prefixes time (fun v => (htime v).2) hprefix hray⟩

end NavierStokes
