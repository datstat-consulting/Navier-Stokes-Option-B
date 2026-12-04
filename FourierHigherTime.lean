import FourierTime

/-!
# Time regularity of the Fourier amplitudes

The modewise Leibniz rule holds for the full convolution, including at the
ends of the time interval. Rapid decay is retained by each derivative, so
iteration of the mode equations gives time regularity of every order.
-/

open Set

namespace NavierStokes

def ModeHasDerivOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ)
    (a a' : ℝ → WaveVector → E) : Prop :=
  ∀ k t, t ∈ Icc 0 T → HasDerivWithinAt (fun s => a s k) (a' t k) (Icc 0 T) t

theorem ModeHasDerivOn.map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {a a' : ℝ → WaveVector → E}
    (h : ModeHasDerivOn T a a') (L : WaveVector → E →L[ℝ] F) :
    ModeHasDerivOn T (fun t k => L k (a t k)) (fun t k => L k (a' t k)) :=
  fun k t ht => (L k).hasFDerivAt.comp_hasDerivWithinAt t (h k t ht)

private theorem hasDerivWithinAt_convectionSummand {T : ℝ}
    {a a' b b' : ℝ → WaveVector → ComplexVelocity}
    (ha : ModeHasDerivOn T a a') (hb : ModeHasDerivOn T b b') (k l : WaveVector)
    (t : ℝ) (ht : t ∈ Icc 0 T) :
    HasDerivWithinAt (fun s => convectionSummand k (a s) (b s) l)
      (convectionSummand k (a' t) (b t) l + convectionSummand k (a t) (b' t) l) (Icc 0 T) t := by
  apply hasDerivWithinAt_pi.mpr
  intro i
  have hd₁ := (waveDotCLM k).hasFDerivAt.comp_hasDerivWithinAt t (ha l t ht)
  have hd₂ := (hasDerivWithinAt_pi.mp (hb (k - l) t ht)) i
  have h₁ : HasDerivWithinAt (fun s => waveDot k (a s l)) (waveDot k (a' t l)) (Icc 0 T) t := by
    simpa only [Function.comp_apply, waveDotCLM_apply] using hd₁
  letI : ContinuousSMul ℝ ℂ := by
    constructor
    change Continuous (fun z : ℝ × ℂ => (z.1 : ℂ) * z.2)
    exact (Complex.continuous_ofReal.comp continuous_fst).mul continuous_snd
  simpa only [convectionSummand, Pi.smul_apply, Pi.add_apply, smul_eq_mul] using
    HasDerivWithinAt.mul (𝕜 := ℝ) h₁ hd₂

/-- Differentiation commutes with the conservative Fourier convolution. -/
theorem ModeHasDerivOn.fullConvection {T : ℝ} (hT : 0 ≤ T)
    {a a' b b' : ℝ → WaveVector → ComplexVelocity}
    (hda : ModeHasDerivOn T a a') (hdb : ModeHasDerivOn T b b')
    (ha : UniformFourierDecayOn (Icc 0 T) a) (ha' : UniformFourierDecayOn (Icc 0 T) a')
    (hb : UniformFourierDecayOn (Icc 0 T) b) (hb' : UniformFourierDecayOn (Icc 0 T) b')
    (hca' : ∀ k, ContinuousOn (fun t => a' t k) (Icc 0 T))
    (hcb' : ∀ k, ContinuousOn (fun t => b' t k) (Icc 0 T)) :
    ModeHasDerivOn T (fun t => NavierStokes.fullConvection (a t) (b t))
      (fun t k => NavierStokes.fullConvection (a' t) (b t) k + NavierStokes.fullConvection (a t) (b' t) k) := by
  intro k t ht
  have hca (l : WaveVector) : ContinuousOn (fun s => a s l) (Icc 0 T) :=
    fun s hs => (hda l s hs).continuousWithinAt
  have hcb (l : WaveVector) : ContinuousOn (fun s => b s l) (Icc 0 T) :=
    fun s hs => (hdb l s hs).continuousWithinAt
  obtain ⟨g₁, hg₁, h₁⟩ := ha'.convectionSummand_majorant hb k
  obtain ⟨g₂, hg₂, h₂⟩ := ha.convectionSummand_majorant hb' k
  obtain ⟨g₀, hg₀, h₀⟩ := ha.convectionSummand_majorant hb k
  have ht₀ : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hs₀ : Summable (fun l => convectionSummand k (a 0) (b 0) l) :=
    (hg₀.of_nonneg_of_le (fun _ => norm_nonneg _) (h₀ 0 ht₀)).of_norm
  let F (l : WaveVector) (s : ℝ) := convectionSummand k (a s) (b s) l
  let G (l : WaveVector) (s : ℝ) := convectionSummand k (a' s) (b s) l + convectionSummand k (a s) (b' s) l
  have hsum : HasDerivWithinAt (fun s => ∑' l, F l s) (∑' l, G l t) (Icc 0 T) t := by
    refine hasDerivWithinAt_tsum_Icc (f := F) (f' := G) hT (hg₁.add hg₂) hs₀ ?_ ?_ ?_ ht
    · exact fun l => (continuousOn_convectionSummand hca' hcb k l).add
        (continuousOn_convectionSummand hca hcb' k l)
    · exact fun l s hs => hasDerivWithinAt_convectionSummand hda hdb k l s hs
    · intro l s hs
      exact (norm_add_le _ _).trans (add_le_add (h₁ s hs l) (h₂ s hs l))
  have hs₁ : Summable (convectionSummand k (a' t) (b t)) :=
    (hg₁.of_nonneg_of_le (fun _ => norm_nonneg _) (h₁ t ht)).of_norm
  have hs₂ : Summable (convectionSummand k (a t) (b' t)) :=
    (hg₂.of_nonneg_of_le (fun _ => norm_nonneg _) (h₂ t ht)).of_norm
  let L : ComplexVelocity →L[ℝ] ComplexVelocity := frequencyUnit • ContinuousLinearMap.id ℝ ComplexVelocity
  have hh := L.hasFDerivAt.comp_hasDerivWithinAt t hsum
  change HasDerivWithinAt (fun s => NavierStokes.fullConvection (a s) (b s) k)
    (frequencyUnit • ∑' l, G l t) (Icc 0 T) t at hh
  have hsplit : (∑' l, G l t) = (∑' l, convectionSummand k (a' t) (b t) l) +
      ∑' l, convectionSummand k (a t) (b' t) l := hs₁.tsum_add hs₂
  rw [hsplit, smul_add] at hh
  exact hh

noncomputable def lerayModeCLM (k : WaveVector) : ComplexVelocity →L[ℝ] ComplexVelocity :=
  ContinuousLinearMap.pi fun i => (ContinuousLinearMap.proj i) -
    (((k i : ℂ) / (waveLengthSq k : ℂ)) • waveDotCLM k)

theorem lerayModeCLM_apply (k : WaveVector) (a : ComplexVelocity) : lerayModeCLM k a = lerayMode k a := by
  funext i
  change a i - ((k i : ℂ) / (waveLengthSq k : ℂ)) * waveDotCLM k a =
    a i - (waveDot k a / (waveLengthSq k : ℂ)) * (k i : ℂ)
  rw [waveDotCLM_apply]
  ring

noncomputable def pressureModeCLM (k : WaveVector) : ComplexVelocity →L[ℝ] ℂ :=
  (-((frequencyUnit * (waveLengthSq k : ℂ))⁻¹)) • waveDotCLM k

theorem pressureModeCLM_apply (k : WaveVector) (a : ComplexVelocity) : pressureModeCLM k a = pressureMode k a := by
  change (-((frequencyUnit * (waveLengthSq k : ℂ))⁻¹)) * waveDotCLM k a = _
  rw [waveDotCLM_apply, pressureMode, div_eq_mul_inv]
  ring

/-- Decay and modewise `Cⁿ` regularity with uniform decay of every time derivative. -/
def FourierContDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) :
    ℕ → (ℝ → WaveVector → E) → Prop
  | 0, a => UniformFourierDecayOn (Icc 0 T) a ∧ ∀ k, ContinuousOn (fun t => a t k) (Icc 0 T)
  | n + 1, a => UniformFourierDecayOn (Icc 0 T) a ∧
      ∃ a', ModeHasDerivOn T a a' ∧ FourierContDiffOn T n a'

namespace FourierContDiffOn

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {n : ℕ}

theorem decay {a : ℝ → WaveVector → E} (ha : FourierContDiffOn T n a) : UniformFourierDecayOn (Icc 0 T) a := by
  cases n <;> exact ha.1

theorem continuousOn {a : ℝ → WaveVector → E} (ha : FourierContDiffOn T n a) (k : WaveVector) :
    ContinuousOn (fun t => a t k) (Icc 0 T) := by
  cases n with
  | zero => exact ha.2 k
  | succ n =>
    obtain ⟨_, _, h, _⟩ := ha
    exact fun t ht => (h k t ht).continuousWithinAt

theorem of_succ {a : ℝ → WaveVector → E} (ha : FourierContDiffOn T (n + 1) a) : FourierContDiffOn T n a := by
  induction n generalizing a with
  | zero => exact ⟨ha.decay, ha.continuousOn⟩
  | succ n ih =>
    obtain ⟨h, a', hd, h'⟩ := ha
    exact ⟨h, a', hd, ih h'⟩

theorem map {a : ℝ → WaveVector → E} (ha : FourierContDiffOn T n a)
    (L : WaveVector → E →L[ℝ] F) {C : ℝ} (hC : 0 ≤ C) (m : ℕ)
    (hL : ∀ k x, ‖L k x‖ ≤ C * waveWeight m k * ‖x‖) :
    FourierContDiffOn T n (fun t k => L k (a t k)) := by
  induction n generalizing a with
  | zero =>
    exact ⟨ha.decay.of_multiplier_bound hC m (fun t _ k => hL k (a t k)),
      fun k => (L k).continuous.comp_continuousOn (ha.continuousOn k)⟩
  | succ n ih =>
    obtain ⟨hd, a', hda, ha'⟩ := ha
    exact ⟨hd.of_multiplier_bound hC m (fun t _ k => hL k (a t k)), _, hda.map L, ih ha'⟩

theorem add {a b : ℝ → WaveVector → E} (ha : FourierContDiffOn T n a) (hb : FourierContDiffOn T n b) :
    FourierContDiffOn T n (fun t k => a t k + b t k) := by
  induction n generalizing a b with
  | zero => exact ⟨ha.decay.add hb.decay, fun k => (ha.continuousOn k).add (hb.continuousOn k)⟩
  | succ n ih =>
    obtain ⟨h₁, a', hd₁, ha'⟩ := ha
    obtain ⟨h₂, b', hd₂, hb'⟩ := hb
    exact ⟨h₁.add h₂, _, fun k t ht => (hd₁ k t ht).add (hd₂ k t ht), ih ha' hb'⟩

theorem sub {a b : ℝ → WaveVector → E} (ha : FourierContDiffOn T n a) (hb : FourierContDiffOn T n b) :
    FourierContDiffOn T n (fun t k => a t k - b t k) := by
  induction n generalizing a b with
  | zero => exact ⟨ha.decay.sub hb.decay, fun k => (ha.continuousOn k).sub (hb.continuousOn k)⟩
  | succ n ih =>
    obtain ⟨h₁, a', hd₁, ha'⟩ := ha
    obtain ⟨h₂, b', hd₂, hb'⟩ := hb
    exact ⟨h₁.sub h₂, _, fun k t ht => (hd₁ k t ht).sub (hd₂ k t ht), ih ha' hb'⟩

end Normed

theorem fullConvection {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {a b : ℝ → WaveVector → ComplexVelocity}
    (ha : FourierContDiffOn T n a) (hb : FourierContDiffOn T n b) :
    FourierContDiffOn T n (fun t => NavierStokes.fullConvection (a t) (b t)) := by
  induction n generalizing a b with
  | zero => exact ⟨ha.decay.fullConvection hb.decay,
      continuousOn_fullConvection ha.decay hb.decay ha.continuousOn hb.continuousOn⟩
  | succ n ih =>
    have ha₀ := ha.of_succ
    have hb₀ := hb.of_succ
    obtain ⟨h₁, a', hd₁, ha'⟩ := ha
    obtain ⟨h₂, b', hd₂, hb'⟩ := hb
    exact ⟨h₁.fullConvection h₂, _, hd₁.fullConvection hT hd₂ h₁ ha'.decay h₂ hb'.decay
      ha'.continuousOn hb'.continuousOn, (ih ha' hb₀).add (ih ha₀ hb')⟩

theorem fourierRhs {ν T : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) {n : ℕ} {a : ℝ → WaveVector → ComplexVelocity}
    (ha : FourierContDiffOn T n a) : FourierContDiffOn T n (fun t => NavierStokes.fourierRhs ν (a t)) := by
  have hn : FourierContDiffOn T n (fun t k => -fullProjectedConvection (a t) (a t) k) := by
    have hm := (ha.fullConvection hT ha).map (fun k => -lerayModeCLM k) (by norm_num : (0 : ℝ) ≤ 4) 0
      (fun k x => by simpa only [ContinuousLinearMap.neg_apply, norm_neg, lerayModeCLM_apply, waveWeight,
        pow_zero, mul_one] using norm_lerayMode_le k x)
    simpa only [ContinuousLinearMap.neg_apply, lerayModeCLM_apply, fullProjectedConvection_eq_leray] using hm
  let L k : ComplexVelocity →L[ℝ] ComplexVelocity := (viscousRate ν k : ℂ) • ContinuousLinearMap.id ℝ ComplexVelocity
  have hv : FourierContDiffOn T n (fun t k => (viscousRate ν k : ℂ) • a t k) := by
    have hC : 0 ≤ 3 * (ν * (2 * Real.pi) ^ 2) := by positivity
    refine ha.map L hC 2 (fun k x => ?_)
    change ‖(viscousRate ν k : ℂ) • x‖ ≤ _
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (viscousRate_nonneg hν k)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    have hk : waveLengthSq k ≤ 3 * waveWeight 2 k :=
      (waveLengthSq_le_waveSize_sq k).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (waveSize_nonneg k) (le_add_of_nonneg_left zero_le_one) 2) (by norm_num))
    calc
      _ = (ν * (2 * Real.pi) ^ 2) * waveLengthSq k := by unfold viscousRate; ring
      _ ≤ (ν * (2 * Real.pi) ^ 2) * (3 * waveWeight 2 k) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  exact hn.sub hv

theorem fourierPressure {T : ℝ} (hT : 0 ≤ T) {n : ℕ} {a : ℝ → WaveVector → ComplexVelocity}
    (ha : FourierContDiffOn T n a) : FourierContDiffOn T n (fun t => NavierStokes.fourierPressure (a t)) := by
  have h := (ha.fullConvection hT ha).map pressureModeCLM (by positivity : 0 ≤ 3 / (2 * Real.pi)) 0
    (fun k x => by simpa only [pressureModeCLM_apply, waveWeight, pow_zero, mul_one] using norm_pressureMode_le k x)
  simpa only [pressureModeCLM_apply, NavierStokes.fourierPressure] using h

theorem solution {ν T : ℝ} (hT : 0 ≤ T) (hν : 0 ≤ ν) {a : ℝ → WaveVector → ComplexVelocity}
    (ha : UniformFourierDecayOn (Icc 0 T) a) (hda : ModeHasDerivOn T a (fun t => NavierStokes.fourierRhs ν (a t)))
    (n : ℕ) : FourierContDiffOn T n a := by
  induction n with
  | zero => exact ⟨ha, fun k t ht => (hda k t ht).continuousWithinAt⟩
  | succ n ih => exact ⟨ha, _, hda, ih.fourierRhs hT hν⟩

end FourierContDiffOn

end NavierStokes
