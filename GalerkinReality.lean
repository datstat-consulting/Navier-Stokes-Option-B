import GalerkinSynthesis
import GalerkinLifespan
import Mathlib.Analysis.ODE.Gronwall

/-!
# Reality of the spectral Galerkin solution

A truncation invariant under frequency reversal preserves the Hermitian
symmetry of the initial coefficients. The corresponding velocity is real.
-/

open Set
open scoped ComplexConjugate ContDiff

namespace NavierStokes

def SymmetricCutoff (S : Finset WaveVector) : Prop := ∀ k, k ∈ S → -k ∈ S

def HermitianModes (S : Finset WaveVector) (a : ModeState S) : Prop :=
  ∀ k, modeValue S a (-k) = conjugateVelocity (modeValue S a k)

private theorem sum_neg_modes {E : Type*} [AddCommMonoid E] {S : Finset WaveVector}
    (hS : SymmetricCutoff S) (F : WaveVector → E) : (∑ k ∈ S, F k) = ∑ k ∈ S, F (-k) := by
  refine Finset.sum_nbij Neg.neg hS (fun _ _ _ _ h => neg_injective h) ?_ ?_
  · intro k hk
    exact ⟨-k, hS k hk, neg_neg k⟩
  · intro k _
    rw [neg_neg]

noncomputable def conjugateReflect {S : Finset WaveVector} (hS : SymmetricCutoff S) :
    ModeState S →L[ℝ] ModeState S :=
  ContinuousLinearMap.pi fun k => ContinuousLinearMap.pi fun i =>
    let p : ModeState S →L[ℝ] ComplexVelocity := ContinuousLinearMap.proj ⟨-k.val, hS _ k.property⟩
    let q : ComplexVelocity →L[ℝ] ℂ := ContinuousLinearMap.proj i
    Complex.conjCLE.toContinuousLinearMap.comp (q.comp p)

@[simp] theorem conjugateReflect_apply {S : Finset WaveVector} (hS : SymmetricCutoff S)
    (a : ModeState S) (k : {m // m ∈ S}) :
    conjugateReflect hS a k = conjugateVelocity (a ⟨-k.val, hS _ k.property⟩) := rfl

theorem modeValue_conjugateReflect {S : Finset WaveVector} (hS : SymmetricCutoff S)
    (a : ModeState S) (k : WaveVector) :
    modeValue S (conjugateReflect hS a) k = conjugateVelocity (modeValue S a (-k)) := by
  classical
  by_cases hk : k ∈ S
  · rw [modeValue_of_mem _ hk, modeValue_of_mem _ (hS k hk), conjugateReflect_apply]
  · have hn : -k ∉ S := fun h => hk (neg_neg k ▸ hS (-k) h)
    simp [hk, hn]

theorem hermitianModes_iff_fixed {S : Finset WaveVector} (hS : SymmetricCutoff S)
    (a : ModeState S) : HermitianModes S a ↔ conjugateReflect hS a = a := by
  constructor
  · intro ha
    funext k
    have h := ha (-k.val)
    rw [neg_neg, modeValue_of_mem _ k.property, modeValue_of_mem _ (hS _ k.property)] at h
    exact h.symm
  · intro ha k
    simpa only [ha, neg_neg] using modeValue_conjugateReflect hS a (-k)

private theorem conj_frequencyUnit : conj frequencyUnit = -frequencyUnit := by
  norm_num [frequencyUnit, map_ofNat]

theorem convectiveCoefficient_conjugateReflect {S : Finset WaveVector} (hS : SymmetricCutoff S)
    (a b : ModeState S) (k : WaveVector) :
    convectiveCoefficient S (conjugateReflect hS a) (conjugateReflect hS b) k =
      conjugateVelocity (convectiveCoefficient S a b (-k)) := by
  unfold convectiveCoefficient
  rw [conjugateVelocity_smul, conj_frequencyUnit, conjugateVelocity_sum, neg_smul,
    ← smul_neg, ← Finset.sum_neg_distrib]
  congr 1
  let F (l : WaveVector) :=
    -conjugateVelocity (waveDot (-k) (modeValue S a l) • modeValue S b ((-k) - l))
  change (∑ l ∈ S, waveDot k (modeValue S (conjugateReflect hS a) l) •
    modeValue S (conjugateReflect hS b) (k - l)) = ∑ l ∈ S, F l
  rw [sum_neg_modes hS F]
  apply Finset.sum_congr rfl
  intro l _
  dsimp [F]
  rw [modeValue_conjugateReflect, modeValue_conjugateReflect,
    show -(k - l) = -k - -l by abel, conjugateVelocity_smul,
    waveDot_neg_mode, map_neg, ← waveDot_conjugateVelocity, neg_smul, neg_neg]

theorem galerkinRhs_conjugateReflect (ν : ℝ) {S : Finset WaveVector}
    (hS : SymmetricCutoff S) (a : ModeState S) :
    galerkinRhs ν S (conjugateReflect hS a) = conjugateReflect hS (galerkinRhs ν S a) := by
  funext k
  simp only [conjugateReflect_apply, galerkinRhs, convectiveCoefficient_conjugateReflect,
    conjugateVelocity_sub, conjugateVelocity_neg, conjugateVelocity_smul, lerayMode_neg_mode,
    lerayMode_conjugate, viscousRate_neg_mode, Complex.conj_ofReal]

private theorem galerkin_modes_unique {ν T : ℝ} {S : Finset WaveVector} {a b : ℝ → ModeState S}
    (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t)
    (hb : ∀ t ∈ Icc 0 T, HasDerivAt b (galerkinRhs ν S (b t)) t)
    (h₀ : a 0 = b 0) : EqOn a b (Icc 0 T) := by
  have hca : ContinuousOn a (Icc 0 T) := fun t ht => (ha t ht).continuousAt.continuousWithinAt
  have hcb : ContinuousOn b (Icc 0 T) := fun t ht => (hb t ht).continuousAt.continuousWithinAt
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn hca
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hcb
  let V := Metric.closedBall (0 : ModeState S) (max A B)
  have hs := smooth_galerkinRhs ν S
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : ModeState S) (max A B)).exists_bound_of_continuousOn
    (hs.continuous_fderiv (by simp)).continuousOn
  let K : NNReal := ⟨max D 0, le_max_right D 0⟩
  have hLip : LipschitzOnWith K (galerkinRhs ν S) V :=
    (convex_closedBall (0 : ModeState S) (max A B)).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => (hs.differentiable (by simp) x))
      (fun x hx => (hD x hx).trans (le_max_left D 0))
  refine ODE_solution_unique_of_mem_Icc_right (v := fun _ => galerkinRhs ν S) (s := fun _ => V)
    (fun _ _ => hLip) hca (fun t ht => (ha t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ?_
    hcb (fun t ht => (hb t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) ?_ h₀
  · intro t ht
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hA t ⟨ht.1, ht.2.le⟩).trans (le_max_left A B))
  · intro t ht
    exact Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hB t ⟨ht.1, ht.2.le⟩).trans (le_max_right A B))

/-- A Galerkin trajectory starting from Hermitian Fourier coefficients remains Hermitian. -/
theorem galerkin_hermitian {ν T : ℝ} {S : Finset WaveVector} {a : ℝ → ModeState S}
    (hS : SymmetricCutoff S)
    (ha : ∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t)
    (h₀ : HermitianModes S (a 0)) : ∀ t ∈ Icc 0 T, HermitianModes S (a t) := by
  let b t := conjugateReflect hS (a t)
  have hb (t : ℝ) (ht : t ∈ Icc 0 T) : HasDerivAt b (galerkinRhs ν S (b t)) t := by
    have h := (conjugateReflect hS).hasFDerivAt.comp_hasDerivAt t (ha t ht)
    change HasDerivAt b (conjugateReflect hS (galerkinRhs ν S (a t))) t at h
    exact (galerkinRhs_conjugateReflect ν hS (a t)).symm ▸ h
  have he := galerkin_modes_unique hb ha ((hermitianModes_iff_fixed hS (a 0)).mp h₀)
  exact fun t ht => (hermitianModes_iff_fixed hS (a t)).mpr (he ht)

@[simp] theorem modeCharacter_neg (k : WaveVector) (x : Space) :
    modeCharacter (-k) x = conj (modeCharacter k x) := by
  simp only [modeCharacter_eq_mFourier, UnitAddTorus.mFourier_neg]

/-- Hermitian modes synthesize a real-valued velocity in every component. -/
theorem velocityPolynomial_im_zero {S : Finset WaveVector} {a : ModeState S}
    (hS : SymmetricCutoff S) (ha : HermitianModes S a) (x : Space) (i : Fin 3) :
    (velocityPolynomial S a x i).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  simp only [velocityPolynomial, scalarPolynomial, map_sum, map_mul]
  rw [sum_neg_modes hS (fun k => modeValue S a k i * modeCharacter k x)]
  apply Finset.sum_congr rfl
  intro k _
  rw [ha k, modeCharacter_neg]
  rfl

/-- Common-time Galerkin approximations for real divergence-free data. -/
theorem exists_real_galerkin_on_of_mass {ν T B : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    (S : Finset WaveVector) (a₀ : ModeState S) (hS : SymmetricCutoff S)
    (hsmall : modeMass S a₀ + (24 * B ^ 2 / Real.sqrt ν) * Real.sqrt T < B)
    (hd : SolenoidalModes S a₀) (hr : HermitianModes S a₀) :
    ∃ a : ℝ → ModeState S, a 0 = a₀ ∧ ContDiffOn ℝ ∞ a (Icc 0 T) ∧
      (∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t) ∧
      ∀ t ∈ Icc 0 T, modeMass S (a t) < B ∧ SolenoidalModes S (a t) ∧
        HermitianModes S (a t) ∧ modeValue S (a t) 0 = modeValue S a₀ 0 := by
  obtain ⟨a, h₀, hs, ha, hb⟩ := exists_galerkin_on_of_mass hν hT S a₀ hsmall
  have hreal := galerkin_hermitian hS ha (h₀.symm ▸ hr)
  refine ⟨a, h₀, hs, ha, ?_⟩
  intro t ht
  have hder : ∀ s ∈ Icc 0 t, HasDerivAt a (galerkinRhs ν S (a s)) s :=
    fun s hs => ha s ⟨hs.1, hs.2.trans ht.2⟩
  refine ⟨hb t ht, galerkin_solenoidal ht.1 hder (h₀.symm ▸ hd), hreal t ht, ?_⟩
  rw [galerkin_zero_mode ht.1 hder, h₀]

theorem exists_uniform_real_galerkin {ν M : ℝ} (hν : 0 < ν) (hM : 0 ≤ M) :
    ∃ T > (0 : ℝ), ∀ (S : Finset WaveVector) (a₀ : ModeState S),
      SymmetricCutoff S → modeMass S a₀ ≤ M → SolenoidalModes S a₀ → HermitianModes S a₀ →
      ∃ a : ℝ → ModeState S, a 0 = a₀ ∧ ContDiffOn ℝ ∞ a (Icc 0 T) ∧
        (∀ t ∈ Icc 0 T, HasDerivAt a (galerkinRhs ν S (a t)) t) ∧
        ∀ t ∈ Icc 0 T, modeMass S (a t) < M + 1 ∧ SolenoidalModes S (a t) ∧
          HermitianModes S (a t) ∧ modeValue S (a t) 0 = modeValue S a₀ 0 := by
  have hMB : M < M + 1 := by linarith
  have hT := fourierMassTime_pos hν hM hMB
  refine ⟨fourierMassTime ν M (M + 1), hT, fun S a₀ hS hm hd hr => ?_⟩
  exact exists_real_galerkin_on_of_mass hν hT.le S a₀ hS
    ((add_le_add hm le_rfl).trans_lt (fourierMassTime_small hν hM hMB)) hd hr

end NavierStokes
