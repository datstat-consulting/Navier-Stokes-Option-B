import RootCollarInsertionOverlap
import RootMovingVelocityDerivative

/-!
# Activation of the overlap in a moving collar insertion

At each time the change from the isolated collar is the negative overlap
synthesis. On the selected shell the activation symbol is the time derivative
of the product of the new profile and the predecessor mask.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private theorem uniformTaylor_mask_mul {X : Type*} {τ C M : ℝ}
    {c m : ℝ → X → ℝ} {c' m' : X → ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hc : ∀ t z, |c t z| ≤ 1) (hm : ∀ t z, |m t z| ≤ 1)
    (hc' : ∀ z, |c' z| ≤ C) (hm' : ∀ z, |m' z| ≤ M)
    (hcT : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |c t z - c τ z - (t - τ) * c' z| ≤ ε * |t - τ|)
    (hmT : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |m t z - m τ z - (t - τ) * m' z| ≤ ε * |t - τ|) :
    ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |c t z * m t z - c τ z * m τ z - (t - τ) * (c' z * m τ z + c τ z * m' z)| ≤
        ε * |t - τ| := by
  intro ε hε
  let D := (C + 1) * (M + 1)
  have hD : 0 < D := mul_pos (by linarith) (by linarith)
  let ρ := (ε / 2) / D
  have hρ : 0 < ρ := div_pos (half_pos hε) hD
  have hsmall : ∀ᶠ t in 𝓝 τ, |t - τ| < ρ := by
    filter_upwards [Metric.ball_mem_nhds τ hρ] with t ht
    simpa only [Metric.mem_ball, Real.dist_eq] using ht
  filter_upwards [hcT (ε / 4) (by positivity), hmT (ε / 4) (by positivity),
    hmT 1 zero_lt_one, hsmall] with t hct hmt hm₁ ht
  intro z
  let v := t - τ
  let ec := c t z - c τ z - v * c' z
  let em := m t z - m τ z - v * m' z
  have hdiff : |m t z - m τ z| ≤ (M + 1) * |v| := by
    calc
      _ = |em + v * m' z| := by rw [show em + v * m' z = _ from sub_add_cancel _ _]
      _ ≤ |em| + |v * m' z| := abs_add_le _ _
      _ ≤ 1 * |v| + |v| * M := by
        rw [abs_mul]
        exact add_le_add (hm₁ z) (mul_le_mul_of_nonneg_left (hm' z) (abs_nonneg _))
      _ = _ := by ring
  have hsize : D * |v| ≤ ε / 2 := by
    have hh : |v| ≤ (ε / 2) / D := ht.le
    simpa only [mul_comm] using (le_div_iff₀ hD).mp hh
  have hcross : |c' z| * |m t z - m τ z| ≤ ε / 2 := by
    calc
      _ ≤ C * ((M + 1) * |v|) := mul_le_mul (hc' z) hdiff (abs_nonneg _) hC
      _ ≤ (C + 1) * ((M + 1) * |v|) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
          (mul_nonneg (by linarith) (abs_nonneg _))
      _ = D * |v| := (mul_assoc _ _ _).symm
      _ ≤ _ := hsize
  have hleft : |ec * m t z| ≤ ε / 4 * |v| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hm t z)).trans (hct z)
  have hright : |c τ z * em| ≤ ε / 4 * |v| := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hc τ z)).trans (hmt z)
  have hlast : |v * (c' z * (m t z - m τ z))| ≤ ε / 2 * |v| := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul_of_nonneg_left hcross (abs_nonneg _)).trans_eq (mul_comm _ _)
  change |c t z * m t z - c τ z * m τ z - v * (c' z * m τ z + c τ z * m' z)| ≤ ε * |v|
  rw [show c t z * m t z - c τ z * m τ z - v * (c' z * m τ z + c τ z * m' z) =
    (ec * m t z + c τ z * em) + v * (c' z * (m t z - m τ z)) by
      dsimp only [ec, em]
      ring]
  calc
    _ ≤ (|ec * m t z| + |c τ z * em|) + |v * (c' z * (m t z - m τ z))| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ (ε / 4 * |v| + ε / 4 * |v|) + ε / 2 * |v| :=
      add_le_add (add_le_add hleft hright) hlast
    _ = _ := by ring

private theorem finiteRootVelocity_eq_singleton_of_mask_zero_off {ι : Type*}
    (I : Finset ι) {k : ι} (hk : k ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hzero : ∀ j ∈ I, j ≠ k → ∀ η, a j η = 0) (u : Packet) :
    finiteRootVelocity I p hp hp₁ ψ hψ a ha ha₁ u =
      finiteRootVelocity {k} p hp hp₁ ψ hψ a ha ha₁ u := by
  classical
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  unfold finiteRootVelocity
  apply congrArg C.symm
  apply PiLp.ext
  intro i
  change finiteRootChannel I p hp hp₁ ψ hψ a ha ha₁ (C u i) =
    finiteRootChannel {k} p hp hp₁ ψ hψ a ha ha₁ (C u i)
  unfold finiteRootChannel
  rw [Finset.sum_singleton, Finset.sum_eq_single_of_mem k hk]
  intro j hj hjk
  let B := rootFourierBand (p j) (hp j) (hp₁ j)
  let T := shortTimeFourierIsometry (ψ j) (hψ j)
  let f := T (B (C u i))
  have hM : realL2Multiplier (a j) (ha j) (ha₁ j) f = 0 := by
    apply Lp.ext
    filter_upwards [coeFn_realL2Multiplier (ha j) (ha₁ j) f,
      Lp.coeFn_zero (μ := phaseVolume) (p := 2) (E := ℂ)] with η hη h₀
    rw [hη, h₀, hzero j hj hjk η, Complex.ofReal_zero, zero_mul]
    rfl
  change B (T.toContinuousLinearMap.adjoint (realL2Multiplier (a j) (ha j) (ha₁ j) f)) = 0
  rw [hM, map_zero, map_zero]

set_option maxHeartbeats 1050000 in
/-- The overlap activation is controlled by the squared derivative symbol
    times the actual packet analysis density on the selected shell. -/
theorem norm_sq_rootShellActivation_le
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (b : V × V → ℝ) (hb : Measurable b) {K : ℝ} (hK : 0 < K)
    (hb₁ : ∀ η, |b η| ≤ K) (u : Packet) :
    let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    let B := rootFourierBand p hp hp₁
    let Q := boundedShortTimeAntiWick ψ hψ b hb hK hb₁
    ‖C.symm (WithLp.toLp 2 fun i => B (Q (B (C u i))))‖ ^ 2 ≤
      ∫ η, |b η| ^ 2 * ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ u η‖ ^ 2 ∂phaseVolume := by
  intro C B Q
  let T := shortTimeFourierIsometry ψ hψ
  let v (i : Fin 3) := T (B (C u i))
  let f (i : Fin 3) := boundedRealL2Multiplier b hb hK hb₁ (v i)
  have hB (w : Signal) : ‖B w‖ ≤ ‖w‖ := by
    rw [← Lp.norm_fourier_eq (B w), ← Lp.norm_fourier_eq w]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_fourier_rootFourierBand hp hp₁ w] with ξ hξ
    rw [show (𝓕 (B w) : Signal) ξ = _ from hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp₁ ξ)
  have hT : ‖T.toContinuousLinearMap.adjoint‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact T.norm_toContinuousLinearMap_le
  have hnorm (i : Fin 3) : ‖B (Q (B (C u i)))‖ ≤ ‖f i‖ := by
    refine (hB _).trans ?_
    change ‖T.toContinuousLinearMap.adjoint (f i)‖ ≤ ‖f i‖
    simpa only [one_mul] using T.toContinuousLinearMap.adjoint.le_of_opNorm_le hT (f i)
  rw [C.symm.norm_map, PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ i : Fin 3, ‖f i‖ ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hnorm i) 2
    _ = _ := by
      simp only [← integral_sq_norm_lp_eq]
      rw [← integral_finset_sum Finset.univ (fun i _ =>
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (f i))).mp (Lp.memLp (f i)))]
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (fun i => coeFn_boundedRealL2Multiplier b hb hK hb₁ (v i)),
        ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 v)] with η hf hη
      change rootVelocityPacketAnalysis p hp hp₁ ψ hψ u η = WithLp.toLp 2 (fun i => v i η) at hη
      rw [hη, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change ‖f i η‖ ^ 2 = |b η| ^ 2 * ‖v i η‖ ^ 2
      rw [show f i η = _ from hf i, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]


set_option maxHeartbeats 2400000 in
/-- For an actual moving shell insertion, differentiate the discrepancy from
    the isolated collar. The symbol derivative on the selected shell is
    determined by the two phase-uniform Taylor estimates at this time. -/
theorem hasDerivAt_finiteRootVelocity_insert_overlap
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (I : Finset ι)
    {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : ℝ → κ → V × V → ℝ) (hm : ∀ t j, Measurable (profile t j))
    (hprofile : ∀ t j z, profile t j z ∈ Icc (0 : ℝ) 1)
    {τ Cc Cm : ℝ} {c' m' : V × V → ℝ}
    (hCc : 0 ≤ Cc) (hCm : 0 ≤ Cm)
    (hc'm : Measurable c') (hm'm : Measurable m')
    (hc' : ∀ z, |c' z| ≤ Cc) (hm' : ∀ z, |m' z| ≤ Cm)
    (hcT : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |profile t i z - profile τ i z - (t - τ) * c' z| ≤ ε * |t - τ|)
    (hmT : ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |rootShellCollarMask S shell (profile t) (shell i) z -
        rootShellCollarMask S shell (profile τ) (shell i) z - (t - τ) * m' z| ≤ ε * |t - τ|)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' τ) :
    let k := shell i
    let mask (t : ℝ) (J : Finset κ) := rootShellCollarMask J shell (profile t)
    let hmask (t : ℝ) (J : Finset κ) := measurable_rootShellCollarMask J shell (profile t) (fun j _ => hm t j)
    let hmask₁ (t : ℝ) (J : Finset κ) (j : ι) (z : V × V) : |mask t J j z| ≤ 1 :=
      (abs_of_nonneg (rootShellCollarMask_bounds J shell (profile t) (fun j _ => hprofile t j) j z).1).trans_le
        (rootShellCollarMask_bounds J shell (profile t) (fun j _ => hprofile t j) j z).2
    let W (J : Finset κ) (t : ℝ) :=
      finiteRootVelocity I p hp hp₁ ψ hψ (mask t J) (hmask t J) (hmask₁ t J) (u t)
    let o (t : ℝ) (j : ι) (z : V × V) := mask t {i} j z * mask t S j z
    let ho (t : ℝ) (j : ι) : Measurable (o t j) := (hmask t {i} j).mul (hmask t S j)
    let ho₁ (t : ℝ) (j : ι) (z : V × V) : |o t j z| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (hmask₁ t {i} j z) (hmask₁ t S j z)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    let b (z : V × V) := c' z * mask τ S k z + profile τ i z * m' z
    let hb : Measurable b := (hc'm.mul (hmask τ S k)).add ((hm τ i).mul hm'm)
    let K := Cc + Cm + 1
    let hK : 0 < K := by dsimp only [K]; linarith
    let hb₁ (z : V × V) : |b z| ≤ K := by
      calc
        _ ≤ |c' z * mask τ S k z| + |profile τ i z * m' z| := abs_add_le _ _
        _ ≤ Cc + Cm := by
          rw [abs_mul, abs_mul]
          exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hmask₁ τ S k z)).trans (hc' z))
            ((mul_le_of_le_one_left (abs_nonneg _)
              ((abs_of_nonneg (hprofile τ i z).1).trans_le (hprofile τ i z).2)).trans (hm' z))
        _ ≤ K := le_add_of_nonneg_right zero_le_one
    let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    let B := rootFourierBand (p k) (hp k) (hp₁ k)
    let Q := boundedShortTimeAntiWick (ψ k) (hψ k) b hb hK hb₁
    let activation := T.symm (WithLp.toLp 2 fun l => B (Q (B (T (u τ) l))))
    HasDerivAt (fun t => (W (insert i S) t - W S t) - W {i} t)
      (-(finiteRootVelocity {k} p hp hp₁ ψ hψ (o τ) (ho τ) (ho₁ τ) u' + activation)) τ ∧
      ‖activation‖ ^ 2 ≤ ∫ η, |b η| ^ 2 *
        ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u τ) η‖ ^ 2 ∂phaseVolume := by
  intro k mask hmask hmask₁ W o ho ho₁ b hb K hK hb₁ T B Q activation
  have hk' : k ∈ I := hk
  have hsingle (t : ℝ) (j : ι) (z : V × V) :
      mask t {i} j z = if k = j then profile t i z else 0 := by
    by_cases h : k = j <;>
      simp [mask, k] at h ⊢ <;>
      simp [rootShellCollarMask, Finset.filter_singleton, rootCollarUnion, h]
  have hoTaylor : ∀ j ∈ ({k} : Finset ι), ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |o t j z - o τ j z - (t - τ) * b z| ≤ ε * |t - τ| := by
    intro j hj
    have heq : j = k := Finset.mem_singleton.mp hj
    subst j
    have h := uniformTaylor_mask_mul (c := fun t => profile t i)
      (m := fun t => mask t S k) hCc hCm
      (fun t z => (abs_of_nonneg (hprofile t i z).1).trans_le (hprofile t i z).2)
      (fun t => hmask₁ t S k) hc' hm' hcT hmT
    simpa [o, hsingle, b] using h
  have hO : HasDerivAt (fun t => finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (u t))
      (finiteRootVelocity {k} p hp hp₁ ψ hψ (o τ) (ho τ) (ho₁ τ) u' + activation) τ := by
    have h := hasDerivAt_finiteRootVelocity_moving_mask ({k} : Finset ι) p hp hp₁ ψ hψ
      (K := fun _ => K) (a := o) (a' := fun _ => b)
      (fun _ => hK) ho ho₁ (fun _ => hb) (fun _ => hb₁) hoTaylor hu
    simpa only [Finset.sum_singleton, activation, T, B, Q] using h
  have hpath (t : ℝ) : (W (insert i S) t - W S t) - W {i} t =
      -finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (u t) := by
    have hEq := (finiteRootVelocity_insert_eq_isolated_sub_overlap_and_bound I hi shell hk
      p hp hp₁ hpartition ψ hψ (profile t) (hm t) (hprofile t) (u t)).1
    change W (insert i S) t - W S t =
      W {i} t - finiteRootVelocity I p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (u t) at hEq
    have hzero (j : ι) (_ : j ∈ I) (hj : j ≠ k) (η : V × V) : o t j η = 0 := by
      simp [o, hsingle, if_neg (Ne.symm hj)]
    rw [hEq, finiteRootVelocity_eq_singleton_of_mask_zero_off I hk' p hp hp₁ ψ hψ
      (o t) (ho t) (ho₁ t) hzero (u t)]
    abel
  exact ⟨hO.neg.congr_of_eventuallyEq (Eventually.of_forall hpath),
    norm_sq_rootShellActivation_le (p k) (hp k) (hp₁ k) (ψ k) (hψ k) b hb hK hb₁ (u τ)⟩

private theorem continuousOn_profile_of_uniformTaylor {X : Type*} {J : Set ℝ}
    {a d : ℝ → X → ℝ}
    (hTaylor : ∀ τ ∈ J, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t z - a τ z - (t - τ) * d τ z| ≤ ε * |t - τ|) (z : X) :
    ContinuousOn (fun t => a t z) J := by
  intro τ hτ
  have hDer : HasDerivAt (fun t => a t z) (d τ z) τ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    filter_upwards [hTaylor τ hτ ε hε] with t ht
    simpa only [Real.norm_eq_abs, smul_eq_mul, mul_comm (d τ z)] using ht z
  exact hDer.continuousAt.continuousWithinAt

set_option maxHeartbeats 900000 in
/-- A fixed finite union inherits its time derivative from the same collar
    profiles used for its plateaux and support. -/
theorem exists_timeDerivative_rootCollarUnion {κ X : Type*} [MeasurableSpace X]
    (H : Finset κ) {J : Set ℝ} (C : κ → ℝ) (profile velocity : ℝ → κ → X → ℝ)
    (hC : ∀ i ∈ H, 0 ≤ C i)
    (hProfile : ∀ t i, i ∈ H → ∀ z, profile t i z ∈ Icc (0 : ℝ) 1)
    (hMeas : ∀ t i, i ∈ H → Measurable (profile t i))
    (hVelocity : ∀ t ∈ J, ∀ i ∈ H, ∀ z, |velocity t i z| ≤ C i)
    (hVelocityMeas : ∀ t ∈ J, ∀ i ∈ H, Measurable (velocity t i))
    (hVelocityCont : ∀ i ∈ H, ∀ z, ContinuousOn (fun t => velocity t i z) J)
    (hTaylor : ∀ τ ∈ J, ∀ i ∈ H, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |profile t i z - profile τ i z - (t - τ) * velocity τ i z| ≤ ε * |t - τ|) :
    let a (t : ℝ) := rootCollarUnion H (profile t)
    ∃ d : ℝ → X → ℝ, (∀ t ∈ J, Measurable (d t)) ∧
      (∀ t ∈ J, ∀ z, |d t z| ≤ ∑ i ∈ H, C i) ∧
      (∀ z, ContinuousOn (fun t => d t z) J) ∧
      ∀ τ ∈ J, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
        |a t z - a τ z - (t - τ) * d τ z| ≤ ε * |t - τ| := by
  classical
  induction H using Finset.induction_on with
  | empty =>
      refine ⟨fun _ _ => 0, fun _ _ => measurable_const, ?_, fun _ => continuousOn_const, ?_⟩
      · simp
      · intro τ hτ ε hε
        exact Eventually.of_forall fun t z => by
          simp only [rootCollarUnion, Finset.prod_empty, sub_self, mul_zero, abs_zero]
          exact mul_nonneg hε.le (abs_nonneg _)
  | @insert i H hi ih =>
      let a (t : ℝ) := rootCollarUnion H (profile t)
      let c (t : ℝ) := profile t i
      let v (t : ℝ) := velocity t i
      let A := ∑ j ∈ H, C j
      have hsub : H ⊆ insert i H := Finset.subset_insert _ _
      obtain ⟨d, hdMeas, hdBound, hdCont, hdTaylor⟩ := ih
        (fun j hj => hC j (hsub hj)) (fun t j hj => hProfile t j (hsub hj))
        (fun t j hj => hMeas t j (hsub hj)) (fun t ht j hj => hVelocity t ht j (hsub hj))
        (fun t ht j hj => hVelocityMeas t ht j (hsub hj)) (fun j hj => hVelocityCont j (hsub hj))
        (fun τ hτ j hj => hTaylor τ hτ j (hsub hj))
      have hi' := Finset.mem_insert_self i H
      have hA : 0 ≤ A := Finset.sum_nonneg fun j hj => hC j (hsub hj)
      have hOld (t : ℝ) (z : X) : a t z ∈ Icc (0 : ℝ) 1 :=
        rootCollarUnion_bounds H (profile t) z (fun j hj => hProfile t j (hsub hj) z)
      have hNew (t : ℝ) (z : X) : c t z ∈ Icc (0 : ℝ) 1 := hProfile t i hi' z
      let out (t : ℝ) (z : X) := d t z * (1 - c t z) + v t z * (1 - a t z)
      have hcTaylor := fun τ hτ => hTaylor τ hτ i hi'
      refine ⟨out, ?_, ?_, ?_, ?_⟩
      · intro t ht
        exact ((hdMeas t ht).mul (measurable_const.sub (hMeas t i hi'))).add
          ((hVelocityMeas t ht i hi').mul (measurable_const.sub
            (measurable_rootCollarUnion H (profile t) fun j hj => hMeas t j (hsub hj))))
      · intro t ht z
        have hc₁ : |1 - c t z| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr (hNew t z).2)]; linarith [(hNew t z).1]
        have ha₁ : |1 - a t z| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr (hOld t z).2)]; linarith [(hOld t z).1]
        change |out t z| ≤ ∑ j ∈ insert i H, C j
        rw [Finset.sum_insert hi, add_comm]
        dsimp only [out]
        refine (abs_add_le _ _).trans ?_
        simp only [abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) hc₁).trans (hdBound t ht z))
          ((mul_le_of_le_one_right (abs_nonneg _) ha₁).trans (hVelocity t ht i hi' z))
      · intro z
        exact ((hdCont z).mul (continuousOn_const.sub (continuousOn_profile_of_uniformTaylor hcTaylor z))).add
          ((hVelocityCont i hi' z).mul (continuousOn_const.sub (continuousOn_profile_of_uniformTaylor hdTaylor z)))
      · intro τ hτ ε hε
        have haComp : ∀ η > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
            |(1 - a t z) - (1 - a τ z) - (t - τ) * (- d τ z)| ≤ η * |t - τ| := by
          intro η hη
          filter_upwards [hdTaylor τ hτ η hη] with t ht z
          rw [show (1 - a t z) - (1 - a τ z) - (t - τ) * (- d τ z) =
            -(a t z - a τ z - (t - τ) * d τ z) by ring, abs_neg]
          exact ht z
        have hProd := uniformTaylor_mask_mul (c := c) (m := fun t z => 1 - a t z)
          (c' := v τ) (m' := fun z => -d τ z) (hC i hi') hA
          (fun t z => (abs_of_nonneg (hNew t z).1).trans_le (hNew t z).2)
          (fun t z => (abs_of_nonneg (sub_nonneg.mpr (hOld t z).2)).trans_le (sub_le_self _ (hOld t z).1))
          (hVelocity τ hτ i hi') (fun z => by simpa only [abs_neg] using hdBound τ hτ z)
          (hcTaylor τ hτ) haComp
        filter_upwards [hdTaylor τ hτ (ε / 2) (half_pos hε), hProd (ε / 2) (half_pos hε)] with t haT hcT z
        have hInsert (r : ℝ) : rootCollarUnion (insert i H) (profile r) z = a r z + c r z * (1 - a r z) := by
          linarith only [rootCollarUnion_insert_sub hi (profile r) z]
        rw [hInsert t, hInsert τ]
        have he : a t z + c t z * (1 - a t z) - (a τ z + c τ z * (1 - a τ z)) -
            (t - τ) * out τ z = (a t z - a τ z - (t - τ) * d τ z) +
            (c t z * (1 - a t z) - c τ z * (1 - a τ z) -
              (t - τ) * (v τ z * (1 - a τ z) + c τ z * (-d τ z))) := by dsimp only [out]; ring
        rw [he]
        exact (abs_add_le _ _).trans ((add_le_add (haT z) (hcT z)).trans_eq (by ring))

#print axioms exists_timeDerivative_rootCollarUnion

end NavierStokes
