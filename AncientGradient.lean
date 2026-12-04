import LacunaryEnergyLimit
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Tactic

/-! A global `L²` field on `ℝ³` with zero distributional gradient vanishes. -/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

private theorem ae_smul_eq_zero_of_tempered_smul_eq_zero (q : V →L[ℝ] ℂ)
    (f : Lp F 2 (volume : Measure V))
    (hq : TemperedDistribution.smulLeftCLM F q (Lp.toTemperedDistribution f) = 0) :
    ∀ᵐ x ∂volume, q x • f x = 0 := by
  have hlocal : LocallyIntegrable (fun x => q x • f x) volume := by
    intro x
    let K := Metric.closedBall x 1
    have hK : IsCompact K := isCompact_closedBall x 1
    have hfK := ((Lp.memLp f).locallyIntegrable (by norm_num)).integrableOn_isCompact hK
    obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn q.continuous.continuousOn
    refine ⟨K, Metric.closedBall_mem_nhds x zero_lt_one, hfK.bdd_smul M
      q.continuous.aestronglyMeasurable ?_⟩
    exact (ae_restrict_iff' hK.isClosed.measurableSet).2 (Eventually.of_forall hM)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hlocal fun g hg hgc => ?_
  let φ := (hgc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hg)
  have htest := congrArg (fun w : 𝓢'(V, F) => w φ) hq
  change (TemperedDistribution.smulLeftCLM F q (Lp.toTemperedDistribution f)) φ = 0 at htest
  rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply] at htest
  rw [SchwartzMap.smulLeftCLM_apply q.hasTemperateGrowth] at htest
  refine (integral_congr_ae (Eventually.of_forall fun x => ?_)).trans htest
  change (g x : ℂ) • (q x • f x) = (q x * (g x : ℂ)) • f x
  rw [smul_smul, mul_comm]

/-- If all three distributional partial derivatives of a square-integrable
    field vanish, its Fourier transform is supported on the null singleton
    at the origin. -/
theorem zero_of_L2_distributional_gradient_zero (f : Lp F 2 (volume : Measure V))
    (hgrad : ∀ i : Fin 3, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (Lp.toTemperedDistribution f) = 0) : f = 0 := by
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  let q (i : Fin 3) : V →L[ℝ] ℂ := Complex.ofRealCLM.comp (innerSL ℝ (b i))
  have hq (i : Fin 3) (x : V) : q i x = (↑⟪x, b i⟫_ℝ : ℂ) := by
    change (↑⟪b i, x⟫_ℝ : ℂ) = _
    rw [real_inner_comm]
  have hmul (i : Fin 3) : TemperedDistribution.smulLeftCLM F (q i)
      (Lp.toTemperedDistribution (𝓕 f)) = 0 := by
    have he := TemperedDistribution.fourier_lineDerivOp_eq (Lp.toTemperedDistribution f) (b i)
    rw [hgrad i, FourierTransform.fourier_zero, Lp.fourier_toTemperedDistribution_eq] at he
    rw [show (fun x => (↑⟪x, b i⟫_ℝ : ℂ)) = q i from funext fun x => (hq i x).symm] at he
    exact (smul_eq_zero.mp he.symm).resolve_left
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'))
        Complex.I_ne_zero)
  have hae : ∀ᵐ x ∂(volume : Measure V), ∀ i, q i x • (𝓕 f) x = 0 :=
    ae_all_iff.mpr fun i => ae_smul_eq_zero_of_tempered_smul_eq_zero (q i) (𝓕 f) (hmul i)
  have hne : ∀ᵐ x ∂(volume : Measure V), x ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not, setOf_eq_eq_singleton] using (measure_singleton (0 : V))
  have hf : 𝓕 f = 0 := by
    apply Lp.ext
    filter_upwards [hae, hne, Lp.coeFn_zero F 2 (volume : Measure V)] with x hx hxne hz
    rw [hz]
    by_contra hfx
    apply hxne
    rw [← b.sum_repr x]
    apply Finset.sum_eq_zero
    intro i _
    have hi := (smul_eq_zero.mp (hx i)).resolve_right hfx
    rw [hq] at hi
    have hib : ⟪b i, x⟫_ℝ = 0 := (real_inner_comm x (b i)).trans (Complex.ofReal_eq_zero.mp hi)
    exact (congrArg (fun r : ℝ => r • b i) ((b.repr_apply_apply x i).trans hib)).trans (zero_smul _ _)
  simpa using congrArg (fun v : Lp F 2 (volume : Measure V) => 𝓕⁻ v) hf

private noncomputable def realSchwartzPairing (φ : 𝓢(V, ℂ)) (z : F) :
    Lp F 2 (volume : Measure V) →L[ℝ] ℝ := by
  let L := (innerSL ℂ z).comp ((PointwiseConvergenceCLM.evalCLM (RingHom.id ℂ) F φ).comp
    (Lp.toTemperedDistributionCLM F volume 2))
  exact
    { toFun := fun f => (L f).re
      map_add' := by intro f g; rw [map_add, Complex.add_re]
      map_smul' := by
        intro a f
        change (L ((a : ℂ) • f)).re = a * (L f).re
        rw [map_smul]
        simp [smul_eq_mul, Complex.mul_re]
      cont := Complex.continuous_re.comp L.continuous }

private theorem realSchwartzPairing_apply (φ : 𝓢(V, ℂ)) (z : F) (f : Lp F 2 (volume : Measure V)) :
    realSchwartzPairing φ z f = (⟪z, Lp.toTemperedDistribution f φ⟫_ℂ).re := rfl

/-- Distributional gradient tests separate global `L²` snapshots. Their
    normalizations give the same bound by the gradient norm for every test. -/
theorem exists_separating_L2_gradient_tests :
    ∃ test : (Fin 3 × 𝓢(V, ℂ) × F) → Lp F 2 (volume : Measure V) →L[ℝ] ℝ,
      (∀ f, (∀ θ, test θ f = 0) → f = 0) ∧
      ∀ f (G : Fin 3 → Lp F 2 (volume : Measure V)),
        (∀ i, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
          (Lp.toTemperedDistribution f) = Lp.toTemperedDistribution (G i)) →
        ∀ θ, (test θ f) ^ 2 ≤ ‖G θ.1‖ ^ 2 := by
  let test (θ : Fin 3 × 𝓢(V, ℂ) × F) : Lp F 2 (volume : Measure V) →L[ℝ] ℝ :=
    (max 1 ‖realSchwartzPairing θ.2.1 θ.2.2‖)⁻¹ •
      realSchwartzPairing (-LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ θ.1) θ.2.1) θ.2.2
  refine ⟨test, ?_, ?_⟩
  · intro f hf
    apply zero_of_L2_distributional_gradient_zero f
    intro i
    ext φ
    let w := LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (Lp.toTemperedDistribution f) φ
    let M : ℝ := max 1 ‖realSchwartzPairing φ w‖
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hz := hf (i, φ, w)
    change M⁻¹ * realSchwartzPairing (-LineDeriv.lineDerivOp _ φ) w f = 0 at hz
    rw [realSchwartzPairing_apply, ← TemperedDistribution.lineDerivOp_apply_apply,
      inner_self_eq_norm_sq_to_K] at hz
    have hsq := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hM.ne')
    have hcast : (((‖w‖ : ℝ) : ℂ) ^ 2).re = ‖w‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hcast.symm.trans hsq))
  · intro f G hG θ
    obtain ⟨i, φ, z⟩ := θ
    let L := realSchwartzPairing φ z
    let M : ℝ := max 1 ‖L‖
    have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hpair : realSchwartzPairing (-LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i) φ) z f =
        L (G i) := by
      change _ = realSchwartzPairing φ z (G i)
      rw [realSchwartzPairing_apply, realSchwartzPairing_apply,
        ← TemperedDistribution.lineDerivOp_apply_apply, hG i]
    change (M⁻¹ * realSchwartzPairing (-LineDeriv.lineDerivOp _ φ) z f) ^ 2 ≤ ‖G i‖ ^ 2
    rw [hpair]
    apply sq_le_sq.mpr
    rw [abs_of_nonneg (norm_nonneg _), abs_mul, abs_inv, abs_of_pos hM, mul_comm, ← div_eq_mul_inv]
    exact (div_le_iff₀ hM).2 (calc
      |L (G i)| ≤ ‖L‖ * ‖G i‖ := L.le_opNorm _
      _ ≤ M * ‖G i‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
      _ = ‖G i‖ * M := mul_comm _ _)

/-- A compact ancient `L²` orbit with distributional gradients and local
    metric energy balances vanishes. The dissipation density is normalized
    to dominate the squared norms of the coordinate derivatives. -/
theorem ancient_L2_zero_of_local_metric_energy
    [MeasurableSpace (Lp F 2 (volume : Measure V))] [BorelSpace (Lp F 2 (volume : Measure V))]
    {R : ℕ → Set V} {u : ℝ → Lp F 2 (volume : Measure V)} {energy : ℝ → ℝ}
    {G : ℝ → Fin 3 → Lp F 2 (volume : Measure V)} {d : ℝ × V → ℝ} {ν c C B : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hu : Measurable u)
    (hcompact : IsCompact (closure (u '' Iic 0)))
    (hm : ∀ j, MeasurableSet (R j)) (hR : Monotone R) (hcover : ⋃ j, R j = univ)
    (hd : Measurable d) (hnonneg : ∀ z, 0 ≤ d z)
    (hgrad : ∀ᵐ r ∂volume, ∀ i : Fin 3, LineDeriv.lineDerivOp (EuclideanSpace.basisFun (Fin 3) ℝ i)
      (Lp.toTemperedDistribution (u r)) = Lp.toTemperedDistribution (G r i))
    (hcoercivity : ∀ᵐ r ∂volume, ∀ i, ‖G r i‖ ^ 2 ≤ ∫ x, d (r, x))
    (henergy : ∀ r ≤ 0, c * ‖u r‖ ^ 2 ≤ energy r ∧ energy r ≤ C * ‖u r‖ ^ 2 ∧ energy r ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j,
      IntegrableOn d (univ ×ˢ R j) ((volume.restrict (Ioc s t)).prod volume))
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j, energy t + ν *
      (∫ z in univ ×ˢ R j, d z ∂(volume.restrict (Ioc s t)).prod volume) ≤ energy s) :
    ∀ t ≤ 0, u t = 0 := by
  obtain ⟨test, hsep, htest⟩ := exists_separating_L2_gradient_tests (F := F)
  have hdom : ∀ᵐ r ∂volume, ∀ θ, (test θ (u r)) ^ 2 ≤ ∫ x, d (r, x) := by
    filter_upwards [hgrad, hcoercivity] with r hr hcr θ
    exact (htest (u r) (G r) hr θ).trans (hcr θ.1)
  exact ancient_zero_of_local_metric_energy hν hc hu hcompact hm hR hcover hd hnonneg
    test hsep hdom henergy hint hbalance

end NavierStokes
