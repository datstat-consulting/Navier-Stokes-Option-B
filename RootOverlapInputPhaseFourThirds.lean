import RootCollarOverlapTaylorTime
import RootOverlapDerivativeTime
import RootForcePacketAffineBound
import RootParabolicTimeNorm

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Phase" => V × V
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem norm_rootVelocityPacketAnalysis_le
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (u : Packet) :
    ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ u‖ ≤ ‖u‖ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let B := rootFourierBand p hp hp₁
  let F := shortTimeFourierIsometry ψ hψ
  have hB (w : Signal) : ‖B w‖ ≤ ‖w‖ := by
    rw [← Lp.norm_fourier_eq (B w), ← Lp.norm_fourier_eq w]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [ae_fourier_rootFourierBand hp hp₁ w] with ξ hξ
    rw [show (𝓕 (B w) : Signal) ξ = _ from hξ, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hp₁ ξ)
  change ‖T.symm (WithLp.toLp 2 fun i => F (B (C u i)))‖ ≤ ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [T.symm.norm_map, ← C.norm_map u, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((F.norm_map _).le.trans (hB (C u i))) 2

private theorem integral_rootVelocityPacketAnalysis_mask_le_norm_sq
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (u : Packet)
    (o : Phase → ℝ) (ho : Measurable o) (ho₀ : ∀ z, 0 ≤ o z) (ho₁ : ∀ z, o z ≤ 1) :
    (∫ η, o η * ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ u η‖ ^ 2 ∂phaseVolume) ≤ ‖u‖ ^ 2 := by
  let A := rootVelocityPacketAnalysis p hp hp₁ ψ hψ u
  have hm (η : Phase) : o η * ‖A η‖ ^ 2 ≤ ‖A η‖ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg _) (ho₁ η)
  have hA : Integrable (fun η => ‖A η‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable A)).mp (Lp.memLp A)
  have hOA : Integrable (fun η => o η * ‖A η‖ ^ 2) phaseVolume :=
    hA.mono' (ho.aestronglyMeasurable.mul hA.aestronglyMeasurable) (Eventually.of_forall fun η => by
      rw [Real.norm_of_nonneg (mul_nonneg (ho₀ η) (sq_nonneg _))]
      exact hm η)
  calc
    _ ≤ ∫ η, ‖A η‖ ^ 2 ∂phaseVolume := integral_mono_ae hOA hA (Eventually.of_forall hm)
    _ = ‖A‖ ^ 2 := integral_sq_norm_lp_eq A
    _ ≤ _ := pow_le_pow_left₀ (norm_nonneg _) (norm_rootVelocityPacketAnalysis_le p hp hp₁ ψ hψ u) 2

private theorem norm_negativeBesselSnapshot_zero_eq (w : Packet) :
    ‖negativeBesselSnapshot 0 le_rfl w‖ = ‖w‖ := by
  have h : negativeBesselSnapshot 0 le_rfl w = (𝓕 w : Packet) := by
    apply Lp.ext
    filter_upwards [represents_negativeBesselSnapshot 0 le_rfl w] with ξ hξ
    change negativeBesselSnapshot 0 le_rfl w ξ = annularSobolevWeight (-0) ξ • (𝓕 w : Packet) ξ at hξ
    rw [hξ, neg_zero, annularSobolevWeight_zero]
    apply PiLp.ext
    intro i
    change (1 : ℝ) • ((𝓕 w : Packet) ξ).ofLp i = ((𝓕 w : Packet) ξ).ofLp i
    rw [Complex.real_smul, Complex.ofReal_one, one_mul]
  rw [h, Lp.norm_fourier_eq]

/-- At a future-minimum root, a rescaled child time derivative has slice
    `L²` amplitude `q^(3/2)` times the covector operator bound. -/
theorem norm_rootParabolicForcePacket_le_of_one_le {q : ℝ} (hq : 1 ≤ q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (b : V) (D : C³ →L[ℂ] C³) (u : Packet) :
    ‖rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u‖ ≤
      q ^ (3 / 2 : ℝ) * ‖D‖ * ‖u‖ := by
  simpa only [norm_negativeBesselSnapshot_zero_eq, zero_div, Real.rpow_zero, mul_one] using
    norm_negativeBesselSnapshot_rootParabolicForcePacket_contraction (s := 0) le_rfl hq
      A hdet b (M := ‖A.symm.toContinuousLinearMap‖) le_rfl D u

set_option maxHeartbeats 1700000 in
/-- The child clock cancels the `q^(3/2)` slice amplitude in the
    four-thirds time norm of the square root of the input phase mass. -/
theorem exists_rootOverlapInputPhase_fourThirds_of_childDerivative
    {q M a b origin : ℝ} (hq : 1 ≤ q) (hM : 0 ≤ M)
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (o : ℝ → Phase → ℝ) (hoj : Measurable (Function.uncurry o))
    (ho₁ : ∀ t z, o t z ≤ 1) (ho₀ : ∀ t z, 0 ≤ o t z)
    (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
    (shift : ℝ → V) (D : ℝ → C³ →L[ℂ] C³)
    (v d e : ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν := (volume : Measure ℝ).restrict (Icc (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin)))
    let clock (t : ℝ) := q ^ 2 * (t - origin)
    AEStronglyMeasurable v μ →
    (∀ᵐ t ∂μ, ‖D t‖ ≤ M) →
    (∀ᵐ t ∂μ, v t = rootParabolicForcePacket q (zero_lt_one.trans_le hq)
      (A t) (hdet t) (shift t) (D t) (d (clock t)) + e t) →
    ∀ (hd : MemLp d (4 / 3) ν) (he : MemLp e (4 / 3) μ),
    let phase (t : ℝ) := Real.sqrt (∫ η, o t η *
      ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ (v t) η‖ ^ 2 ∂phaseVolume)
    ∃ hphase : MemLp phase (4 / 3) μ,
      ‖hphase.toLp phase‖ ≤ M * ‖hd.toLp d‖ + ‖he.toLp e‖ := by
  intro μ ν clock hv hD hmatch hd he phase
  let w (t : ℝ) := v t - e t
  have hw : AEStronglyMeasurable w μ := hv.sub he.aestronglyMeasurable
  have hpoint : ∀ᵐ t ∂μ, ‖w t‖ ≤ q ^ (3 / 2 : ℝ) * M * ‖d (clock t)‖ := by
    filter_upwards [hmatch, hD] with t ht hDt
    dsimp only [w]
    rw [ht, add_sub_cancel_right]
    exact (norm_rootParabolicForcePacket_le_of_one_le hq (A t) (hdet t) (shift t) (D t) _).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hDt (Real.rpow_nonneg (zero_le_one.trans hq) _)) (norm_nonneg _))
  have hdPow : Integrable (fun t => ‖d t‖ ^ (4 / 3 : ℝ)) ν := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      (hd.integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
        (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤))
  obtain ⟨hd', hwLp, hwBound⟩ := exists_memLp_parabolic_timeNorm_bound_on_Icc
    (zero_lt_one.trans_le hq) hM origin a b d w hd.aestronglyMeasurable hw hdPow hpoint
  let hsum := hwLp.add he
  let α (t : ℝ) (η : Phase) := Real.sqrt (o t η)
  have hαj : Measurable (Function.uncurry α) := Real.continuous_sqrt.measurable.comp hoj
  have hα₁ (t : ℝ) (η : Phase) : |α t η| ≤ 1 := by
    change |Real.sqrt (o t η)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (ho₁ t η)
  have hphaseMeas : AEStronglyMeasurable phase μ := by
    let F (w : ℝ → Packet) (t : ℝ) := Real.sqrt (∫ η, o t η *
      ‖rootVelocityPacketAnalysis p hp hp₁ ψ hψ (w t) η‖ ^ 2 ∂phaseVolume)
    have hm := stronglyMeasurable_rootVelocityPhaseSquareMass p hp hp₁ ψ hψ
      α hαj zero_lt_one hα₁ (hv.mk v) hv.stronglyMeasurable_mk
    have heq (t : ℝ) (η : Phase) : |α t η| ^ 2 = o t η := by
      dsimp only [α]
      rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (ho₀ t η)]
    have hF : StronglyMeasurable (F (hv.mk v)) := by
      simpa only [F, heq] using Real.continuous_sqrt.comp_stronglyMeasurable hm
    apply hF.aestronglyMeasurable.congr
    filter_upwards [hv.ae_eq_mk.symm] with t ht
    change F (hv.mk v) t = F v t
    dsimp only [F]
    rw [ht]
  have hphasePoint (t : ℝ) : ‖phase t‖ ≤ ‖(w + e) t‖ := by
    change ‖phase t‖ ≤ ‖v t - e t + e t‖
    rw [sub_add_cancel, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_sq (norm_nonneg (v t))]
    have ho (t : ℝ) : Measurable (o t) := hoj.comp (measurable_const.prodMk measurable_id)
    exact Real.sqrt_le_sqrt
      (integral_rootVelocityPacketAnalysis_mask_le_norm_sq p hp hp₁ ψ hψ (v t) (o t) (ho t) (ho₀ t) (ho₁ t))
  have hphaseLp : MemLp phase (4 / 3) μ := hsum.of_le hphaseMeas (Eventually.of_forall hphasePoint)
  refine ⟨hphaseLp, ?_⟩
  calc
    _ ≤ ‖hsum.toLp (w + e)‖ := by
      simpa only [Lp.norm_toLp] using
        ENNReal.toReal_mono hsum.eLpNorm_lt_top.ne (eLpNorm_mono_ae (Eventually.of_forall hphasePoint))
    _ ≤ ‖hwLp.toLp w‖ + ‖he.toLp e‖ := by
      rw [MemLp.toLp_add hwLp he]
      exact norm_add_le _ _
    _ ≤ _ := add_le_add (by simpa only [Lp.norm_toLp] using hwBound) le_rfl

set_option maxHeartbeats 1000000 in
/-- The single-shell input synthesis is bounded by the square root of its
    phase mass, with the negative Bessel gain from its outer Fourier floor. -/
theorem exists_rootOverlapInputBessel_fourThirds_of_phase
    {μ : Measure ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    {ι : Type*} (k : ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hp₁ : ∀ j ξ, |p j ξ| ≤ 1) (hfloor : ∀ ξ, ‖ξ‖ < r → p k ξ = 0)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (o : ℝ → ι → Phase → ℝ) (hoj : Measurable (fun z : ℝ × Phase => o z.1 k z.2))
    (ho : ∀ t j, Measurable (o t j)) (ho₁ : ∀ t j z, |o t j z| ≤ 1) (ho₀ : ∀ t j z, 0 ≤ o t j z)
    (v : ℝ → Packet) (hv : AEStronglyMeasurable v μ) :
    let L (t : ℝ) := finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (v t)
    let phase (t : ℝ) := Real.sqrt (∫ η, o t k η *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (v t) η‖ ^ 2 ∂phaseVolume)
    let R (t : ℝ) := negativeBesselSnapshot s hs (L t)
    ∀ hphase : MemLp phase (4 / 3) μ, ∃ hR : MemLp R (4 / 3) μ,
      ‖hR.toLp R‖ ≤ (1 + r ^ 2) ^ (-s / 2) * ‖hphase.toLp phase‖ := by
  intro L phase R hphaseLp
  have hLmeas : AEStronglyMeasurable L μ := by
    apply aestronglyMeasurable_finiteRootVelocity_of_joint_mask {k} p hp hp₁ ψ hψ o _ ho ho₁ hv
    intro j hj
    obtain rfl := Finset.mem_singleton.mp hj
    exact hoj
  have hLphase (t : ℝ) : ‖L t‖ ≤ phase t := by
    apply Real.le_sqrt_of_sq_le
    have hpSum (ξ : V) : ∑ j ∈ ({k} : Finset ι), p j ξ ^ 2 ≤ 1 := by
      rw [Finset.sum_singleton, ← sq_abs (p k ξ)]
      nlinarith [hp₁ k ξ, abs_nonneg (p k ξ)]
    simpa only [Finset.sum_singleton, L] using
      norm_sq_finiteRootVelocity_le_maskMass {k} p hp hp₁ hpSum ψ hψ (o t) (ho t) (ho₁ t) (ho₀ t) (v t)
  let C := (1 + r ^ 2) ^ (-s / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hRpoint (t : ℝ) : ‖R t‖ ≤ ‖(C • phase) t‖ := by
    change ‖R t‖ ≤ ‖C * phase t‖
    rw [norm_mul, Real.norm_of_nonneg hC, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hLband : L t ∈ packetFourierBand {ξ : V | r ≤ ‖ξ‖} :=
      finiteRootVelocity_mem_packetFourierBand {k} p hp hp₁ ψ hψ _ _ _
        (by
          intro j hj ξ hx
          rw [Finset.mem_singleton.mp hj]
          exact hfloor ξ (lt_of_not_ge hx)) (v t)
    exact (norm_negativeBesselSnapshot_le_of_packetFourierFloor hs hr hLband).trans
      (mul_le_mul_of_nonneg_left (hLphase t) hC)
  have hRmeas : AEStronglyMeasurable R μ :=
    (continuous_negativeBesselSnapshot s hs).comp_aestronglyMeasurable hLmeas
  have hCphase := hphaseLp.const_smul C
  refine ⟨hCphase.of_le hRmeas (Eventually.of_forall hRpoint), ?_⟩
  calc
    _ ≤ (eLpNorm (C • phase) (4 / 3) μ).toReal := by
      simpa only [Lp.norm_toLp] using
        ENNReal.toReal_mono hCphase.eLpNorm_lt_top.ne (eLpNorm_mono_ae (Eventually.of_forall hRpoint))
    _ = _ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hC,
        ENNReal.toReal_mul, ENNReal.toReal_ofReal hC, Lp.norm_toLp]

end NavierStokes
