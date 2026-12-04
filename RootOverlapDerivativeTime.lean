import RootCollarOverlapActivation
import RootChannelMaskBand
import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

private theorem real_smul_overlapFourierValue (a : ℝ) (w : C³) : a • w = (a : ℂ) • w := by
  apply PiLp.ext
  intro i
  exact Complex.real_smul

/-- The signed activation synthesis on one shell. -/
noncomputable def rootShellActivation
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (b : V × V → ℝ) (hb : Measurable b) {K : ℝ} (hK : 0 < K)
    (hb₁ : ∀ η, |b η| ≤ K) (u : Packet) : Packet :=
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let B := rootFourierBand p hp hp₁
  let Q := boundedShortTimeAntiWick ψ hψ b hb hK hb₁
  C.symm (WithLp.toLp 2 fun i => B (Q (B (C u i))))

private theorem rootShellActivation_mem_packetFourierBand
    (p : V → ℝ) (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (b : V × V → ℝ) (hb : Measurable b) {K : ℝ} (hK : 0 < K)
    (hb₁ : ∀ η, |b η| ≤ K) (u : Packet) {F : Set V}
    (hF : ∀ ξ ∉ F, p ξ = 0) : rootShellActivation p hp hp₁ ψ hψ b hb hK hb₁ u ∈
      packetFourierBand F := by
  let W := rootShellActivation p hp hp₁ ψ hψ b hb hK hb₁ u
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let B := rootFourierBand p hp hp₁
  let Q := boundedShortTimeAntiWick ψ hψ b hb hK hb₁
  have hs (i : Fin 3) : ∀ᵐ ξ ∂vol, ξ ∉ F → ((𝓕 W : Packet) ξ).ofLp i = 0 := by
    have hW : C W i = B (Q (B (C u i))) := by
      change (C (C.symm (WithLp.toLp 2 _))) i = _
      rw [LinearIsometryEquiv.apply_symm_apply]
    have hc := ae_fourier_vectorL2Coordinates W i
    change ((𝓕 (C W i) : Signal) : V → ℂ) =ᵐ[vol] _ at hc
    rw [hW] at hc
    filter_upwards [hc, ae_fourier_rootFourierBand hp hp₁ (Q (B (C u i)))] with ξ hξ hB hξF
    rw [← hξ, hB, hF ξ hξF, Complex.ofReal_zero, zero_mul]
  change ∀ᵐ ξ ∂vol, ξ ∉ F → (𝓕 W : Packet) ξ = 0
  filter_upwards [ae_all_iff.mpr hs] with ξ hξ hξF
  apply PiLp.ext
  intro i
  exact hξ i hξF

/-- A lower Fourier radius gives the negative Bessel gain for an arbitrary packet. -/
theorem norm_negativeBesselSnapshot_le_of_packetFourierFloor
    {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) {u : Packet}
    (hu : u ∈ packetFourierBand {ξ : V | r ≤ ‖ξ‖}) :
    ‖negativeBesselSnapshot s hs u‖ ≤ (1 + r ^ 2) ^ (-s / 2) * ‖u‖ := by
  let a : ℝ := (1 + r ^ 2) ^ (-s / 2)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let z := negativeBesselSnapshot s hs u
  change ‖z‖ ≤ a * ‖u‖
  have hzero : ∀ᵐ ξ ∂vol, ξ ∉ {ξ : V | r ≤ ‖ξ‖} → (𝓕 u : Packet) ξ = 0 := hu
  have hrep := represents_negativeBesselSnapshot s hs u
  have hd : ‖z‖ ≤ ‖(a : ℂ) • (𝓕 u : Packet)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hzero, hrep, Lp.coeFn_smul (a : ℂ) (𝓕 u : Packet)] with ξ hξ hz haξ
    change z ξ = annularSobolevWeight (-s) ξ • (𝓕 u : Packet) ξ at hz
    rw [hz, haξ, Pi.smul_apply, real_smul_overlapFourierValue,
      norm_smul, norm_smul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ha,
      Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    by_cases hξr : r ≤ ‖ξ‖
    · apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_nonpos (by positivity)
        (by gcongr : 1 + r ^ 2 ≤ 1 + ‖ξ‖ ^ 2) (by linarith)
    · rw [hξ hξr, norm_zero, mul_zero, mul_zero]
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha, Lp.norm_fourier_eq] at hd

set_option maxHeartbeats 900000 in
/-- The two phase masses control the actual signed derivative coordinate in time.
    Its lower Fourier radius supplies the negative Bessel gain before the
    finite-measure embedding into the four-thirds time norm. -/
theorem exists_rootOverlapDerivative_time_bound
    {μ : Measure ℝ} [IsFiniteMeasure μ] {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {ι : Type*} (k : ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j))
    (hp₁ : ∀ j ξ, |p j ξ| ≤ 1) (hfloor : ∀ ξ, ‖ξ‖ < r → p k ξ = 0)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (o : ℝ → ι → V × V → ℝ) (ho : ∀ t j, Measurable (o t j))
    (ho₁ : ∀ t j z, |o t j z| ≤ 1) (ho₀ : ∀ t j z, 0 ≤ o t j z)
    (b : ℝ → V × V → ℝ) (hb : ∀ t, Measurable (b t))
    (K : ℝ → ℝ) (hK : ∀ t, 0 < K t) (hb₁ : ∀ t η, |b t η| ≤ K t)
    (u v : ℝ → Packet) :
    let d (t : ℝ) := -(finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (v t) +
      rootShellActivation (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (b t) (hb t) (hK t) (hb₁ t) (u t))
    let Mv (t : ℝ) := ∫ η, o t k η *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (v t) η‖ ^ 2 ∂phaseVolume
    let Mu (t : ℝ) := ∫ η, |b t η| ^ 2 *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u t) η‖ ^ 2 ∂phaseVolume
    AEStronglyMeasurable d μ → Integrable Mv μ → Integrable Mu μ →
      let R (t : ℝ) := negativeBesselSnapshot s hs (d t)
      ∃ hR : MemLp R (4 / 3) μ,
        ‖hR.toLp R‖ ≤ (1 + r ^ 2) ^ (-s / 2) *
          Real.sqrt (2 * ∫ t, (Mv t + Mu t) ∂μ) * (μ Set.univ).toReal ^ (1 / 4 : ℝ) := by
  intro d Mv Mu hdm hMv hMu R
  let F := {ξ : V | r ≤ ‖ξ‖}
  let a : ℝ := (1 + r ^ 2) ^ (-s / 2)
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  let L (t : ℝ) := finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (v t)
  let A (t : ℝ) := rootShellActivation (p k) (hp k) (hp₁ k) (ψ k) (hψ k)
    (b t) (hb t) (hK t) (hb₁ t) (u t)
  have hF (ξ : V) (hξ : ξ ∉ F) : p k ξ = 0 := hfloor ξ (lt_of_not_ge hξ)
  have hdBand (t : ℝ) : d t ∈ packetFourierBand F := by
    apply (packetFourierBand F).neg_mem
    apply (packetFourierBand F).add_mem
    · exact finiteRootVelocity_mem_packetFourierBand {k} p hp hp₁ ψ hψ _ _ _
        (by simpa only [Finset.mem_singleton, forall_eq] using hF) (v t)
    · exact rootShellActivation_mem_packetFourierBand _ _ _ _ _ _ _ _ _ _ hF
  have hL (t : ℝ) : ‖L t‖ ^ 2 ≤ Mv t := by
    have hpSum (ξ : V) : ∑ j ∈ ({k} : Finset ι), p j ξ ^ 2 ≤ 1 := by
      rw [Finset.sum_singleton, ← sq_abs (p k ξ)]
      nlinarith [hp₁ k ξ, abs_nonneg (p k ξ)]
    simpa only [Finset.sum_singleton, L, Mv] using
      norm_sq_finiteRootVelocity_le_maskMass {k} p hp hp₁ hpSum ψ hψ (o t) (ho t) (ho₁ t) (ho₀ t) (v t)
  have hA (t : ℝ) : ‖A t‖ ^ 2 ≤ Mu t :=
    norm_sq_rootShellActivation_le (p k) (hp k) (hp₁ k) (ψ k) (hψ k)
      (b t) (hb t) (hK t) (hb₁ t) (u t)
  have hMass (t : ℝ) : ‖d t‖ ^ 2 ≤ 2 * (Mv t + Mu t) := by
    change ‖-(L t + A t)‖ ^ 2 ≤ _
    rw [norm_neg]
    calc
      _ ≤ (‖L t‖ + ‖A t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
      _ ≤ _ := by nlinarith [sq_nonneg (‖L t‖ - ‖A t‖), hL t, hA t]
  have hMajor : Integrable (fun t => 2 * (Mv t + Mu t)) μ := (hMv.add hMu).const_mul 2
  have hdsq : Integrable (fun t => ‖d t‖ ^ 2) μ :=
    hMajor.mono' (hdm.norm.pow 2) (Eventually.of_forall fun t => by
      simpa only [Real.norm_of_nonneg (sq_nonneg _)] using hMass t)
  have hd : MemLp d 2 μ := (memLp_two_iff_integrable_sq_norm hdm).mpr hdsq
  have hdNorm : ‖hd.toLp d‖ ≤ Real.sqrt (2 * ∫ t, (Mv t + Mu t) ∂μ) := by
    apply Real.le_sqrt_of_sq_le
    have hInt := integral_mono_ae hdsq hMajor (Eventually.of_forall hMass)
    rw [integral_const_mul] at hInt
    have heq : ∫ t, ‖d t‖ ^ 2 ∂μ = ‖hd.toLp d‖ ^ 2 := by
      rw [← integral_sq_norm_lp_eq (hd.toLp d)]
      exact integral_congr_ae (hd.coeFn_toLp.symm.mono fun _ ht =>
        congrArg (fun w : Packet => ‖w‖ ^ 2) ht)
    rwa [heq] at hInt
  have hRm : AEStronglyMeasurable R μ := by
    exact (continuous_negativeBesselSnapshot s hs).comp_aestronglyMeasurable hdm
  have hpoint : ∀ᵐ t ∂μ, ‖R t‖ ≤ ‖(a • d) t‖ := Eventually.of_forall fun t => by
    change ‖negativeBesselSnapshot s hs (d t)‖ ≤ ‖a • d t‖
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact norm_negativeBesselSnapshot_le_of_packetFourierFloor hs hr (hdBand t)
  have hRd := hd.const_smul a
  have hR₂ : MemLp R 2 μ := hRd.of_le hRm hpoint
  have hp₂ : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  have hR₂Norm : (eLpNorm R 2 μ).toReal ≤ a * ‖hd.toLp d‖ := by
    calc
      _ ≤ (eLpNorm (a • d) 2 μ).toReal :=
        ENNReal.toReal_mono hRd.eLpNorm_lt_top.ne (eLpNorm_mono_ae hpoint)
      _ = _ := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg ha,
          ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, Lp.norm_toLp]
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp₂ hRm
  have hexp : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  rw [hexp] at htime
  have htimeFinite : eLpNorm R 2 μ * (μ Set.univ) ^ (1 / 4 : ℝ) ≠ ∞ :=
    ENNReal.mul_ne_top hR₂.eLpNorm_lt_top.ne
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top μ Set.univ))
  have htimeNorm := ENNReal.toReal_mono htimeFinite htime
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow] at htimeNorm
  refine ⟨hR₂.mono_exponent hp₂, ?_⟩
  rw [Lp.norm_toLp]
  exact htimeNorm.trans (mul_le_mul_of_nonneg_right
    (hR₂Norm.trans (mul_le_mul_of_nonneg_left hdNorm ha)) (by positivity))

end NavierStokes
