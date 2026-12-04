import RootPointDetectorGuardLeakageRate
import PeriodicGuardedRootPacketMass
import RootForceFourierMultiplier

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "ax" => EuclideanSpace.basisFun (Fin 3) ℝ
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem norm_sq_rootFrequencyProjectedForce_eq_phaseIntegral
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (U : Packet) :
    ‖rootFrequencyProjectedForce p hp hb U‖ ^ 2 =
      ∫ z : V × V, ‖rootVelocityPacketAnalysis p hp hb ψ hψ U z‖ ^ 2 ∂((vol).prod vol) := by
  let F := Lp.fourierTransformₗᵢ V C³
  let P := rootVectorFrequencyMultiplier p hp hb (F U)
  change ‖F.symm P‖ ^ 2 = _
  rw [F.symm.norm_map, ← integral_sq_norm_lp_eq P, integral_sq_norm_lp_eq (rootVelocityPacketAnalysis p hp hb ψ hψ U),
    norm_sq_rootVelocityPacketAnalysis_eq_fourier p hp hb ψ hψ U]
  apply integral_congr_ae
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb (F U)] with ξ hξ
  rw [show P ξ = _ from hξ]
  rfl

set_option maxHeartbeats 2800000 in
/-- For the actual expanding root cutoff, the same guarded energy cap
    gives the projected upper norm and a small signed-pairing exterior
    debit. The scale threshold precedes the observed physical slice. -/
theorem exists_sqrtRootCutoff_guarded_read_inputs
    (χ₀ : V → ℝ) (hχ₀ : HasCompactSupport χ₀) (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ))
    (hχreal : ∀ y, χ y = (χ y).re) (hχabs : ∀ y, |(χ y).re| ≤ 1)
    (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1)
    {C E upper d ε : ℝ} (hC : 0 ≤ C) (hE : 0 ≤ E) (hd : 0 < d) (hε : 0 < ε)
    {H : Set V} (hH : IsCompact H) (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpH : ∀ ξ ∉ H, p ξ = 0) (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) :
    ∃ Λ ≥ (1 : ℝ), ∀ {a : ℝ} (ha : Λ ≤ a) (hr : 0 < Real.sqrt a)
      (center corner : Space) (F : Space ≃L[ℝ] Space),
      LinearMap.det F.toLinearEquiv.toLinearMap = 1 → ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C →
      tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / Real.sqrt a) center F ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      ∀ {w : Space → Space}, SmoothPeriodicSolenoidal w → cellEnergy corner w ≤ E →
      ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) → a * ∑ k ∈ O, velocityModeEnergy w k ≤ upper ^ 2 →
      (∀ ξ ∈ H, ∀ k ∉ O, d ≤ ‖ξ - (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)‖) →
      ∀ U UO : Packet,
      let η (y : V) := (dilatedSpatialCutoff χ (Real.sqrt a) hr.ne' y).re
      let field (f : Space → Space) (y : V) := complexAffineVelocity (η y • (a⁻¹ •
        spatialTranspose F.toContinuousLinearMap (f (affinePosition a center F (chart y)))))
      (∀ᵐ y ∂vol, U y = field w y) → (∀ᵐ y ∂vol, UO y = field (periodicTerminalAnnularVelocity O w) y) →
      (∀ y, χ₀ y ≠ 0 → η y = 1) ∧
      tsupport (fun y : Space => η (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} ∧
      Real.sqrt (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (U - UO) : Packet) ξ‖ ^ 2 ∂vol) ≤ ε ∧
      ‖rootFrequencyProjectedForce p hp hb U‖ ≤ Real.sqrt (2 * (3 * C ^ 2 * upper ^ 2 + ε ^ 2)) := by
  let I := ∑ j : Fin 3, ∫ y : V, ‖((LineDeriv.lineDerivOp (ax j) : 𝓢(V, ℂ) → 𝓢(V, ℂ))^[3] χ) y‖ ^ 2
  let CD := ‖complexAffineOperator‖ * C
  let M := CD ^ 2 * (3 * (vol H).toReal * E * I)
  have hI : 0 ≤ I := Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  obtain ⟨ΛE, hΛE, hSmall⟩ := exists_expandingRootCutoff_cubicLeakage_threshold hM hd hε
  obtain ⟨ΛP, _, hCover⟩ := exists_dilatedSpatialCutoff_plateau_on_compact hχ₀ χ hχone
  refine ⟨max ΛE ΛP, hΛE.trans (le_max_left _ _), ?_⟩
  intro a ha hr center corner F hdet hFrame hCell w hw hCellEnergy O hSym hEnergy hGap U UO η field hU hUO
  have ha₀ : 0 < a := zero_lt_one.trans_le (hΛE.trans ((le_max_left _ _).trans ha))
  have hCellReal : tsupport (fun y : Space => η (chart.symm y)) ⊆ affinePosition a center F ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} := by
    have hIncluded : tsupport (fun y : Space => η (chart.symm y)) ⊆
        (fun y : Space => (Real.sqrt a)⁻¹ • y) ⁻¹' tsupport (fun y : Space => χ (chart.symm y)) := by
      refine closure_minimal ?_ (isClosed_tsupport _ |>.preimage (continuous_const.smul continuous_id))
      intro y hy
      by_contra hn
      apply hy
      change (Real.sqrt a)⁻¹ • y ∉ tsupport (fun x : Space => χ (chart.symm x)) at hn
      have hz := image_eq_zero_of_notMem_tsupport (f := fun x : Space => χ (chart.symm x)) hn
      change χ (chart.symm ((Real.sqrt a)⁻¹ • y)) = 0 at hz
      change (dilatedSpatialCutoff χ (Real.sqrt a) hr.ne' (chart.symm y)).re = 0
      rw [dilatedSpatialCutoff_apply, ← map_smul, hz, Complex.zero_re]
    intro y hy
    have hyCell := hCell (hIncluded hy)
    have hPosition : affinePosition (a / Real.sqrt a) center F ((Real.sqrt a)⁻¹ • y) =
        affinePosition a center F y := by
      unfold affinePosition
      simp only [map_smul, smul_smul]
      rw [show (a / Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹ = a⁻¹ by field_simp [ha₀.ne', hr.ne']]
    simpa only [mem_preimage, hPosition] using hyCell
  obtain ⟨hError, hMass⟩ := rootPacket_tubeMass_and_exterior_le_of_annular_energy_cap hw O hSym
    ha₀ hEnergy ha₀ hr hd F hdet hFrame center corner χ hχ hχreal hχabs hCell 3 hH p hp hb hpH
    ψ hψ Set.univ U UO hGap hU hUO
  let D := complexAffineOperator (spatialTranspose F.toContinuousLinearMap)
  let r := Real.sqrt a
  let slope := (((2 * Real.pi) * (r * d / 3)) ^ (3 : ℕ))
  let exterior := (vol H).toReal * (cellEnergy corner w * ((a * r ^ 3 * I) / slope ^ 2))
  have hD : ‖D‖ ≤ CD := (complexAffineOperator.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left hFrame (norm_nonneg _))
  have hBound : ‖D‖ ^ 2 * (3 * exterior) ≤ M * (a * r ^ 3) / slope ^ 2 := by
    have hOuter : exterior ≤ (vol H).toReal * (E * ((a * r ^ 3 * I) / slope ^ 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCellEnergy
        (div_nonneg (by positivity) (sq_nonneg _))) ENNReal.toReal_nonneg
    have hExterior₀ : 0 ≤ exterior := mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (cellEnergy_nonneg corner w) (div_nonneg (by positivity) (sq_nonneg slope)))
    calc
      _ ≤ CD ^ 2 * (3 * ((vol H).toReal * (E * ((a * r ^ 3 * I) / slope ^ 2)))) := by
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hD 2)
          (mul_le_mul_of_nonneg_left hOuter (by norm_num)) (mul_nonneg (by norm_num) hExterior₀) (sq_nonneg CD)
      _ = _ := by dsimp only [M]; ring
  have hBudget : ‖D‖ ^ 2 * (3 * exterior) ≤ ε ^ 2 := hBound.trans
    ((Real.sqrt_le_left hε.le).mp (hSmall a ((le_max_left _ _).trans ha)))
  refine ⟨fun y hy => hCover a ((le_max_right _ _).trans ha) hr.ne' y (subset_closure hy), hCellReal,
    (Real.sqrt_le_left hε.le).mpr (hError.trans hBudget), ?_⟩
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  rw [norm_sq_rootFrequencyProjectedForce_eq_phaseIntegral p hp hb ψ hψ U, ← setIntegral_univ]
  refine hMass.trans ?_
  change 2 * (3 * C ^ 2 * ((a / a) * upper ^ 2) + ‖D‖ ^ 2 * (3 * exterior)) ≤ _
  rw [div_self ha₀.ne', one_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add (le_refl (3 * C ^ 2 * upper ^ 2)) hBudget) (by norm_num)

#print axioms exists_sqrtRootCutoff_guarded_read_inputs

set_option maxHeartbeats 1900000 in
/-- The energy cap of the whole preassigned guard is available at the point
    time, or that same guard already paid at its own earlier first hit. -/
theorem SolvesOn.exists_guard_cap_or_paid_before_point
    {T ν reset ρ R upper : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hReset : reset ∈ Ico 0 T) (hρ : 0 < ρ) (hR : 0 < R) (hUpper : 0 < upper) (base : Space) :
    let width := Real.log 2 / (ν * ρ ^ 2)
    ∃ Λ ≥ (1 : ℝ), ∀ {a q : ℝ}, Λ ≤ a → reset ≤ q → q < T →
      ∀ O : Finset WaveVector, 0 ∉ O →
        (∀ k ∈ O, ρ * a ≤ frequencyMagnitude k) → (∀ k ∈ O, frequencyMagnitude k ≤ R * a) →
      (a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, q)) k ≤ upper ^ 2) ∨
      ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (periodicCoreCrossingPayment ν ρ R upper 0 width),
        reset < v.left ∧ v.right ≤ q ∧ v.scale = a ∧
        upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, v.right)) k ∧
        a ^ 2 * (v.right - v.left) ≤ width := by
  intro width
  obtain ⟨N, _, hSmall⟩ := hu.exists_small_band_reset hReset (sq_pos_of_pos hUpper)
  let Λ := max 1 (max (N / ρ) ((ρ ^ 2)⁻¹))
  have hΛ : 1 ≤ Λ := le_max_left (1 : ℝ) (max (N / ρ) (ρ ^ 2)⁻¹)
  refine ⟨Λ, hΛ, ?_⟩
  intro a q hLarge hRq hq O hO hlo hhi
  by_cases hcap : a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, q)) k ≤ upper ^ 2
  · exact Or.inl hcap
  right
  have ha := zero_lt_one.trans_le (hΛ.trans hLarge)
  let b := ρ * a
  have hb : 0 < b := mul_pos hρ ha
  have hN : N ≤ b := by
    have h := (div_le_iff₀ hρ).mp ((le_max_left (N / ρ) (ρ ^ 2)⁻¹).trans ((le_max_right 1 _).trans hLarge))
    exact h.trans_eq (mul_comm a ρ)
  have hρa : (ρ ^ 2)⁻¹ ≤ a := (le_max_right (N / ρ) (ρ ^ 2)⁻¹).trans ((le_max_right 1 _).trans hLarge)
  have hOne : 1 ≤ ρ ^ 2 * a := by
    have h := (div_le_iff₀ (sq_pos_of_pos hρ)).mp (show 1 / ρ ^ 2 ≤ a by simpa only [one_div] using hρa)
    exact h.trans_eq (mul_comm a (ρ ^ 2))
  have hab : a ≤ b ^ 2 := by
    calc
      a = 1 * a := (one_mul a).symm
      _ ≤ (ρ ^ 2 * a) * a := mul_le_mul_of_nonneg_right hOne ha.le
      _ = b ^ 2 := by dsimp only [b]; ring
  have hRaw := hSmall b O hN hlo
  have hResetBand : 4 * (a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, reset)) k) < upper ^ 2 := by
    let initial := ∑ k ∈ O, velocityModeEnergy (fun x => u (x, reset)) k
    change 4 * (a * initial) < upper ^ 2
    calc
      _ = (a / b * b) * (4 * initial) := by rw [div_mul_cancel₀ _ hb.ne']; ring
      _ = (a / b) * (4 * (b * initial)) := by ring
      _ < (a / b) * (upper ^ 2 / b) := mul_lt_mul_of_pos_left hRaw (div_pos ha hb)
      _ = upper ^ 2 * (a / b ^ 2) := by field_simp [hb.ne'] <;> ring
      _ ≤ _ := mul_le_of_le_one_right (sq_nonneg upper) ((div_le_one (sq_pos_of_pos hb)).mpr hab)
  obtain ⟨v, hLeft, hRight, hScale, hHit, _, hWidth⟩ :=
    hu.exists_paid_annular_interval_with_guard_prefix hmean hν ha hUpper hReset.1 hRq hq O hO hρ hR hlo hhi base
      hResetBand (le_of_not_ge hcap)
  exact ⟨v, hLeft, hRight, hScale, hHit, hWidth⟩

#print axioms SolvesOn.exists_guard_cap_or_paid_before_point

end NavierStokes
