import PeriodicAnnularCutoffSolenoidalRead
import RootPointDetectorGuardDebit
import PeriodicGuardedAnnularPrefixPayment

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem spatialTranspose_identity (x : Space) :
    spatialTranspose (ContinuousLinearEquiv.refl ℝ Space).toContinuousLinearMap x = x := by
  funext j
  simp [spatialTranspose_apply, basis, Pi.single_apply]

/-- The centered expansion of a continuous physical slice has an exact
    vector L² representative under the compact root cutoff. -/
theorem exists_periodicRootExpandingCutoff_packet
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) {a : ℝ} (ha : 0 < a)
    (center : Space) (w : Space → Space) (hw : Continuous w) :
    ∃ U : Packet, ∀ᵐ y ∂vol, U y = complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
      (a⁻¹ • w (center + a⁻¹ • chart y))) := by
  let r := Real.sqrt a
  have hr : 0 < r := Real.sqrt_pos.mpr ha
  let C := ((Units.mk0 r hr.ne')⁻¹ • ContinuousLinearEquiv.refl ℝ V).toHomeomorph
  let cut (y : V) := (χ (r⁻¹ • y)).re
  let f (y : V) := complexAffineVelocityCLM (cut y • (a⁻¹ • w (center + a⁻¹ • chart y)))
  have hc : HasCompactSupport cut := (hχ.comp_homeomorph C).comp_left Complex.zero_re
  have hfc : HasCompactSupport f := by
    apply hc.mono'
    intro y hy
    by_contra hn
    exact hy (by simp only [f, image_eq_zero_of_notMem_tsupport hn, zero_smul, map_zero])
  have hfc' : Continuous f := complexAffineVelocityCLM.continuous.comp
    ((Complex.continuous_re.comp (χ.continuous.comp (continuous_const.smul continuous_id))).smul
      ((hw.comp (continuous_const.add (chart.continuous.const_smul _))).const_smul _))
  have hmem : MemLp f 2 vol := hfc'.memLp_of_hasCompactSupport hfc
  exact ⟨hmem.toLp f, hmem.coeFn_toLp⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6500000 in
/-- A real solenoidal read of the actual point-hit annulus transfers to
    the whole root cutoff. In the read branch the same guard controls
    the projected expanding field throughout the prefix. The payment
    branches retain their own hit times. -/
theorem SolvesOn.exists_rootSolenoidalGuardedSignedRead_or_payment
    {T ν reset ρ R c A upper E gap : ℝ} {u₀ : Space → Space} {u : Velocity} {π : Pressure}
    (hu : SolvesOn (before T) ν u₀ u π) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hReset : reset ∈ Ico 0 T) (hρ : 0 < ρ) (hR : ρ ≤ R)
    (hc : 0 < c) (hA : 0 < A) (hUpper : 0 < upper) (hE : 0 ≤ E) (hGap : 0 < gap) (base : Space)
    (p₀ η : 𝓢(V, ℂ)) (hη : HasCompactSupport (η : V → ℂ)) (hηzero : (0 : V) ∉ tsupport (η : V → ℂ))
    {K H : Set V} (hK : IsCompact K) (hH : IsCompact H) (hp₀ : ∀ ξ ∉ K, p₀ ξ = 0)
    (hη₁ : ∀ ξ, η ξ ≠ 1 → p₀ ξ = 0) (hpHerm : ∀ ξ, star (p₀ (-ξ)) = p₀ ξ)
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hpH : ∀ ξ ∉ H, p ξ = 0) (hpOne : ∀ ξ ∈ K, p ξ = 1)
    (χ : 𝓢(V, ℂ)) (hχ : HasCompactSupport (χ : V → ℂ)) (hχreal : ∀ y, χ y = (χ y).re)
    (hχabs : ∀ y, |(χ y).re| ≤ 1) (hχone : ∀ y ∈ Metric.closedBall (0 : V) 1, χ y = 1)
    (g : 𝓢(V, ℂ)) (hg : (∫⁻ y : V, ‖g y‖ₑ ^ (2 : ℕ)) = 1) :
    ∃ φ : Fin 3 → Field, (∀ i, (φ i).toLp 2 vol ∈ annularEuclideanSolenoidalBand K ∧
      ∀ y, φ i y = complexAffineVelocity (complexPacketRealVelocity (φ i y))) ∧
    ∃ Λ ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∃ cap > (0 : ℝ),
    ∀ {a q : ℝ}, Λ ≤ a → reset ≤ q → q < T →
    ∀ {S O : Finset WaveVector}, S ⊆ O → (∀ k, -k ∈ S ↔ k ∈ S) →
      (∀ k, -k ∈ O ↔ k ∈ O) → 0 ∉ O → (∀ k ∈ O, ρ * a ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ R * a) →
      (∀ k ∈ S, p₀ (a⁻¹ • euclideanWaveVector k) = 1) →
    ∀ (center corner : Space),
      let F := ContinuousLinearEquiv.refl ℝ Space
      tsupport (fun y : Space => χ (chart.symm y)) ⊆ affinePosition (a / Real.sqrt a) center F ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)} →
      (∀ ξ ∈ H, ∀ k ∉ O, gap ≤ ‖ξ - (periodicAffineEuclideanLinearPart a F).adjoint (euclideanWaveVector k)‖) →
      let w (x : Space) := u (x, q)
      let v := periodicTerminalAnnularVelocity S w
      let h (f : Space → Space) (y : V) := complexAffineVelocity (((χ ((Real.sqrt a)⁻¹ • y)).re) •
        (a⁻¹ • f (center + a⁻¹ • chart y)))
      cellEnergy corner w ≤ E → (∀ x, ‖v x‖ ≤ A * a) → c * a ≤ ‖v center‖ →
      ∀ U UO US : Packet,
      (∀ᵐ y ∂vol, U y = h w y) → (∀ᵐ y ∂vol, UO y = h (periodicTerminalAnnularVelocity O w) y) →
      (∀ᵐ y ∂vol, US y = h v y) →
      ((∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T
          (periodicCoreCrossingPayment ν ρ R upper 0 (Real.log 2 / (ν * ρ ^ 2))),
          reset < v.left ∧ v.right ≤ q ∧ v.scale = a ∧
          upper ^ 2 = a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, v.right)) k ∧
          a ^ 2 * (v.right - v.left) ≤ Real.log 2 / (ν * ρ ^ 2)) ∨
        (∃ j : ℤ, ∃ v : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularCorePayment ν δ),
          reset < v.left ∧ v.right ≤ q ∧ (ρ / 4) * a ≤ v.scale ∧ v.scale ≤ R * a ∧
          v.scale = periodicDyadicScale j ∧
          δ ^ 2 = v.scale * ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, v.right)) k ∧
          v.scale ^ 2 * (v.right - v.left) ≤ Real.log 2 / ν) ∨
        ‖rootFrequencyProjectedForce p hp hb U‖ ≤ cap ∧
          (∀ τ ∈ Icc reset q,
            a * ∑ k ∈ O, velocityModeEnergy (fun x => u (x, τ)) k ≤ upper ^ 2) ∧
          (∀ τ ∈ Icc reset q, cellEnergy corner (fun x => u (x, τ)) ≤ E →
            ∀ X : Packet, (∀ᵐ y ∂vol, X y = h (fun x => u (x, τ)) y) →
              ‖rootFrequencyProjectedForce p hp hb X‖ ≤ cap) ∧
          ∃ i, c / 4 ≤ |(⟪U, (φ i).toLp 2 vol⟫_ℂ).re|) := by
  classical
  obtain ⟨φ, hφ, ΛPoint, hΛPoint, hPoint⟩ := exists_annularSolenoidal_expandingCutoff_terminalRead p₀ η hη hηzero
    hK hp₀ hη₁ hpHerm χ hχabs hχone hc hA
  let F := ContinuousLinearEquiv.refl ℝ Space
  let C := 1 + ‖spatialTranspose F.toContinuousLinearMap‖
  have hC : 0 < C := by dsimp only [C]; positivity
  have hFrame : ‖spatialTranspose F.toContinuousLinearMap‖ ≤ C := le_add_of_nonneg_left zero_le_one
  have hDet : LinearMap.det F.toLinearEquiv.toLinearMap = 1 := by
    change LinearMap.det (LinearMap.id : Space →ₗ[ℝ] Space) = 1
    exact LinearMap.det_id
  let B := 1 + ∑ i, ‖(φ i).toLp 2 vol‖
  have hB : 0 < B := by dsimp only [B]; positivity
  let ε := c / (8 * B)
  have hε : 0 < ε := div_pos hc (by positivity)
  let C₁ := Real.sqrt 3 * C
  have hC₁ : 0 < C₁ := mul_pos (Real.sqrt_pos.mpr (by norm_num)) hC
  let b := ε / C₁
  let lo := ρ / 4
  let hi := R / 4
  have hlo : 0 < lo := div_pos hρ (by norm_num)
  have hhi : lo ≤ hi := div_le_div_of_nonneg_right hR (by norm_num)
  have hhi₀ := hlo.trans_le hhi
  let δ := lo * b / Real.sqrt (8 * hi)
  have hδ : 0 < δ := div_pos (mul_pos hlo (div_pos hε hC₁)) (Real.sqrt_pos.mpr (by positivity))
  have hBudget : 128 * hi * δ ^ 2 ≤ 16 * lo ^ 2 * b ^ 2 := by
    dsimp only [δ]
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 8 * hi), mul_pow]
    apply le_of_eq
    field_simp [hhi₀.ne']
    <;> ring
  obtain ⟨ΛWhole, _, hWhole⟩ := hu.exists_guard_prefix_cap_or_paid hν hmean hReset hρ (hρ.trans_le hR) hUpper base
  obtain ⟨M, hM, hAlt⟩ := hu.exists_annular_energyCap_or_comparable_paid_interval hν hmean hReset hlo hhi hδ hBudget base
  obtain ⟨N, _, hSmall⟩ := hu.exists_small_band_reset hReset (sq_pos_of_pos hδ)
  obtain ⟨ΛRead, _, hRead⟩ := exists_sqrtRootCutoff_guarded_read_inputs (upper := upper)
    (fun _ : V => (0 : ℝ)) HasCompactSupport.zero χ hχ hχreal hχabs hχone hC.le hE hGap hε hH p hp hb hpH g hg
  let cap := Real.sqrt (2 * (3 * C ^ 2 * upper ^ 2 + ε ^ 2))
  have hCap : 0 < cap := Real.sqrt_pos.mpr (by positivity)
  let Λ := max (max ΛPoint ΛRead) (max ΛWhole ((max M N) / lo))
  have hΛ : 1 ≤ Λ := hΛPoint.trans ((le_max_left ΛPoint ΛRead).trans (le_max_left _ _))
  refine ⟨φ, hφ, Λ, hΛ, δ, hδ, cap, hCap, ?_⟩
  intro a q ha hRq hq S O hSO hS hO hOzero hModes hpS center corner F₀ hCell hGapLive w v h hCellE hV hPointValue
    U UO US hU hUO hUS
  have hPointScale := ((le_max_left ΛPoint ΛRead).trans (le_max_left _ _)).trans ha
  have hReadScale := ((le_max_right ΛPoint ΛRead).trans (le_max_left _ _)).trans ha
  have hWholeScale := ((le_max_left ΛWhole ((max M N) / lo)).trans (le_max_right _ _)).trans ha
  have hInnerScale : max M N ≤ lo * a := by
    have hx : (max M N) / lo ≤ a := ((le_max_right ΛWhole ((max M N) / lo)).trans (le_max_right _ _)).trans ha
    exact ((div_le_iff₀ hlo).mp hx).trans_eq (mul_comm a lo)
  rcases hWhole hWholeScale hRq hq O hOzero (fun k hk => (hModes k hk).1) (fun k hk => (hModes k hk).2) with hNormO | hPayO
  · have hModesRem (k : WaveVector) (hk : k ∈ O \ S) :
        4 * (lo * a) ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ 4 * (hi * a) := by
      simpa only [show 4 * (lo * a) = ρ * a by dsimp only [lo]; ring,
        show 4 * (hi * a) = R * a by dsimp only [hi]; ring] using hModes k (Finset.mem_sdiff.mp hk).1
    rcases hAlt ((le_max_left M N).trans hInnerScale) hRq hq (O \ S) hModesRem with hIn | ⟨j, z, hzL, hzR, hzLo, hzHi, hzScale, hzHit⟩
    · right
      right
      have ha₀ := zero_lt_one.trans_le (hΛ.trans ha)
      have hqreg : q ∈ Ico 0 T := ⟨hReset.1.trans hRq, hq⟩
      have hw := hu.smoothPeriodicSolenoidal_slice hqreg
      have hr := Real.sqrt_pos.mpr ha₀
      let cut (y : V) := (dilatedSpatialCutoff χ (Real.sqrt a) hr.ne' y).re
      have hReadU (f : Space → Space) (Z : Packet) (hZ : ∀ᵐ y ∂vol, Z y = h f y) :
          ∀ᵐ y ∂vol, Z y = complexAffineVelocity (cut y • (a⁻¹ • spatialTranspose F.toContinuousLinearMap
            (f (affinePosition a center F (chart y))))) := by
        filter_upwards [hZ] with y hy
        have hPos : affinePosition a center F (chart y) = center + a⁻¹ • chart y := by
          change a⁻¹ • chart y + center = _
          exact add_comm _ _
        rw [hy, hPos, spatialTranspose_identity]
        rfl
      have hWideU := hReadU w U hU
      have hWideO := hReadU (periodicTerminalAnnularVelocity O w) UO hUO
      have hWideS := hReadU v US hUS
      obtain ⟨_, hCutCell, hExt, hCapU⟩ := hRead hReadScale hr center corner F hDet hFrame hCell hw hCellE O hO
        (hNormO q ⟨hRq, le_rfl⟩) hGapLive U UO hWideU hWideO
      have hPrefix : ∀ τ ∈ Icc reset q, cellEnergy corner (fun x => u (x, τ)) ≤ E →
          ∀ X : Packet, (∀ᵐ y ∂vol, X y = h (fun x => u (x, τ)) y) →
            ‖rootFrequencyProjectedForce p hp hb X‖ ≤ cap := by
        intro τ hτ hEnergy X hX
        let f (x : Space) := u (x, τ)
        have hf := hu.smoothPeriodicSolenoidal_slice (show τ ∈ Ico 0 T from
          ⟨hReset.1.trans hτ.1, hτ.2.trans_lt hq⟩)
        let fO := periodicTerminalAnnularVelocity O f
        obtain ⟨XO, hXO₀⟩ := exists_periodicRootExpandingCutoff_packet χ hχ ha₀ center fO
          (smooth_periodicTerminalAnnularVelocity O f).continuous
        have hXO : ∀ᵐ y ∂vol, XO y = h fO y := hXO₀
        obtain ⟨_, _, _, hCapX⟩ := hRead hReadScale hr center corner F hDet hFrame hCell hf hEnergy O hO
          (hNormO τ hτ) hGapLive X XO (hReadU f X hX) (hReadU fO XO hXO)
        exact hCapX
      obtain ⟨i, hiRead⟩ := hPoint a hPointScale S hS hpS hw center hV hPointValue US hUS
      have hCutC : Continuous cut := Complex.continuous_re.comp (dilatedSpatialCutoff χ _ _).continuous
      have hCutBound (y : V) : |cut y| ≤ 1 := by
        simpa only [cut, dilatedSpatialCutoff_apply] using hχabs ((Real.sqrt a)⁻¹ • y)
      have hDebit := abs_re_inner_rootPointDetector_sub_le_guardDebit ha₀ center corner F hDet hFrame cut hCutC
        hCutBound hCutCell hw hSO hS hO p hp hb hpOne U UO US ((φ i).toLp 2 vol)
        (mem_annularEuclideanSolenoidalBand.mp (hφ i).1).1 hWideO hWideS
      have hC₁sq : C₁ ^ 2 = 3 * C ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      have hInterior : Real.sqrt (3 * C ^ 2 * (a * ∑ k ∈ O \ S, velocityModeEnergy w k)) ≤ ε := by
        rw [← hC₁sq]
        calc
          _ ≤ Real.sqrt (C₁ ^ 2 * b ^ 2) := Real.sqrt_le_sqrt
            (mul_le_mul_of_nonneg_left (hIn q ⟨hRq, le_rfl⟩) (sq_nonneg C₁))
          _ = C₁ * b := by rw [← mul_pow, Real.sqrt_sq (mul_nonneg hC₁.le (div_nonneg hε.le hC₁.le))]
          _ = ε := by dsimp only [b]; field_simp [hC₁.ne']
      have hNorm : ‖(φ i).toLp 2 vol‖ ≤ B :=
        (Finset.single_le_sum (fun j _ => norm_nonneg ((φ j).toLp 2 vol)) (Finset.mem_univ i)).trans
          (le_add_of_nonneg_left zero_le_one)
      have hLoss : |(⟪U, (φ i).toLp 2 vol⟫_ℂ).re - (⟪US, (φ i).toLp 2 vol⟫_ℂ).re| ≤ c / 4 := by
        refine hDebit.trans ((mul_le_mul (add_le_add hExt hInterior) hNorm (norm_nonneg _) (by positivity)).trans_eq ?_)
        change (ε + ε) * B = c / 4
        dsimp only [ε]
        field_simp [hB.ne']
        norm_num
      have hAbs := (le_abs_self _).trans (abs_abs_sub_abs_le_abs_sub
        (⟪US, (φ i).toLp 2 vol⟫_ℂ).re (⟪U, (φ i).toLp 2 vol⟫_ℂ).re)
      rw [abs_sub_comm (⟪US, (φ i).toLp 2 vol⟫_ℂ).re] at hAbs
      exact ⟨hCapU, hNormO, hPrefix, i, by linarith only [hiRead, hLoss, hAbs]⟩
    · right
      left
      have hjLo : lo * a ≤ periodicDyadicScale j := hzLo.trans_eq hzScale
      have hjLarge : N ≤ periodicDyadicScale j := ((le_max_right M N).trans hInnerScale).trans hjLo
      have hjOne : 1 ≤ periodicDyadicScale j := hM.trans (((le_max_left M N).trans hInnerScale).trans hjLo)
      have hResetS := (hSmall (periodicDyadicScale j) (periodicDyadicBandModes j) hjLarge
        (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)).trans_le (div_le_self (sq_nonneg δ) hjOne)
      have hHit : δ ^ 2 ≤ periodicDyadicScale j *
          ∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun x => u (x, z.right)) k :=
        le_of_eq (by simpa only [hzScale] using hzHit)
      obtain ⟨v, hvL, hvR, hvScale, hvHit, _, hvWidth⟩ := hu.exists_paid_annular_core_interval_of_small_reset_with_prefix
        hmean hν (periodicDyadicScale_pos j) hδ hReset.1 (hzL.trans z.leftLtRight).le (hzR.trans_lt hq)
        (periodicDyadicBandModes j) (periodicDyadicBandModes_zero_notMem j)
        (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le) (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
        base hResetS hHit
      have hvHi : v.scale ≤ R * a := by rw [hvScale, ← hzScale]; simpa only [show 4 * (hi * a) = R * a by dsimp only [hi]; ring] using hzHi
      exact ⟨j, v, hvL, hvR.trans hzR, hjLo.trans_eq hvScale.symm, hvHi, hvScale,
        by simpa only [hvScale] using hvHit, by simpa only [hvScale] using hvWidth⟩
  · exact Or.inl hPayO

#print axioms SolvesOn.exists_rootSolenoidalGuardedSignedRead_or_payment
#print axioms exists_periodicRootExpandingCutoff_packet

end NavierStokes
