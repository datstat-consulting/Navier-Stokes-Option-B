import RootFiniteProjectedVelocityCutoffBound
import RootBandRealPiecewiseEnergy

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Pointwise SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "timeVol" => (volume : Measure ℝ)
local notation "Packet" => AffinePacketVectorL2
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem continuousOn_closed_partition {X : Type*} [TopologicalSpace X]
    (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) {f : ℝ → X}
    (h : ∀ j < N, ContinuousOn f (Icc (τ j) (τ (j + 1)))) : ContinuousOn f (Icc (τ 0) (τ N)) := by
  have hh (k : ℕ) (hk : k ≤ N) : ContinuousOn f (Icc (τ 0) (τ k)) := by
    induction k with
    | zero => simpa only [Icc_self] using continuousOn_singleton f (τ 0)
    | succ k ih =>
        rw [← Icc_union_Icc_eq_Icc (hτ (Nat.zero_le k)) (hτ (Nat.le_succ k))]
        exact (ih ((Nat.le_succ k).trans hk)).union_of_isClosed
          (h k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)) isClosed_Icc isClosed_Icc
  exact hh N le_rfl

private theorem intervalIntegrable_integral_of_fixed_compact_support {a b : ℝ} (hab : a ≤ b)
    {K : Set Space} (hK : IsCompact K) {f : Spacetime → ℝ}
    (hf : ContinuousOn f (univ ×ˢ Icc a b))
    (hZero : ∀ t ∈ Icc a b, ∀ x ∉ K, f (x, t) = 0) :
    IntervalIntegrable (fun t => ∫ x, f (x, t)) timeVol a b := by
  have hSwap : ContinuousOn (Function.uncurry (fun (t : ℝ) (x : Space) => f (x, t))) (Icc a b ×ˢ univ) :=
    hf.comp (continuous_snd.prodMk continuous_fst).continuousOn (fun _ hz => ⟨mem_univ _, hz.1⟩)
  exact (continuousOn_integral_of_compact_support hK hSwap
    (fun t x ht hx => hZero t ht x hx)).intervalIntegrable_of_Icc hab

private theorem boundaryWork_eq_zero_at_cutoff_zero {χ : Space → ℝ} (F : ℝ → Space ≃L[ℝ] Space)
    (w v : Velocity) (p : Pressure) (ν γ : ℝ) (z : Spacetime) (hz : χ z.1 = 0) :
    affineCutoffBoundaryWork χ F w v p ν γ z = 0 := by
  change
    (2 * χ z.1 * fderiv ℝ χ z.1 (v z)) * affineOneFormEnergy (F z.2) (w z) +
      γ * ((2 * χ z.1 * fderiv ℝ χ z.1 (affineSharp (F z.2) (w z))) * p z) -
      ν * ∑ i : Fin 3, (2 * χ z.1 * fderiv ℝ χ z.1 ((F z.2).symm (basis i))) *
        dotVelocity (spatialTranspose (F z.2).symm.toContinuousLinearMap (w z))
          (spatialTranspose (F z.2).symm.toContinuousLinearMap (spatialFDeriv w z ((F z.2).symm (basis i)))) = 0
  simp [hz]

attribute [local irreducible] affinePhysicalLeray affineFrameInverseTranspose rootPacketRealProjection
  finiteRootVelocity rootBandRealVelocity negativeBesselSnapshot rootOrderThreeSignedAffineLedger

set_option maxHeartbeats 2700000 in
/-- Exact signed cutoff balances on the pieces of one projected finite
    mask telescope with the same owned force and the same recovered
    pressure. The boundary coefficient is evaluated on the entire strip. -/
theorem affineCutoffEnergy_le_of_piecewise_realAffineProjected_finiteRootVelocity
    {ν : ℝ} (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ) {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hχb : ∀ x, |χ x| ≤ 1)
    {d radius : ℝ} (hd : 0 ≤ d) (hχd : ∀ x, ‖fderiv ℝ χ x‖ ≤ d) (hRadius : 0 < radius)
    {ι : Type*} (I : Finset ι) (g : ι → V → ℝ)
    (hg : ∀ j, Measurable (g j)) (hg₁ : ∀ j ξ, |g j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hSym : ∀ ξ ∈ K, -ξ ∈ K)
    (hOff : ∀ j ∈ I, ∀ ξ ∉ K, g j ξ = 0)
    (mask : ℝ → ι → V × V → ℝ) (hm : ∀ t j, Measurable (mask t j))
    (hm₁ : ∀ t j z, |mask t j z| ≤ 1)
    (F : ℝ → Space ≃L[ℝ] Space) (F' : ℕ → ℝ → Space →L[ℝ] Space)
    (u residual ownedForce : ℝ → Packet) (du z₂ : ℕ → ℝ → Packet) (R : Velocity)
    {E B M L c : ℝ} (hE : 0 ≤ E) (hM : 0 ≤ M) (hL : 0 ≤ L) (hc : 0 < c)
    (hEll : ∀ t ∈ Icc (τ 0) (τ N), ∀ ξ : V,
      c * ‖ξ‖ ^ 2 ≤ ‖(affineEuclideanFrame (F t)).symm.toContinuousLinearMap.adjoint ξ‖ ^ 2) :
    let a := τ 0
    let b := τ N
    let Jj (j : ℕ) := Icc (τ j) (τ (j + 1))
    let μ := Measure.restrict timeVol (Ioc a b)
    let μj (j : ℕ) := Measure.restrict timeVol (Ioc (τ j) (τ (j + 1)))
    let cut := scaledCutoff radius χ
    let U (t : ℝ) := finiteRootVelocity I g hg hg₁ ψ hψ (mask t) (hm t) (hm₁ t) (u t)
    let D (t : ℝ) := affineFrameInverseTranspose (F t)
    let A (t : ℝ) := (D t).toContinuousLinearMap.adjoint.comp (D t).toContinuousLinearMap
    let W (t : ℝ) := rootPacketRealProjection (affinePhysicalLeray (D t) (U t))
    let w := rootBandRealVelocity K hK W
    let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
    (∀ j < N, ∀ t ∈ Jj j, HasDerivWithinAt W (du j t) (Jj j) t) →
    (∀ j < N, ContinuousOn (du j) (Jj j)) →
    (∀ j < N, ∀ t ∈ Jj j, HasDerivWithinAt (fun r => (F r).toContinuousLinearMap) (F' j t) (Jj j) t) →
    (∀ j < N, ContinuousOn (F' j) (Jj j)) →
    (∀ j < N, ∀ᵐ t ∂μj j, rootOrderThreeSignedAffineLedger ν (F t) (F' j t) (W t) (du j t) (z₂ j t) (residual t)) →
    (∀ᵐ t ∂μ, neg (ownedForce t) = residual t) →
    (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, cut (chart x) ≠ 0 →
      rootPacketRealProjection (ownedForce t) x = complexAffineVelocity (R (chart x, t))) →
    (∀ᵐ t ∂μ, ‖W t‖ ≤ E) →
    ((∫ t, (∫ ξ, ‖radialFourierGradient (W t) ξ‖ ^ 2) ∂μ) ≤ B) →
    (∀ᵐ t ∂μ, ‖(F t).symm.toContinuousLinearMap‖ ≤ M) →
    (∀ᵐ t ∂μ, ‖A t‖ ≤ L) →
    affineCutoffEnergy cut F w b +
      ν * (∫ t in a..b, ∫ x, cut x ^ 2 * affineOneFormDissipation (F t) w (x, t)) ≤
      affineCutoffEnergy cut F w a +
        (∫ t in a..b, ∫ x, cut x ^ 2 * dotVelocity (affineSharp (F t) (w (x, t))) (R (x, t))) +
        (2 * (radius⁻¹ * d)) * affineCutoffBoundaryCoefficientOfRadialGradient ν E B M L c a b := by
  intro a b Jj μ μj cut U D A W w neg hdu hduc hF hF' hLedger hOwned hOwnedRead hEnergy hGrad hInvBound hA
  let J := Icc a b
  have hab : a ≤ b := hτ (Nat.zero_le N)
  have hSub (j : ℕ) (hj : j < N) : Jj j ⊆ J := Icc_subset_Icc (hτ (Nat.zero_le j)) (hτ hj)
  have hμsub (j : ℕ) (hj : j < N) : μj j ≤ μ :=
    Measure.restrict_mono (Ioc_subset_Ioc (hτ (Nat.zero_le j)) (hτ hj)) le_rfl
  have hTime : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := timeVol) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have hInv : ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J :=
    continuousOn_closed_partition τ hτ N (fun j hj t ht => (affineFrame_symm_hasDerivWithinAt (hF j hj t ht)).continuousWithinAt)
  have hW : ContinuousOn W J :=
    continuousOn_closed_partition τ hτ N (fun j hj t ht => (hdu j hj t ht).continuousWithinAt)
  have hSharp : ContinuousOn (fun t => affineSharp (F t)) J :=
    hInv.clm_comp (spatialTranspose.continuous.comp_continuousOn hInv)
  have hAc : ContinuousOn A J := (complexAffineOperator.continuous.comp_continuousOn hSharp).congr
    (fun t _ => affineFramePressureMetric_eq_complexAffineOperator (F t))
  obtain ⟨_, _, hBand, _⟩ := exists_orderTwo_realAffineProjected_finiteRootVelocity
    I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F u
  have hWBand (t : ℝ) : W t ∈ packetFourierBand K := (hBand t).1
  obtain ⟨S, _, hS⟩ := exists_continuous_rootSelfConvectionStress_of_band hK hW (fun t _ => hWBand t) hAc
  obtain ⟨P, p, hP, _, _, hp, _, _, hpRead, _⟩ :=
    exists_continuous_rootSelfConvectionPressure_on_strip hK hc F W S hInv hW (fun t _ => hWBand t) hS hEll
  have hCut : ContDiff ℝ ∞ cut := hχ.comp (radius⁻¹ • ContinuousLinearMap.id ℝ Space).contDiff
  have hCutc : HasCompactSupport cut := hasCompactSupport_scaledCutoff hχc hRadius
  obtain ⟨hws, hwGrad, _, _⟩ :=
    rootBandRealVelocity_spatialJets_on_strip hK W hW (fun t _ => hWBand t) F hInv
  let v : Velocity := fun z => affineSharp (F z.2) (w z)
  have hSharpS : ContinuousOn (fun z : Spacetime => affineSharp (F z.2)) (univ ×ˢ J) :=
    hSharp.comp continuous_snd.continuousOn (fun _ hz => hz.2)
  have hv : ContinuousOn v (univ ×ˢ J) := hSharpS.clm_apply hws
  have hCutOn : ContinuousOn (fun z : Spacetime => cut z.1 ^ 2) (univ ×ˢ J) :=
    ((hCut.continuous.comp continuous_fst).pow 2).continuousOn
  let diss (t : ℝ) := ∫ x, cut x ^ 2 * affineOneFormDissipation (F t) w (x, t)
  let work (R₁ : Velocity) (t : ℝ) := ∫ x, cut x ^ 2 * dotVelocity (v (x, t)) (R₁ (x, t))
  let flux (p₁ : Pressure) (t : ℝ) := ∫ x, affineCutoffBoundaryWork cut F w v p₁ ν 1 (x, t)
  have hDiss : IntervalIntegrable diss timeVol a b := by
    have hInvS : ContinuousOn (fun z : Spacetime => (F z.2).symm.toContinuousLinearMap) (univ ×ˢ J) :=
      hInv.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    have hDir (i : Fin 3) : ContinuousOn (fun z : Spacetime =>
        spatialTranspose (F z.2).symm.toContinuousLinearMap (spatialFDeriv w z ((F z.2).symm (basis i)))) (univ ×ˢ J) :=
      (spatialTranspose.continuous.comp_continuousOn hInvS).clm_apply
        (hwGrad.clm_apply (hInvS.clm_apply continuousOn_const))
    have hDissOn : ContinuousOn (fun z : Spacetime => cut z.1 ^ 2 * affineOneFormDissipation (F z.2) w z)
        (univ ×ˢ J) := hCutOn.mul (continuousOn_finset_sum _ fun i _ =>
          smooth_squaredSpeed.continuous.comp_continuousOn (hDir i))
    exact intervalIntegrable_integral_of_fixed_compact_support hab hCutc hDissOn (fun t ht x hx => by
      simp [image_eq_zero_of_notMem_tsupport hx])
  have hFluxI : IntervalIntegrable (flux p) timeVol a b :=
    intervalIntegrable_integral_of_fixed_compact_support hab hCutc
      (continuousOn_affineCutoffBoundaryWork hCut hInv hws hwGrad hv hp)
      (fun t _ x hx => boundaryWork_eq_zero_at_cutoff_zero F w v p ν 1 (x, t) (image_eq_zero_of_notMem_tsupport hx))
  have hChart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hChartInv : MeasurePreserving (chart.symm : Space → V) volume vol :=
    hChart.symm chart.toHomeomorph.toMeasurableEquiv
  have hPair (j : ℕ) (hj : j < N) : IntervalIntegrable (work R) timeVol (τ j) (τ (j + 1)) ∧
      affineCutoffEnergy cut F w (τ (j + 1)) + ν * (∫ t in τ j..τ (j + 1), diss t) =
        affineCutoffEnergy cut F w (τ j) + (∫ t in τ j..τ (j + 1), work R t) +
          ∫ t in τ j..τ (j + 1), flux p t := by
    have hle := hτ (Nat.le_succ j)
    rcases lt_or_eq_of_le hle with hlt | hSame
    swap
    · simp [hSame]
    have hTimej : ∀ᵐ t ∂μj j, t ∈ Jj j :=
      (ae_restrict_mem (μ := timeVol) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
    obtain ⟨force, S₀, P₀, p₀, hFBand, hForce, _, hS₀, hP₀, _, hp₀Read, hR₀, _, hBalance⟩ :=
      exists_affineCutoffEnergy_pressure_of_realAffineProjected_finiteRootVelocity hlt hCut hCutc
        I g hg hg₁ ψ hψ hK hSym hOff mask hm hm₁ F (F' j) u (du j) (z₂ j) residual hc
        (fun t ht => hEll t (hSub j hj ht)) (hdu j hj) (hduc j hj) (hF j hj) (hF' j hj) (hLedger j hj)
    let Lset := K ∪ (K + K)
    let hLc := hK.union (hK.add hK)
    let R₀ := rootBandRealVelocity Lset hLc force
    have hPressureEq : ∀ᵐ t ∂μj j, ∀ᵐ x ∂(volume : Measure Space), p₀ (x, t) = p (x, t) := by
      filter_upwards [hTimej] with t ht
      have ht' := hSub j hj ht
      have hSunique : S₀ t = S t := Lp.ext ((hS₀ t ht).symm.trans (hS t ht'))
      have hPunique : P₀ t = P t := by rw [hP₀ t ht, hP t ht', hSunique]
      have hEqV : ∀ᵐ x ∂vol, p₀ (chart x, t) = p (chart x, t) := by
        filter_upwards [hp₀Read t ht, hpRead t ht'] with x hx₀ hx
        rw [hx₀, hx, hPunique]
      exact (hChartInv.quasiMeasurePreserving.ae hEqV).mono fun x hx => by
        simpa only [chart.apply_symm_apply] using hx
    have hOwnj := hOwned.filter_mono (ae_mono (hμsub j hj))
    have hReadj := hOwnedRead.filter_mono (ae_mono (hμsub j hj))
    have hWorkEq : work R₀ =ᵐ[μj j] work R := by
      filter_upwards [hTimej, hForce, hOwnj, hReadj] with t ht hf ho hr
      have he := negativeBesselSnapshot_injective 3 (by norm_num) (hf.trans ho.symm)
      have hRead : ∀ᵐ x ∂vol, rootPacketRealProjection (ownedForce t) x = complexAffineVelocity (R₀ (chart x, t)) := by
        unfold R₀ rootBandRealVelocity
        rw [← he]
        exact ae_rootPacketRealProjection_eq_rootBandRealEvaluation hLc (hFBand t ht)
      apply integral_congr_ae
      filter_upwards [hChartInv.quasiMeasurePreserving.ae hRead, hChartInv.quasiMeasurePreserving.ae hr] with x h₀ h₁
      rw [chart.apply_symm_apply] at h₀ h₁
      by_cases hx : cut x = 0
      · simp [hx]
      have hR := congrArg complexPacketRealVelocity (h₀.symm.trans (h₁ hx))
      have hReal (z : Space) : complexPacketRealVelocity (complexAffineVelocity z) = z :=
        funext fun i => Complex.ofReal_re (z i)
      rw [hReal, hReal] at hR
      rw [hR]
    have hWork₀ : IntervalIntegrable (work R₀) timeVol (τ j) (τ (j + 1)) := by
      have hSubS : (univ : Set Space) ×ˢ Jj j ⊆ univ ×ˢ J :=
        fun _ hz => ⟨hz.1, hSub j hj hz.2⟩
      have hCont : ContinuousOn (fun z : Spacetime => cut z.1 ^ 2 * dotVelocity (v z) (R₀ z)) (univ ×ˢ Jj j) :=
        (hCutOn.mono hSubS).mul (continuousOn_finset_sum _ fun i _ =>
          ((continuous_apply i).comp_continuousOn (hv.mono hSubS)).mul ((continuous_apply i).comp_continuousOn hR₀))
      exact intervalIntegrable_integral_of_fixed_compact_support hle hCutc hCont (fun _ _ x hx => by
        simp [image_eq_zero_of_notMem_tsupport hx])
    have hWorkI : IntervalIntegrable (work R) timeVol (τ j) (τ (j + 1)) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).2
        (((intervalIntegrable_iff_integrableOn_Ioc_of_le hle).1 hWork₀).congr hWorkEq)
    have hWorkInt : (∫ t in τ j..τ (j + 1), work R₀ t) = ∫ t in τ j..τ (j + 1), work R t := by
      simp only [intervalIntegral.integral_of_le hle]
      exact integral_congr_ae hWorkEq
    have hFluxInt : (∫ t in τ j..τ (j + 1), flux p₀ t) = ∫ t in τ j..τ (j + 1), flux p t := by
      simp only [intervalIntegral.integral_of_le hle]
      apply integral_congr_ae
      filter_upwards [hPressureEq] with t ht
      apply integral_congr_ae
      exact ht.mono fun x hx => affineCutoffBoundaryWork_congr_pressure cut F w v ν 1 hx
    change affineCutoffEnergy cut F w (τ (j + 1)) + ν * (∫ t in τ j..τ (j + 1), diss t) =
      affineCutoffEnergy cut F w (τ j) + (∫ t in τ j..τ (j + 1), work R₀ t) +
        ∫ t in τ j..τ (j + 1), flux p₀ t at hBalance
    rw [hWorkInt, hFluxInt] at hBalance
    exact ⟨hWorkI, hBalance⟩
  have hWorkPrefix (k : ℕ) (hk : k ≤ N) : IntervalIntegrable (work R) timeVol (τ 0) (τ k) := by
    induction k with
    | zero => simp
    | succ k ih =>
        exact (ih ((Nat.le_succ k).trans hk)).trans (hPair k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)).1
  have hBalance := affineCutoffEnergy_balance_of_finite_time_partition
    (χ := cut) (F := F) (W := w) (v := v) (R := R) (p := p) (ν := ν) (γ := 1)
    τ hτ N hDiss (hWorkPrefix N le_rfl) hFluxI (fun j hj => (hPair j hj).2)
  have hBound := affineCutoffBoundaryWork_interval_le_of_radialGradient_budget_of_continuousOn
    (ν := ν) hab hχ hχb hd hχd hRadius hK W hW hWBand F hInv hE hM hL hc
    S P p hp hEll hP hpRead (Eventually.of_forall fun t => (hBand t).2.1)
    hEnergy hGrad hInvBound hA (hTime.mono hS)
  change |∫ t in a..b, flux p t| ≤ _ at hBound
  change affineCutoffEnergy cut F w b + ν * (∫ t in a..b, diss t) ≤
    affineCutoffEnergy cut F w a + (∫ t in a..b, work R t) + _
  rw [hBalance]
  exact add_le_add_right ((le_abs_self _).trans hBound) _

#print axioms affineCutoffEnergy_le_of_piecewise_realAffineProjected_finiteRootVelocity

end NavierStokes
