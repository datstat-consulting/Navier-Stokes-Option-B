import PeriodicAffineOwnedRootPayment
import PeriodicAffineMovingUniformHorizon

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 12000000 in
/-- A charged continuum affine trace pays at the root wavelength when
    its moving test has a uniform pointwise energy bound. -/
theorem SolvesOn.exists_uniform_affineOwnedSource_root_dissipation
    {T ν r duration θ R E L K d : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hK : 0 ≤ K) (hd : 0 < d) :
    ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ), horizon < T →
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        (∀ t ∈ Icc 0 duration, affineResidualTestEnergy E R (Ψ t) ≤ K ^ 2) →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        2 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      ν * d ≤ a * K *
        (dissipationMeasure T ν 0 u (Ioc (physicalTime scale r t₀) (physicalTime scale r t₁))).toReal := by
  obtain ⟨Λcut, hΛcut, hcut⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon
    (R := R) (r := 0) (s := duration) hν hmean hr hduration hθ₁ hθ₂ hE hL (show 0 < d / 2 by linarith)
  let Λ := max Λcut (2 * R + 1)
  have hΛ : 1 ≤ Λ := hΛcut.trans (le_max_left _ _)
  refine ⟨Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hstage⟩ := hcut horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M
  have hcutScale : Λcut ≤ a := (le_max_left Λcut (2 * R + 1)).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have hlarge : 2 * R < a := by
    have h := (le_max_right Λcut (2 * R + 1)).trans hscale
    linarith
  have hM : 1 ≤ M := Real.one_le_rpow ha (by linarith)
  have hMscale : M ≤ a := (Real.rpow_le_rpow_of_exponent_le ha (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one a)
  obtain ⟨hreset, happrox⟩ := hstage scale hcutScale
  refine ⟨hreset, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom henergy t₀ ht₀ t₁ ht₁ htt hcross
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  obtain ⟨Ksupport, hKsupport, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have herror₀ := happrox r hclock center e hflow hframe Ψ Ksupport hKsupport hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t₀ ht₀
  have herror₁ := happrox r hclock center e hflow hframe Ψ Ksupport hKsupport hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t₁ ht₁
  let f := parabolicAffineMovingLowSourceTrace scale r M u center e Ψ
  let g := parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ
  have hclockT : MapsTo (physicalTime scale r) (Icc 0 duration) (Ico 0 T) :=
    fun q hq => ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  have hf : ContinuousOn f (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hduration scale center e hclockT hc he
      Ψ Ksupport hKsupport hsmooth hsupp hΨ hDΨ
  have hg : ContinuousOn g (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S scale center e hclockT hc he
      Ψ Ksupport hKsupport hsupp hΨ hDΨ
  have hsub₀ : Icc 0 t₀ ⊆ Icc 0 duration := Icc_subset_Icc_right ht₀.2
  have hsub₁ : Icc t₀ t₁ ⊆ Icc 0 duration := fun q hq => ⟨ht₀.1.trans hq.1, hq.2.trans ht₁.2⟩
  have hf₀ : IntervalIntegrable f volume 0 t₀ := (hf.mono hsub₀).intervalIntegrable_of_Icc ht₀.1
  have hf₁ : IntervalIntegrable f volume t₀ t₁ := (hf.mono hsub₁).intervalIntegrable_of_Icc htt.le
  have hg₀ : IntervalIntegrable g volume 0 t₀ := (hg.mono hsub₀).intervalIntegrable_of_Icc ht₀.1
  have hg₁ : IntervalIntegrable g volume t₀ t₁ := (hg.mono hsub₁).intervalIntegrable_of_Icc htt.le
  have hfadd := intervalIntegral.integral_add_adjacent_intervals hf₀ hf₁
  have hgadd := intervalIntegral.integral_add_adjacent_intervals hg₀ hg₁
  let F₀ := ∫ τ in (0 : ℝ)..t₀, f τ
  let F₁ := ∫ τ in (0 : ℝ)..t₁, f τ
  let F := ∫ τ in t₀..t₁, f τ
  let G₀ := ∫ τ in (0 : ℝ)..t₀, g τ
  let G₁ := ∫ τ in (0 : ℝ)..t₁, g τ
  let G := ∫ τ in t₀..t₁, g τ
  have heq : F - G = (F₁ - G₁) - (F₀ - G₀) := by
    change F₀ + F = F₁ at hfadd
    change G₀ + G = G₁ at hgadd
    linarith
  have herror : |F - G| ≤ d := by
    rw [heq]
    have htri := abs_sub (F₁ - G₁) (F₀ - G₀)
    change |F₀ - G₀| ≤ d / 2 at herror₀
    change |F₁ - G₁| ≤ d / 2 at herror₁
    linarith
  have htriangle : |F| ≤ |F - G| + |G| := by
    calc
      |F| = |(F - G) + G| := by congr 1 <;> ring
      _ ≤ _ := abs_add_le _ _
  have hfourier : d ≤ |G| := by
    change 2 * d < |F| at hcross
    linarith
  exact hu.affineOwnedFourierTrace_root_dissipation hν scale ha hM hMscale hE hR hlarge hduration hK
    S hS center e Ψ hclockT hc he hframe hdet geom henergy ht₀ ht₁ htt hfourier

end NavierStokes
