import PeriodicAffineOwnedPowerParents
import PeriodicAffineMovingUniformHorizon

open Filter MeasureTheory Set
open scoped InnerProductSpace Classical

namespace NavierStokes

set_option maxHeartbeats 15000000 in
/-- The continuum affine trace on a subinterval has a localized
    gradient-energy payment or a preassigned bounded strict parent. -/
theorem SolvesOn.exists_uniform_affineOwnedSource_powerParent_or_payment
    {T ν r duration θ R E L budget d C : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hduration : 0 ≤ duration)
    (hθ₁ : (1 / 2 : ℝ) < θ) (hθ₂ : θ < 4 / 5)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hL : 0 ≤ L) (hbudget : 0 ≤ budget) (hd : 0 < d) (hC : 2 ≤ C) :
    ∃ level > (0 : ℝ), ∃ Λ ≥ (1 : ℝ), ∀ (horizon : ℝ) (hh : horizon < T),
      ∃ S : Finset WaveVector, (0 : WaveVector) ∉ S ∧
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      let a : ℝ := scale
      let M := a ^ θ
      let cutoff := C * a * Real.sqrt a
      let floor := RecurrentBlockBandExit.heatInputFloor a
      let bound := 1 + 2 * Real.sqrt budget
      a * highVelocityEnergy (fun x => u (x, r)) M ≤ d / 2 ∧
      ∃ J : Finset OwnershipSpatialSourceIndex, ∃ events : Finset FloorTaylorEvent,
        (∀ x ∈ events, r < x.2 ∧ ∀ n ∈ ownershipInputClusterModes x.1, floor ≤ frequencyMagnitude n) ∧
      ∀ (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space)
        (hclock : MapsTo (physicalTime scale r) (Icc 0 duration) (Icc 0 horizon)),
        SolvesAffineChartOn (fun t => periodicLowFrequencyVelocity M
          (fun x => u (x, physicalTime scale r t))) (a⁻¹ ^ 2) center e (Icc 0 duration) →
        (∀ t ∈ Icc 0 duration, ‖(e t).toContinuousLinearMap‖ ≤ E ∧
          ‖(e t).symm.toContinuousLinearMap‖ ≤ E) →
        (∀ t ∈ Icc 0 duration, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
        MovingAffineTestGeometry duration R L e Ψ →
        MovingAffineIntegratedEnergy duration E R budget Ψ →
      ∀ t₀ ∈ Icc 0 duration, ∀ t₁ ∈ Icc 0 duration, t₀ < t₁ →
        3 * d < |∫ τ in t₀..t₁, parabolicAffineMovingLowSourceTrace scale r M u center e Ψ τ| →
      d ^ 2 * (C * Real.sqrt a) ≤ 2 * budget *
        ∫ q in Ioc (physicalTime scale r t₀) (physicalTime scale r t₁),
          (cellIntegral 0 (gradientSquared (fun x => u (x, q)))) ^ 2 ∨
      ∃ P : Finset OwnershipInteractionPacketIndex,
        (∀ z ∈ P, z.2 ∈ J ∧
          (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S.filter (fun k => frequencyMagnitude k < cutoff)).Nonempty ∧
          (ownershipInputPacketAboveFloor floor z.2.1 ∨ ownershipInputPacketAboveFloor floor z.2.2)) ∧
        ((d / 2) / (2 * bound)) ^ 2 ≤
          affineBundleChargeSq hu (physicalTime scale r t₀) (physicalTime scale r t₁) P ∧
      ∃ second : Bool, ∃ Q ⊆ P,
        ((d / 2) / (2 * bound)) ^ 2 / 2 ≤
          affineBundleChargeSq hu (physicalTime scale r t₀) (physicalTime scale r t₁) Q ∧
      ∃ x ∈ events, x.1 = Q.image (fun z => if second then z.2.2 else z.2.1) ∧
        AffineStrictParentAtLevel hu r (physicalTime scale r t₁) level x ∧
        ∀ n ∈ ownershipInputClusterModes x.1, frequencyMagnitude n ≤ 4 * cutoff := by
  obtain ⟨Λcut, hΛcut, hcut⟩ := hu.exists_recurrent_affineMoving_cutoff_uniform_horizon
    (R := R) (r := 0) (s := duration) hν hmean hr hduration hθ₁ hθ₂ hE hL (show 0 < d / 2 by linarith)
  obtain ⟨level, hlevel, Λpower, hΛpower, hpower⟩ :=
    hu.exists_uniform_affineOwnedPower_parent_or_payment hν hr hduration hE hR hbudget hd hC
  let Λ := max Λcut Λpower
  have hΛ : 1 ≤ Λ := hΛcut.trans (le_max_left _ _)
  refine ⟨level, hlevel, Λ, hΛ, ?_⟩
  intro horizon hh
  obtain ⟨S, hS, hstage⟩ := hcut horizon hh
  refine ⟨S, hS, ?_⟩
  intro scale hscale a M cutoff floor bound
  have hcutScale : Λcut ≤ a := (le_max_left Λcut Λpower).trans hscale
  have hpowerScale : Λpower ≤ a := (le_max_right Λcut Λpower).trans hscale
  have ha : 1 ≤ a := hΛ.trans hscale
  have hM : 1 ≤ M := Real.one_le_rpow ha (by linarith)
  have hMscale : M ≤ a := (Real.rpow_le_rpow_of_exponent_le ha (by linarith : θ ≤ 1)).trans_eq (Real.rpow_one a)
  have hsqrt : Real.sqrt a ≤ M := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ha (by linarith)
  have hfloorM : 4 * floor ≤ M := by
    have hsqrt0 := Real.sqrt_nonneg a
    dsimp only [floor, RecurrentBlockBandExit.heatInputFloor]
    linarith
  obtain ⟨hreset, happrox⟩ := hstage scale hcutScale
  refine ⟨hreset, ?_⟩
  obtain ⟨J, events, hevents, hparents⟩ := hpower horizon hh scale hpowerScale M hM hMscale hfloorM S hS
  refine ⟨J, events, hevents, ?_⟩
  intro center e Ψ hclock hflow hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hcross
  have hc : ContinuousOn center (Icc 0 duration) := fun q hq => (hflow q hq).1.continuousWithinAt
  have he : ContinuousOn (fun q => (e q).toContinuousLinearMap) (Icc 0 duration) :=
    fun q hq => (hflow q hq).2.continuousWithinAt
  obtain ⟨K, hK, hsmooth, hsupp, hΨ, hDΨ⟩ := geom.support
  have herror₀ := happrox r hclock center e hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t₀ ht₀
  have herror₁ := happrox r hclock center e hflow hframe Ψ K hK hsmooth hsupp hΨ hDΨ
    geom.core geom.testBound t₁ ht₁
  let f := parabolicAffineMovingLowSourceTrace scale r M u center e Ψ
  let g := parabolicAffineMovingLowFourierTrace S scale r M u center e Ψ
  have hclockT : MapsTo (physicalTime scale r) (Icc 0 duration) (Ico 0 T) :=
    fun q hq => ⟨(hclock hq).1, (hclock hq).2.trans_lt hh⟩
  have hf : ContinuousOn f (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowSourceTrace hν.le hM hduration scale center e hclockT hc he
      Ψ K hK hsmooth hsupp hΨ hDΨ
  have hg : ContinuousOn g (Icc 0 duration) :=
    hu.continuousOn_parabolicAffineMovingLowFourierTrace hν.le hM hduration S scale center e hclockT hc he
      Ψ K hK hsupp hΨ hDΨ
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
  have hfourier : 2 * d < |G| := by
    change 3 * d < |F| at hcross
    linarith
  exact hparents center e Ψ hclock hc he hframe hdet geom energy t₀ ht₀ t₁ ht₁ htt hfourier

end NavierStokes
