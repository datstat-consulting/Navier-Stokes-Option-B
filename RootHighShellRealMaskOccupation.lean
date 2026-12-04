import RootHighShellMaskUpdate
import RootHighShellRealMaskWeakTransfer

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

set_option maxHeartbeats 1200000 in
/-- Uniform occupation of the relative shells gives a geometric energy
    cap for the added finite mask. As the first added shell recedes, the
    signed increment of the two real root fields vanishes in fixed tests. -/
theorem exists_finiteRootMaskRealFields_and_tendsto_highShell_weakIncrement
    {X ι : Type*} [MeasurableSpace X] [DecidableEq ι] {μ : Measure X} [IsFiniteMeasure μ]
    (scale : ℕ → ℝ) (root high : ℕ → ℕ) {R E : ℝ} {M C : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hroot : ∀ n, FutureMinimum scale (root n))
    (hM : ∀ n k, shellOccupation scale R (root n) k ≤ M) (hE : 0 ≤ E)
    (hhighlim : Tendsto high atTop atTop)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (hHigh : ∀ n j, j ∈ J n → R ^ high n * scale (root n) ≤ scale j)
    (shell : ℕ → ℕ × Fin C → ι) (tube : ℕ → X → ℕ × Fin C → Set (V × V))
    (outer : ℕ → Finset ι)
    (hTube : ∀ n t i, i ∈ J n ×ˢ Finset.univ → MeasurableSet (tube n t i))
    (hI : ∀ n i, i ∈ J n ×ˢ Finset.univ → shell n i ∈ outer n)
    (p : ℕ → ι → V → ℝ) (hp : ∀ n j, Measurable (p n j)) (hp₁ : ∀ n j ξ, |p n j ξ| ≤ 1)
    (hpartition : ∀ n ξ, ∑ j ∈ outer n, p n j ξ ^ 2 ≤ 1)
    (ψ : ℕ → ι → 𝓢(V, ℂ)) (hψ : ∀ n j, (∫⁻ y : V, ‖ψ n j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ℕ → X → ι → V × V → ℝ)
    (ha : ∀ n t j, Measurable (a n t j)) (ha₁ : ∀ n t j z, |a n t j z| ≤ 1)
    (hb : ∀ n t j, Measurable (b n t j)) (hb₁ : ∀ n t j z, |b n t j z| ≤ 1)
    (ha₀ : ∀ n t j z, 0 ≤ a n t j z) (hab : ∀ n t j z, a n t j z ≤ b n t j z)
    (hajoint : ∀ n j, j ∈ outer n → Measurable (fun z : X × (V × V) => a n z.1 j z.2))
    (hbjoint : ∀ n j, j ∈ outer n → Measurable (fun z : X × (V × V) => b n z.1 j z.2))
    (hcover : ∀ n, ∀ᵐ t ∂μ, ∀ j ∈ outer n, ∀ᵐ z ∂phaseVolume, b n t j z - a n t j z ≤
      ∑ i ∈ (J n ×ˢ Finset.univ).filter (fun i => shell n i = j),
        (tube n t i).indicator (fun _ => (1 : ℝ)) z)
    (band : ℕ → Set V) (hbandCompact : ∀ n, IsCompact (band n))
    (hband : ∀ n j, j ∈ outer n → ∀ ξ ∉ band n, p n j ξ = 0)
    (u : ℕ → X → Packet) (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    (hbudget : ∀ n, ∀ᵐ t ∂μ, ∀ i ∈ J n ×ˢ Finset.univ,
      (∫ η in tube n t i, ‖rootVelocityPacketAnalysis (p n (shell n i)) (hp n (shell n i))
        (hp₁ n (shell n i)) (ψ n (shell n i)) (hψ n (shell n i)) (u n t) η‖ ^ 2 ∂phaseVolume) ≤
        E * (scale (root n) / scale i.1))
    {E_W : ℝ}
    (linear : ℕ → Lp Space 2 (μ.prod vol) →L[ℝ] ℝ) {L : ℝ} (hlinear : ∀ n, ‖linear n‖ ≤ L)
    (coeff : ℕ → X × V → Fin 3 → Fin 3 → ℝ)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (fun q => coeff n q i j) (μ.prod vol))
    {D : ℝ} (hD : 0 ≤ D) (hbound : ∀ n i j, ∀ᵐ q ∂(μ.prod vol), |coeff n q i j| ≤ D) :
    let W := fun n t => finiteRootVelocity (outer n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n)
      (a n t) (ha n t) (ha₁ n t) (u n t)
    let U := fun n t => finiteRootVelocity (outer n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n)
      (b n t) (hb n t) (hb₁ n t) (u n t)
    let cap := fun n => (C : ℝ) * E * (((M : ℝ) / (1 - R⁻¹)) * (R⁻¹) ^ high n)
    (∀ n, ∀ᵐ t ∂μ, ‖W n t‖ ^ 2 ≤ E_W) →
    (∀ n, ∀ᵐ t ∂μ, ‖U n t - W n t‖ ^ 2 ≤ cap n) ∧
    ∃ w z : ℕ → Lp Space 2 (μ.prod vol),
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, w n (t, x) = complexPacketRealVelocity (W n t x)) ∧
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, (w n + z n) (t, x) = complexPacketRealVelocity (U n t x)) ∧
      Tendsto (fun n => maskedMomentumResidualIncrement (linear n).toAddMonoidHom
        (localConvectionAddHom (coeff n) (hcoeff n) (hbound n)) (w n) (z n)) atTop (𝓝 0) := by
  intro W U cap hWenergy
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hinv₀ : 0 ≤ R⁻¹ := inv_nonneg.mpr hRpos.le
  have hinv : R⁻¹ < 1 := (inv_lt_one₀ hRpos).mpr hR
  have hfactor : 0 ≤ (C : ℝ) * E * ((M : ℝ) / (1 - R⁻¹)) :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg C) hE) (div_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hinv.le))
  have hcap₀ (n : ℕ) : 0 ≤ cap n := by
    dsimp only [cap]
    rw [← mul_assoc]
    exact mul_nonneg hfactor (pow_nonneg hinv₀ _)
  have hcaplim : Tendsto cap atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hinv₀ hinv).comp hhighlim
    simpa only [cap, Function.comp_apply, mul_assoc, mul_zero] using
      hpow.const_mul ((C : ℝ) * E * ((M : ℝ) / (1 - R⁻¹)))
  have hZenergy (n : ℕ) : ∀ᵐ t ∂μ, ‖U n t - W n t‖ ^ 2 ≤ cap n := by
    filter_upwards [hcover n, hbudget n] with t htCover htBudget
    exact norm_sq_finiteRootVelocity_sub_le_highShellOccupation (M := M) (K := high n)
      hscale hR hpos (hroot n) (hM n) hE (outer n) (J n) (hJ n) (hHigh n) (shell n) (tube n t)
      (hTube n t) (hI n) (p n) (hp n) (hp₁ n) (hpartition n) (ψ n) (hψ n)
      (a n t) (b n t) (ha n t) (ha₁ n t) (hb n t) (hb₁ n t) (ha₀ n t) (hab n t) htCover (u n t) htBudget
  exact ⟨hZenergy, exists_finiteRootMaskRealFields_and_tendsto_weakIncrement (μ := μ)
    outer p hp hp₁ ψ hψ a b ha ha₁ hb hb₁ hajoint hbjoint band hbandCompact hband u hu cap hcap₀ hcaplim
    linear hlinear coeff hcoeff hD hbound hWenergy hZenergy⟩

end NavierStokes
