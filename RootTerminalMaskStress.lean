import RootChannelMaskIncrementTube
import RootTerminalStressDivergence

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "Stress" => Lp ComplexPressureStress 2 vol
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- The total added tube mass bounds the squared velocity norm of the
    actual finite mask increment. -/
theorem norm_sq_finiteRootVelocity_sub_le_addedTubes
    {ι κ : Type*} [DecidableEq ι]
    (I : Finset ι) (J : Finset κ) (shell : κ → ι) (tube : κ → Set (V × V))
    (hTube : ∀ i ∈ J, MeasurableSet (tube i)) (hI : ∀ i ∈ J, shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z) (hab : ∀ j z, a j z ≤ b j z)
    (hcover : ∀ j ∈ I, ∀ᵐ z ∂phaseVolume,
      b j z - a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (tube i).indicator (fun _ => (1 : ℝ)) z)
    (u : Packet) :
    let Z := finiteRootVelocity I p hp hp₁ ψ hψ b hb hb₁ u - finiteRootVelocity I p hp hp₁ ψ hψ a ha ha₁ u
    ‖Z‖ ^ 2 ≤ ∑ i ∈ J, ∫ η in tube i,
      ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hp₁ (shell i))
        (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2 ∂phaseVolume := by
  intro Z
  have h := (weighted_fourier_finiteRootVelocity_sub_le_addedTubes I J shell tube hTube hI p hp hp₁
    hpartition ψ hψ a b ha ha₁ hb hb₁ ha₀ hab hcover u (fun _ => 1) measurable_const
    (fun _ => zero_le_one) (fun _ => 1) (fun _ _ => zero_le_one) (fun _ _ _ _ => le_rfl)).2
  change (∫ ξ : V, ‖(1 : ℂ) • (𝓕 Z : Packet) ξ‖ ^ 2) ≤ _ at h
  simpa only [one_smul, one_pow, one_mul, integral_sq_norm_lp_eq, Lp.norm_fourier_eq] using h

set_option maxHeartbeats 1050000 in
/-- Added-tube mass tending to zero at the reciprocal terminal scale gives
    strong order-minus-one convergence of the projected quadratic stress
    change between the two exact finite root masks. -/
theorem exists_terminalRootMaskStressDivergence_one_tendsto_zero
    {T ι κ : Type*} [MeasurableSpace T] [DecidableEq ι] {μ : Measure T}
    (I : ℕ → Finset ι) (J : ℕ → Finset κ) (shell : ℕ → κ → ι) (tube : ℕ → T → κ → Set (V × V))
    (hTube : ∀ n t i, i ∈ J n → MeasurableSet (tube n t i)) (hI : ∀ n i, i ∈ J n → shell n i ∈ I n)
    (p : ℕ → ι → V → ℝ) (hp : ∀ n j, Measurable (p n j)) (hp₁ : ∀ n j ξ, |p n j ξ| ≤ 1)
    (hpartition : ∀ n ξ, ∑ j ∈ I n, p n j ξ ^ 2 ≤ 1)
    (ψ : ℕ → ι → 𝓢(V, ℂ)) (hψ : ∀ n j, (∫⁻ y : V, ‖ψ n j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ℕ → T → ι → V × V → ℝ)
    (ha : ∀ n t j, Measurable (a n t j)) (ha₁ : ∀ n t j z, |a n t j z| ≤ 1)
    (hb : ∀ n t j, Measurable (b n t j)) (hb₁ : ∀ n t j z, |b n t j z| ≤ 1)
    (ha₀ : ∀ n t j z, 0 ≤ a n t j z) (hab : ∀ n t j z, a n t j z ≤ b n t j z)
    (hcover : ∀ n, ∀ᵐ t ∂μ, ∀ j ∈ I n, ∀ᵐ z ∂phaseVolume,
      b n t j z - a n t j z ≤
        ∑ i ∈ (J n).filter (fun i => shell n i = j), (tube n t i).indicator (fun _ => (1 : ℝ)) z)
    (u W Z : ℕ → T → Packet)
    (hWold : ∀ n, ∀ᵐ t ∂μ, W n t =
      finiteRootVelocity (I n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n) (a n t) (ha n t) (ha₁ n t) (u n t))
    (hWnew : ∀ n, ∀ᵐ t ∂μ, W n t + Z n t =
      finiteRootVelocity (I n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n) (b n t) (hb n t) (hb₁ n t) (u n t))
    {q : ℕ → ℝ} (hqlim : Tendsto q atTop atTop)
    {C : ℝ} (hC : 0 ≤ C)
    (hbudget : ∀ n, ∀ᵐ t ∂μ, (∑ i ∈ J n, ∫ η in tube n t i,
      ‖rootVelocityPacketAnalysis (p n (shell n i)) (hp n (shell n i)) (hp₁ n (shell n i))
        (ψ n (shell n i)) (hψ n (shell n i)) (u n t) η‖ ^ 2 ∂phaseVolume) ≤ C ^ 2 * (q n)⁻¹)
    (G : ℕ → T → C³ ≃L[ℂ] C³) (gInv : ℕ → T → C³ →L[ℂ] C³)
    {K L MW MZ : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hmetric : ∀ n, ∀ᵐ t ∂μ, ‖gInv n t‖ ≤ K)
    (hframe : ∀ n, ∀ᵐ t ∂μ, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ L)
    (W₆ Z₆ : ℕ → T → Lp C³ 6 vol) (Z₃ : ℕ → T → Lp C³ 3 vol)
    (hW₆ : ∀ n, MemLp (W₆ n) 2 μ) (hZ₆ : ∀ n, MemLp (Z₆ n) 2 μ)
    (hWcap : ∀ n, (eLpNorm (W₆ n) 2 μ).toReal ≤ MW) (hZcap : ∀ n, (eLpNorm (Z₆ n) 2 μ).toReal ≤ MZ)
    (hZm : ∀ n, AEStronglyMeasurable (Z n) μ) (hZ₃ : ∀ n, AEStronglyMeasurable (Z₃ n) μ)
    (hWrep : ∀ n, ∀ᵐ t ∂μ, (W n t : V → C³) =ᵐ[vol] (W₆ n t : V → C³))
    (hZ₂₃ : ∀ n, ∀ᵐ t ∂μ, (Z n t : V → C³) =ᵐ[vol] (Z₃ n t : V → C³))
    (hZ₃₆ : ∀ n, ∀ᵐ t ∂μ, (Z₃ n t : V → C³) =ᵐ[vol] (Z₆ n t : V → C³))
    (S : ℕ → T → Stress) (hS : ∀ n, AEStronglyMeasurable (S n) μ)
    (hSrep : ∀ n, ∀ᵐ t ∂μ,
      (rootAffineStressIncrement (gInv n t) (W n t) (Z n t) : V → ComplexPressureStress) =ᵐ[vol]
        (S n t : V → ComplexPressureStress))
    (hDm : ∀ n, AEStronglyMeasurable (fun t => affineBesselStressDivergence (G n t) 1 le_rfl (S n t)) μ) :
    let A := fun n => C * Real.sqrt ((q n)⁻¹)
    let B := fun n => K * (Real.sqrt (A n * MZ) * (2 * MW + MZ))
    let D := fun n t => affineBesselStressDivergence (G n t) 1 le_rfl (S n t)
    ∃ (hStress : ∀ n, MemLp (S n) (4 / 3) μ) (hDiv : ∀ n, MemLp (D n) (4 / 3) μ),
      (∀ n, ‖(hStress n).toLp (S n)‖ ≤ B n) ∧
      (∀ n, ‖(hDiv n).toLp (D n)‖ ≤ (L * (3 * (2 * Real.pi))) * ‖(hStress n).toLp (S n)‖) ∧
      Tendsto (fun n => (hDiv n).toLp (D n)) atTop (𝓝 0) := by
  have hZsmall (n : ℕ) : ∀ᵐ t ∂μ, ‖Z n t‖ ≤ C * Real.sqrt ((q n)⁻¹) := by
    filter_upwards [hWold n, hWnew n, hcover n, hbudget n] with t htOld htNew htCover htBudget
    have h := norm_sq_finiteRootVelocity_sub_le_addedTubes (I n) (J n) (shell n) (tube n t) (hTube n t)
      (hI n) (p n) (hp n) (hp₁ n) (hpartition n) (ψ n) (hψ n)
      (a n t) (b n t) (ha n t) (ha₁ n t) (hb n t) (hb₁ n t) (ha₀ n t) (hab n t) htCover (u n t)
    dsimp only at h
    rw [← htOld, ← htNew, add_sub_cancel_left] at h
    exact (Real.le_sqrt_of_sq_le (h.trans htBudget)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])
  exact exists_terminalRootAffineStressDivergence_one_tendsto_zero (μ := μ)
    G gInv hK hL hC hmetric hframe hqlim W Z W₆ Z₆ Z₃ hW₆ hZ₆ hWcap hZcap hZm hZ₃ hZsmall
    hWrep hZ₂₃ hZ₃₆ S hS hSrep hDm

end NavierStokes
