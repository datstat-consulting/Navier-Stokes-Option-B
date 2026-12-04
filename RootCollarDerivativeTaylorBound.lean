import RootCollarOverlapDerivative
import RootCollarOverlapTaylorTime

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

set_option maxHeartbeats 1700000 in
/-- Quadratic Taylor control of the inserted profile and predecessor mask
    bounds activation by the velocity overlap mass. The input derivative
    phase mass remains in the estimate for the actual collar discrepancy. -/
theorem exists_finiteRootCollarOverlapDerivative_time_bound_of_quadratic
    {μ : Measure ℝ} [IsFiniteMeasure μ] {a b : ℝ} (hab : a < b)
    (hinterval : ∀ᵐ t ∂μ, t ∈ Icc a b) {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1) (hfloor : ∀ ξ, ‖ξ‖ < r → p (shell i) ξ = 0)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : ℝ → κ → Phase → ℝ)
    (hjoint : ∀ j, Measurable (fun z : ℝ × Phase => profile z.1 j z.2))
    (hprofile : ∀ t j z, profile t j z ∈ Icc (0 : ℝ) 1)
    (u v : ℝ → Packet) (hu : StronglyMeasurable u) (hv : ∀ᵐ t ∂μ, HasDerivAt u (v t) t)
    (dc dm : ℝ → Phase → ℝ) (hdcj : Measurable (Function.uncurry dc))
    (hdmj : Measurable (Function.uncurry dm)) {Lc Lm : ℝ} (hLc : 0 ≤ Lc) (hLm : 0 ≤ Lm) :
    let k := shell i
    let mask (t : ℝ) (J : Finset κ) := rootShellCollarMask J shell (profile t)
    let hm (t : ℝ) (j : κ) : Measurable (profile t j) :=
      (hjoint j).comp (measurable_const.prodMk measurable_id)
    let hmask (t : ℝ) (J : Finset κ) := measurable_rootShellCollarMask J shell (profile t) (fun j _ => hm t j)
    let hmask₀ (t : ℝ) (J : Finset κ) (j : ι) (z : Phase) :=
      rootShellCollarMask_bounds J shell (profile t) (fun l _ => hprofile t l) j z
    let hmask₁ (t : ℝ) (J : Finset κ) (j : ι) (z : Phase) : |mask t J j z| ≤ 1 :=
      (abs_of_nonneg (hmask₀ t J j z).1).trans_le (hmask₀ t J j z).2
    let W (J : Finset κ) (t : ℝ) :=
      finiteRootVelocity I p hp hp₁ ψ hψ (mask t J) (hmask t J) (hmask₁ t J) (u t)
    let D (t : ℝ) := (W (insert i S) t - W S t) - W {i} t
    let c (t : ℝ) (z : Phase) := profile t i z
    let m (t : ℝ) (z : Phase) := mask t S k z
    let Mv (t : ℝ) := ∫ η, (mask t {i} k η * m t η) *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (v t) η‖ ^ 2 ∂phaseVolume
    let Ω (t : ℝ) := ∫ η, (c t η * m t η) *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u t) η‖ ^ 2 ∂phaseVolume
    (∀ t h z, |c (t + h) z - c t z - h * dc t z| ≤ Lc / 2 * h ^ 2) →
    (∀ t h z, |m (t + h) z - m t z - h * dm t z| ≤ Lm / 2 * h ^ 2) →
    Integrable Mv μ → Integrable Ω μ →
    let T (t : ℝ) := negativeBesselSnapshot s hs (derivWithin D (Icc a b) t)
    StronglyMeasurable D ∧ StronglyMeasurable (derivWithin D (Icc a b)) ∧
      ∃ hT : MemLp T (4 / 3) μ,
        ‖hT.toLp T‖ ≤ (1 + r ^ 2) ^ (-s / 2) *
          Real.sqrt (2 * ((∫ t, Mv t ∂μ) + 4 * (Lc + Lm) * (∫ t, Ω t ∂μ))) *
          (μ Set.univ).toReal ^ (1 / 4 : ℝ) := by
  intro k mask hm hmask hmask₀ hmask₁ W D c m Mv Ω hcT hmT hMv hΩ T
  have hmj : Measurable (Function.uncurry m) := by
    let profiles (l : κ) (z : ℝ × Phase) := profile z.1 l z.2
    exact measurable_rootShellCollarMask S shell profiles (fun l _ => hjoint l) k
  let β (t : ℝ) (z : Phase) := dc t z * m t z + c t z * dm t z
  let Mu (t : ℝ) := ∫ η, |β t η| ^ 2 *
    ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u t) η‖ ^ 2 ∂phaseVolume
  have hAct : Integrable Mu μ ∧ (∫ t, Mu t ∂μ) ≤ 4 * (Lc + Lm) * (∫ t, Ω t ∂μ) :=
    integrable_rootCollarActivationMass_and_integral_le_overlap (p k) (hp k) (hp₁ k) (ψ k) (hψ k)
      c m dc dm (hjoint i) hmj hdcj hdmj (fun t z => hprofile t i z) (fun t z => hmask₀ t S k z)
      hLc hLm hcT hmT u hu hΩ
  have hdc (t : ℝ) (z : Phase) : |dc t z| ≤ Real.sqrt (2 * Lc) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (sq_nonnegativeCutoff_timeDerivative_le (fun τ => (hprofile τ i z).1) hLc
      (fun h => hcT t h z)).trans (mul_le_of_le_one_right (by positivity) (hprofile t i z).2)
  have hdm (t : ℝ) (z : Phase) : |dm t z| ≤ Real.sqrt (2 * Lm) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (sq_nonnegativeCutoff_timeDerivative_le (fun τ => (hmask₀ τ S k z).1) hLm
      (fun h => hmT t h z)).trans (mul_le_of_le_one_right (by positivity) (hmask₀ t S k z).2)
  obtain ⟨hD, hDm, hT, hbound⟩ := exists_finiteRootCollarOverlapDerivative_time_bound hab hinterval hs hr
    I hi shell hk p hp hp₁ hpartition hfloor ψ hψ profile hjoint hprofile u v hu hv dc dm
    (fun _ => hdcj.comp (measurable_const.prodMk measurable_id))
    (fun _ => hdmj.comp (measurable_const.prodMk measurable_id))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hdc hdm
    (Eventually.of_forall fun t =>
      ⟨uniform_phaseTaylor_of_quadratic hLc (hcT t), uniform_phaseTaylor_of_quadratic hLm (hmT t)⟩)
    hMv hAct.1
  have hbudget : (∫ t, (Mv t + Mu t) ∂μ) ≤ (∫ t, Mv t ∂μ) + 4 * (Lc + Lm) * (∫ t, Ω t ∂μ) := by
    rw [integral_add hMv hAct.1]
    exact add_le_add le_rfl hAct.2
  refine ⟨hD, hDm, hT, hbound.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hbudget (by norm_num)))
      (by positivity)) (by positivity)

end NavierStokes
