import RootMovingVelocityDerivative
import RootFiniteMaskContraction
import RootChannelMaskBand
import RootChannelMaskLinear
import RootChannelMovingMaskMeasurability
import RootPressureFreeStressActiveWindow

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem abs_div_le_one_of_abs_le {b K : ℝ} (hK : 0 < K) (hb : |b| ≤ K) : |b / K| ≤ 1 := by
  rw [abs_div, abs_of_pos hK]
  exact (div_le_one₀ hK).2 hb

/-- The time commutator of a moving phase mask, acting on its velocity.
    The signed derivative symbols are normalized by one common bound. -/
noncomputable def finiteRootVelocityActivation {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j)) {K : ℝ} (hK : 0 < K)
    (hD : ∀ j z, |d j z| ≤ K) (u : Packet) : Packet :=
  K • finiteRootVelocity S p hp hb ψ hψ (fun j z => d j z / K)
    (fun j => (hd j).div_const K) (fun j z => abs_div_le_one_of_abs_le hK (hD j z)) u

/-- Differentiating the actual finite mask produces its signed activation,
    in addition to the same mask acting on the input derivative. -/
theorem hasDerivAt_finiteRootVelocity_of_activation {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {τ K : ℝ} (hK : 0 < K) (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j))
    (ha₁ : ∀ t j z, |a t j z| ≤ 1) (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j))
    (hD : ∀ j z, |d j z| ≤ K)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * d j z| ≤ ε * |t - τ|)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' τ) :
    HasDerivAt (fun t => finiteRootVelocity S p hp hb ψ hψ (a t) (ha t) (ha₁ t) (u t))
      (finiteRootVelocity S p hp hb ψ hψ (a τ) (ha τ) (ha₁ τ) u' +
        finiteRootVelocityActivation S p hp hb ψ hψ d hd hK hD (u τ)) τ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let B := fun j => rootFourierBand (p j) (hp j) (hb j)
  let Q' := fun j => boundedShortTimeAntiWick (ψ j) (hψ j) (d j) (hd j) hK (hD j)
  let Q := fun j => shortTimeAntiWick (ψ j) (hψ j) (fun z => d j z / K)
    ((hd j).div_const K) (fun z => abs_div_le_one_of_abs_le hK (hD j z))
  have hQ (j : ι) (v : Signal) : Q' j v = (K : ℂ) • Q j v := by
    simp only [Q', Q, boundedShortTimeAntiWick, boundedRealL2Multiplier, shortTimeAntiWick, antiWick,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, map_smul]
  have heq : C.symm (WithLp.toLp 2 fun i => ∑ j ∈ S, B j (Q' j (B j (C (u τ) i)))) =
      finiteRootVelocityActivation S p hp hb ψ hψ d hd hK hD (u τ) := by
    unfold finiteRootVelocityActivation finiteRootVelocity
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
    change _ = (K : ℂ) • C.symm _
    rw [← C.symm.map_smul]
    apply congrArg C.symm
    apply PiLp.ext
    intro i
    change (∑ j ∈ S, B j (Q' j (B j (C (u τ) i)))) =
      (K : ℂ) • ∑ j ∈ S, B j (Q j (B j (C (u τ) i)))
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [hQ, map_smul]
  have h := hasDerivAt_finiteRootVelocity_moving_mask S p hp hb ψ hψ
    (fun _ => hK) ha ha₁ hd hD hTaylor hu
  change HasDerivAt _ (_ + C.symm (WithLp.toLp 2 fun i => ∑ j ∈ S, B j (Q' j (B j (C (u τ) i))))) τ at h
  simpa only [heq] using h

/-- A common bound on the derivative symbols gives a velocity-to-
    activation bound uniform in the number of shells. -/
theorem norm_finiteRootVelocityActivation_le {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j)) {K : ℝ} (hK : 0 < K)
    (hD : ∀ j z, |d j z| ≤ K) (u : Packet) :
    ‖finiteRootVelocityActivation S p hp hb ψ hψ d hd hK hD u‖ ≤ K * ‖u‖ := by
  rw [finiteRootVelocityActivation, norm_smul, Real.norm_of_nonneg hK.le]
  exact mul_le_mul_of_nonneg_left (norm_finiteRootVelocity_signed_le S p hp hb hpartition ψ hψ _ _ _ u) hK.le

/-- In the projected moving-mask commutator, the input time derivative
    cancels exactly. The activation and the spatial commutator use the
    same moving mask and the same velocity. -/
theorem projected_finiteRootVelocity_commutator_eq {ι : Type*}
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {τ K : ℝ} (hK : 0 < K) (a : ℝ → ι → V × V → ℝ) (ha : ∀ t j, Measurable (a t j))
    (ha₁ : ∀ t j z, |a t j z| ≤ 1) (d : ι → V × V → ℝ) (hd : ∀ j, Measurable (d j))
    (hD : ∀ j z, |d j z| ≤ K)
    (hTaylor : ∀ j ∈ S, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t j z - a τ j z - (t - τ) * d j z| ≤ ε * |t - τ|)
    {u : ℝ → Packet} {u' : Packet} (hu : HasDerivAt u u' τ)
    (P : Packet →L[ℝ] Packet) (spatial : Packet → Packet) :
    let Q (t : ℝ) := finiteRootVelocityAddHom S p hp hb ψ hψ (a t) (ha t) (ha₁ t)
    let W (t : ℝ) := Q t (u t)
    let activation := finiteRootVelocityActivation S p hp hb ψ hψ d hd hK hD (u τ)
    P (deriv W τ + spatial (W τ) - Q τ (u' + spatial (u τ))) =
      P activation + P (spatial (W τ) - Q τ (spatial (u τ))) := by
  intro Q W activation
  have h : deriv W τ = Q τ u' + activation :=
    (hasDerivAt_finiteRootVelocity_of_activation S p hp hb ψ hψ hK a ha ha₁ d hd hD hTaylor hu).deriv
  calc
    _ = P (activation + (spatial (W τ) - Q τ (spatial (u τ)))) := by
      rw [h, map_add]
      congr 1
      abel
    _ = _ := P.map_add _ _

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1300000 in
/-- On a child window the actual activation has the four-thirds time
    bound, with the length of that window and the same compact band as
    the finite shell synthesis. -/
theorem memLp_finiteRootVelocityActivation_of_activeWindow {ι : Type*}
    {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ} (hJ : MeasurableSet J)
    (S : Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    {F : Set V} (hOff : ∀ j ∈ S, ∀ ξ ∉ F, p j ξ = 0)
    (d : ℝ → ι → V × V → ℝ) (hd : ∀ t j, Measurable (d t j))
    (hJoint : ∀ j ∈ S, Measurable (fun x : ℝ × (V × V) => d x.1 j x.2))
    {K E : ℝ} (hK : 0 < K) (hD : ∀ t j z, |d t j z| ≤ K) (hE : 0 ≤ E)
    (u : ℝ → Packet) (hu : AEStronglyMeasurable u (μ.restrict J))
    (hEnergy : ∀ᵐ t ∂μ.restrict J, ‖u t‖ ≤ E) :
    let v (t : ℝ) := finiteRootVelocityActivation S p hp hb ψ hψ (d t) (hd t) hK (hD t) (J.indicator u t)
    (∀ t, v t ∈ packetFourierBand F) ∧ MemLp v (4 / 3) μ ∧
    (eLpNorm v (4 / 3) μ).toReal ≤ (K * E) * (μ J).toReal ^ (3 / 4 : ℝ) := by
  intro v
  let H := J.indicator u
  let m (t : ℝ) (j : ι) (z : V × V) := d t j z / K
  have hm (t : ℝ) (j : ι) : Measurable (m t j) := (hd t j).div_const K
  have hm₁ (t : ℝ) (j : ι) (z : V × V) : |m t j z| ≤ 1 := abs_div_le_one_of_abs_le hK (hD t j z)
  have hmJoint (j : ι) (hj : j ∈ S) : Measurable (fun x : ℝ × (V × V) => m x.1 j x.2) :=
    (hJoint j hj).div_const K
  have hH : AEStronglyMeasurable H μ := (aestronglyMeasurable_indicator_iff hJ).2 hu
  have hMeas := aestronglyMeasurable_finiteRootVelocity_of_joint_mask S p hp hb ψ hψ m hmJoint hm hm₁ hH
  have hvMeas : AEStronglyMeasurable v μ := (continuous_const_smul K).comp_aestronglyMeasurable hMeas
  have hBand (t : ℝ) : v t ∈ packetFourierBand F :=
    (packetFourierBand F).smul_mem _ (finiteRootVelocity_mem_packetFourierBand S p hp hb ψ hψ
      (m t) (hm t) (hm₁ t) hOff (H t))
  have hPoint : ∀ᵐ t ∂μ, ‖v t‖ ≤ J.indicator (fun _ => K * E) t := by
    filter_upwards [(ae_restrict_iff' hJ).mp hEnergy] with t ht
    have hNorm := norm_finiteRootVelocityActivation_le S p hp hb hpartition ψ hψ (d t) (hd t) hK (hD t) (H t)
    change ‖v t‖ ≤ K * ‖H t‖ at hNorm
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]
      exact hNorm.trans (mul_le_mul_of_nonneg_left (by simpa only [H, indicator_of_mem h] using ht h) hK.le)
    · simpa only [H, indicator_of_notMem h, norm_zero, mul_zero] using hNorm
  have hB : 0 ≤ K * E := mul_nonneg hK.le hE
  have hv : MemLp v (4 / 3) μ := MemLp.of_bound hvMeas (K * E) (hPoint.mono fun t ht => by
    by_cases h : t ∈ J
    · simpa only [indicator_of_mem h] using ht
    · exact (ht.trans_eq (indicator_of_notMem h _)).trans hB)
  exact ⟨hBand, hv, by simpa only [Lp.norm_toLp] using norm_toLp_fourThirds_le_of_supportedCap hJ hv hB hPoint⟩

end NavierStokes
