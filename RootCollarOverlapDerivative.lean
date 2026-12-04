import RootOverlapDerivativeTime
import RootChannelMovingMaskMeasurability
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- The derivative of a real-time packet path inside a closed interval is
    strongly measurable, including its endpoint values. -/
theorem stronglyMeasurable_packet_derivWithin_Icc (u : ℝ → Packet) {a b : ℝ} (hab : a < b) :
    StronglyMeasurable (derivWithin u (Icc a b)) := by
  classical
  let D := derivWithin u (Icc a b)
  let ends (t : ℝ) := if t = a then D a else if t = b then D b else 0
  have hends : StronglyMeasurable ends := by
    change StronglyMeasurable (({a} : Set ℝ).piecewise (fun _ => D a)
      (({b} : Set ℝ).piecewise (fun _ => D b) (fun _ => 0)))
    exact stronglyMeasurable_const.piecewise (measurableSet_singleton _)
      (stronglyMeasurable_const.piecewise (measurableSet_singleton _) stronglyMeasurable_const)
  have hEq : D = (Ioo a b).piecewise (deriv u) ends := by
    funext t
    by_cases ht : t ∈ Ioo a b
    · rw [Set.piecewise_eq_of_mem (Ioo a b) _ _ ht]
      exact derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)
    · rw [Set.piecewise_eq_of_notMem (Ioo a b) _ _ ht]
      by_cases ha : t = a
      · simp [ends, ha]
      by_cases hb : t = b
      · simp [ends, hab.ne', hb]
      have hclose : t ∉ closure (Icc a b) := by
        rw [isClosed_Icc.closure_eq]
        intro ht'
        exact ht ⟨lt_of_le_of_ne ht'.1 (Ne.symm ha), lt_of_le_of_ne ht'.2 hb⟩
      simpa only [ends, if_neg ha, if_neg hb] using
        (derivWithin_zero_of_notMem_closure (f := u) hclose)
  rw [show derivWithin u (Icc a b) = D from rfl, hEq]
  exact (stronglyMeasurable_deriv u).piecewise measurableSet_Ioo hends

set_option maxHeartbeats 1700000 in
/-- The closed-interval derivative of an actual mask insertion discrepancy
    has the negative Bessel time bound from the selected shell's two phase masses. -/
theorem exists_finiteRootCollarOverlapDerivative_time_bound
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
    (dc dm : ℝ → Phase → ℝ) (hdcm : ∀ t, Measurable (dc t)) (hdmm : ∀ t, Measurable (dm t))
    {Cc Cm : ℝ} (hCc : 0 ≤ Cc) (hCm : 0 ≤ Cm)
    (hdc : ∀ t z, |dc t z| ≤ Cc) (hdm : ∀ t z, |dm t z| ≤ Cm) :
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
    let o (t : ℝ) (j : ι) (z : Phase) := mask t {i} j z * mask t S j z
    let β (t : ℝ) (z : Phase) := dc t z * mask t S k z + profile t i z * dm t z
    let Mv (t : ℝ) := ∫ η, o t k η *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (v t) η‖ ^ 2 ∂phaseVolume
    let Mu (t : ℝ) := ∫ η, |β t η| ^ 2 *
      ‖rootVelocityPacketAnalysis (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (u t) η‖ ^ 2 ∂phaseVolume
    (∀ᵐ τ ∂μ, (∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
      |profile t i z - profile τ i z - (t - τ) * dc τ z| ≤ ε * |t - τ|) ∧
      (∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ, ∀ z,
        |mask t S k z - mask τ S k z - (t - τ) * dm τ z| ≤ ε * |t - τ|)) →
    Integrable Mv μ → Integrable Mu μ →
    let T (t : ℝ) := negativeBesselSnapshot s hs (derivWithin D (Icc a b) t)
    StronglyMeasurable D ∧ StronglyMeasurable (derivWithin D (Icc a b)) ∧
      ∃ hT : MemLp T (4 / 3) μ,
        ‖hT.toLp T‖ ≤ (1 + r ^ 2) ^ (-s / 2) *
          Real.sqrt (2 * ∫ t, (Mv t + Mu t) ∂μ) * (μ Set.univ).toReal ^ (1 / 4 : ℝ) := by
  intro k mask hm hmask hmask₀ hmask₁ W D o β Mv Mu hTaylor hMv hMu T
  have hW (J : Finset κ) : StronglyMeasurable (W J) := by
    apply stronglyMeasurable_finiteRootVelocity_of_joint_mask I p hp hp₁ ψ hψ (fun t => mask t J)
      _ (fun t => hmask t J) (fun t => hmask₁ t J) hu
    intro j _
    let profiles (l : κ) (z : ℝ × Phase) := profile z.1 l z.2
    exact measurable_rootShellCollarMask J shell profiles (fun l _ => hjoint l) j
  have hDm : StronglyMeasurable D := ((hW (insert i S)).sub (hW S)).sub (hW {i})
  have hD : StronglyMeasurable (derivWithin D (Icc a b)) := stronglyMeasurable_packet_derivWithin_Icc D hab
  let ho (t : ℝ) (j : ι) : Measurable (o t j) := (hmask t {i} j).mul (hmask t S j)
  have ho₀ (t : ℝ) (j : ι) (z : Phase) : 0 ≤ o t j z :=
    mul_nonneg (hmask₀ t {i} j z).1 (hmask₀ t S j z).1
  have ho₁ (t : ℝ) (j : ι) (z : Phase) : |o t j z| ≤ 1 := by
    change |mask t {i} j z * mask t S j z| ≤ 1
    rw [abs_mul]
    exact mul_le_one₀ (hmask₁ t {i} j z) (abs_nonneg _) (hmask₁ t S j z)
  let hβ (t : ℝ) : Measurable (β t) := (hdcm t).mul (hmask t S k) |>.add ((hm t i).mul (hdmm t))
  let K : ℝ := Cc + Cm + 1
  have hK : 0 < K := by dsimp only [K]; linarith
  have hβ₁ (t : ℝ) (z : Phase) : |β t z| ≤ K := by
    calc
      _ ≤ |dc t z * mask t S k z| + |profile t i z * dm t z| := abs_add_le _ _
      _ ≤ Cc + Cm := by
        rw [abs_mul, abs_mul]
        exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (hmask₁ t S k z)).trans (hdc t z))
          ((mul_le_of_le_one_left (abs_nonneg _)
            ((abs_of_nonneg (hprofile t i z).1).trans_le (hprofile t i z).2)).trans (hdm t z))
      _ ≤ K := le_add_of_nonneg_right zero_le_one
  let d (t : ℝ) := -(finiteRootVelocity {k} p hp hp₁ ψ hψ (o t) (ho t) (ho₁ t) (v t) +
    rootShellActivation (p k) (hp k) (hp₁ k) (ψ k) (hψ k) (β t) (hβ t) hK (hβ₁ t) (u t))
  have hdeq : derivWithin D (Icc a b) =ᵐ[μ] d := by
    filter_upwards [hinterval, hv, hTaylor] with t ht huv hT
    have h := (hasDerivAt_finiteRootVelocity_insert_overlap I hi shell hk p hp hp₁ hpartition ψ hψ
      profile hm hprofile hCc hCm (hdcm t) (hdmm t) (hdc t) (hdm t) hT.1 hT.2 huv).1
    have hdAt : HasDerivAt D (d t) t := h
    exact hdAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hab t ht)
  have hdm' : AEStronglyMeasurable d μ := hD.aestronglyMeasurable.congr hdeq
  let R (t : ℝ) := negativeBesselSnapshot s hs (d t)
  obtain ⟨hR, hbound⟩ := exists_rootOverlapDerivative_time_bound hs hr k p hp hp₁ hfloor ψ hψ
    o ho ho₁ ho₀ β hβ (fun _ => K) (fun _ => hK) hβ₁ u v hdm' hMv hMu
  have hre : T =ᵐ[μ] R := hdeq.mono fun _ ht => congrArg (negativeBesselSnapshot s hs) ht
  refine ⟨hDm, hD, (memLp_congr_ae hre).mpr hR, ?_⟩
  simpa only [Lp.norm_toLp, eLpNorm_congr_ae hre] using hbound

end NavierStokes
