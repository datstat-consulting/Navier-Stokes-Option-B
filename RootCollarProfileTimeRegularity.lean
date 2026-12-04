import RootCollarOverlapTaylorTime
import RootCollarOverlapActivation

open Filter Set
open scoped Topology

namespace NavierStokes

/-- The quadratic remainder already used in the overlap ledger supplies
    continuity and a bound for the same profile's signed derivative. -/
theorem phaseTimeDerivative_properties_of_quadraticTaylor {X : Type*} {J : Set ℝ} {L : ℝ}
    (hL : 0 ≤ L) (a d : ℝ → X → ℝ) (ha : ∀ t z, |a t z| ≤ 1)
    (hTaylor : ∀ t ∈ J, ∀ h z, |a (t + h) z - a t z - h * d t z| ≤ L / 2 * h ^ 2) :
    (∀ t ∈ J, ∀ z, |d t z| ≤ 2 + L / 2) ∧
    (∀ z, ContinuousOn (fun t => d t z) J) ∧
    ∀ τ ∈ J, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
      ∀ z, |a t z - a τ z - (t - τ) * d τ z| ≤ ε * |t - τ| := by
  refine ⟨?_, ?_, fun t ht => uniform_phaseTaylor_of_quadratic hL (hTaylor t ht)⟩
  · intro t ht z
    have h := hTaylor t ht 1 z
    simp only [one_mul, one_pow, mul_one] at h
    calc
      |d t z| = |(a (t + 1) z - a t z) - (a (t + 1) z - a t z - d t z)| := by
        congr 1
        ring
      _ ≤ |a (t + 1) z - a t z| + |a (t + 1) z - a t z - d t z| := abs_sub _ _
      _ ≤ 2 + L / 2 := add_le_add ((abs_sub _ _).trans (by linarith [ha (t + 1) z, ha t z])) h
  · intro z
    apply (LipschitzOnWith.of_dist_le_mul (K := ⟨L, hL⟩) ?_).continuousOn
    intro t ht s hs
    rw [Real.dist_eq, Real.dist_eq]
    by_cases hts : t = s
    · simp [hts]
    have h₁ := hTaylor s hs (t - s) z
    have h₂ := hTaylor t ht (s - t) z
    rw [show s + (t - s) = t by ring] at h₁
    rw [show t + (s - t) = s by ring] at h₂
    have hEq : (t - s) * (d t z - d s z) =
        (a t z - a s z - (t - s) * d s z) + (a s z - a t z - (s - t) * d t z) := by ring
    have hProduct : |t - s| * |d t z - d s z| ≤ |t - s| * (L * |t - s|) := by
      calc
        _ = |(t - s) * (d t z - d s z)| := (abs_mul _ _).symm
        _ ≤ |a t z - a s z - (t - s) * d s z| + |a s z - a t z - (s - t) * d t z| := by
          rw [hEq]
          exact abs_add_le _ _
        _ ≤ L / 2 * (t - s) ^ 2 + L / 2 * (s - t) ^ 2 := add_le_add h₁ h₂
        _ = _ := by rw [show (s - t) ^ 2 = (t - s) ^ 2 by ring, ← sq_abs (t - s)]; ring
    exact le_of_mul_le_mul_left hProduct (abs_pos.2 (sub_ne_zero.mpr hts))

/-- A continuous profile supported up to the right endpoint of an active
    window has zero value at that endpoint. -/
theorem rootCollarProfile_eq_zero_at_activeWindowEnd {X : Type*} (profile : ℝ → X → ℝ)
    {b : ℝ} (z : X) (hc : ContinuousAt (fun t => profile t z) b)
    (hs : ∀ t > b, profile t z = 0) : profile b z = 0 := by
  letI : (𝓝[>] b).NeBot := nhdsWithin_Ioi_neBot le_rfl
  have hz : ∀ᶠ t in 𝓝[>] b, (0 : ℝ) = profile t z :=
    eventually_mem_nhdsWithin.mono (fun t ht => (hs t ht).symm)
  exact tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' hz)

set_option maxHeartbeats 850000 in
/-- A fixed hull of the same selected profiles gives the signed phase
    derivative of each actual shell mask. The derivative bound is local to
    the time strip and may depend on the finite hull. -/
theorem exists_timeDerivative_rootShellCollarMask_of_quadraticTaylor
    {ι κ X : Type*} [DecidableEq ι] [MeasurableSpace X] (H : Finset κ) (shell : κ → ι) {J : Set ℝ}
    (L : κ → ℝ) (profile velocity : ℝ → κ → X → ℝ)
    (hL : ∀ i ∈ H, 0 ≤ L i)
    (hProfile : ∀ t i, i ∈ H → ∀ z, profile t i z ∈ Icc (0 : ℝ) 1)
    (hMeas : ∀ t i, i ∈ H → Measurable (profile t i))
    (hVelMeas : ∀ t ∈ J, ∀ i ∈ H, Measurable (velocity t i))
    (hTaylor : ∀ t ∈ J, ∀ i ∈ H, ∀ h z,
      |profile (t + h) i z - profile t i z - h * velocity t i z| ≤ L i / 2 * h ^ 2) :
    let a (t : ℝ) := rootShellCollarMask H shell (profile t)
    ∃ B > (0 : ℝ), ∃ d : ℝ → ι → X → ℝ,
      (∀ t ∈ J, ∀ j, Measurable (d t j)) ∧ (∀ t ∈ J, ∀ j z, |d t j z| ≤ B) ∧
      (∀ j z, ContinuousOn (fun t => d t j z) J) ∧
      ∀ τ ∈ J, ∀ j, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
        ∀ z, |a t j z - a τ j z - (t - τ) * d τ j z| ≤ ε * |t - τ| := by
  classical
  intro a
  let C (i : κ) := 2 + L i / 2
  let B : ℝ := 1 + ∑ i ∈ H, C i
  have hC (i : κ) (hi : i ∈ H) : 0 ≤ C i := by dsimp only [C]; linarith [hL i hi]
  have hB : 0 < B := by dsimp only [B]; linarith [Finset.sum_nonneg hC]
  have hProfileTime (i : κ) (hi : i ∈ H) := phaseTimeDerivative_properties_of_quadraticTaylor
    (hL i hi) (fun t => profile t i) (fun t => velocity t i)
    (fun t z => (abs_of_nonneg (hProfile t i hi z).1).trans_le (hProfile t i hi z).2)
    (fun t ht => hTaylor t ht i hi)
  have hShell (j : ι) : ∃ d : ℝ → X → ℝ, (∀ t ∈ J, Measurable (d t)) ∧
      (∀ t ∈ J, ∀ z, |d t z| ≤ B) ∧ (∀ z, ContinuousOn (fun t => d t z) J) ∧
      ∀ τ ∈ J, ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 τ,
        ∀ z, |a t j z - a τ j z - (t - τ) * d τ z| ≤ ε * |t - τ| := by
    let K := H.filter (fun i => shell i = j)
    have hSub : K ⊆ H := Finset.filter_subset _ _
    obtain ⟨d, hm, hb, hc, hT⟩ :=
      exists_timeDerivative_rootCollarUnion K (J := J) C profile velocity
        (fun i hi => hC i (hSub hi)) (fun t i hi => hProfile t i (hSub hi))
        (fun t i hi => hMeas t i (hSub hi))
        (fun t ht i hi => (hProfileTime i (hSub hi)).1 t ht)
        (fun t ht i hi => hVelMeas t ht i (hSub hi))
        (fun i hi => (hProfileTime i (hSub hi)).2.1)
        (fun τ hτ i hi => (hProfileTime i (hSub hi)).2.2 τ hτ)
    have hSum : (∑ i ∈ K, C i) ≤ B :=
      (Finset.sum_le_sum_of_subset_of_nonneg hSub (fun i hi _ => hC i hi)).trans (by dsimp only [B]; linarith)
    exact ⟨d, hm, fun t ht z => (hb t ht z).trans hSum, hc, hT⟩
  choose d hm hb hc hT using hShell
  exact ⟨B, hB, fun t j => d j t, fun t ht j => hm j t ht, fun t ht j z => hb j t ht z,
    hc, fun τ hτ j => hT j τ hτ⟩

#print axioms phaseTimeDerivative_properties_of_quadraticTaylor
#print axioms rootCollarProfile_eq_zero_at_activeWindowEnd
#print axioms exists_timeDerivative_rootShellCollarMask_of_quadraticTaylor

end NavierStokes
