import RootCollarInsertionOverlap
import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Phase" => V × V
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 850000 in
/-- Inserting a profile supported on a closed time window changes the
    signed collar discrepancy only on that window. The represented
    derivative norm on the window therefore equals its enclosing time norm. -/
theorem exists_finiteRootCollarDerivative_norm_eq_activeWindow
    {μ : Measure ℝ} {a b : ℝ} {J : Set ℝ} (hJ : IsClosed J) {s : ℝ} (hs : 0 ≤ s)
    {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (I : Finset ι) {S : Finset κ} {i : κ} (hi : i ∉ S) (shell : κ → ι) (hk : shell i ∈ I)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : ℝ → κ → Phase → ℝ) (hm : ∀ t j, Measurable (profile t j))
    (hprofile : ∀ t j z, profile t j z ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ t ∉ J, ∀ z, profile t i z = 0) (u : ℝ → Packet) :
    let mask (t : ℝ) (K : Finset κ) := rootShellCollarMask K shell (profile t)
    let hmask (t : ℝ) (K : Finset κ) := measurable_rootShellCollarMask K shell (profile t) (fun j _ => hm t j)
    let hmask₀ (t : ℝ) (K : Finset κ) (j : ι) (z : Phase) :=
      rootShellCollarMask_bounds K shell (profile t) (fun l _ => hprofile t l) j z
    let hmask₁ (t : ℝ) (K : Finset κ) (j : ι) (z : Phase) : |mask t K j z| ≤ 1 :=
      (abs_of_nonneg (hmask₀ t K j z).1).trans_le (hmask₀ t K j z).2
    let W (K : Finset κ) (t : ℝ) :=
      finiteRootVelocity I p hp hp₁ ψ hψ (mask t K) (hmask t K) (hmask₁ t K) (u t)
    let D (t : ℝ) := (W (insert i S) t - W S t) - W {i} t
    let T (t : ℝ) := negativeBesselSnapshot s hs (derivWithin D (Icc a b) t)
    ∀ (hT : MemLp T (4 / 3) (μ.restrict J)), ∃ hFull : MemLp T (4 / 3) μ,
      ‖hFull.toLp T‖ = ‖hT.toLp T‖ := by
  intro mask hmask hmask₀ hmask₁ W D T hT
  have hDzero (t : ℝ) (ht : t ∉ J) : D t = 0 := by
    have h := (finiteRootVelocity_insert_eq_isolated_sub_overlap_and_bound I hi shell hk
      p hp hp₁ hpartition ψ hψ (profile t) (hm t) (hprofile t) (u t)).2
    have hsq : ‖D t‖ ^ 2 ≤ 0 := by
      simpa only [hzero t ht, zero_mul, integral_zero] using h
    apply norm_eq_zero.mp
    exact le_antisymm ((sq_le_sq₀ (norm_nonneg _) le_rfl).mp (by simpa using hsq)) (norm_nonneg _)
  have hTzero (t : ℝ) (ht : t ∉ J) : T t = 0 := by
    have hnhd : Jᶜ ∈ 𝓝 t := hJ.isOpen_compl.mem_nhds ht
    have heq : D =ᶠ[𝓝 t] (fun _ => 0) := Filter.mem_of_superset hnhd fun y hy => hDzero y hy
    change negativeBesselSnapshot s hs (derivWithin D (Icc a b) t) = 0
    rw [heq.derivWithin_eq_of_nhds, derivWithin_fun_const]
    change lowerFourierSobolev 0 s hs ((Lp.fourierTransformₗᵢ V (EuclideanSpace ℂ (Fin 3))) 0) = 0
    rw [map_zero, map_zero]
  have heq : J.indicator T = T := by
    funext t
    by_cases ht : t ∈ J
    · exact indicator_of_mem ht T
    · rw [indicator_of_notMem ht T, hTzero t ht]
  have hFull := (memLp_indicator_iff_restrict hJ.measurableSet).mpr hT
  refine ⟨heq ▸ hFull, ?_⟩
  rw [Lp.norm_toLp, Lp.norm_toLp, ← eLpNorm_indicator_eq_eLpNorm_restrict hJ.measurableSet, heq]

end NavierStokes
