import RootChannelCenterGeometry
import RootChannelCompactness
import RootShellCollarMask

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

/-- The root's shell occupation bound controls the transported center at
    every later vertex when consecutive interaction collars meet. -/
theorem rootCenter_dist_le_of_relativeShellOccupation
    {X : Type*} [PseudoMetricSpace X] {scale : ℕ → ℝ} {R C : ℝ} {n M : ℕ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hsum : Summable fun j => (scale j)⁻¹) (hmin : FutureMinimum scale n)
    (hM : ∀ k, shellOccupation scale R n k ≤ M) (hC : 0 ≤ C)
    (center : ℕ → X)
    (hEdge : ∀ j ≥ n, ∃ y : X, dist (center j) y ≤ C * (scale j)⁻¹ ∧
      dist (center (j + 1)) y ≤ C * (scale (j + 1))⁻¹) :
    ∀ j ≥ n, scale n * dist (center n) (center j) ≤ 2 * C * ((M : ℝ) / (1 - R⁻¹)) := by
  let e : ℕ ≃ {j : ℕ // n ≤ j} :=
    ⟨fun k => ⟨n + k, Nat.le_add_right n k⟩, fun j => j - n,
      fun k => Nat.add_sub_cancel_left n k,
      fun j => Subtype.ext (Nat.add_sub_of_le j.property)⟩
  have hTail : (∑' k, (scale (n + k))⁻¹) = ∑' j : {j : ℕ // n ≤ j}, (scale j)⁻¹ :=
    e.tsum_eq (fun j => (scale j)⁻¹)
  have hsum' : Summable (fun k => (scale (n + k))⁻¹) :=
    hsum.comp_injective (fun i j hij => Nat.add_left_cancel hij)
  have hCarleson : scale (n + 0) * (∑' k, (scale (n + k))⁻¹) ≤ (M : ℝ) / (1 - R⁻¹) := by
    rw [Nat.add_zero, hTail]
    exact root_tail_le_of_shellOccupation hscale hR hpos hsum hmin hM
  have hShift := rootCenter_dist_le_of_collarOverlap
    (fun k => center (n + k)) (fun k => scale (n + k)) (fun k => hpos (n + k))
    hC hsum' hCarleson (fun k => by
      simpa only [Nat.add_assoc] using hEdge (n + k) (Nat.le_add_right n k))
  intro j hj
  simpa only [Nat.add_zero, Nat.add_sub_of_le hj] using hShift (j - n)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3500000 in
/-- The actual shellwise union of interaction collars has precompact
    synthesis in the root chart. The overlap estimate supplies compact
    spatial support for the phase tubes and the Carleson estimate
    controls the omitted shells. -/
theorem isCompact_closure_rootShellCollarVelocity_of_causal_tubes {I : Type*}
    {scale : ℕ → ℝ} {R U E Cx Cw : ℝ} {M C : ℕ} {L : ℤ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hsum : Summable fun j => (scale j)⁻¹) (hU : 0 < U) (hE : 0 ≤ E)
    (hCx : 0 ≤ Cx) (hCw : 0 ≤ Cw)
    (root : I → ℕ) (hn : ∀ r, FutureMinimum scale (root r))
    (hM : ∀ r k, shellOccupation scale R (root r) k ≤ M)
    (center : I → ℕ → V)
    (hEdge : ∀ r j, root r ≤ j → ∃ y : V,
      dist (center r j) y ≤ Cx * (scale j)⁻¹ ∧
      dist (center r (j + 1)) y ≤ Cx * (scale (j + 1))⁻¹)
    (J : I → Finset ℕ) (hJ : ∀ r j, j ∈ J r → root r ≤ j)
    (shell : I → ℕ × Fin C → ℤ) (T : I → ℕ × Fin C → Set (V × V))
    (hT : ∀ r i, i ∈ J r ×ˢ Finset.univ → MeasurableSet (T r i))
    (hdyadic : ∀ r i, i ∈ J r ×ˢ Finset.univ →
      L ≤ shell r i ∧ (2 : ℝ) ^ shell r i ≤ U * (scale i.1 / scale (root r)))
    (F : ℤ → ℝ)
    (hTube : ∀ r i, i ∈ J r ×ˢ Finset.univ → ∀ z ∈ T r i,
      dist z.1 (scale (root r) • (center r i.1 - center r (root r))) ≤
        Cw * (scale (root r) / scale i.1) ∧ ‖z.2‖ ≤ F (shell r i))
    (p : ℤ → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ r ξ, ∑ j ∈ (J r ×ˢ Finset.univ).image (shell r), p j ξ ^ 2 ≤ 1)
    (ψ : ℤ → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : I → ℕ × Fin C → V × V → ℝ)
    (hprofile : ∀ r i, i ∈ J r ×ˢ Finset.univ → ∀ z, profile r i z ∈ Icc (0 : ℝ) 1)
    (hMeas : ∀ r i, i ∈ J r ×ˢ Finset.univ → Measurable (profile r i))
    (hSupp : ∀ r i, i ∈ J r ×ˢ Finset.univ → ∀ z ∉ T r i, profile r i z = 0)
    (u : I → AffinePacketVectorL2)
    (hbudget : ∀ r i, i ∈ J r ×ˢ Finset.univ → (∫ z in T r i,
      ‖rootVelocityPacketAnalysis (p (shell r i)) (hp (shell r i)) (hb (shell r i))
        (ψ (shell r i)) (hψ (shell r i)) (u r) z‖ ^ 2 ∂phaseVolume) ≤ E * (scale (root r) / scale i.1)) :
    let H (r : I) := J r ×ˢ (Finset.univ : Finset (Fin C))
    let S (r : I) := (H r).image (shell r)
    let a (r : I) := rootShellCollarMask (H r) (shell r) (profile r)
    let ha (r : I) := measurable_rootShellCollarMask (H r) (shell r) (profile r) (hMeas r)
    let hb' (r : I) (j : ℤ) (z : V × V) := by
      have hz := rootShellCollarMask_bounds (H r) (shell r) (profile r) (hprofile r) j z
      exact (abs_of_nonneg hz.1).trans_le hz.2
    IsCompact (closure (range fun r => finiteRootVelocity (S r) p hp hb ψ hψ (a r) (ha r) (hb' r) (u r))) := by
  classical
  intro H S a ha hb'
  let X := 2 * Cx * ((M : ℝ) / (1 - R⁻¹)) + Cw
  let K (j : ℤ) := Metric.closedBall (0 : V) X ×ˢ Metric.closedBall (0 : V) (F j)
  have hK (j : ℤ) : IsCompact (K j) := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
  have hcontain (r : I) (i : ℕ × Fin C) (hi : i ∈ H r) : T r i ⊆ K (shell r i) := by
    intro z hz
    have hiRoot := hJ r i.1 (Finset.mem_product.mp hi).1
    have hcenter := rootCenter_dist_le_of_relativeShellOccupation hscale hR hpos hsum (hn r) (hM r) hCx
      (center r) (hEdge r) i.1 hiRoot
    let x := scale (root r) • (center r i.1 - center r (root r))
    have hx : ‖x‖ ≤ 2 * Cx * ((M : ℝ) / (1 - R⁻¹)) := by
      dsimp only [x]
      rw [norm_smul, Real.norm_of_nonneg (hpos _).le, ← dist_eq_norm, dist_comm]
      exact hcenter
    have hr : scale (root r) / scale i.1 ≤ 1 :=
      (div_le_one (hpos _)).mpr (hn r i.1 hiRoot)
    obtain ⟨hspatial, hfrequency⟩ := hTube r i hi z hz
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖z.1‖ = dist z.1 (0 : V) := (dist_zero_right _).symm
        _ ≤ dist z.1 x + ‖x‖ := by simpa only [dist_zero_right] using dist_triangle z.1 x (0 : V)
        _ ≤ Cw + 2 * Cx * ((M : ℝ) / (1 - R⁻¹)) :=
          add_le_add (hspatial.trans (mul_le_of_le_one_right hCw hr)) hx
        _ = X := add_comm _ _
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hfrequency
  have ha₀ (r : I) (j : ℤ) (z : V × V) : 0 ≤ a r j z :=
    (rootShellCollarMask_bounds (H r) (shell r) (profile r) (hprofile r) j z).1
  have hcover (r : I) (j : ℤ) :
      ∀ᵐ z ∂phaseVolume, a r j z ≤
        ∑ i ∈ (H r).filter (fun i => shell r i = j), (T r i).indicator (fun _ => (1 : ℝ)) z := by
    apply Eventually.of_forall
    intro z
    have h := (rootShellCollarMask_sub_bounds (Finset.empty_subset (H r)) (shell r)
      (profile r) (T r) (hprofile r) (fun i hi => hSupp r i (Finset.sdiff_subset hi)) j z).2
    simpa only [a, Finset.sdiff_empty, rootShellCollarMask, Finset.filter_empty,
      rootCollarUnion, Finset.prod_empty, sub_self, sub_zero] using h
  exact isCompact_closure_finiteRootVelocity_of_tube_budgets hscale hR hpos hU hE root hn hM S J hJ
    shell T (fun r i hi => Finset.mem_image_of_mem (shell r) hi) hT hdyadic K hK hcontain
    p hp hb hpartition ψ hψ a ha hb' ha₀ (fun r j _ => hcover r j) u hbudget

#print axioms rootCenter_dist_le_of_relativeShellOccupation
#print axioms isCompact_closure_rootShellCollarVelocity_of_causal_tubes

end NavierStokes
