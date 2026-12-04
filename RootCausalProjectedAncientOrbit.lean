import RootCausalCollarCompactness
import RootProjectedAncientOrbit
import RootProjectedDetectorRetention

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4800000 in
/-- Transported collar tubes give compactness for the finite saturated
    masks on their actual backward strips. Weak momentum on those strips
    yields a common ancient limit, with the terminal norm inherited from
    a signed transverse detector through the same mask. -/
theorem exists_realProjectedAncientOrbit_of_causalCollarWeakMomentum
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : X → C³ ≃L[ℂ] C³)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hDi : Continuous fun x => (D x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {length : ℕ → ℝ}
    (hlength : Tendsto length atTop atTop) (hlength₀ : ∀ n, 0 ≤ length n)
    {scale : ℕ → ℝ} {R U E Cx Cw : ℝ} {M C : ℕ} {L : ℤ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hsum : Summable fun j => (scale j)⁻¹) (hU : 0 < U) (hE : 0 ≤ E)
    (hCx : 0 ≤ Cx) (hCw : 0 ≤ Cw) :
    let I := {z : ℕ × ℝ // z.2 ∈ Icc (-(length z.1)) 0}
    let terminal (n : ℕ) : I := ⟨(n, 0), ⟨neg_nonpos.mpr (hlength₀ n), le_rfl⟩⟩
    ∀ (root : I → ℕ) (hn : ∀ r, FutureMinimum scale (root r))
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
      (u : I → Packet)
      (hbudget : ∀ r i, i ∈ J r ×ˢ Finset.univ → (∫ z in T r i,
        ‖rootVelocityPacketAnalysis (p (shell r i)) (hp (shell r i)) (hb (shell r i))
          (ψ (shell r i)) (hψ (shell r i)) (u r) z‖ ^ 2 ∂phaseVolume) ≤
        E * (scale (root r) / scale i.1))
      (mark : ℕ → ℕ × Fin C) (hmark : ∀ n, mark n ∈ J (terminal n) ×ˢ Finset.univ)
      (B : Set (V × V)) (hB : MeasurableSet B)
      (hplateau : ∀ n z, z ∈ B → profile (terminal n) (mark n) z = 1)
      (K : ℕ → Set V) (hOne : ∀ n ξ, ξ ∈ K n → p (shell (terminal n) (mark n)) ξ = 1)
      (v : ℕ → Packet) (hv : ∀ n, v n ∈ annularEuclideanSolenoidalBand (K n))
      (vReal : ℕ → V → Space) (hReal : ∀ n, ∀ᵐ y ∂vol, v n y = complexAffineVelocity (vReal n y))
      (A d : ℝ) (hA : 0 < A) (hd : 0 < d) (hvNorm : ∀ n, ‖v n‖ ≤ 1)
      (hcap : ∀ n, let j := shell (terminal n) (mark n)
        ‖rootFrequencyProjectedForce (p j) (hp j) (hb j) (u (terminal n))‖ ≤ A)
      (hRead : ∀ n, d ≤ |(⟪u (terminal n), v n⟫_ℂ).re|)
      (hTail : ∀ n, let j := shell (terminal n) (mark n)
        ‖cutoffL2 hB.compl (rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j)
          (v n))‖ ≤ d / (2 * A))
      (σ : ℝ) (hσ : 0 ≤ σ) (cap : ℕ → ℝ) (hcap₀ : ∀ k, 0 ≤ cap k)
      (g : ℕ → ℝ → Packet)
      (hg : ∀ k n : ℕ, (k : ℝ) ≤ length n →
        MemLp (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
        eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (cap k)),
    let H (r : I) := J r ×ˢ (Finset.univ : Finset (Fin C))
    let S (r : I) := (H r).image (shell r)
    let a (r : I) := rootShellCollarMask (H r) (shell r) (profile r)
    let ha (r : I) := measurable_rootShellCollarMask (H r) (shell r) (profile r) (hMeas r)
    let hab (r : I) (j : ℤ) (z : V × V) := by
      have hz := rootShellCollarMask_bounds (H r) (shell r) (profile r) (hprofile r) j z
      exact (abs_of_nonneg hz.1).trans_le hz.2
    let snapshot (r : I) := finiteRootVelocity (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (u r)
    let raw (n : ℕ) (t : ℝ) := if ht : t ∈ Icc (-(length n)) 0 then snapshot ⟨(n, t), ht⟩ else 0
    let projected (n : ℕ) (t : ℝ) :=
      rootPacketRealProjection (affinePhysicalLeray (D (frame n t)) (raw n t))
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ a b, a ∈ Icc (-(k : ℝ)) 0 →
      b ∈ Icc (-(k : ℝ)) 0 → a ≤ b →
      ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev σ (φ.toLp 2 vol) z →
        (⟪projected n b - projected n a, φ.toLp 2 vol⟫_ℂ).re = ∫ r in a..b, (⟪g n r, z⟫_ℂ).re) →
    ∃ (subseq : ℕ → ℕ) (W : C(ℝ, Packet)), StrictMono subseq ∧
      IsCompact (closure (W '' Iic 0)) ∧ d / 2 ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      (∀ t ≤ 0, rootPacketRealProjection (W t) = W t) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => projected (subseq n)) W atTop (Icc (-(k : ℝ)) 0) := by
  classical
  intro I terminal root hn hM center hEdge J hJ shell T hT hdyadic F hTube p hp hb hpartition ψ hψ
    profile hprofile hMeas hSupp u hbudget mark hmark B hB hplateau K hOne v hv vReal hReal
    A d hA hd hvNorm hcap hRead hTail σ hσ cap hcap₀ g hg H S a ha hab snapshot raw projected hMomentum
  have hCompact : IsCompact (closure (range snapshot)) :=
    isCompact_closure_rootShellCollarVelocity_of_causal_tubes hscale hR hpos hsum hU hE
      hCx hCw root hn hM center hEdge J hJ shell T hT hdyadic F hTube p hp hb hpartition ψ hψ
      profile hprofile hMeas hSupp u hbudget
  have hOn (r : I) : raw r.1.1 r.1.2 = snapshot r := dif_pos r.2
  have hRaw : IsCompact (closure (range fun r : I => raw r.1.1 r.1.2)) := by
    simp only [hOn]
    exact hCompact
  have hLower (n : ℕ) : d / 2 ≤ ‖projected n 0‖ := by
    let r := terminal n
    change d / 2 ≤ ‖rootPacketRealProjection (affinePhysicalLeray (D (frame n 0)) (raw n 0))‖
    rw [show raw n 0 = snapshot r from hOn r]
    have hi : mark n ∈ H r := hmark n
    exact norm_realAffineProjected_rootShellCollarVelocity_ge_of_detector (S r) (H r)
      (shell r) hi (Finset.mem_image_of_mem (shell r) hi) p hp hb (hpartition r) ψ hψ
      (profile r) (hMeas r) (hprofile r) hB (hplateau n) (hOne n) (D (frame n 0)) (u r) (v n)
      (hv n) (vReal n) (hReal n) hA hd (hvNorm n) (hcap n) (hRead n) (hTail n)
  exact exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm D hD hDi
    frame hlength raw hRaw (half_pos hd) hσ hcap₀ g hg hLower hMomentum

#print axioms exists_realProjectedAncientOrbit_of_causalCollarWeakMomentum

end NavierStokes
