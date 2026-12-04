import RootPacketRealProjection
import AffineBesselTime

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- A fixed compact class of frames and a compact closure of finite-mask
    snapshots give a compact closure of the physical projected snapshots. -/
theorem isCompact_closure_realAffineProjectedSnapshots {X I : Type*}
    [TopologicalSpace X] [CompactSpace X]
    (D : X → C³ ≃L[ℂ] C³)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hDi : Continuous fun x => (D x).symm.toContinuousLinearMap)
    (frame : I → X) (u : I → Packet) (hu : IsCompact (closure (range u))) :
    IsCompact (closure (range fun i =>
      rootPacketRealProjection (affinePhysicalLeray (D (frame i)) (u i)))) := by
  let F := Lp.fourierTransformₗᵢ V C³
  let G (z : X × Packet) := rootPacketRealProjection (affinePhysicalLeray (D z.1) z.2)
  have hP : Continuous (fun z : X × Packet => affineBesselLerayCoordinate (D z.1)) :=
    (continuous_affineBesselLerayCoordinate hD hDi).comp continuous_fst
  have hG : Continuous G := rootPacketRealProjection.continuous.comp
    (F.symm.continuous.comp (hP.clm_apply (F.continuous.comp continuous_snd)))
  apply ((isCompact_univ.prod hu).image hG).closure_of_subset
  rintro _ ⟨i, rfl⟩
  exact ⟨(frame i, u i), ⟨mem_univ _, subset_closure (mem_range_self i)⟩, rfl⟩

set_option maxHeartbeats 2800000 in
/-- Compact root snapshots and weak momentum yield a physical ancient
    orbit. A lower bound for the actual projected terminal norm passes
    to the limit. -/
theorem exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : X → C³ ≃L[ℂ] C³)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hDi : Continuous fun x => (D x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (raw : ℕ → ℝ → Packet)
    (hraw : IsCompact (closure (range fun z : {z : ℕ × ℝ // z.2 ∈ Icc (-(L z.1)) 0} =>
      raw z.1.1 z.1.2)))
    {δ : ℝ} (hδ : 0 < δ)
    {σ : ℝ} (hσ : 0 ≤ σ) {cap : ℕ → ℝ} (hcap : ∀ k, 0 ≤ cap k)
    (g : ℕ → ℝ → Packet)
    (hg : ∀ k n : ℕ, (k : ℝ) ≤ L n →
      MemLp (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (cap k)) :
    let u (n : ℕ) (t : ℝ) :=
      rootPacketRealProjection (affinePhysicalLeray (D (frame n t)) (raw n t))
    (∀ n, δ ≤ ‖u n 0‖) →
    (∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ a b, a ∈ Icc (-(k : ℝ)) 0 →
      b ∈ Icc (-(k : ℝ)) 0 → a ≤ b →
      ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev σ (φ.toLp 2 vol) z →
        (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ r in a..b, (⟪g n r, z⟫_ℂ).re) →
    ∃ (subseq : ℕ → ℕ) (W : C(ℝ, Packet)), StrictMono subseq ∧
      IsCompact (closure (W '' Iic 0)) ∧ δ ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      (∀ t ≤ 0, rootPacketRealProjection (W t) = W t) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (subseq n)) W atTop (Icc (-(k : ℝ)) 0) := by
  intro u hterminal hmomentum
  let Domain := {z : ℕ × ℝ // z.2 ∈ Icc (-(L z.1)) 0}
  let K := closure (range fun z : Domain => u z.1.1 z.1.2)
  have hK : IsCompact K := isCompact_closure_realAffineProjectedSnapshots D hD hDi
    (fun z : Domain => frame z.1.1 z.1.2) (fun z : Domain => raw z.1.1 z.1.2) hraw
  have hku (n : ℕ) (t : ℝ) (ht : t ∈ Icc (-(L n)) 0) : u n t ∈ K :=
    subset_closure ⟨⟨(n, t), ht⟩, rfl⟩
  let scalarTower : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
  obtain ⟨subseq, W, hsubseq, hcompact, hbound, hconv⟩ :=
    @exists_compact_ancient_orbit_of_bessel_weak_momentum C³ _ _ _ scalarTower
      σ hσ K hK L hL u hku cap hcap g hg hmomentum _ hterminal
  have hnonzero : W 0 ≠ 0 := by
    intro hzero
    rw [hzero, norm_zero] at hbound
    exact (not_le_of_gt hδ) hbound
  refine ⟨subseq, W, hsubseq, hcompact, hbound, hnonzero, ?_, hconv⟩
  intro t ht
  obtain ⟨k, hk⟩ := exists_nat_ge (-t)
  have hwin : t ∈ Icc (-(k : ℝ)) 0 := ⟨neg_le.mp hk, ht⟩
  have hClosed : IsClosed {v : Packet | rootPacketRealProjection v = v} :=
    isClosed_eq rootPacketRealProjection.continuous continuous_id
  apply hClosed.mem_of_tendsto ((hconv k).tendsto_at hwin)
  refine Eventually.of_forall fun n => ?_
  let q := affinePhysicalLeray (D (frame (subseq n) t)) (raw (subseq n) t)
  exact rootPacketRealProjection_eq_self_of_real_input
    (rootPacketRealProjection q) (fun x => complexPacketRealVelocity (q x))
    (coeFn_rootPacketRealProjection q)

set_option maxHeartbeats 2800000 in
/-- The projected real root fields have a common ancient limit under the
    stripwise weak momentum bounds. A fixed positive affine-metric detector
    at time zero gives a quantitative lower bound for its terminal norm. -/
theorem exists_realProjectedAncientOrbit_of_rootWeakMomentum
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (D : X → C³ ≃L[ℂ] C³)
    (hD : Continuous fun x => (D x).toContinuousLinearMap)
    (hDi : Continuous fun x => (D x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {L : ℕ → ℝ} (hL : Tendsto L atTop atTop)
    (raw : ℕ → ℝ → Packet)
    (hraw : IsCompact (closure (range fun z : {z : ℕ × ℝ // z.2 ∈ Icc (-(L z.1)) 0} =>
      raw z.1.1 z.1.2)))
    (terminalInput : ℕ → Packet)
    {δ M U : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hU : 0 < U)
    (hframe : ∀ n, ‖(D (frame n 0)).toContinuousLinearMap‖ ≤ M)
    {σ : ℝ} (hσ : 0 ≤ σ) {cap : ℕ → ℝ} (hcap : ∀ k, 0 ≤ cap k)
    (g : ℕ → ℝ → Packet)
    (hg : ∀ k n : ℕ, (k : ℝ) ≤ L n →
      MemLp (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (g n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (cap k)) :
    let u (n : ℕ) (t : ℝ) :=
      rootPacketRealProjection (affinePhysicalLeray (D (frame n t)) (raw n t))
    let metric (n : ℕ) := (D (frame n 0)).toContinuousLinearMap.compLpL 2 vol
    (∀ n, ‖metric n (terminalInput n)‖ ≤ U) →
    (∀ n, δ ≤ (⟪metric n (u n 0), metric n (terminalInput n)⟫_ℂ).re) →
    (∀ k n : ℕ, (k : ℝ) ≤ L n → ∀ a b, a ∈ Icc (-(k : ℝ)) 0 →
      b ∈ Icc (-(k : ℝ)) 0 → a ≤ b →
      ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev σ (φ.toLp 2 vol) z →
        (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ r in a..b, (⟪g n r, z⟫_ℂ).re) →
    ∃ (subseq : ℕ → ℕ) (W : C(ℝ, Packet)), StrictMono subseq ∧
      IsCompact (closure (W '' Iic 0)) ∧ δ / (M * U) ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      (∀ t ≤ 0, rootPacketRealProjection (W t) = W t) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (subseq n)) W atTop (Icc (-(k : ℝ)) 0) := by
  intro u metric hinput hdet hmomentum
  have hterminal (n : ℕ) : δ / (M * U) ≤ ‖u n 0‖ := by
    have hLnorm : ‖metric n (u n 0)‖ ≤ M * ‖u n 0‖ := (metric n).le_of_opNorm_le
      ((ContinuousLinearMap.norm_compLpL_le _).trans (hframe n)) _
    apply (div_le_iff₀ (mul_pos hM hU)).2
    calc
      δ ≤ (⟪metric n (u n 0), metric n (terminalInput n)⟫_ℂ).re := hdet n
      _ ≤ ‖metric n (u n 0)‖ * ‖metric n (terminalInput n)‖ :=
        (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
      _ ≤ (M * ‖u n 0‖) * U := mul_le_mul hLnorm (hinput n) (norm_nonneg _)
        (mul_nonneg hM.le (norm_nonneg _))
      _ = _ := by ring
  exact exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm
    D hD hDi frame hL raw hraw (div_pos hδ (mul_pos hM hU)) hσ hcap g hg hterminal hmomentum

#print axioms exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm
#print axioms exists_realProjectedAncientOrbit_of_rootWeakMomentum

end NavierStokes
