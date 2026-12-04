import CompactSupportL2PacketConstruction
import RealFieldComplexPacketPairing
import CompactChartTimeChange

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 2300000 in
/-- Pointwise time momentum with a common compact support gives a spatial
    L² path whose derivative represents the same source on the strip.
    The primitive extends the path differentiably past its endpoints. -/
theorem exists_packet_timeDerivative_of_compactSupported_realField
    {a b : ℝ} (hab : a ≤ b) (χ : V → ℝ) (hχc : HasCompactSupport χ)
    (field source : ℝ × V → Space) :
    let J := Icc a b
    ContinuousOn field (J ×ˢ univ) → ContinuousOn source (J ×ˢ univ) →
    (∀ t ∈ J, ∀ y ∉ tsupport χ, field (t, y) = 0) →
    (∀ t ∈ J, ∀ y ∉ tsupport χ, source (t, y) = 0) →
    (∀ t ∈ J, ∀ y ∈ tsupport χ,
      HasDerivWithinAt (fun s => field (s, y)) (source (t, y)) J t) →
    ∃ U G : ℝ → Packet, ContinuousOn G J ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, U t y = complexAffineVelocity (field (t, y))) ∧
      (∀ t ∈ J, ∀ᵐ y ∂vol, G t y = complexAffineVelocity (source (t, y))) ∧
      ∀ t ∈ J, HasDerivAt U (G t) t := by
  intro J hfield hsource hFieldZero hSourceZero hDeriv
  have hPackets (f : ℝ × V → Space) (h : ContinuousOn f (J ×ˢ univ))
      (hZero : ∀ t ∈ J, ∀ y ∉ tsupport χ, f (t, y) = 0) :
      ∃ v : ℝ → Packet, ContinuousOn v J ∧
        ∀ t ∈ J, ∀ᵐ y ∂vol, v t y = complexAffineVelocity (f (t, y)) := by
    apply exists_continuous_packet_of_joint_continuous_compactSupport χ hχc (fun z => complexAffineVelocity (f z))
      (complexAffineVelocityCLM.continuous.comp_continuousOn h)
    intro t ht y hy
    change complexAffineVelocityCLM (f (t, y)) = 0
    rw [hZero t ht y hy, map_zero]
  obtain ⟨U, _, hU⟩ := hPackets field hfield hFieldZero
  obtain ⟨G, hGc, hG⟩ := hPackets source hsource hSourceZero
  let g (t : ℝ) := G (projIcc a b hab t)
  have hg : Continuous g := hGc.restrict.comp continuous_projIcc
  have hOn (t : ℝ) (ht : t ∈ J) : g t = G t :=
    congrArg (fun x : Icc a b => G x) (projIcc_of_mem hab ht)
  let K := tsupport χ
  have hWeak (s : ℝ) (hs : s ∈ J) (φ : 𝓢(V, C³)) :
      ⟪U s, φ.toLp 2 vol⟫_ℝ - ⟪U a, φ.toLp 2 vol⟫_ℝ =
        ∫ t in a..s, ⟪g t, φ.toLp 2 vol⟫_ℝ := by
    let Φ (y : V) := complexPacketRealVelocity (φ y)
    let f (z : V × ℝ) := dotVelocity (Φ z.1) (field (z.2, z.1))
    let r (z : V × ℝ) := dotVelocity (Φ z.1) (source (z.2, z.1))
    have hΦ : Continuous Φ := complexPacketRealVelocity.continuous.comp φ.continuous
    have hSub : Icc a s ⊆ J := Icc_subset_Icc_right hs.2
    have hscalar (w : ℝ × V → Space) (hw : ContinuousOn w (J ×ˢ univ)) :
        ContinuousOn (fun z : V × ℝ => dotVelocity (Φ z.1) (w (z.2, z.1))) (K ×ˢ Icc a s) := by
      have hW := hw.comp continuous_swap.continuousOn
        (show MapsTo Prod.swap (K ×ˢ Icc a s) (J ×ˢ univ) from fun _ hz => ⟨hSub hz.2, mem_univ _⟩)
      have hTest := (hΦ.comp continuous_fst).continuousOn (s := K ×ˢ Icc a s)
      exact continuousOn_finset_sum _ fun i _ =>
        ((continuous_apply i).comp_continuousOn hTest).mul ((continuous_apply i).comp_continuousOn hW)
    have hFTC := compactChart_integral_time_change hχc hs.1 f r (hscalar _ hfield) (hscalar _ hsource) (by
      intro y hy t ht
      change HasDerivWithinAt (fun q => dotVelocity (Φ y) (field (q, y)))
        (dotVelocity (Φ y) (source (t, y))) (Icc a s) t
      unfold dotVelocity
      apply HasDerivWithinAt.fun_sum
      intro i _
      exact ((hasDerivWithinAt_pi.mp (hDeriv t (hSub ht) y hy)) i).const_mul (Φ y i) |>.mono hSub)
    have hRead (v : Packet) (w : V → Space) (hRep : ∀ᵐ y ∂vol, v y = complexAffineVelocity (w y))
        (hZero : ∀ y ∉ K, w y = 0) :
        (∫ y in K, dotVelocity (Φ y) (w y) ∂vol) = ⟪v, φ.toLp 2 vol⟫_ℝ := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => by
        rw [hZero y hy]
        simp [dotVelocity])]
      exact (realField_complexPacket_pairing v (φ.toLp 2 vol) w φ hRep
        (SchwartzMap.coeFn_toLp φ 2 vol)).2
    rw [show (∫ y in K, f (y, s) ∂vol) = ⟪U s, φ.toLp 2 vol⟫_ℝ from
        hRead (U s) (fun y => field (s, y)) (hU s hs) (hFieldZero s hs),
      show (∫ y in K, f (y, a) ∂vol) = ⟪U a, φ.toLp 2 vol⟫_ℝ from
        hRead (U a) (fun y => field (a, y)) (hU a ⟨le_rfl, hab⟩) (hFieldZero a ⟨le_rfl, hab⟩)] at hFTC
    refine hFTC.trans (intervalIntegral.integral_congr ?_)
    intro τ hτ
    have hτ' := hSub (by simpa only [uIcc_of_le hs.1] using hτ)
    change (∫ y in K, dotVelocity (Φ y) (source (τ, y)) ∂vol) =
      ⟪g τ, φ.toLp 2 vol⟫_ℝ
    rw [hOn τ hτ']
    exact hRead (G τ) (fun y => source (τ, y)) (hG τ hτ') (hSourceZero τ hτ')
  have hPrimitive (s : ℝ) (hs : s ∈ J) : U s = U a + ∫ t in a..s, g t := by
    let v := U a + ∫ t in a..s, g t
    have hTest (φ : 𝓢(V, C³)) : ⟪U s, φ.toLp 2 vol⟫_ℝ = ⟪v, φ.toLp 2 vol⟫_ℝ := by
      let L := innerSL ℝ (φ.toLp 2 vol)
      have hInt : (∫ t in a..s, ⟪g t, φ.toLp 2 vol⟫_ℝ) =
          ⟪(∫ t in a..s, g t), φ.toLp 2 vol⟫_ℝ := by
        calc
          _ = ∫ t in a..s, ⟪φ.toLp 2 vol, g t⟫_ℝ :=
            intervalIntegral.integral_congr (fun t _ => real_inner_comm _ _)
          _ = ⟪φ.toLp 2 vol, (∫ t in a..s, g t)⟫_ℝ :=
            L.intervalIntegral_comp_comm (μ := (volume : Measure ℝ)) (hg.intervalIntegrable a s)
          _ = _ := real_inner_comm _ _
      rw [show ⟪v, φ.toLp 2 vol⟫_ℝ = ⟪U a, φ.toLp 2 vol⟫_ℝ +
          ⟪(∫ t in a..s, g t), φ.toLp 2 vol⟫_ℝ from inner_add_left _ _ _, ← hInt]
      exact ((sub_eq_iff_eq_add).mp (hWeak s hs φ)).trans (add_comm _ _)
    have hClosed : IsClosed {ψ : Packet | ⟪U s, ψ⟫_ℝ = ⟪v, ψ⟫_ℝ} :=
      isClosed_eq (innerSL ℝ (U s)).continuous (innerSL ℝ v).continuous
    have hRange : range (SchwartzMap.toLpCLM ℂ C³ 2 vol) ⊆ {ψ : Packet | ⟪U s, ψ⟫_ℝ = ⟪v, ψ⟫_ℝ} := by
      rintro _ ⟨φ, rfl⟩
      exact hTest φ
    have hAll (ψ : Packet) : ⟪U s, ψ⟫_ℝ = ⟪v, ψ⟫_ℝ :=
      closure_minimal hRange hClosed (SchwartzMap.denseRange_toLpCLM (by simp) ψ)
    apply sub_eq_zero.mp
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    rw [inner_sub_left, hAll, sub_self]
  let extended (t : ℝ) := U a + ∫ s in a..t, g s
  refine ⟨extended, G, hGc, ?_, hG, ?_⟩
  · intro t ht
    rw [show extended t = U t from (hPrimitive t ht).symm]
    exact hU t ht
  · intro t ht
    rw [← hOn t ht]
    exact (intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter volume (𝓝 t)) hg.continuousAt).const_add (U a)

#print axioms exists_packet_timeDerivative_of_compactSupported_realField

end NavierStokes
