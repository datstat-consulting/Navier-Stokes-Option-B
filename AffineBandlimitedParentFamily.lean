import AffineRaisedFrameApproximation
import AffineBandlimitedEnvelope
import AffineLoweredMetricSolenoidal
import AffineFixedEnvelopeParent

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxHeartbeats 4000000 in
/-- At a fixed stage, every charged whole bundle of transported snapshots
    has an earlier metric-solenoidal detector in one preassigned finite
    band-limited envelope. -/
theorem exists_bandlimitedEnvelope_metric_parents_for_transported_bundles
    {X ι F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (A : X → V ≃L[ℝ] V) (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous fun x => (A x).toContinuousLinearMap)
    (G : X → C³ ≃L[ℂ] C³)
    (hG : Continuous fun x => (G x).toContinuousLinearMap)
    (hGi : Continuous fun x => (G x).symm.toContinuousLinearMap)
    {E inputCap cap S d C : ℝ} (hE : 0 ≤ E) (hinputCap : 0 ≤ inputCap)
    (hcap : 0 ≤ cap) (hS : 0 < S) (hd : 0 < d) (hC : 0 < C)
    (hGnorm : ∀ x, ‖(G x).toContinuousLinearMap‖ ≤ E)
    (hGinorm : ∀ x, ‖(G x).symm.toContinuousLinearMap‖ ≤ E)
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (index : ι → X) (u : ι → Packet) (hu : ∀ i, ‖u i‖ ≤ inputCap)
    (p : 𝓢(V, ℂ)) (K : Set V) (hp : ∀ ξ ∉ K, p ξ = 0)
    (hcapSnapshot : ∀ i, ‖affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))‖ ≤ cap) :
    let original (i : ι) := affineAnnularVelocity p
      (transportedAffineProjectedShortTimeAntiWick (A (index i)) (hdet (index i)) (G (index i)) m ψ hψ (u i))
    let raised (i : ι) := affineRaisedPacket (G (index i)) (original i)
    let gap := min (S / 4) (d / (8 * C * (cap + 1) ^ 2))
    ∃ centers : Finset Packet, ∃ envelope : Submodule ℝ Packet, FiniteDimensional ℝ envelope ∧
      envelope ≤ packetFourierBand K ∧
      (∀ z ∈ centers, z ∈ annularSolenoidalPacketClass p ∧
        (∀ᵐ ξ ∂(volume : Measure V), ξ ∉ K → (𝓕 z : Packet) ξ = 0)) ∧
      (∀ z ∈ Submodule.span ℝ (↑centers : Set Packet),
        affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) z = z) ∧
      let W := Submodule.span ℝ (↑centers : Set Packet)
      letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
      ∀ (a b : ℝ), a ≤ b → b - a ≤ S →
      ∀ (which : ℝ → ι) (B : ℝ → Packet →L[ℝ] Packet →L[ℝ] F),
        (∀ t ∈ Icc a b, ‖B t‖ ≤ C) →
        IntervalIntegrable (fun t => B t (original (which t)) (original (which t))) volume a b →
        IntervalIntegrable (fun t =>
          let j := which t
          let projected := affineLoweredPacket (G (index j)) (W.starProjection (raised j))
          B t projected projected) volume a b →
        2 * d ≤ ‖∫ t in a..b, B t (original (which t)) (original (which t))‖ →
        ∃ t ∈ Icc a (b - gap), ∃ φ : Packet, φ ∈ envelope ∧ ‖φ‖ = 1 ∧
          affinePhysicalLeray (G (index (which t))) φ = φ ∧
          Real.sqrt (d / (4 * C * S)) / 2 ≤ ⟪original (which t), φ⟫_ℝ := by
  intro original raised gap
  let ε := min 1 (min (d / (8 * C * S * (2 * cap + 1))) (Real.sqrt (d / (4 * C * S)) / 2))
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hεone : ε ≤ 1 := min_le_left _ _
  have hεbudget : ε ≤ d / (8 * C * S * (2 * cap + 1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hεparent : ε ≤ Real.sqrt (d / (4 * C * S)) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨centers, hcenters, hsol, happrox⟩ :=
    exists_framewise_lowered_solenoidal_approximation A hdet hA G hG hGi
      hE hinputCap hε hGnorm hGinorm m ψ hψ index u hu p K hp
  obtain ⟨envelope, hfinite, hband, hcover⟩ :=
    exists_bandlimited_lowering_envelope K centers (fun z hz => (hcenters z hz).2)
  refine ⟨centers, envelope, hfinite, hband, hcenters, hsol, ?_⟩
  dsimp only
  intro a b hab hwidth which B hB hfull hprojected hcharge
  let W := Submodule.span ℝ (↑centers : Set Packet)
  letI : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ centers.finite_toSet
  let projected (t : ℝ) := affineLoweredPacket (G (index (which t))) (W.starProjection (raised (which t)))
  have hmem (t : ℝ) : W.starProjection (raised (which t)) ∈ W := W.starProjection_apply_mem _
  have henv (t : ℝ) : projected t ∈ envelope := hcover (G (index (which t))) _ (hmem t)
  have happrox' (t : ℝ) : ‖original (which t) - projected t‖ ≤ ε := (happrox (which t)).le
  have hmetric (t : ℝ) : affinePhysicalLeray (G (index (which t))) (projected t) = projected t :=
    affineLoweredPacket_is_metric_solenoidal _ _ (hsol _ (hmem t))
  exact exists_fixedEnvelope_metric_parent_of_charged_approximation hab hS hwidth hd hC hcap
    hε.le hεone hεbudget hεparent envelope (fun t => G (index (which t))) B
    (fun t => original (which t)) projected hB (fun t _ => hcapSnapshot (which t))
    (fun t _ => happrox' t) (fun t _ => henv t) (fun t _ => hmetric t)
    hfull hprojected hcharge

end NavierStokes
