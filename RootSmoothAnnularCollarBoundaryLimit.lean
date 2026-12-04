import RootAnnularRawForceLimit
import RootSmoothAnnularCollarForce

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

/-- The physical E¹⁰ collar term decays at the full annular rate. The
    projected equation supplies the transition force with its own
    fixed annular support. -/
theorem exists_tendsto_rootSmoothAnnularCollarForce_time
    {s r M L C : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {K Ktransition : Set V} (hK : IsCompact K) (hKt : IsCompact Ktransition)
    (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖) (hFloorTransition : ∀ ξ ∈ Ktransition, r ≤ ‖ξ‖)
    (p : 𝓢(V, ℂ)) (hP : ∀ ξ ∉ K, p ξ = 0)
    (B : ℕ → ℝ → V →L[ℝ] V) (ρ : ℕ → ℝ → Fin 3 → 𝓢(V, ℝ))
    (W Z₁ projected : ℕ → ℝ → Packet)
    (hTransition : ∀ n t, projected n t ∈ packetFourierBand Ktransition)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n))
    (hA : ∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L) :
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n a) (σ n b))
    let U (n : ℕ) (t : ℝ) := rootSmoothAnnularCollarForce p
      (B n t) (ρ n t) (W n t) (Z₁ n t) (projected n t)
    (∀ n, MemLp (U n) (4 / 3) (ν n)) →
    (∀ n, (eLpNorm (U n) (4 / 3) (ν n)).toReal ≤ C) →
    ∃ R : ℕ → Lp Packet (4 / 3) μ,
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (U n (σ n t)))) ∧
      (∀ n, ‖R n‖ ≤ (L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * C) *
        (q n) ^ (-s)) ∧
      Tendsto R atTop (𝓝 0) := by
  intro σ μ ν U hMem hCap
  have hUnion : ∀ ξ ∈ K ∪ Ktransition, r ≤ ‖ξ‖ := by
    intro ξ hξ
    rcases hξ with hξ | hξ
    · exact hFloor ξ hξ
    · exact hFloorTransition ξ hξ
  have hBand (n : ℕ) (t : ℝ) : U n t ∈ packetFourierBand (K ∪ Ktransition) :=
    rootSmoothAnnularCollarForce_mem_packetFourierBand p hP (B n t) (ρ n t) (W n t) (Z₁ n t)
      (projected n t) (hTransition n t)
  exact exists_tendsto_rootAnnularRawForce_time hs hr hL (hK.union hKt) hUnion
    q origin hq hlim a b A hdet hAcont offset hoffset D hDcont U hBand hA hD hMem hCap

end NavierStokes
