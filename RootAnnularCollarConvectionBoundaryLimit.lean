import RootActiveWindowCollarConvection
import RootAnnularRawForceLimit

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

set_option maxHeartbeats 1900000 in
/-- The three quadratic collar forces E¹¹, E¹² and E¹³ converge to zero
    on the root clock. Their representatives use the exact smooth output
    symbol and the complement of that symbol in the child velocity. -/
theorem exists_tendsto_rootAnnularCollarConvection_time
    {s r M L : ℝ} (hs : 0 < s) (hr : 0 < r) (hL : 0 ≤ L)
    {K : Set V} (hK : IsCompact K) (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖)
    (p : 𝓢(V, ℂ)) (hp : ∀ ξ, ‖p ξ‖ ≤ 1) (hsupp : ∀ ξ ∉ K, p ξ = 0)
    (q origin : ℕ → ℝ) (hq : ∀ n, 1 ≤ q n) (hlim : Tendsto q atTop atTop) (a b : ℝ)
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAcont : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDcont : ∀ n, Continuous (D n))
    (hA : ∀ n, ∀ t ∈ Icc a b, ‖(A n t).symm.toContinuousLinearMap‖ ≤ M)
    (hD : ∀ n, ∀ t ∈ Icc a b, ‖D n t‖ ≤ L)
    (w : ℕ → ℝ → Packet) (J : ℕ → Set ℝ) (hJ : ∀ n, MeasurableSet (J n))
    (gInv : ℕ → ℝ → C³ →L[ℂ] C³) (G : ℕ → ℝ → C³ ≃L[ℂ] C³)
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {E ℓ M₀ L₀ : ℝ} (hE : 0 ≤ E) (hM₀ : 0 ≤ M₀) (hL₀ : 0 ≤ L₀) :
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n a) (σ n b))
    (∀ n, ((ν n) (J n)).toReal ≤ ℓ) →
    (∀ n, AEStronglyMeasurable (w n) ((ν n).restrict (J n))) →
    (∀ n, ∀ᵐ t ∂(ν n).restrict (J n), ‖w n t‖ ≤ E) →
    (∀ n, AEStronglyMeasurable (gInv n) (ν n)) →
    (∀ n, ∀ᵐ t ∂ν n, ‖gInv n t‖ ≤ M₀) →
    (∀ n, ∀ᵐ t ∂ν n, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ L₀) →
    let Y (n : ℕ) (t : ℝ) := affineAnnularVelocity p (w n t)
    let C (n : ℕ) (t : ℝ) := w n t - Y n t
    let pair (i : Fin 3) (n : ℕ) := rootMixedConvectionInputs ((J n).indicator (Y n)) ((J n).indicator (C n)) i
    let coord (i : Fin 3) (n : ℕ) (t : ℝ) := schwartzCutoffL2 p
      (affineBesselConvectionL1 (G n t) (gInv n t) ((pair i n).1 t) ((pair i n).2 t))
    ∃ (B : Packet →L[ℝ] Packet) (R : Fin 3 → ℕ → Lp Packet (4 / 3) μ) (cap : Fin 3 → ℝ),
      (∀ i n t, B (coord i n t) ∈ packetFourierBand K ∧
        negativeBesselSnapshot 3 (by norm_num) (B (coord i n t)) = coord i n t) ∧
      (∀ i n, (R i n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (B (coord i n (σ n t))))) ∧
      (∀ i n, ‖R i n‖ ≤ cap i * (q n) ^ (-s)) ∧
      (∀ i, Tendsto (R i) atTop (𝓝 0)) ∧
      Tendsto (fun n => ∑ i, R i n) atTop (𝓝 0) := by
  classical
  intro σ μ ν hLength hw hWCap hInv hMetric hFrame Y C pair coord
  obtain ⟨B, hB⟩ := exists_rootActiveWindowAnnularCollarConvection hK p hp hsupp
  let P := rootMixedConvectionInputs E (2 * E)
  let C₀ (i : Fin 3) := ‖B‖ * ((L₀ * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M₀) *
    ((P i).1 * (P i).2)
  let c (i : Fin 3) := C₀ i * ℓ ^ (3 / 4 : ℝ)
  let cap (i : Fin 3) := L * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2) * c i
  have hChild (i : Fin 3) (n : ℕ) := hB (μ := ν n) (hJ n) (w n) (hw n) hE (hWCap n)
    (gInv n) (hInv n) hM₀ hL₀ (hMetric n) (G n) (hG n) (hGi n) (hFrame n) i
  have hNonneg : ∀ i, 0 ≤ C₀ i := by
    intro i
    have h₂ : 0 ≤ 2 * E := mul_nonneg (by norm_num) hE
    have hPair : 0 ≤ (P i).1 ∧ 0 ≤ (P i).2 := by
      fin_cases i
      · exact ⟨hE, h₂⟩
      · exact ⟨h₂, hE⟩
      · exact ⟨h₂, h₂⟩
    have hFactor : 0 ≤ ‖B‖ * ((L₀ * (3 * ((2 * Real.pi) * inverseBesselWeightTwoNorm))) * M₀) := by
      unfold inverseBesselWeightTwoNorm
      positivity
    exact mul_nonneg hFactor (mul_nonneg hPair.1 hPair.2)
  have hNorm (i : Fin 3) (n : ℕ) : (eLpNorm (fun t => B (coord i n t)) (4 / 3) (ν n)).toReal ≤ c i :=
    (hChild i n).2.2.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow ENNReal.toReal_nonneg (hLength n) (by norm_num)) (hNonneg i))
  have hSector (i : Fin 3) : ∃ R : ℕ → Lp Packet (4 / 3) μ,
      (∀ n, (R n : ℝ → Packet) =ᵐ[μ] fun t => negativeBesselSnapshot s hs.le
        (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
          (A n t) (hdet n t) (offset n t) (D n t) (B (coord i n (σ n t))))) ∧
      (∀ n, ‖R n‖ ≤ cap i * (q n) ^ (-s)) ∧ Tendsto R atTop (𝓝 0) :=
    exists_tendsto_rootAnnularRawForce_time hs hr hL hK hFloor q origin hq hlim a b
      A hdet hAcont offset hoffset D hDcont (fun n t => B (coord i n t))
      (fun n t => ((hChild i n).1 t).1) hA hD (fun n => (hChild i n).2.1) (hNorm i)
  choose R hR hDecay hTendsto using hSector
  refine ⟨B, R, cap, fun i n => (hChild i n).1, hR, hDecay, hTendsto, ?_⟩
  simpa only [Finset.sum_const_zero] using tendsto_finset_sum Finset.univ (fun i _ => hTendsto i)

end NavierStokes
