import RootAnnularForceEnergyWork
import RootLacunaryEnergyPairing

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1950000 in
/-- A physical force row of the signed ledger is identified through its
    negative Bessel coordinate. A uniformly supported child source yields
    vanishing work when its measured source cap times the half-scale factor
    tends to zero. The test is the actual localized metric velocity. -/
theorem integrable_and_tendsto_rootAnnularLedgerEnergyWork
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s)
    {a b T L M U ρ : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L) (hM : 0 ≤ M) (hU : 0 ≤ U) (hρ : ρ ≠ 0)
    (χ : 𝓢(V, ℂ))
    (left right origin q E : ℕ → ℝ) (hWindow : ∀ n, q n ^ 2 * (right n - left n) ≤ T)
    (hLeft : ∀ n, a ≤ left n) (hRight : ∀ n, right n ≤ b) (hOrd : ∀ n, left n ≤ right n)
    (hq : ∀ n, 1 ≤ q n) (hSmall : Tendsto (fun n => E n * (q n) ^ (-(1 / 2) : ℝ)) atTop (𝓝 0))
    (A : ℕ → ℝ → V ≃L[ℝ] V) (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hAc : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (offset : ℕ → ℝ → V) (hoffset : ∀ n, Continuous (offset n))
    (D : ℕ → ℝ → C³ →L[ℂ] C³) (hDc : ∀ n, Continuous (D n))
    (metric : ℕ → ℝ → C³ →L[ℂ] C³) (velocity actual child source : ℕ → ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Icc a b)
    let I (n : ℕ) := Icc (left n) (right n)
    let σ (n : ℕ) (t : ℝ) := q n ^ 2 * (t - origin n)
    let ν (n : ℕ) := (volume : Measure ℝ).restrict (Icc (σ n (left n)) (σ n (right n)))
    let pull (n : ℕ) (f : ℝ → Packet) (t : ℝ) := rootParabolicForcePacket (q n)
      (zero_lt_one.trans_le (hq n)) (A n t) (hdet n t) (offset n t) (D n t) (f (σ n t))
    let test (n : ℕ) (t : ℝ) := affineLocalizedEnergyVelocity χ ρ hρ (metric n t) (velocity n t)
    (∀ n, AEStronglyMeasurable (metric n) μ) → (∀ n, AEStronglyMeasurable (velocity n) μ) →
    (∀ n, ∀ᵐ t ∂μ, ‖metric n t‖ ≤ M) → (∀ n, ∀ᵐ t ∂μ, ‖velocity n t‖ ≤ U) →
    (∀ n, ∀ᵐ t ∂((volume : Measure ℝ).restrict (I n)), ‖D n t‖ ≤ L) →
    (∀ n, ∀ᵐ t ∂ν n, ∀ᵐ ξ ∂vol, ξ ∉ K → source n t ξ = 0) →
    (∀ n, MemLp (source n) (4 / 3) (ν n)) →
    (∀ n, (eLpNorm (source n) (4 / 3) (ν n)).toReal ≤ E n) →
    (∀ n, ∀ᵐ t ∂ν n, negativeBesselSnapshot s hs (child n t) = source n t) →
    (∀ n, ∀ᵐ t ∂μ, negativeBesselSnapshot s hs (actual n t) =
      negativeBesselSnapshot s hs ((I n).indicator (pull n (child n)) t)) →
    let work (n : ℕ) (t : ℝ) := (⟪actual n t, test n t⟫_ℂ).re
    (∀ n, Integrable (work n) μ) ∧ Tendsto (fun n => ∫ t, work n t ∂μ) atTop (𝓝 0) := by
  intro μ I σ ν pull test hmetric hv hmetricCap hvCap hD hSupport hSource hSourceCap
    hChild hActual work
  obtain ⟨B, hB⟩ := exists_rootBandedForce_energyWork_le hK hs
  let Mtest := (SchwartzMap.seminorm ℂ 0 0 χ) ^ 2 * M * U
  have hMtest : 0 ≤ Mtest := by dsimp only [Mtest]; positivity
  let C := (L * ‖B‖) * Mtest * T ^ (1 / 4 : ℝ)
  have hTestMeas (n : ℕ) : AEStronglyMeasurable (test n) μ :=
    aestronglyMeasurable_affineLocalizedEnergyVelocity χ ρ hρ (hmetric n) (hv n)
  have hTestCap (n : ℕ) : ∀ᵐ t ∂μ, ‖test n t‖ ≤ Mtest := by
    filter_upwards [hmetricCap n, hvCap n] with t hm hu
    exact (norm_affineLocalizedEnergyVelocity_le χ ρ hρ (metric n t) (velocity n t)).trans
      (by dsimp only [Mtest]; gcongr)
  have hWork (n : ℕ) : Integrable (work n) μ ∧
      |∫ t, work n t ∂μ| ≤ C * (E n * (q n) ^ (-(1 / 2) : ℝ)) := by
    have hsub : I n ⊆ Icc a b := Icc_subset_Icc (hLeft n) (hRight n)
    have hμn : μ.restrict (I n) = (volume : Measure ℝ).restrict (I n) :=
      Measure.restrict_restrict_of_subset hsub
    have hmeas : AEStronglyMeasurable (test n) ((volume : Measure ℝ).restrict (I n)) := by
      rw [← hμn]
      exact (hTestMeas n).mono_measure Measure.restrict_le_self
    have hcap : ∀ᵐ t ∂((volume : Measure ℝ).restrict (I n)), ‖test n t‖ ≤ Mtest := by
      rw [← hμn]
      exact ae_restrict_of_ae (hTestCap n)
    obtain ⟨hRep, _, _, hInt, hBound⟩ := hB (hq n) hT hL hMtest (origin n) (left n) (right n)
      (hOrd n) (hWindow n) (A n) (hdet n) (hAc n) (offset n) (hoffset n) (D n) (hDc n)
      (source n) (test n) (hD n) (hSupport n) (hSource n) (hSourceCap n) hmeas hcap
    have hChildEq : B ∘ source n =ᵐ[ν n] child n := by
      filter_upwards [hRep, hChild n] with t hz hzt
      exact negativeBesselSnapshot_injective s hs (hz.2.trans hzt.symm)
    have hClockEq : (fun t => B (source n (σ n t))) =ᵐ[(volume : Measure ℝ).restrict (I n)]
        fun t => child n (σ n t) :=
      (quasiMeasurePreserving_parabolicTime_on_Icc (zero_lt_one.trans_le (hq n)) (origin n)
        (left n) (right n)).tendsto_ae.eventually hChildEq
    have hPullEq : pull n (B ∘ source n) =ᵐ[(volume : Measure ℝ).restrict (I n)] pull n (child n) := by
      filter_upwards [hClockEq] with t ht
      exact congrArg (rootParabolicForcePacket (q n) (zero_lt_one.trans_le (hq n))
        (A n t) (hdet n t) (offset n t) (D n t)) ht
    have hPairEq : (fun t => (⟪pull n (B ∘ source n) t, test n t⟫_ℂ).re) =ᵐ[(volume : Measure ℝ).restrict (I n)]
        (fun t => (⟪pull n (child n) t, test n t⟫_ℂ).re) :=
      hPullEq.mono fun t ht => congrArg (fun f : Packet => (⟪f, test n t⟫_ℂ).re) ht
    have hIntRaw : Integrable (fun t => (⟪pull n (child n) t, test n t⟫_ℂ).re) (μ.restrict (I n)) := by
      rw [hμn]
      exact hInt.congr hPairEq
    have hInd := integrable_and_integral_indicator_rootEnergyWork measurableSet_Icc (pull n (child n)) (test n) hIntRaw
    have hWorkEq : work n =ᵐ[μ] fun t => (⟪(I n).indicator (pull n (child n)) t, test n t⟫_ℂ).re :=
      (hActual n).mono fun t ht => congrArg (fun f : Packet => (⟪f, test n t⟫_ℂ).re)
        (negativeBesselSnapshot_injective s hs ht)
    refine ⟨hInd.1.congr hWorkEq.symm, ?_⟩
    rw [integral_congr_ae hWorkEq, hInd.2, hμn, ← integral_congr_ae hPairEq]
    exact hBound.trans_eq (by dsimp only [C]; ring)
  refine ⟨fun n => (hWork n).1, ?_⟩
  have hlim : Tendsto (fun n => C * (E n * (q n) ^ (-(1 / 2) : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using hSmall.const_mul C
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa only [Real.norm_eq_abs] using (hWork n).2) hlim

end NavierStokes
