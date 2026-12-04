import RootMaskedCollarForce
import RootProjectedStressForce

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : Fact (1 ≤ (4 / 3 : ℝ≥0∞)) := ⟨by
  apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
  norm_num [ENNReal.toReal_div]⟩

private theorem eLpNorm_fourThirds_le_of_ae_bound_local
    {μ : Measure ℝ} [IsFiniteMeasure μ] {f : ℝ → Packet} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ t ∂μ, ‖f t‖ ≤ C) :
    eLpNorm f (4 / 3) μ ≤ ENNReal.ofReal (C * (μ Set.univ).toReal ^ (3 / 4 : ℝ)) := by
  have hb := eLpNorm_le_of_ae_bound (p := (4 / 3 : ℝ≥0∞)) h
  have hr : ((4 / 3 : ℝ≥0∞).toReal)⁻¹ = (3 / 4 : ℝ) := by norm_num [ENNReal.toReal_div]
  rw [hr] at hb
  have hm := measure_ne_top μ Set.univ
  have hfinite := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 4) hm)
    (ENNReal.ofReal_ne_top (r := C))
  have hn := ENNReal.toReal_mono hfinite hb
  have hf : eLpNorm f (4 / 3) μ ≠ ⊤ := ne_top_of_le_ne_top hfinite hb
  rw [← ENNReal.ofReal_toReal hf]
  exact ENNReal.ofReal_le_ofReal (by
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC, mul_comm] using hn)

set_option maxHeartbeats 650000 in
private theorem exists_norm_toLp_bandedChildDerivative_le_negativeCoordinate
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} (d : ℝ → Packet),
      (∀ᵐ t ∂μ, d t ∈ packetFourierBand K) →
      let z (t : ℝ) := negativeBesselSnapshot s hs (d t)
      ∀ hz : MemLp z (4 / 3) μ, ∃ hd : MemLp d (4 / 3) μ,
        ‖hd.toLp d‖ ≤ C * ‖hz.toLp z‖ := by
  obtain ⟨Q, hQ⟩ := exists_root_bandedForce_realization hK s hs
  refine ⟨‖Q‖, norm_nonneg _, ?_⟩
  intro μ d hBand z hz
  have hRaw : Q ∘ z =ᵐ[μ] d := hBand.mono fun t ht => by
    have hFourier : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (d t) : Packet) ξ = 0 := ht
    have hSupp : ∀ᵐ ξ ∂vol, ξ ∉ K → z t ξ = 0 := by
      filter_upwards [hFourier, represents_negativeBesselSnapshot s hs (d t)] with ξ hξ hWeight hOut
      change z t ξ = annularSobolevWeight (-s) ξ • (𝓕 (d t) : Packet) ξ at hWeight
      rw [hWeight, hξ hOut]
      apply PiLp.ext
      intro i
      change annularSobolevWeight (-s) ξ • (0 : ℂ) = 0
      rw [Complex.real_smul, mul_zero]
    exact negativeBesselSnapshot_injective s hs (hQ (z t) hSupp).2
  have hd : MemLp d (4 / 3) μ := (Q.comp_memLp' hz).ae_eq hRaw
  refine ⟨hd, ?_⟩
  have hdBound : ∀ᵐ t ∂μ, ‖d t‖ ≤ ‖(‖Q‖ • z) t‖ := hRaw.mono fun t ht => by
    change Q (z t) = d t at ht
    change ‖d t‖ ≤ ‖‖Q‖ • z t‖
    rw [← ht, norm_smul, Real.norm_of_nonneg (norm_nonneg Q)]
    exact Q.le_opNorm _
  calc
    ‖hd.toLp d‖ ≤ (eLpNorm (‖Q‖ • z) (4 / 3) μ).toReal := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_mono (hz.const_smul ‖Q‖).eLpNorm_lt_top.ne (eLpNorm_mono_ae hdBound)
    _ = ‖Q‖ * ‖hz.toLp z‖ := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg Q),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg Q), Lp.norm_toLp]

set_option maxHeartbeats 900000 in
private theorem memLp_childDerivative_coordinate_of_equation
    {μ : Measure ℝ} [IsFiniteMeasure μ]
    (z linear quadratic : ℝ → Packet) (source : Fin 4 → ℝ → Packet)
    {Blin Bquad : ℝ} (hBlin : 0 ≤ Blin) (hBquad : 0 ≤ Bquad)
    (hLin : AEStronglyMeasurable linear μ) (hQuad : AEStronglyMeasurable quadratic μ)
    (hLinCap : ∀ᵐ t ∂μ, ‖linear t‖ ≤ Blin) (hQuadCap : ∀ᵐ t ∂μ, ‖quadratic t‖ ≤ Bquad)
    (hSource : ∀ i, MemLp (source i) (4 / 3) μ)
    (hEq : ∀ᵐ t ∂μ, z t + linear t + quadratic t = ∑ i, source i t) :
    MemLp z (4 / 3) μ ∧ eLpNorm z (4 / 3) μ ≤
      ENNReal.ofReal ((Blin + Bquad) * (μ Set.univ).toReal ^ (3 / 4 : ℝ)) +
        ∑ i, eLpNorm (source i) (4 / 3) μ := by
  let F (t : ℝ) := ∑ i : Fin 4, source i t
  let G (t : ℝ) := linear t + quadratic t
  have hF : MemLp F (4 / 3) μ := memLp_finset_sum Finset.univ (fun i _ => hSource i)
  have hGMeas : AEStronglyMeasurable G μ := hLin.add hQuad
  have hGCap : ∀ᵐ t ∂μ, ‖G t‖ ≤ Blin + Bquad := by
    filter_upwards [hLinCap, hQuadCap] with t hL hQ
    exact (norm_add_le _ _).trans (add_le_add hL hQ)
  have hG : MemLp G (4 / 3) μ := MemLp.of_bound hGMeas _ hGCap
  have hEz : z =ᵐ[μ] F + (-G) := hEq.mono fun t ht => by
    change z t + linear t + quadratic t = F t at ht
    change z t = F t + -(linear t + quadratic t)
    rw [← ht]
    abel
  have hz : MemLp z (4 / 3) μ := (memLp_congr_ae hEz).mpr (hF.add hG.neg)
  have hp' := (inferInstance : Fact (1 ≤ (4 / 3 : ℝ≥0∞))).out
  have hFnorm : eLpNorm F (4 / 3) μ ≤ ∑ i, eLpNorm (source i) (4 / 3) μ := by
    have hF' : F = ∑ i : Fin 4, source i := funext fun t => (Finset.sum_apply t Finset.univ source).symm
    rw [hF']
    exact eLpNorm_sum_le (fun i _ => (hSource i).aestronglyMeasurable) hp'
  have hGnorm := eLpNorm_fourThirds_le_of_ae_bound_local (add_nonneg hBlin hBquad) hGCap
  refine ⟨hz, ?_⟩
  rw [eLpNorm_congr_ae hEz]
  calc
    eLpNorm (F + (-G)) (4 / 3) μ ≤ eLpNorm F (4 / 3) μ + eLpNorm (-G) (4 / 3) μ :=
      eLpNorm_add_le hF.aestronglyMeasurable hG.neg.aestronglyMeasurable hp'
    _ = eLpNorm G (4 / 3) μ + eLpNorm F (4 / 3) μ := by rw [eLpNorm_neg, add_comm]
    _ ≤ _ := add_le_add hGnorm hFnorm

set_option maxHeartbeats 550000 in
/-- The projected localized child equation bounds the actual projected
    time derivative in `L^(4/3)` with spatial `L²` norm. The linear terms
    include the affine transport, drift and diffusion of the spatially
    localized input. Their slice bounds and the projected quadratic slice
    bound are recorded separately from the four measured source sectors. -/
theorem exists_memLp_fixedAnnulus_childDerivative_of_projectedEquation
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ {μ : Measure ℝ} [IsFiniteMeasure μ] {J : Set ℝ}
    {p : V → ℝ} (hp : Measurable p) (hp₁ : ∀ ξ, |p ξ| ≤ 1) (hP : ∀ ξ ∉ K, p ξ = 0)
    (w linear quadratic : ℝ → Packet) (source : Fin 4 → ℝ → Packet)
    {Blin Bquad : ℝ} (hBlin : 0 ≤ Blin) (hBquad : 0 ≤ Bquad)
    (hLin : AEStronglyMeasurable linear μ) (hQuad : AEStronglyMeasurable quadratic μ)
    (hLinCap : ∀ᵐ t ∂μ, ‖linear t‖ ≤ Blin) (hQuadCap : ∀ᵐ t ∂μ, ‖quadratic t‖ ≤ Bquad)
    (hSource : ∀ i, MemLp (source i) (4 / 3) μ),
    let d (t : ℝ) := rootFrequencyProjectedForce p hp hp₁ (derivWithin w J t)
    (∀ᵐ t ∂μ, negativeBesselSnapshot s hs (d t) + linear t + quadratic t = ∑ i, source i t) →
    ∃ hd : MemLp d (4 / 3) μ,
      ‖hd.toLp d‖ ≤ C * ((Blin + Bquad) * (μ Set.univ).toReal ^ (3 / 4 : ℝ) +
        ∑ i, ‖(hSource i).toLp (source i)‖) := by
  obtain ⟨C, hC, hLift⟩ := exists_norm_toLp_bandedChildDerivative_le_negativeCoordinate hK hs
  refine ⟨C, hC, ?_⟩
  intro μ _ J p hp hp₁ hP w linear quadratic source Blin Bquad hBlin hBquad hLin hQuad hLinCap hQuadCap hSource d hEq
  have hBand : ∀ᵐ t ∂μ, d t ∈ packetFourierBand K := Eventually.of_forall fun t => by
    dsimp only [d]
    exact rootFrequencyProjectedForce_mem_packetFourierBand hp hp₁ hP (derivWithin w J t)
  obtain ⟨hz, hzBound⟩ := memLp_childDerivative_coordinate_of_equation
    (fun t => negativeBesselSnapshot s hs (d t)) linear quadratic source hBlin hBquad
    hLin hQuad hLinCap hQuadCap hSource hEq
  obtain ⟨hd, hdBound⟩ := hLift d hBand hz
  let S := (Blin + Bquad) * (μ Set.univ).toReal ^ (3 / 4 : ℝ)
  have hS : 0 ≤ S := by dsimp only [S]; positivity
  have hsum : (∑ i : Fin 4, eLpNorm (source i) (4 / 3) μ) =
      ENNReal.ofReal (∑ i, ‖(hSource i).toLp (source i)‖) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _)]
    apply Finset.sum_congr rfl
    intro i _
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal (hSource i).eLpNorm_lt_top.ne]
  change _ ≤ ENNReal.ofReal S + ∑ i, eLpNorm (source i) (4 / 3) μ at hzBound
  rw [hsum, ← ENNReal.ofReal_add hS (Finset.sum_nonneg fun _ _ => norm_nonneg _)] at hzBound
  refine ⟨hd, hdBound.trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
  have hnorm : 0 ≤ S + ∑ i, ‖(hSource i).toLp (source i)‖ :=
    add_nonneg hS (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hzBound
  rw [ENNReal.toReal_ofReal hnorm] at hreal
  simpa only [Lp.norm_toLp] using hreal

end NavierStokes
