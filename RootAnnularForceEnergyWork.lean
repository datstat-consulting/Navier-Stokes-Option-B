import RootParabolicForceEnergyWork
import RootProjectedStressForce

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

set_option maxHeartbeats 1500000 in
/-- One inverse Sobolev multiplier converts the child's compactly supported
    source coordinate into the physical force used in the root energy work.
    Its cost depends only on the fixed child band and the Sobolev order. -/
theorem exists_rootBandedForce_energyWork_le
    {K : Set V} (hK : IsCompact K) {s : ℝ} (hs : 0 ≤ s) :
    ∃ B : Packet →L[ℝ] Packet, ∀ {q T L E M : ℝ}
      (hq : 1 ≤ q) (_ : 0 ≤ T) (_ : 0 ≤ L) (_ : 0 ≤ M)
      (origin a b : ℝ) (_ : a ≤ b) (_ : q ^ 2 * (b - a) ≤ T)
      (A : ℝ → V ≃L[ℝ] V) (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (offset : ℝ → V) (_ : Continuous offset) (D : ℝ → C³ →L[ℂ] C³) (_ : Continuous D)
      (source test : ℝ → Packet),
      let σ (t : ℝ) := q ^ 2 * (t - origin)
      let μ := (volume : Measure ℝ).restrict (Icc a b)
      let ν := (volume : Measure ℝ).restrict (Icc (σ a) (σ b))
      let R (t : ℝ) := rootParabolicForcePacket q (zero_lt_one.trans_le hq)
        (A t) (hdet t) (offset t) (D t) (B (source (σ t)))
      (∀ᵐ t ∂μ, ‖D t‖ ≤ L) →
      (∀ᵐ t ∂ν, ∀ᵐ ξ ∂vol, ξ ∉ K → source t ξ = 0) →
      MemLp source (4 / 3) ν → (eLpNorm source (4 / 3) ν).toReal ≤ E →
      AEStronglyMeasurable test μ → (∀ᵐ t ∂μ, ‖test t‖ ≤ M) →
      (∀ᵐ t ∂ν, B (source t) ∈ packetFourierBand K ∧
        negativeBesselSnapshot s hs (B (source t)) = source t) ∧
      MemLp R (4 / 3) μ ∧ (eLpNorm R (4 / 3) μ).toReal ≤ L * (‖B‖ * E) ∧
      Integrable (fun t => (⟪R t, test t⟫_ℂ).re) μ ∧
      |∫ t, (⟪R t, test t⟫_ℂ).re ∂μ| ≤ ((L * (‖B‖ * E)) * M * T ^ (1 / 4 : ℝ)) * q ^ (-(1 / 2) : ℝ) := by
  obtain ⟨B, hB⟩ := exists_root_bandedForce_realization hK s hs
  refine ⟨B, ?_⟩
  intro q T L E M hq hT hL hM origin a b hab hWindow A hdet hAc offset hoffset D hDc source test
    σ μ ν R hD hSupport hSource hCap hTest hTestCap
  let child := B ∘ source
  have hChild : MemLp child (4 / 3) ν := B.comp_memLp' hSource
  have hPoint : ∀ᵐ t ∂ν, ‖child t‖ ≤ ‖(‖B‖ • source) t‖ := Eventually.of_forall fun t => by
    change ‖B (source t)‖ ≤ ‖‖B‖ • source t‖
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg B)]
    exact B.le_opNorm _
  have hBound : (eLpNorm child (4 / 3) ν).toReal ≤ ‖B‖ * E := by
    calc
      _ ≤ (eLpNorm (‖B‖ • source) (4 / 3) ν).toReal :=
        ENNReal.toReal_mono (hSource.const_smul ‖B‖).eLpNorm_lt_top.ne (eLpNorm_mono_ae hPoint)
      _ = ‖B‖ * (eLpNorm source (4 / 3) ν).toReal := by
        rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (norm_nonneg B),
          ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg B)]
      _ ≤ _ := mul_le_mul_of_nonneg_left hCap (norm_nonneg B)
  exact ⟨hSupport.mono (fun t ht => hB (source t) ht),
    abs_integral_rootParabolicForce_energyWork_le hq hT hL hM origin a b hab hWindow
      A hdet hAc offset hoffset D hDc child test hD hChild hBound hTest hTestCap⟩

end NavierStokes
