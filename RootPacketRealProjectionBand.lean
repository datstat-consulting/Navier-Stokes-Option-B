import RootPacketRealProjection
import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Pointwise

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def packetValueConjugation : C³ →L[ℝ] C³ :=
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℂ)
  let C : (Fin 3 → ℂ) →L[ℝ] Fin 3 → ℂ :=
    ContinuousLinearMap.pi fun i => Complex.conjCLE.toContinuousLinearMap.comp (ContinuousLinearMap.proj i)
  e.symm.toContinuousLinearMap.comp (C.comp e.toContinuousLinearMap)

private theorem packetValueConjugation_apply (z : C³) (i : Fin 3) :
    packetValueConjugation z i = star (z i) := rfl

private theorem inverseFourier_conjugate_reflection {g h : V → C³} (hg : Integrable g vol)
    (hh : h =ᵐ[vol] fun ξ => packetValueConjugation (g (-ξ))) (x : V) :
    (𝓕⁻ h) x = packetValueConjugation ((𝓕⁻ g) x) := by
  let phase (ξ : V) := ((𝐞 ⟪ξ, x⟫_ℝ : Circle) : ℂ)
  have hphase : Continuous phase := continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_inner.comp (continuous_id.prodMk continuous_const)))
  have hInt : Integrable (fun ξ => phase ξ • g ξ) vol := by
    exact hg.bdd_smul 1 hphase.aestronglyMeasurable (Eventually.of_forall fun ξ =>
      le_of_eq (Circle.norm_coe (𝐞 ⟪ξ, x⟫_ℝ)))
  have hFwd : (𝓕⁻ h) x = (𝓕 (fun ξ : V => h (-ξ))) x := congrFun (Real.fourierInv_eq_fourier_comp_neg h) x
  rw [hFwd]
  rw [Real.fourier_eq, Real.fourierInv_eq]
  change (∫ ξ, 𝐞 (-⟪ξ, x⟫_ℝ) • h (-ξ)) = packetValueConjugation (∫ ξ, phase ξ • g ξ)
  rw [← packetValueConjugation.integral_comp_comm hInt]
  apply integral_congr_ae
  filter_upwards [(volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hh] with ξ hξ
  change h (-ξ) = packetValueConjugation (g (-(-ξ))) at hξ
  rw [neg_neg] at hξ
  rw [hξ]
  apply PiLp.ext
  intro i
  change ((𝐞 (-⟪ξ, x⟫_ℝ) : Circle) : ℂ) * packetValueConjugation (g ξ) i =
    packetValueConjugation (phase ξ • g ξ) i
  rw [packetValueConjugation_apply, packetValueConjugation_apply]
  change ((𝐞 (-⟪ξ, x⟫_ℝ) : Circle) : ℂ) * star (g ξ i) = (starRingEnd ℂ) (phase ξ * g ξ i)
  rw [map_mul, show (starRingEnd ℂ) (phase ξ) = ((𝐞 (-⟪ξ, x⟫_ℝ) : Circle) : ℂ) by
    rw [show phase ξ = ((𝐞 ⟪ξ, x⟫_ℝ : Circle) : ℂ) from rfl, ← Circle.coe_inv_eq_conj,
      ← AddChar.map_neg_eq_inv]]
  rw [Complex.star_def]

/-- The Fourier transform of the physical real part averages a spectrum with
    its conjugate reflection. -/
theorem ae_rootPacketRealProjection_fourier_of_packetFourierBand {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    ∀ᵐ ξ ∂vol, ∀ i, (𝓕 (rootPacketRealProjection u) : Packet) ξ i =
      ((𝓕 u : Packet) ξ i + star ((𝓕 u : Packet) (-ξ) i)) / 2 := by
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.restrictScalars ℝ
  let G : Packet := T u
  let hn := (volume : Measure V).measurePreserving_neg
  let N : Packet := Lp.compMeasurePreserving Neg.neg hn G
  let H : Packet := packetValueConjugation.compLpL 2 vol N
  have hG : Integrable (G : V → C³) vol := integrable_of_compact_spectrum hK G hu
  have hHRep : (H : V → C³) =ᵐ[vol] fun ξ => packetValueConjugation (G (-ξ)) := by
    filter_upwards [packetValueConjugation.coeFn_compLpL N, Lp.coeFn_compMeasurePreserving G hn]
      with ξ hC hN
    change H ξ = packetValueConjugation (N ξ) at hC
    change N ξ = G (-ξ) at hN
    rw [hC, hN]
  have hH : Integrable (H : V → C³) vol :=
    (packetValueConjugation.integrable_comp (hn.integrable_comp_of_integrable hG)).congr hHRep.symm
  have hInvH : (T.symm H : V → C³) =ᵐ[vol] fun x => packetValueConjugation (u x) := by
    filter_upwards [ae_inverseFourierLp_eq_integral_of_integrable H hH,
      ae_inverseFourierLp_eq_integral_of_integrable G hG] with x hh hg
    change T.symm H x = (𝓕⁻ (H : V → C³)) x at hh
    change T.symm (T u) x = (𝓕⁻ (G : V → C³)) x at hg
    rw [T.symm_apply_apply] at hg
    rw [hh, inverseFourier_conjugate_reflection hG hHRep, ← hg]
  have hReal : rootPacketRealProjection u = (1 / 2 : ℝ) • (u + T.symm H) := by
    apply Lp.ext
    filter_upwards [coeFn_rootPacketRealProjection u, hInvH,
      Lp.coeFn_smul (1 / 2 : ℝ) (u + T.symm H), Lp.coeFn_add u (T.symm H)] with x hP hC hS hA
    change ((1 / 2 : ℝ) • (u + T.symm H)) x = (1 / 2 : ℝ) • (u + T.symm H) x at hS
    change (u + T.symm H) x = u x + T.symm H x at hA
    rw [hP, hS, hA, hC]
    apply PiLp.ext
    intro i
    change ((u x i).re : ℂ) = (1 / 2 : ℝ) • (u x i + packetValueConjugation (u x) i)
    rw [packetValueConjugation_apply]
    change ((u x i).re : ℂ) = (1 / 2 : ℝ) • (u x i + (starRingEnd ℂ) (u x i))
    rw [Complex.add_conj, Algebra.smul_def]
    push_cast
    ring
  change ∀ᵐ ξ ∂vol, ∀ i, T (rootPacketRealProjection u) ξ i = (G ξ i + star (G (-ξ) i)) / 2
  rw [hReal, map_smul, map_add, T.apply_symm_apply]
  filter_upwards [hHRep, Lp.coeFn_smul (1 / 2 : ℝ) (G + H), Lp.coeFn_add G H] with ξ hHξ hS hA
  change ((1 / 2 : ℝ) • (G + H)) ξ = (1 / 2 : ℝ) • (G + H) ξ at hS
  change (G + H) ξ = G ξ + H ξ at hA
  intro i
  rw [hS, hA, hHξ]
  change (1 / 2 : ℝ) • (G ξ i + packetValueConjugation (G (-ξ)) i) = (G ξ i + star (G (-ξ) i)) / 2
  rw [packetValueConjugation_apply, Algebra.smul_def]
  push_cast
  ring

/-- Taking the physical real part can add only the reflected frequencies
    of a compact-band root packet. -/
theorem rootPacketRealProjection_mem_packetFourierBand_union_neg {K : Set V} (hK : IsCompact K)
    {u : Packet} (hu : u ∈ packetFourierBand K) :
    rootPacketRealProjection u ∈ packetFourierBand (K ∪ -K) := by
  change ∀ᵐ ξ ∂vol, ξ ∉ K ∪ -K → (𝓕 (rootPacketRealProjection u) : Packet) ξ = 0
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 u : Packet) ξ = 0 at hu
  have hNeg := (volume : Measure V).measurePreserving_neg.quasiMeasurePreserving.ae hu
  filter_upwards [ae_rootPacketRealProjection_fourier_of_packetFourierBand hK hu, hu, hNeg]
    with ξ hReal hξ hnξ hOut
  have hKout : ξ ∉ K := fun h => hOut (Or.inl h)
  have hNegOut : -ξ ∉ K := fun h => hOut (Or.inr (Set.mem_neg.mpr h))
  apply PiLp.ext
  intro i
  rw [hReal i, hξ hKout, hnξ hNegOut]
  simp

/-- Symmetric compact bands contain the real projection of every packet in the band. -/
theorem rootPacketRealProjection_mem_packetFourierBand {K : Set V} (hK : IsCompact K)
    (hSym : ∀ ξ ∈ K, -ξ ∈ K) {u : Packet} (hu : u ∈ packetFourierBand K) :
    rootPacketRealProjection u ∈ packetFourierBand K := by
  have h := rootPacketRealProjection_mem_packetFourierBand_union_neg hK hu
  change ∀ᵐ ξ ∂vol, ξ ∉ K ∪ -K → (𝓕 (rootPacketRealProjection u) : Packet) ξ = 0 at h
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (rootPacketRealProjection u) : Packet) ξ = 0
  filter_upwards [h] with ξ hξ hOut
  apply hξ
  rintro (hk | hk)
  · exact hOut hk
  · exact hOut (by simpa only [neg_neg] using hSym (-ξ) (Set.mem_neg.mp hk))

end NavierStokes
