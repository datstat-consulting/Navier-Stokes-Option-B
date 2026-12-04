import RootChannelVelocity
import AffineBandlimitedEnvelope

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

private theorem ae_fourier_sum_signal_zero_off
    {ι : Type*} (S : Finset ι) (F : ι → Signal) {K : Set V}
    (h : ∀ j ∈ S, ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (F j) : Signal) ξ = 0) :
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (∑ j ∈ S, F j) : Signal) ξ = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (Lp.fourierTransformₗᵢ V ℂ (0 : Signal)) ξ = 0
    rw [map_zero]
    exact (Lp.coeFn_zero (μ := vol) (p := 2) (E := ℂ)).mono fun ξ hξ _ => hξ
  | insert j S hj ih =>
    have hjzero := h j (Finset.mem_insert_self j S)
    have hSz := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    rw [Finset.sum_insert hj]
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (Lp.fourierTransformₗᵢ V ℂ (F j + ∑ i ∈ S, F i)) ξ = 0
    rw [map_add]
    filter_upwards [Lp.coeFn_add (𝓕 (F j) : Signal) (𝓕 (∑ i ∈ S, F i) : Signal),
      hjzero, hSz] with ξ hξ hjξ hSξ hξK
    change ((𝓕 (F j) : Signal) + (𝓕 (∑ i ∈ S, F i) : Signal)) ξ = 0
    rw [hξ, Pi.add_apply, hjξ hξK, hSξ hξK, add_zero]

/-- Every finite root mask uses only the union of the outer Fourier
    supports of its shells. -/
theorem finiteRootVelocity_mem_packetFourierBand
    {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hK : ∀ j ∈ S, ∀ ξ ∉ K, p j ξ = 0) (u : AffinePacketVectorL2) :
    finiteRootVelocity S p hp hb ψ hψ a ha hab u ∈ packetFourierBand K := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
  let B (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  have hW (i : Fin 3) : C W i = finiteRootChannel S p hp hb ψ hψ a ha hab (C u i) := by
    change (C (C.symm (WithLp.toLp 2 _))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hs (i : Fin 3) : ∀ᵐ ξ ∂vol, ξ ∉ K →
      ((𝓕 W : AffinePacketVectorL2) ξ).ofLp i = 0 := by
    let U j := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) (B j (C u i))
    have hz : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (∑ j ∈ S, B j (U j)) : Signal) ξ = 0 := by
      apply ae_fourier_sum_signal_zero_off
      intro j hj
      filter_upwards [ae_fourier_rootFourierBand (hp j) (hb j) (U j)] with ξ hξ hξK
      rw [hξ, hK j hj ξ hξK, Complex.ofReal_zero, zero_mul]
    have hc := ae_fourier_vectorL2Coordinates W i
    change ((𝓕 (C W i) : Signal) : V → ℂ) =ᵐ[vol] _ at hc
    rw [hW i] at hc
    filter_upwards [hc, hz] with ξ hξ hzero hout
    exact hξ.symm.trans (hzero hout)
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 W : AffinePacketVectorL2) ξ = 0
  filter_upwards [ae_all_iff.mpr hs] with ξ hξ hξK
  apply PiLp.ext
  intro i
  exact hξ i hξK

end NavierStokes
