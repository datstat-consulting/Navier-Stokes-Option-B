import RootChannelVelocity

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol

private theorem shortTimeAntiWick_apply_eq_of_mask_eq
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {a b : V × V → ℝ} (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hbb : ∀ z, |b z| ≤ 1) (h : a = b) (u : Signal) :
    shortTimeAntiWick ψ hψ a ha hab u = shortTimeAntiWick ψ hψ b hb hbb u := by
  subst b
  rfl

private theorem ae_fourier_finiteRootChannel_sub_zero_off_one_shell
    {ι : Type*} (S : Finset ι) {k : ι} (hk : k ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (hsame : ∀ j ∈ S, j ≠ k → a j = b j) {K : Set V}
    (hK : ∀ ξ ∉ K, p k ξ = 0) (u : Signal) :
    let δ := finiteRootChannel S p hp hp₁ ψ hψ b hb hb₁ u -
      finiteRootChannel S p hp hp₁ ψ hψ a ha ha₁ u
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 δ : Signal) ξ = 0 := by
  classical
  let T (j : ι) := rootFourierBand (p j) (hp j) (hp₁ j)
  let U (j : ι) := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (ha₁ j) (T j u)
  let W (j : ι) := shortTimeAntiWick (ψ j) (hψ j) (b j) (hb j) (hb₁ j) (T j u)
  intro δ
  have hδ : δ = T k (W k - U k) := by
    change (∑ j ∈ S, T j (W j)) - (∑ j ∈ S, T j (U j)) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
    · rw [map_sub]
    · intro j hj hjk
      have hjEq := shortTimeAntiWick_apply_eq_of_mask_eq (ψ j) (hψ j)
        (ha j) (ha₁ j) (hb j) (hb₁ j) (hsame j hj hjk) (T j u)
      change U j = W j at hjEq
      rw [hjEq, sub_self]
    · exact fun h => (h hk).elim
  rw [hδ]
  filter_upwards [ae_fourier_rootFourierBand (hp k) (hp₁ k) (W k - U k)] with ξ hξ hout
  change (𝓕 (T k (W k - U k)) : Signal) ξ = (p k ξ : ℂ) * (𝓕 (W k - U k) : Signal) ξ at hξ
  rw [hξ, hK ξ hout, Complex.ofReal_zero, zero_mul]

/-- A change of the root mask on one shell produces a velocity increment
    supported in the outer Fourier band of that shell. -/
theorem ae_fourier_finiteRootVelocity_sub_zero_off_one_shell
    {ι : Type*} (S : Finset ι) {k : ι} (hk : k ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hp₁ : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (ha₁ : ∀ j z, |a j z| ≤ 1)
    (hb : ∀ j, Measurable (b j)) (hb₁ : ∀ j z, |b j z| ≤ 1)
    (hsame : ∀ j ∈ S, j ≠ k → a j = b j) {K : Set V}
    (hK : ∀ ξ ∉ K, p k ξ = 0) (u : AffinePacketVectorL2) :
    let δ := finiteRootVelocity S p hp hp₁ ψ hψ b hb hb₁ u -
      finiteRootVelocity S p hp hp₁ ψ hψ a ha ha₁ u
    ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 δ : AffinePacketVectorL2) ξ = 0 := by
  intro δ
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let A (i : Fin 3) := finiteRootChannel S p hp hp₁ ψ hψ a ha ha₁ (C u i)
  let B (i : Fin 3) := finiteRootChannel S p hp hp₁ ψ hψ b hb hb₁ (C u i)
  have hδ (i : Fin 3) : C δ i = B i - A i := by
    change (C (C.symm (WithLp.toLp 2 B) - C.symm (WithLp.toLp 2 A))) i = _
    rw [map_sub, LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply] <;> rfl
  have hcoord (i : Fin 3) : ∀ᵐ ξ ∂vol, ξ ∉ K → ((𝓕 δ : AffinePacketVectorL2) ξ).ofLp i = 0 := by
    have h := ae_fourier_vectorL2Coordinates δ i
    change ((𝓕 (C δ i) : Signal) : V → ℂ) =ᵐ[vol] _ at h
    rw [hδ i] at h
    filter_upwards [h,
      ae_fourier_finiteRootChannel_sub_zero_off_one_shell S hk p hp hp₁ ψ hψ
        a b ha ha₁ hb hb₁ hsame hK (C u i)] with ξ hξ hzξ hout
    exact hξ.symm.trans (hzξ hout)
  filter_upwards [ae_all_iff.mpr hcoord] with ξ hξ hout
  apply PiLp.ext
  intro i
  exact hξ i hout

end NavierStokes
