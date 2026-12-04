import RootFiniteMaskContraction
import RootChannelMovingMaskMeasurability
import RootForceFourierMultiplier
import AffineBandlimitedEnvelope

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

theorem continuous_rootFrequencyProjectedForce
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) :
    Continuous (rootFrequencyProjectedForce p hp hb) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)
  let F := Lp.fourierTransformₗᵢ V C³
  let m := realL2Multiplier (μ := vol) p hp hb
  have hcoord : Continuous (fun u : Packet => fun i : Fin 3 => m (C u i)) := by
    apply continuous_pi
    intro i
    exact m.continuous.comp (((continuous_apply i).comp P.continuous).comp C.continuous)
  have hmult : Continuous (rootVectorFrequencyMultiplier p hp hb) :=
    C.symm.continuous.comp (P.symm.continuous.comp hcoord)
  exact F.symm.continuous.comp (hmult.comp F.continuous)

theorem norm_rootFrequencyProjectedForce_le
    {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1) (u : Packet) :
    ‖rootFrequencyProjectedForce p hp hb u‖ ≤ ‖u‖ := by
  let F := Lp.fourierTransformₗᵢ V C³
  change ‖F.symm (rootVectorFrequencyMultiplier p hp hb (F u))‖ ≤ ‖u‖
  rw [F.symm.norm_map, ← F.norm_map u]
  exact Lp.norm_le_norm_of_ae_le (ae_norm_rootVectorFrequencyMultiplier_le hp hb (F u))

theorem rootFrequencyProjectedForce_mem_packetFourierBand
    {K : Set V} {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hSupport : ∀ ξ ∉ K, p ξ = 0) (u : Packet) :
    rootFrequencyProjectedForce p hp hb u ∈ packetFourierBand K := by
  let F := Lp.fourierTransformₗᵢ V C³
  change ∀ᵐ ξ ∂vol, ξ ∉ K → F (F.symm (rootVectorFrequencyMultiplier p hp hb (F u))) ξ = 0
  rw [F.apply_symm_apply]
  filter_upwards [coeFn_rootVectorFrequencyMultiplier hp hb (F u)] with ξ hξ hK
  rw [hξ, hSupport ξ hK, Complex.ofReal_zero, zero_smul]

private theorem rootFrequencyProjectedForce_eq_of_fourier_eq_on
    {K : Set V} {p : V → ℝ} (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (hSupport : ∀ ξ ∉ K, p ξ = 0) {u v : Packet}
    (hEq : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 u : Packet) ξ = (𝓕 v : Packet) ξ) :
    rootFrequencyProjectedForce p hp hb u = rootFrequencyProjectedForce p hp hb v := by
  apply congrArg (Lp.fourierTransformₗᵢ V C³).symm
  apply Lp.ext
  filter_upwards [hEq, coeFn_rootVectorFrequencyMultiplier hp hb (𝓕 u : Packet),
    coeFn_rootVectorFrequencyMultiplier hp hb (𝓕 v : Packet)] with ξ hEq hu hv
  rw [hu, hv]
  by_cases hξ : ξ ∈ K
  · rw [hEq hξ]
  · rw [hSupport ξ hξ, Complex.ofReal_zero, zero_smul, zero_smul]

/-- The finite phase mask only uses the input Fourier support of its
    shell symbols. -/
theorem finiteRootVelocity_eq_of_fourier_eq_on
    {ι : Type*} (I : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hSupport : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0) {u v : Packet}
    (hEq : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 u : Packet) ξ = (𝓕 v : Packet) ξ) :
    finiteRootVelocity I p hp hb ψ hψ a ha hab u =
      finiteRootVelocity I p hp hb ψ hψ a ha hab v := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let B (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  have hInner (i : Fin 3) (j : ι) (hj : j ∈ I) : B j (C u i) = B j (C v i) := by
    apply (Lp.fourierTransformₗᵢ V ℂ).injective
    apply Lp.ext
    filter_upwards [ae_fourier_rootFourierBand (hp j) (hb j) (C u i),
      ae_fourier_rootFourierBand (hp j) (hb j) (C v i), ae_fourier_vectorL2Coordinates u i,
      ae_fourier_vectorL2Coordinates v i, hEq] with ξ hu hv hcu hcv hEq
    change (𝓕 (B j (C u i)) : Signal) ξ = (𝓕 (B j (C v i)) : Signal) ξ
    rw [hu, hv]
    by_cases hξ : ξ ∈ K
    · rw [hcu, hcv, hEq hξ]
    · rw [hSupport j hj ξ hξ, Complex.ofReal_zero, zero_mul, zero_mul]
  unfold finiteRootVelocity
  refine congrArg (fun x : Fin 3 → Signal => C.symm (WithLp.toLp 2 x)) ?_
  funext i
  unfold finiteRootChannel
  apply Finset.sum_congr rfl
  intro j hj
  exact congrArg
    (fun x => B j (shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j) x))
    (hInner i j hj)

/-- The signed phase mask followed by the outer Fourier symbol depends
    only on the weak force coordinate in the common input collar. -/
theorem rootSignedMaskForce_eq_of_negativeCoordinate_eq_on_collar
    {ι : Type*} (I : Finset ι) {s : ℝ} (hs : 0 ≤ s)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    {K : Set V} (hCollar : ∀ j ∈ I, ∀ ξ ∉ K, p j ξ = 0)
    {pOuter : V → ℝ} (hpOuter : Measurable pOuter) (hbOuter : ∀ ξ, |pOuter ξ| ≤ 1)
    (hOuter : ∀ ξ ∉ K, pOuter ξ = 0) {u v : Packet}
    (hEq : ∀ᵐ ξ ∂vol, ξ ∈ K → negativeBesselSnapshot s hs u ξ = negativeBesselSnapshot s hs v ξ) :
    rootFrequencyProjectedForce pOuter hpOuter hbOuter
        (finiteRootVelocity I p hp hb ψ hψ a ha hab u - u) =
      rootFrequencyProjectedForce pOuter hpOuter hbOuter
        (finiteRootVelocity I p hp hb ψ hψ a ha hab v - v) := by
  have hFourier : ∀ᵐ ξ ∂vol, ξ ∈ K → (𝓕 u : Packet) ξ = (𝓕 v : Packet) ξ := by
    filter_upwards [hEq, represents_negativeBesselSnapshot s hs u, represents_negativeBesselSnapshot s hs v]
      with ξ hEq hu hv hξ
    exact (smul_right_injective C³ (annularSobolevWeight_pos (-s) ξ).ne')
      (hu.symm.trans ((hEq hξ).trans hv))
  let Qu := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  have hMask := finiteRootVelocity_eq_of_fourier_eq_on I p hp hb ψ hψ a ha hab hCollar hFourier
  rw [← hMask]
  apply rootFrequencyProjectedForce_eq_of_fourier_eq_on hpOuter hbOuter hOuter
  let F := Lp.fourierTransformₗᵢ V C³
  change ∀ᵐ ξ ∂vol, ξ ∈ K → F (Qu - u) ξ = F (Qu - v) ξ
  rw [map_sub, map_sub]
  filter_upwards [hFourier, Lp.coeFn_sub (F Qu) (F u), Lp.coeFn_sub (F Qu) (F v)] with ξ hξ hu hv hK
  have heq : F u ξ = F v ξ := hξ hK
  rw [hu, hv, Pi.sub_apply, Pi.sub_apply, heq]

end NavierStokes
