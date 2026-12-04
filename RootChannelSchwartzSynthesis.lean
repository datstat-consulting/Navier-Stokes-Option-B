import CompactPhaseKernelL2
import ShortTimeFourierAtomKernel
import RootChannelVelocity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol

set_option maxHeartbeats 1300000 in
/-- The actual banded anti-Wick synthesis of a compact phase mask has a
Schwartz representative when its outer frequency symbol is smooth and compactly supported. -/
theorem exists_schwartz_rootFourierBand_shortTimeAntiWick
    (p : V → ℝ) (hp : ContDiff ℝ ∞ p) (hpc : HasCompactSupport p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set (V × V)} (hK : IsCompact K) (a : V × V → ℝ)
    (ha : Measurable a) (hab : ∀ z, |a z| ≤ 1)
    (haK : ∀ᵐ z ∂phaseVol, z ∉ K → a z = 0) (f : Signal) :
    let g := realL2Multiplier a ha hab (shortTimeFourierIsometry ψ hψ f)
    ∃ w : 𝓢(V, ℂ), w.toLp 2 vol =
      rootFourierBand p hp.continuous.measurable hb (shortTimeAntiWick ψ hψ a ha hab f) ∧
      ∀ ξ, (𝓕 w : 𝓢(V, ℂ)) ξ = ∫ z in K,
        g z • ((p ξ : ℂ) * shortTimeFourierAtomSpectrum ψ z ξ) ∂phaseVol := by
  let hpm := hp.continuous.measurable
  let A := shortTimeFourierIsometry ψ hψ
  intro g
  have hgK : ∀ᵐ z ∂phaseVol, z ∉ K → g z = 0 := by
    filter_upwards [coeFn_realL2Multiplier ha hab (A f), haK] with z hz hzK hOutside
    change g z = _ at hz
    rw [hz, hzK hOutside, Complex.ofReal_zero, zero_mul]
  have hg := integrableOn_shortTimeFourierPhaseCoefficient hK g
  let k (s : (V × V) × V) := (p s.2 : ℂ) * shortTimeFourierAtomSpectrum ψ s.1 s.2
  have hk : ContDiff ℝ ∞ k :=
    (Complex.ofRealCLM.contDiff.comp (hp.comp contDiff_snd)).mul (contDiff_shortTimeFourierAtomSpectrum ψ)
  have hkSupport (z : V × V) (ξ : V) (hξ : ξ ∉ tsupport p) : k (z, ξ) = 0 := by
    have hp0 : p ξ = 0 := by
      by_contra hp0
      exact hξ (subset_closure hp0)
    simp [k, hp0]
  let l (ξ : V) := ∫ z in K, g z • k (z, ξ) ∂phaseVol
  have hlSmooth : ContDiff ℝ ∞ l := contDiff_compactPhaseKernelIntegral hK hg hk
  have hlSupport : tsupport l ⊆ tsupport p := by
    apply closure_minimal _ isClosed_closure
    intro ξ hξ
    by_contra hpξ
    apply hξ
    simp only [l, hkSupport _ _ hpξ, smul_zero, integral_zero]
  have hlCompact : HasCompactSupport l := hpc.of_isClosed_subset isClosed_closure hlSupport
  let lS : 𝓢(V, ℂ) := hlCompact.toSchwartzMap hlSmooth
  let F : Signal ≃ₗᵢ[ℂ] Signal := Lp.fourierTransformₗᵢ V ℂ
  let L : Signal →L[ℂ] Signal := (realL2Multiplier p hpm hb).comp F.toLinearIsometry.toContinuousLinearMap
  let B (z : V × V) := L (shortTimeFourierAtom ψ z)
  have hB : Continuous B := L.continuous.comp (continuous_shortTimeFourierAtom ψ)
  have hRep (z : V × V) : (B z : V → ℂ) =ᵐ[vol] fun ξ => k (z, ξ) := by
    have hG : (𝓕 (shortTimeFourierAtom ψ z) : Signal) = (shortTimeFourierAtomSpectrum ψ z).toLp 2 vol :=
      (shortTimeFourierAtomSpectrum_toLp ψ z).symm
    change (realL2Multiplier p hpm hb (𝓕 (shortTimeFourierAtom ψ z)) : V → ℂ) =ᵐ[vol] _
    rw [hG]
    filter_upwards [coeFn_realL2Multiplier hpm hb ((shortTimeFourierAtomSpectrum ψ z).toLp 2 vol),
      (shortTimeFourierAtomSpectrum ψ z).coeFn_toLp 2 vol] with ξ h₁ h₂
    rw [h₁, h₂]
  have hL2 := integral_compactPhaseKernel_eq_toLp hK hpc hg hk.continuous hkSupport B hB hRep lS (fun _ => rfl)
  have hSynth : L (shortTimeAntiWick ψ hψ a ha hab f) = ∫ z in K, g z • B z ∂phaseVol := by
    change L (A.toContinuousLinearMap.adjoint g) = _
    rw [shortTimeFourierAdjoint_eq_integral_of_compact_phase_support ψ hψ hK g hgK]
    refine (L.integral_comp_comm (integrableOn_shortTimeFourierSynthesis ψ hK g)).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun z => L.map_smul (g z) (shortTimeFourierAtom ψ z))
  refine ⟨𝓕⁻ lS, F.injective ?_, ?_⟩
  · change (𝓕 ((𝓕⁻ lS : 𝓢(V, ℂ)).toLp 2 vol) : Signal) = _
    rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq]
    have hBand (u : Signal) :
        F (rootFourierBand p hpm hb u) = L u := F.apply_symm_apply _
    rw [hBand, hSynth, hL2]
  · intro ξ
    have h : (𝓕 (𝓕⁻ lS : 𝓢(V, ℂ)) : 𝓢(V, ℂ)) = lS := FourierTransform.fourier_fourierInv_eq lS
    exact congrArg (fun w : 𝓢(V, ℂ) => w ξ) h

/-- A finite sum of the physical banded anti-Wick channels remains Schwartz. -/
theorem exists_schwartz_finiteRootChannel {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j))
    (haK : ∀ j ∈ S, ∀ᵐ z ∂phaseVol, z ∉ K j → a j z = 0) (u : Signal) :
    ∃ w : 𝓢(V, ℂ), w.toLp 2 vol =
      finiteRootChannel S p (fun j => (hp j).continuous.measurable) hb ψ hψ a ha hab u := by
  classical
  let hpm (j : ι) := (hp j).continuous.measurable
  let U (j : ι) := rootFourierBand (p j) (hpm j) (hb j)
    (shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j)
      (rootFourierBand (p j) (hpm j) (hb j) u))
  have hRep (j : ι) (hj : j ∈ S) : ∃ w : 𝓢(V, ℂ), w.toLp 2 vol = U j := by
    obtain ⟨w, hw, _⟩ := exists_schwartz_rootFourierBand_shortTimeAntiWick (p j) (hp j) (hpc j hj) (hb j)
      (ψ j) (hψ j) (hK j hj) (a j) (ha j) (hab j) (haK j hj) (rootFourierBand (p j) (hpm j) (hb j) u)
    exact ⟨w, hw⟩
  let w (j : ι) : 𝓢(V, ℂ) := if hj : j ∈ S then (hRep j hj).choose else 0
  refine ⟨∑ j ∈ S, w j, ?_⟩
  let P := SchwartzMap.toLpCLM ℂ ℂ 2 vol
  change P (∑ j ∈ S, w j) = ∑ j ∈ S, U j
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  change (w j).toLp 2 vol = U j
  simpa only [w, dif_pos hj] using (hRep j hj).choose_spec

/-- The finite vector synthesis supplies the Schwartz velocity used in the
affine E¹⁰ commutator identity. -/
theorem exists_schwartz_finiteRootVelocity {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j))
    (haK : ∀ j ∈ S, ∀ᵐ z ∂phaseVol, z ∉ K j → a j z = 0) (u : AffinePacketVectorL2) :
    ∃ w : 𝓢(V, C³), w.toLp 2 vol =
      finiteRootVelocity S p (fun j => (hp j).continuous.measurable) hb ψ hψ a ha hab u := by
  let hpm (j : ι) := (hp j).continuous.measurable
  let scalar (i : Fin 3) := finiteRootChannel S p hpm hb ψ hψ a ha hab ((vectorL2Coordinates vol) u i)
  have hW (i : Fin 3) : ∃ w : 𝓢(V, ℂ), w.toLp 2 vol = scalar i :=
    exists_schwartz_finiteRootChannel S p hp hpc hb ψ hψ a ha hab K hK haK ((vectorL2Coordinates vol) u i)
  choose w hw using hW
  let embed (i : Fin 3) : ℂ →L[ℂ] C³ := ContinuousLinearMap.toSpanSingleton ℂ (EuclideanSpace.single i 1)
  let W := ∑ i : Fin 3, (w i).postcompCLM (embed i)
  have hPoint (x : V) (i : Fin 3) : W x i = w i x := by
    have hTerm (j : Fin 3) : (EuclideanSpace.proj i) ((w j).postcompCLM (embed j) x) =
        if i = j then w j x else 0 := by
      rw [SchwartzMap.postcompCLM_apply]
      change (w j x • EuclideanSpace.single j (1 : ℂ) : C³) i = _
      simp [EuclideanSpace.single, PiLp.single_apply]
    change (EuclideanSpace.proj i) (W x) = _
    simp only [W, SchwartzMap.sum_apply, map_sum, hTerm]
    simp
  refine ⟨W, ?_⟩
  apply Lp.ext
  change (W.toLp 2 vol : V → C³) =ᵐ[vol] (vectorL2Coordinates vol).symm (WithLp.toLp 2 scalar)
  have hScalar : ∀ i : Fin 3, (scalar i : V → ℂ) =ᵐ[vol] w i := by
    intro i
    rw [← hw i]
    exact (w i).coeFn_toLp 2 vol
  filter_upwards [W.coeFn_toLp 2 vol, ae_vectorL2Coordinates_symm vol (WithLp.toLp 2 scalar),
    ae_all_iff.mpr hScalar] with x hx hVec hi
  rw [hx, hVec]
  apply WithLp.ofLp_injective 2
  funext i
  exact (hPoint x i).trans (hi i).symm

end NavierStokes
