import RootChannelAffineCommutatorTime
import RootChannelAffineMomentExpansion

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Field" => 𝓢(V, ℂ)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVol := (vol).prod vol
local notation "PhasePacket" => Lp ℂ 2 phaseVol

noncomputable def rootScalarAffineTransport (B : V →L[ℝ] V) : Field →L[ℂ] Field :=
  ∑ i : Fin 3, ∑ j : Fin 3, ((B (e j)) i : ℂ) •
    ((SchwartzMap.smulLeftCLM ℂ (fun x : V => (⟪e j, x⟫_ℝ : ℂ))).comp
      (LineDeriv.lineDerivOpCLM ℂ Field (e i)))

theorem rootScalarAffineTransport_apply (B : V →L[ℝ] V) (f : Field) :
    rootScalarAffineTransport B f = ∑ i : Fin 3, ∑ j : Fin 3, ((B (e j)) i : ℂ) •
      rootChannelSpatialGradientMoment (e i) (e j) f := by
  have hMoment (i j : Fin 3) :
      (SchwartzMap.smulLeftCLM ℂ (fun x : V => (⟪e j, x⟫_ℝ : ℂ))) (LineDeriv.lineDerivOp (e i) f) =
        rootChannelSpatialGradientMoment (e i) (e j) f := by
    have h : Function.HasTemperateGrowth (fun x : V => ⟪e j, x⟫_ℝ) := (innerSL ℝ (e j)).hasTemperateGrowth
    have h' : Function.HasTemperateGrowth (fun x : V => (⟪e j, x⟫_ℝ : ℂ)) :=
      Complex.ofRealCLM.hasTemperateGrowth.comp h
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.smulLeftCLM_apply_apply h', rootChannelSpatialGradientMoment,
      SchwartzMap.smulLeftCLM_apply_apply h]
    exact Complex.real_smul.symm
  simp only [rootScalarAffineTransport, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, LineDeriv.lineDerivOpCLM_apply, hMoment]

theorem postcomp_schwartzAffineLinearTransport_eq_rootScalarAffineTransport
    (B : V →L[ℝ] V) (w : 𝓢(V, EuclideanSpace ℂ (Fin 3)))
    (P : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ) :
    (schwartzAffineLinearTransport B w).postcompCLM P = rootScalarAffineTransport B (w.postcompCLM P) := by
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.postcompCLM_apply,
    postcomp_schwartzAffineLinearTransport_eq_sum_spatialGradientMoment, rootScalarAffineTransport_apply]
  simp only [SchwartzMap.sum_apply, SchwartzMap.smul_apply, Complex.real_smul, smul_eq_mul]

private theorem toLp_two_schwartz_injective : Function.Injective (fun f : Field => f.toLp 2 vol) := by
  intro f g h
  have h' : f.toLp 2 vol = g.toLp 2 vol := h
  have hG : (f.toLp 2 vol : V → ℂ) =ᵐ[vol] g := by
    rw [h']
    exact g.coeFn_toLp 2 vol
  have hae : (f : V → ℂ) =ᵐ[vol] g := (f.coeFn_toLp 2 vol).symm.trans hG
  exact SchwartzMap.ext (congrFun (MeasureTheory.Measure.eq_of_ae_eq hae f.continuous g.continuous))

private theorem abs_affineMatrix_entry_le (B : V →L[ℝ] V) (i j : Fin 3) : |(B (e j)) i| ≤ ‖B‖ := by
  rw [← Real.norm_eq_abs]
  exact (PiLp.norm_apply_le (B (e j)) i).trans ((B.le_opNorm _).trans_eq (by simp))

/-- Sum the scalar coordinate moments over the directions and the finite
root collar. The coefficients are the entries of the moving affine matrix. -/
noncomputable def finiteRootChannelAffineCommutator {ι : Type*} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (R : ι → PhasePacket →L[ℂ] PhasePacket) (B : V →L[ℝ] V) : Signal →L[ℂ] Signal :=
  ∑ j ∈ S, ∑ i : Fin 3, ∑ k : Fin 3, ((B (e k)) i : ℂ) •
    rootRankOneChannelCommutator (A j) (D j i k) (R j) ⟪e k, e i⟫_ℝ

set_option maxHeartbeats 2200000 in
/-- The finite root channel has a bounded affine commutator which agrees
with the physical Schwartz commutator on every input in its domain. -/
theorem exists_finiteRootChannelAffineCommutator {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → Field) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j)) :
    let A (j : ι) := rootBandedChannelAnalysis (p j) (hp j).continuous.measurable (hb j) (ψ j) (hψ j)
    ∃ C ≥ (0 : ℝ), ∃ D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal,
      ∀ (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1),
        (∀ j ∈ S, ∀ᵐ z ∂phaseVol, z ∉ K j → a j z = 0) → ∀ B : V →L[ℝ] V,
        let U := finiteRootChannelAffineCommutator S A D (fun j => realL2Multiplier (a j) (ha j) (hab j)) B
        let Q := finiteRootChannel S p (fun j => (hp j).continuous.measurable) hb ψ hψ a ha hab
        (∀ u, ‖U u‖ ≤ C * ‖B‖ * ‖u‖) ∧
        ∀ f : Field, ∃ w : Field, w.toLp 2 vol = Q (f.toLp 2 vol) ∧
          U (f.toLp 2 vol) = (rootScalarAffineTransport B w).toLp 2 vol -
            Q ((rootScalarAffineTransport B f).toLp 2 vol) := by
  classical
  intro A
  let P (j : ι) := rootFourierBand (p j) (hp j).continuous.measurable (hb j)
  have hLocal (j : ι) (hj : j ∈ S) (i k : Fin 3) :=
    exists_rootRankOneChannelCommutator (p j) (hp j) (hpc j hj) (hb j) (ψ j) (hψ j) (hK j hj) (e i) (e k)
  choose C₀ hC₀ D₀ hD₀ using hLocal
  let C (j : ι) (i k : Fin 3) := if hj : j ∈ S then C₀ j hj i k else 0
  let D (j : ι) (i k : Fin 3) := if hj : j ∈ S then D₀ j hj i k else 0
  have hC (j : ι) (hj : j ∈ S) (i k : Fin 3) : 0 ≤ C j i k := by
    simpa only [C, dif_pos hj] using hC₀ j hj i k
  refine ⟨∑ j ∈ S, ∑ i, ∑ k, C j i k,
    Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hC j hj i k,
    D, fun a ha hab haK B => ?_⟩
  intro U Q
  let R (j : ι) : PhasePacket →L[ℂ] PhasePacket := realL2Multiplier (a j) (ha j) (hab j)
  let Qj (j : ι) := (P j).comp ((shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j)).comp (P j))
  let Uj (j : ι) (i k : Fin 3) := rootRankOneChannelCommutator (A j) (D j i k) (R j) ⟪e k, e i⟫_ℝ
  have hEach (j : ι) (hj : j ∈ S) (i k : Fin 3) := hD₀ j hj i k (a j) (ha j) (hab j) (haK j hj)
  have hNorm (j : ι) (hj : j ∈ S) (i k : Fin 3) (u : Signal) : ‖Uj j i k u‖ ≤ C j i k * ‖u‖ := by
    simpa only [Uj, D, C, dif_pos hj] using (hEach j hj i k).1 u
  have hU (u : Signal) : U u = ∑ j ∈ S, ∑ i : Fin 3, ∑ k : Fin 3, ((B (e k)) i : ℂ) • Uj j i k u := by
    simp only [U, finiteRootChannelAffineCommutator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, Uj, R]
  have hQ (u : Signal) : Q u = ∑ j ∈ S, Qj j u := rfl
  constructor
  · intro u
    rw [hU]
    calc
      _ ≤ ∑ j ∈ S, ∑ i : Fin 3, ∑ k : Fin 3, C j i k * (‖B‖ * ‖u‖) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul (abs_affineMatrix_entry_le B i k) (hNorm j hj i k u) (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring)
      _ = _ := by simp only [← Finset.sum_mul, mul_assoc]
  · intro f
    let L := SchwartzMap.toLpCLM ℂ ℂ 2 vol
    have hW (j : ι) (hj : j ∈ S) : ∃ w : Field, L w = Qj j (L f) := by
      obtain ⟨w, hw, _⟩ := (hEach j hj 0 0).2 f
      exact ⟨w, hw⟩
    let w (j : ι) : Field := if hj : j ∈ S then (hW j hj).choose else 0
    have hw (j : ι) (hj : j ∈ S) : L (w j) = Qj j (L f) := by
      simpa only [w, dif_pos hj] using (hW j hj).choose_spec
    have hTerm (j : ι) (hj : j ∈ S) (i k : Fin 3) : Uj j i k (L f) =
        L (rootChannelSpatialGradientMoment (e i) (e k) (w j)) -
          Qj j (L (rootChannelSpatialGradientMoment (e i) (e k) f)) := by
      obtain ⟨g, hg, hUi⟩ := (hEach j hj i k).2 f
      have hg' : L g = Qj j (L f) := hg
      have he : g = w j := toLp_two_schwartz_injective (hg'.trans (hw j hj).symm)
      simpa only [Uj, D, dif_pos hj, he] using hUi
    refine ⟨∑ j ∈ S, w j, ?_, ?_⟩
    · change L (∑ j ∈ S, w j) = Q (L f)
      rw [map_sum, hQ]
      exact Finset.sum_congr rfl hw
    · change U (L f) = L (rootScalarAffineTransport B (∑ j ∈ S, w j)) - Q (L (rootScalarAffineTransport B f))
      rw [hU, map_sum, map_sum, hQ, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      simp only [rootScalarAffineTransport_apply, map_sum, map_smul, ← Finset.sum_sub_distrib, ← smul_sub]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        congrArg (((B (e k)) i : ℂ) • ·) (hTerm j hj i k)

/-- Summing the fixed coordinate readouts gives an a.e. strongly
measurable affine commutator for a moving matrix and phase masks. -/
theorem aestronglyMeasurable_finiteRootChannelAffineCommutator_of_joint_mask
    {T ι : Type*} [MeasurableSpace T] {μ : Measure T} (S : Finset ι)
    (A : ι → Signal →L[ℂ] PhasePacket) (D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal)
    (a : T → ι → V × V → ℝ) (hjoint : ∀ j ∈ S, Measurable (fun z : T × (V × V) => a z.1 j z.2))
    (ha : ∀ t j, Measurable (a t j)) (hab : ∀ t j z, |a t j z| ≤ 1)
    {B : T → V →L[ℝ] V} (hB : AEStronglyMeasurable B μ)
    {f : T → Signal} (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => finiteRootChannelAffineCommutator S A D
      (fun j => realL2Multiplier (a t j) (ha t j) (hab t j)) (B t) (f t)) μ := by
  let u (j : ι) (i k : Fin 3) (t : T) := ((B t (e k)) i : ℂ) •
    rootRankOneChannelCommutator (A j) (D j i k) (realL2Multiplier (a t j) (ha t j) (hab t j))
      ⟪e k, e i⟫_ℝ (f t)
  have hu (j : ι) (hj : j ∈ S) (i k : Fin 3) : AEStronglyMeasurable (u j i k) μ := by
    have hCoeff : AEStronglyMeasurable (fun t => ((B t (e k)) i : ℂ)) μ :=
      (Complex.continuous_ofReal.comp ((EuclideanSpace.proj i : V →L[ℝ] ℝ).continuous.comp
        (ContinuousLinearMap.apply ℝ V (e k)).continuous)).comp_aestronglyMeasurable hB
    exact hCoeff.smul (aestronglyMeasurable_rootRankOneChannelCommutator_of_joint_mask
      (A j) (D j i k) ⟪e k, e i⟫_ℝ (fun t => a t j) (hjoint j hj) (fun t => ha t j) (fun t => hab t j) hf)
  have hSum := Finset.aestronglyMeasurable_sum S (fun j hj =>
    Finset.aestronglyMeasurable_sum Finset.univ (fun i _ =>
      Finset.aestronglyMeasurable_sum Finset.univ (fun k _ => hu j hj i k)))
  have hApply : (fun t => finiteRootChannelAffineCommutator S A D
      (fun j => realL2Multiplier (a t j) (ha t j) (hab t j)) (B t) (f t)) =
      ∑ j ∈ S, ∑ i : Fin 3, ∑ k : Fin 3, u j i k := by
    funext t
    simp only [finiteRootChannelAffineCommutator, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply,
      Finset.sum_apply, u]
  rw [hApply]
  exact hSum

private theorem coordinates_schwartzToLp (f : 𝓢(V, EuclideanSpace ℂ (Fin 3))) (i : Fin 3) :
    vectorL2Coordinates vol (f.toLp 2 vol) i = (f.postcompCLM (EuclideanSpace.proj i)).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates vol (f.toLp 2 vol) i, f.coeFn_toLp 2 vol,
    (f.postcompCLM (EuclideanSpace.proj i)).coeFn_toLp 2 vol] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]
  rfl

set_option maxHeartbeats 1550000 in
/-- The coordinate readouts of the bounded scalar commutator give the
exact affine commutator of the finite vector root velocity on Schwartz inputs. -/
theorem exists_finiteRootVelocityAffineCommutator_coordinates {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, ContDiff ℝ ∞ (p j)) (hpc : ∀ j ∈ S, HasCompactSupport (p j))
    (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → Field) (hψ : ∀ j, (∫⁻ x : V, ‖ψ j x‖ₑ ^ (2 : ℕ)) = 1)
    (K : ι → Set (V × V)) (hK : ∀ j ∈ S, IsCompact (K j)) :
    let A (j : ι) := rootBandedChannelAnalysis (p j) (hp j).continuous.measurable (hb j) (ψ j) (hψ j)
    ∃ C ≥ (0 : ℝ), ∃ D : ι → Fin 3 → Fin 3 → PhasePacket →L[ℂ] Signal,
      ∀ (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1),
        (∀ j ∈ S, ∀ᵐ z ∂phaseVol, z ∉ K j → a j z = 0) → ∀ B : V →L[ℝ] V,
        let U := finiteRootChannelAffineCommutator S A D (fun j => realL2Multiplier (a j) (ha j) (hab j)) B
        let Q := finiteRootVelocity S p (fun j => (hp j).continuous.measurable) hb ψ hψ a ha hab
        (∀ u, ‖U u‖ ≤ C * ‖B‖ * ‖u‖) ∧
        ∀ f : 𝓢(V, EuclideanSpace ℂ (Fin 3)), ∃ w : 𝓢(V, EuclideanSpace ℂ (Fin 3)),
          w.toLp 2 vol = Q (f.toLp 2 vol) ∧ ∀ i : Fin 3,
          U (vectorL2Coordinates vol (f.toLp 2 vol) i) =
            vectorL2Coordinates vol ((schwartzAffineLinearTransport B w).toLp 2 vol) i -
              vectorL2Coordinates vol (Q ((schwartzAffineLinearTransport B f).toLp 2 vol)) i := by
  intro A
  obtain ⟨C, hC, D, hD⟩ := exists_finiteRootChannelAffineCommutator S p hp hpc hb ψ hψ K hK
  refine ⟨C, hC, D, fun a ha hab haK B => ?_⟩
  intro U Q
  let q := finiteRootChannel S p (fun j => (hp j).continuous.measurable) hb ψ hψ a ha hab
  have hq (v : AffinePacketVectorL2) (i : Fin 3) :
      vectorL2Coordinates vol (Q v) i = q (vectorL2Coordinates vol v i) := by
    let Vect := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
    change (Vect (Vect.symm (WithLp.toLp 2 (fun i => q (Vect v i))))).ofLp i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  obtain ⟨hNorm, hSchwartz⟩ := hD a ha hab haK B
  refine ⟨hNorm, fun f => ?_⟩
  obtain ⟨w, hw⟩ := exists_schwartz_finiteRootVelocity S p hp hpc hb ψ hψ a ha hab K hK haK (f.toLp 2 vol)
  refine ⟨w, hw, fun i => ?_⟩
  let P : EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ := EuclideanSpace.proj i
  obtain ⟨w₀, hw₀, h₀⟩ := hSchwartz (f.postcompCLM P)
  have hCoordW : (w.postcompCLM P).toLp 2 vol = q ((f.postcompCLM P).toLp 2 vol) := by
    rw [← coordinates_schwartzToLp w i, hw, hq, coordinates_schwartzToLp f i]
  have eW : w₀ = w.postcompCLM P := toLp_two_schwartz_injective (hw₀.trans hCoordW.symm)
  rw [coordinates_schwartzToLp f i, coordinates_schwartzToLp (schwartzAffineLinearTransport B w) i,
    hq, coordinates_schwartzToLp (schwartzAffineLinearTransport B f) i,
    postcomp_schwartzAffineLinearTransport_eq_rootScalarAffineTransport,
    postcomp_schwartzAffineLinearTransport_eq_rootScalarAffineTransport]
  simpa only [eW] using h₀

end NavierStokes
