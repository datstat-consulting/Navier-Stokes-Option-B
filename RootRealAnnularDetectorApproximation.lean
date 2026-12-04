import AffineAnnularTransport
import FourierAnnularDetectorDensity
import PeriodicCollarParentRealFourierRead
import RootPacketRealProjectionBand
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem exists_norm_bounds_of_compact_away_zero {J : Set V} (hJ : IsCompact J)
    (hJzero : (0 : V) ∉ J) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∀ ξ ∈ J, r ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R := by
  by_cases hne : J.Nonempty
  · obtain ⟨y, hy, hmin⟩ := hJ.exists_isMinOn hne continuous_norm.continuousOn
    obtain ⟨R₀, hR₀⟩ := hJ.exists_bound_of_continuousOn continuous_id.continuousOn
    have hr : 0 < ‖y‖ := norm_pos_iff.mpr (fun heq => hJzero (heq ▸ hy))
    refine ⟨‖y‖, hr, max ‖y‖ R₀, le_max_left _ _, fun ξ hξ => ⟨hmin hξ, ?_⟩⟩
    exact (hR₀ ξ hξ).trans (le_max_right _ _)
  · exact ⟨1, zero_lt_one, 1, le_rfl, fun ξ hξ => (hne ⟨ξ, hξ⟩).elim⟩

private theorem exists_schwartz_symbol_for_annulus {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    let K : Set V := {ξ | r / 2 ≤ ‖ξ‖} ∩ Metric.closedBall 0 (R + 1)
    ∃ p : 𝓢(V, ℂ), (∀ ξ, ‖p ξ‖ ≤ 1) ∧
      (∀ ξ, r ≤ ‖ξ‖ → ‖ξ‖ ≤ R → p ξ = 1) ∧ (∀ ξ ∉ K, p ξ = 0) := by
  intro K
  let low : ContDiffBump (0 : V) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  let high : ContDiffBump (0 : V) := ⟨R, R + 1, hr.trans_le hR, lt_add_one R⟩
  let q (ξ : V) := (1 - low ξ) * high ξ
  have hqc : ContDiff ℝ ∞ q := (contDiff_const.sub low.contDiff).mul high.contDiff
  have hqS : HasCompactSupport q := by
    apply high.hasCompactSupport.mono'
    intro ξ hξ
    apply subset_closure
    change high ξ ≠ 0
    exact fun hzero => hξ (by simp [q, hzero])
  let p : 𝓢(V, ℂ) := (hqS.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hqc)
  have hVal (ξ : V) : p ξ = (q ξ : ℂ) := rfl
  have hLowZero (ξ : V) (hξ : r ≤ ‖ξ‖) : low ξ = 0 := by
    by_contra h
    change ξ ∈ Function.support (low : V → ℝ) at h
    rw [low.support_eq] at h
    exact (show ‖ξ‖ < r by simpa only [Metric.mem_ball, dist_zero_right] using h).not_ge hξ
  have hHighZero (ξ : V) (hξ : R + 1 < ‖ξ‖) : high ξ = 0 := by
    by_contra h
    change ξ ∈ Function.support (high : V → ℝ) at h
    rw [high.support_eq] at h
    exact (show ‖ξ‖ < R + 1 by simpa only [Metric.mem_ball, dist_zero_right] using h).not_ge hξ.le
  refine ⟨p, ?_, ?_, ?_⟩
  · intro ξ
    rw [hVal, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (sub_nonneg.mpr low.le_one) high.nonneg)]
    exact (mul_le_of_le_one_left high.nonneg (sub_le_self (1 : ℝ) low.nonneg)).trans high.le_one
  · intro ξ hξ hξ'
    have hHighOne : high ξ = 1 := high.one_of_mem_closedBall (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hξ')
    simp only [hVal, q, hLowZero ξ hξ, hHighOne, sub_zero, mul_one, Complex.ofReal_one]
  · intro ξ hξ
    by_cases hlo : r / 2 ≤ ‖ξ‖
    · have hup : R + 1 < ‖ξ‖ := lt_of_not_ge (fun hh => hξ ⟨hlo, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hh⟩)
      simp only [hVal, q, hHighZero ξ hup, mul_zero, Complex.ofReal_zero]
    · have hLowOne : low ξ = 1 := low.one_of_mem_closedBall (by
        simpa only [Metric.mem_closedBall, dist_zero_right] using (lt_of_not_ge hlo).le)
      simp only [hVal, q, hLowOne, sub_self, zero_mul, Complex.ofReal_zero]

private noncomputable def smoothAnnularDetectorCLM (p : 𝓢(V, ℂ)) : Packet →L[ℂ] Packet :=
  let F := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv
  F.symm.toContinuousLinearMap.comp ((schwartzCutoffL2CLM p).comp F.toContinuousLinearMap)

private theorem smoothAnnularDetectorCLM_apply (p : 𝓢(V, ℂ)) (u : Packet) :
    smoothAnnularDetectorCLM p u = affineAnnularVelocity p u := rfl

private theorem smoothAnnularDetectorCLM_contract (p : 𝓢(V, ℂ)) (hp : ∀ ξ, ‖p ξ‖ ≤ 1)
    (u : Packet) : ‖smoothAnnularDetectorCLM p u‖ ≤ ‖u‖ := by
  rw [smoothAnnularDetectorCLM_apply]
  have hSem : SchwartzMap.seminorm ℂ 0 0 p ≤ 1 := by
    apply SchwartzMap.seminorm_le_bound ℂ 0 0 p zero_le_one
    intro ξ
    simpa only [pow_zero, one_mul, norm_iteratedFDeriv_zero] using hp ξ
  exact (norm_affineAnnularVelocity_le p u).trans (mul_le_of_le_one_left (norm_nonneg _) hSem)

private theorem smoothAnnularDetectorCLM_eq_self_of_band (p : 𝓢(V, ℂ)) {J : Set V}
    (hp : ∀ ξ ∈ J, p ξ = 1) {u : Packet} (hu : u ∈ packetFourierBand J) :
    smoothAnnularDetectorCLM p u = u := by
  rw [smoothAnnularDetectorCLM_apply]
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affineAnnularVelocity p u) : Packet) = 𝓕 u
  rw [show (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (𝓕 u) from
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _]
  apply Lp.ext
  change ∀ᵐ ξ ∂vol, ξ ∉ J → (𝓕 u : Packet) ξ = 0 at hu
  filter_upwards [coeFn_schwartzCutoffL2 p (𝓕 u), hu] with ξ hξ hOut
  rw [hξ]
  by_cases h : ξ ∈ J
  · rw [hp ξ h, one_smul]
  · rw [hOut h, smul_zero]

private noncomputable abbrev realDetectorValue : C³ →L[ℝ] C³ :=
  complexAffineVelocityCLM.comp complexPacketRealVelocity

private theorem toLp_postcomp_realDetectorValue (φ : Field) :
    (SchwartzMap.postcompCLM realDetectorValue φ).toLp 2 vol =
      rootPacketRealProjection (φ.toLp 2 vol) := by
  apply Lp.ext
  filter_upwards [(SchwartzMap.postcompCLM realDetectorValue φ).coeFn_toLp 2 vol,
    coeFn_rootPacketRealProjection (φ.toLp 2 vol), φ.coeFn_toLp 2 vol] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]
  rfl

private theorem ae_fourier_toLp_detector (φ : Field) :
    ∀ᵐ ξ ∂vol, (𝓕 (φ.toLp 2 vol) : Packet) ξ = (𝓕 φ : Field) ξ := by
  have hFourier : (𝓕 (φ.toLp 2 vol) : Packet) = (𝓕 φ : Field).toLp 2 vol := by
    rw [SchwartzMap.toLp_fourier_eq]
  rw [hFourier]
  exact (𝓕 φ : Field).coeFn_toLp 2 vol

private theorem fourier_schwartz_eq_zero_off_of_band {K : Set V} (hK : IsClosed K) (φ : Field)
    (hBand : φ.toLp 2 vol ∈ packetFourierBand K) : ∀ ξ ∉ K, (𝓕 φ : Field) ξ = 0 := by
  let G : Field := 𝓕 φ
  change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (φ.toLp 2 vol) : Packet) ξ = 0 at hBand
  have hAE : ∀ᵐ ξ ∂vol, ξ ∉ K → G ξ = 0 := by
    filter_upwards [hBand, ae_fourier_toLp_detector φ] with ξ hBandξ hRep hOut
    exact hRep.symm.trans (hBandξ hOut)
  let Bad : Set V := {ξ | ξ ∉ K ∧ G ξ ≠ 0}
  have hNull : vol {ξ : V | ¬ (ξ ∉ K → G ξ = 0)} = 0 := ae_iff.mp hAE
  have hBadSub : Bad ⊆ {ξ : V | ¬ (ξ ∉ K → G ξ = 0)} :=
    fun _ hξ hg => hξ.2 (hg hξ.1)
  have hBad : vol Bad = 0 := by
    exact le_antisymm ((measure_mono hBadSub).trans_eq hNull) (zero_le _)
  have hOpen : IsOpen Bad := hK.isOpen_compl.inter ((isClosed_singleton.preimage G.continuous).isOpen_compl)
  intro ξ hξ
  by_contra hNonzero
  exact (hOpen.measure_ne_zero vol ⟨ξ, hξ, hNonzero⟩) hBad

set_option maxHeartbeats 5500000 in
/-- One compact annulus works for all members of a fixed finite real
    Schwartz detector family. The approximants are real Schwartz
    functions and the operation on the selected profiles is contractive. -/
theorem exists_realSchwartz_annularDetector_approximants_preserving_solenoidal {ι : Type*} [Finite ι]
    (φ : ι → Field) (hφ : ∀ i x, φ i x = complexAffineVelocity (complexPacketRealVelocity (φ i x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∃ ψ : ι → Field,
      let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      ∀ i, (∀ x, ψ i x = complexAffineVelocity (complexPacketRealVelocity (ψ i x))) ∧
        (∀ ξ ∉ K, (𝓕 (ψ i) : Field) ξ = 0) ∧
        (ψ i).toLp 2 vol ∈ packetFourierBand K ∧ ‖(ψ i).toLp 2 vol‖ ≤ ‖(φ i).toLp 2 vol‖ ∧
        ‖(ψ i).toLp 2 vol - (φ i).toLp 2 vol‖ < ε ∧
        ((∀ ξ : V, (∑ j : Fin 3, (ξ j : ℂ) * (𝓕 (φ i) : Field) ξ j) = 0) →
          affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) ((ψ i).toLp 2 vol) = (ψ i).toLp 2 vol) := by
  classical
  let a (i : ι) := (φ i).toLp 2 vol
  have hFit (i : ι) : ∃ d : Packet, d ∈ compactAnnularFourierPackets ∧ ‖d - a i‖ < ε / 2 := by
    obtain ⟨d, hd, hClose⟩ := Metric.mem_closure_iff.mp (compactAnnularFourierPackets_dense (a i)) (ε / 2) (half_pos hε)
    exact ⟨d, hd, by simpa only [dist_eq_norm, norm_sub_rev] using hClose⟩
  choose d hd hClose using hFit
  choose J₀ hJ₀ hJ₀zero hD using hd
  let J := ⋃ i, J₀ i
  have hJ : IsCompact J := isCompact_iUnion hJ₀
  have hJzero : (0 : V) ∉ J := fun h => by
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact hJ₀zero i hi
  obtain ⟨r, hr, R, hR, hBounds⟩ := exists_norm_bounds_of_compact_away_zero hJ hJzero
  let K : Set V := {ξ | r / 2 ≤ ‖ξ‖} ∩ Metric.closedBall 0 (R + 1)
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_left (isClosed_le continuous_const continuous_norm)
  have hSym (ξ : V) (hξ : ξ ∈ K) : -ξ ∈ K := by
    rcases hξ with ⟨h₀, h₁⟩
    exact ⟨by simpa only [mem_setOf_eq, norm_neg] using h₀, by
      simpa only [Metric.mem_closedBall, dist_zero_right, norm_neg] using h₁⟩
  obtain ⟨p, hp, hpone, hpzero⟩ := exists_schwartz_symbol_for_annulus hr hR
  let T := smoothAnnularDetectorCLM p
  let raw (i : ι) := schwartzAnnularCutoff p (φ i)
  let ψ (i : ι) := SchwartzMap.postcompCLM realDetectorValue (raw i)
  have hRaw (i : ι) : (raw i).toLp 2 vol = T (a i) :=
    (schwartzAnnularCutoff_toLp p (φ i)).trans (smoothAnnularDetectorCLM_apply p (a i)).symm
  have hΨ (i : ι) : (ψ i).toLp 2 vol = rootPacketRealProjection (T (a i)) :=
    (toLp_postcomp_realDetectorValue (raw i)).trans (congrArg rootPacketRealProjection (hRaw i))
  have hFix (i : ι) : T (d i) = d i :=
    smoothAnnularDetectorCLM_eq_self_of_band p (fun ξ hξ => by
      obtain ⟨h₀, h₁⟩ := hBounds ξ (mem_iUnion.mpr ⟨i, hξ⟩)
      exact hpone ξ h₀ h₁) (hD i)
  have hRealFix (i : ι) : rootPacketRealProjection (a i) = a i :=
    rootPacketRealProjection_eq_self_of_real_input (a i) (fun x => complexPacketRealVelocity (φ i x))
      ((φ i).coeFn_toLp 2 vol |>.mono fun x hx => hx.trans (hφ i x))
  have hRawBand (i : ι) : T (a i) ∈ packetFourierBand K := by
    change ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (T (a i)) : Packet) ξ = 0
    rw [show T (a i) = affineAnnularVelocity p (a i) from smoothAnnularDetectorCLM_apply _ _]
    exact ae_fourier_affineAnnularVelocity_zero_off p hpzero (a i)
  have hNormReal (u : Packet) : ‖rootPacketRealProjection u‖ ≤ ‖u‖ :=
    rootPacketRealProjection.le_of_opNorm_le norm_rootPacketRealProjection_le_one u |>.trans_eq (one_mul _)
  refine ⟨r / 2, half_pos hr, R + 1, (half_le_self hr.le).trans (hR.trans (le_add_of_nonneg_right zero_le_one)),
    ψ, hK, ?_⟩
  intro i
  have hBand : (ψ i).toLp 2 vol ∈ packetFourierBand K := by
    rw [hΨ]
    exact rootPacketRealProjection_mem_packetFourierBand hK hSym (hRawBand i)
  refine ⟨?_, fourier_schwartz_eq_zero_off_of_band hK.isClosed (ψ i) hBand, hBand, ?_, ?_, ?_⟩
  · intro x
    apply PiLp.ext
    intro j
    change ((raw i x j).re : ℂ) = ((((raw i x j).re : ℂ).re : ℝ) : ℂ)
    rw [Complex.ofReal_re]
  · rw [hΨ]
    exact (hNormReal _).trans (smoothAnnularDetectorCLM_contract p hp _)
  · have hContractDiff : ‖T (a i - d i)‖ ≤ ‖a i - d i‖ :=
      smoothAnnularDetectorCLM_contract p hp (a i - d i)
    calc
      _ = ‖rootPacketRealProjection (T (a i) - a i)‖ := by rw [hΨ, map_sub, hRealFix]
      _ ≤ ‖T (a i) - a i‖ := hNormReal _
      _ = ‖T (a i - d i) + (d i - a i)‖ := by rw [map_sub, hFix, sub_add_sub_cancel]
      _ ≤ ‖T (a i - d i)‖ + ‖d i - a i‖ := norm_add_le _ _
      _ ≤ ‖a i - d i‖ + ‖d i - a i‖ :=
        add_le_add hContractDiff (le_refl ‖d i - a i‖)
      _ < ε := by
        rw [norm_sub_rev (a i) (d i), ← add_halves ε]
        exact add_lt_add (hClose i) (hClose i)
  · intro hTrans
    rw [hΨ]
    apply affinePhysicalLeray_refl_eq_self_of_ae_fourier_transverse
    apply ae_fourier_rootPacketRealProjection_transverse hK (hRawBand i)
    have hFourier : (𝓕 (T (a i)) : Packet) = schwartzCutoffL2 p (𝓕 (a i)) :=
      (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
    rw [hFourier]
    filter_upwards [coeFn_schwartzCutoffL2 p (𝓕 (a i)), ae_fourier_toLp_detector (φ i)] with ξ hP hRep
    have hEq (j : Fin 3) : ((schwartzCutoffL2 p (𝓕 (a i))) : Packet) ξ j =
        p ξ * (𝓕 (φ i) : Field) ξ j := by
      change (𝓕 (a i) : Packet) ξ = (𝓕 (φ i) : Field) ξ at hRep
      rw [hP, hRep]
      rfl
    have hMul (j : Fin 3) : (ξ j : ℂ) * (p ξ * (𝓕 (φ i) : Field) ξ j) =
        p ξ * ((ξ j : ℂ) * (𝓕 (φ i) : Field) ξ j) := mul_left_comm _ _ _
    simp only [hEq, hMul, ← Finset.mul_sum, hTrans ξ, mul_zero]

/-- A finite family of real Schwartz profiles admits contractive Schwartz
    approximations supported in one fixed compact annulus in Fourier space. -/
theorem exists_realSchwartz_annularDetector_approximants {ι : Type*} [Finite ι]
    (φ : ι → Field) (hφ : ∀ i x, φ i x = complexAffineVelocity (complexPacketRealVelocity (φ i x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0 : ℝ), ∃ R ≥ r, ∃ ψ : ι → Field,
      let K : Set V := {ξ | r ≤ ‖ξ‖} ∩ Metric.closedBall 0 R
      IsCompact K ∧
      ∀ i, (∀ x, ψ i x = complexAffineVelocity (complexPacketRealVelocity (ψ i x))) ∧
        (∀ ξ ∉ K, (𝓕 (ψ i) : Field) ξ = 0) ∧
        (ψ i).toLp 2 vol ∈ packetFourierBand K ∧ ‖(ψ i).toLp 2 vol‖ ≤ ‖(φ i).toLp 2 vol‖ ∧
        ‖(ψ i).toLp 2 vol - (φ i).toLp 2 vol‖ < ε := by
  obtain ⟨r, hr, R, hR, ψ, hK, hψ⟩ :=
    exists_realSchwartz_annularDetector_approximants_preserving_solenoidal φ hφ hε
  refine ⟨r, hr, R, hR, ψ, hK, fun i => ?_⟩
  rcases hψ i with ⟨hReal, hSupport, hBand, hCap, hClose, _⟩
  exact ⟨hReal, hSupport, hBand, hCap, hClose⟩

/-- Replacing a detector preserves its signed real pairing up to the
    input norm times the approximation error. -/
theorem abs_re_inner_sub_le_packetApproximation (u φ ψ : Packet) :
    |(⟪u, ψ⟫_ℂ).re - (⟪u, φ⟫_ℂ).re| ≤ ‖u‖ * ‖ψ - φ‖ := by
  rw [← Complex.sub_re, ← inner_sub_right]
  exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

#print axioms exists_realSchwartz_annularDetector_approximants
#print axioms exists_realSchwartz_annularDetector_approximants_preserving_solenoidal
#print axioms abs_re_inner_sub_le_packetApproximation

end NavierStokes
