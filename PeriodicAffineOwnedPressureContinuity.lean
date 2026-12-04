import PeriodicAffineAdjointSpatialDivergence
import PeriodicAffineHighReceiverPressure

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- The spatial cutoff derivative against the owned adjoint test has continuous
    Fourier samples along the moving chart. -/
theorem continuousOn_affineScalarFourierTest_cutoffAdjointDerivative
    {J : Set ℝ} (B : ℝ → Space →L[ℝ] Space) (hB : ContinuousOn B J)
    (center : ℝ → Space) (hc : ContinuousOn center J)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ J))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ) (q : WaveVector) :
    ContinuousOn (fun t => affineScalarFourierTest (B t) (center t)
      (fun y => (fderiv ℝ χ y (complexPacketRealVelocity (Φ (chart.symm y, t))) : ℂ)) q) J := by
  let S : Set (ℝ × Space) := J ×ˢ univ
  let Ψ (p : ℝ × Space) := complexPacketRealVelocity (Φ (chart.symm p.2, p.1))
  let f (t : ℝ) (y : Space) : ℂ := (fderiv ℝ χ y (Ψ (t, y)) : ℂ) *
    modeCharacter q (B t y + center t)
  have hΨ : ContinuousOn Ψ S := complexPacketRealVelocity.continuous.comp_continuousOn
    (hΦ.comp ((chart.symm.continuous.comp continuous_snd).prodMk continuous_fst).continuousOn
      (fun p hp => ⟨mem_univ _, hp.1⟩))
  have hpos : ContinuousOn (fun p : ℝ × Space => B p.1 p.2 + center p.1) S :=
    ((hB.comp continuous_fst.continuousOn (fun _ hp => hp.1)).clm_apply
      continuous_snd.continuousOn).add (hc.comp continuous_fst.continuousOn (fun _ hp => hp.1))
  have hd : ContinuousOn (fun p : ℝ × Space => fderiv ℝ χ p.2) S :=
    ((hχ.continuous_fderiv one_ne_zero).comp continuous_snd).continuousOn
  have hf : ContinuousOn f.uncurry S :=
    (Complex.continuous_ofReal.comp_continuousOn (hd.clm_apply hΨ)).mul
      ((smooth_modeCharacter q).continuous.comp_continuousOn hpos)
  exact continuousOn_integral_of_compact_support hcomp hf
    (fun t y _ hy => by simp only [fderiv_of_notMem_tsupport ℝ hy,
      ContinuousLinearMap.zero_apply, Complex.ofReal_zero, zero_mul])

private theorem continuousOn_waveDot_of_modes {J : Set ℝ} {v : ℝ → ComplexVelocity}
    (hv : ContinuousOn v J) (q : WaveVector) : ContinuousOn (fun t => waveDot q (v t)) J := by
  unfold waveDot
  exact continuousOn_finset_sum _ fun i _ =>
    continuousOn_const.mul ((continuous_apply i).comp_continuousOn hv)

/-- Fixed input selectors and continuous velocity modes give continuous
    selected pressure coefficients. -/
theorem continuousOn_periodicSelectedPressureCoeff {J : Set ℝ} (N : Finset WaveVector)
    {a b : ℝ → WaveVector → ComplexVelocity}
    (ha : ∀ n, ContinuousOn (fun t => a t n) J) (hb : ∀ n, ContinuousOn (fun t => b t n) J)
    (q : WaveVector) : ContinuousOn (fun t => periodicSelectedPressureCoeff N (a t) (b t) q) J := by
  unfold periodicSelectedPressureCoeff
  exact (continuousOn_finset_sum _ fun n _ =>
    (continuousOn_waveDot_of_modes (ha n) q).mul (continuousOn_waveDot_of_modes (hb (q - n)) q)).neg.div_const _

/-- The finite selected-pressure correction for the actual cutoff adjoint test
    is integrable on the owned interval. The velocity modes and the Fourier
    samples use the same two selectors as the signed source work. -/
theorem SolvesOn.integrableOn_owned_selectedPressure_cutoffProjectedAdjoint
    {K : Set V} (hK : IsCompact K) {T ν left right s t origin : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (scale : ℝˣ) (hs : s ∈ Icc left right) (ht : t ∈ Icc left right)
    (e : ℝ → Space ≃L[ℝ] Space) (he : ContinuousOn (fun τ => (e τ).toContinuousLinearMap) (Icc left right))
    (center : ℝ → Space) (hc : ContinuousOn center (Icc left right))
    (hTime : MapsTo (physicalTime scale origin) (Icc left right) (Ico 0 T))
    (z : ℝ → Packet) (hz : ∀ τ ∈ Icc left right, z τ ∈ packetFourierBand K)
    (Φ : V × ℝ → C³) (hΦ : ContinuousOn Φ (univ ×ˢ Icc left right))
    (hrep : ∀ τ ∈ Icc left right, (fun x => Φ (x, τ)) =ᵐ[vol]
      (affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z τ) : V → C³))
    {χ : Space → ℝ} (hχ : ContDiff ℝ 1 χ) (hcomp : HasCompactSupport χ)
    (E N L : Finset WaveVector) :
    let θ (τ : ℝ) (y : Space) := χ y • complexPacketRealVelocity (Φ (chart.symm y, τ))
    let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
    let a (τ : ℝ) (n : WaveVector) := if n ∈ N then c τ n else 0
    let b (τ : ℝ) (n : WaveVector) := if n ∈ L then c τ n else 0
    let pressure (τ : ℝ) := (↑((scale : ℝ)⁻¹ ^ 2) : ℂ) *
      (∑ q ∈ E, periodicSelectedPressureCoeff N (a τ) (b τ) q *
        affineScalarFourierTest ((scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap) (center τ)
          (fun y => (spatialDivergence (θ τ) y : ℂ)) q)
    IntegrableOn (fun τ => (pressure τ).re) (Ioc s t) := by
  intro θ c a b pressure
  let J := Icc left right
  let clock := physicalTime scale origin
  let B (τ : ℝ) : Space →L[ℝ] Space := (scale : ℝ)⁻¹ • (e τ).toContinuousLinearMap
  have hRight : clock right ∈ Ico 0 T := hTime ⟨ht.1.trans ht.2, le_rfl⟩
  have hMap : MapsTo clock J (Icc 0 (clock right)) := fun τ hτ =>
    ⟨(hTime hτ).1, add_le_add (mul_le_mul_of_nonneg_left hτ.2 (sq_nonneg _)) le_rfl⟩
  have hClock : Continuous clock := continuous_iff_continuousAt.mpr
    fun τ => (physicalTime_hasDerivAt scale origin τ).continuousAt
  have hcModes (n : WaveVector) : ContinuousOn (fun τ => c τ n) J :=
    (hu.continuousOn_velocityFourierCoeff hRight.2 n).comp hClock.continuousOn hMap
  have ha (n : WaveVector) : ContinuousOn (fun τ => a τ n) J := by
    by_cases hn : n ∈ N
    · simpa only [a, if_pos hn] using hcModes n
    · simpa only [a, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hb (n : WaveVector) : ContinuousOn (fun τ => b τ n) J := by
    by_cases hn : n ∈ L
    · simpa only [b, if_pos hn] using hcModes n
    · simpa only [b, if_neg hn] using (continuousOn_const (c := (0 : ComplexVelocity)) (s := J))
  have hB : ContinuousOn B J := he.const_smul _
  have hP : ContinuousOn pressure J := by
    have hScale : ContinuousOn (fun _ : ℝ => (↑((scale : ℝ)⁻¹ ^ 2) : ℂ)) J := continuousOn_const
    apply (hScale.mul (continuousOn_finset_sum E fun q _ =>
      (continuousOn_periodicSelectedPressureCoeff N ha hb q).mul
        (continuousOn_affineScalarFourierTest_cutoffAdjointDerivative B hB center hc Φ hΦ hχ hcomp q))).congr
    intro τ hτ
    have hdiv (y : Space) : spatialDivergence (θ τ) y =
        fderiv ℝ χ y (complexPacketRealVelocity (Φ (chart.symm y, τ))) :=
      spatialDivergence_cutoff_of_solenoidal (hχ.differentiable one_ne_zero y)
        ((contDiff_projectedCutoffAdjointSlice hK z hz Φ hΦ hrep hτ).differentiable (by simp) y)
        (spatialDivergence_projectedCutoffAdjointSlice_eq_zero hK z hz Φ hΦ hrep hτ y)
    simp only [pressure, hdiv, Pi.mul_apply, B]
  exact ((Complex.continuous_re.comp_continuousOn hP).integrableOn_compact isCompact_Icc).mono_set
    (fun τ hτ => ⟨hs.1.trans hτ.1.le, hτ.2.trans ht.2⟩)

end NavierStokes
