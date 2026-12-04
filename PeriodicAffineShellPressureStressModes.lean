import PeriodicAffineShellPressureGauge
import PeriodicAffineTwoSeriesIntegral

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
/-- The actual pressure-shell work is an explicit Fourier stress
    transposition against the derivative of the cutoff test. -/
theorem SolvesOn.affineCutoffShellPressure_work_eq_stressModes
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ)
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³) (hΨc : Continuous Ψ)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³)) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let W := fun x : Space => u (x, clock t)
    let P := affinePressure clock center B p
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let test (x : Space) : ℂ := (σ * dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
    (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (chart y, t)) • g (chart y))) =
      (∑' k : WaveVector, periodicStressPressureMode (periodicVelocityStressCoeff W) k *
        affineScalarFourierTest (B t).toContinuousLinearMap (center t) test k).re := by
  intro clock B σ W P g test
  rw [hu.affineCutoffShellPressure_work_eq_fourierPressure hν scale F center ht χ hχ hc D z Ψ hΨc hΨ]
  let A := (B t).toContinuousLinearMap
  let H := fourierPressure (velocityFourierCoeff W)
  have hW := hu.smoothPeriodicSolenoidal_slice ht
  have hs : Summable (fun k => ‖H k‖) := by
    have hU : UniformFourierDecayOn ({0} : Set ℝ) (fun _ => velocityFourierCoeff W) := by
      apply uniformFourierDecayOn_of_moments
      intro m
      have hm := summable_weighted_velocityFourierCoeff hW m
      exact ⟨_, tsum_nonneg (fun k => mul_nonneg (waveWeight_nonneg m k) (norm_nonneg _)),
        fun _ _ => ⟨hm, le_rfl⟩⟩
    obtain ⟨_, _, hB⟩ := hU.fourierPressure.uniform_moment 0
    simpa only [H, waveWeight, pow_zero, one_mul] using (hB 0 (mem_singleton 0)).1
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hv : Continuous complexPacketRealVelocity := continuous_pi fun i =>
    Complex.continuous_re.comp (EuclideanSpace.proj i).continuous
  have htest : Continuous test := Complex.continuous_ofReal.comp
    ((continuous_dotVelocity (hv.comp (hΨc.comp chart.symm.continuous)) hg).const_mul σ)
  have htestc : HasCompactSupport test := by
    apply (hc.comp_homeomorph chart.symm.toHomeomorph).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    have hder : fderiv ℝ (χ ∘ chart.symm) x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [test, g, hder, dotVelocity])
  have hFourier := integral_affineProfile_mul_twoFourierSeries id (fun _ : Unit => (0 : WaveVector))
    A (center t) htest htestc (a := H) (b := fun _ => (1 : ℂ)) hs (hasSum_fintype _).summable
  have hone (x : Space) : (∑' _ : Unit, (1 : ℂ) * modeCharacter (0 : WaveVector) x) = 1 := by
    simp [modeCharacter, modePhase_apply]
  let eu : WaveVector ≃ WaveVector × Unit :=
    ⟨fun k => (k, ()), Prod.fst, fun _ => rfl, fun ⟨k, u⟩ => by cases u; rfl⟩
  have hsingle : (∫ x : Space, test x * scalarFourierSeries H (A x + center t)) =
      ∑' k : WaveVector, H k * affineScalarFourierTest A (center t) test k := by
    have hpair : (∫ x : Space, test x * scalarFourierSeries H (A x + center t)) =
        ∑' k : WaveVector × Unit, H k.1 * affineScalarFourierTest A (center t) test k.1 := by
      simpa only [scalarFourierSeries, id_eq, hone, mul_one, add_zero] using hFourier
    exact hpair.trans (eu.tsum_eq (fun k => H k.1 * affineScalarFourierTest A (center t) test k.1)).symm
  have hInt : Integrable (fun x : Space => test x * scalarFourierSeries H (A x + center t)) := by
    have hcF : Continuous (fun x : Space => scalarFourierSeries H (A x + center t)) :=
      (continuous_scalarFourierSeries hs).comp (A.continuous.add continuous_const)
    apply (htest.mul hcF).integrable_of_hasCompactSupport
    apply htestc.of_isClosed_subset (isClosed_tsupport _)
    apply closure_mono
    intro x hx hx'
    apply hx
    change test x * scalarFourierSeries H (A x + center t) = 0
    rw [hx', zero_mul]
  have hchart : MeasurePreserving (chart : V → Space) vol volume := PiLp.volume_preserving_ofLp (Fin 3)
  have hpull : (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y))
      ((σ * (pressureFourierSeries (velocityFourierCoeff W) (B t (chart y) + center t)).re) • g (chart y))) =
      ∫ x : Space, (test x * scalarFourierSeries H (A x + center t)).re := by
    rw [← hchart.integral_comp chart.toHomeomorph.measurableEmbedding
      (fun x => (test x * scalarFourierSeries H (A x + center t)).re)]
    apply integral_congr_ae
    filter_upwards [] with y
    have hdot (k : ℝ) (v w : Space) : dotVelocity v (k • w) = k * dotVelocity v w := by
      simp [dotVelocity, ← Finset.mul_sum, mul_left_comm]
    rw [hdot]
    dsimp only [test, Function.comp_apply, H, pressureFourierSeries, A]
    rw [chart.symm_apply_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    change σ * (scalarFourierSeries H (B t (chart y) + center t)).re * _ =
      _ * (scalarFourierSeries H (B t (chart y) + center t)).re
    ring
  have hreal : (∫ x : Space, (test x * scalarFourierSeries H (A x + center t)).re) =
      (∫ x : Space, test x * scalarFourierSeries H (A x + center t)).re := integral_re hInt
  rw [hpull, hreal, hsingle]
  have hcoef (k : WaveVector) : H k = periodicStressPressureMode (periodicVelocityStressCoeff W) k :=
    fourierPressure_velocityFourierCoeff_eq_stress (show SmoothPeriodicSolenoidal W from hW) k
  simp only [hcoef]
  rfl

end NavierStokes
