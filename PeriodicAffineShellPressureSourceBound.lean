import PeriodicAffineShellPressureSourcePairing

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5500000 in
/-- The pressure-shell work on a regular mean-zero slice has an explicit
    physical source test and its one-cell scale bound. -/
theorem SolvesOn.exists_affineCutoffShellPressure_normalizedSource_bound
    {T ν origin t : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (scale : ℝˣ) (hscale : 1 ≤ (scale : ℝ))
    (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space) (ht : physicalTime scale origin t ∈ Ico 0 T)
    (hdet : LinearMap.det (F t).toLinearEquiv.toLinearMap = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (corner : Space)
    (hcell : tsupport (χ ∘ chart.symm) ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (D : C³ ≃L[ℂ] C³) (z : Packet) (Ψ : V → C³) (hΨc : Continuous Ψ)
    (hΨ : Ψ =ᵐ[vol] ((affinePhysicalLeray D).adjoint z : V → C³))
    (hmean : velocityFourierCoeff (fun x => u (x, physicalTime scale origin t)) 0 = 0) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let σ := (scale : ℝ)⁻¹ ^ 2
    let P := affinePressure clock center B p
    let g (x : Space) : Space := fun i => fderiv ℝ (χ ∘ chart.symm) x (basis i)
    let profile (x : Space) : ℂ := (dotVelocity (complexPacketRealVelocity (Ψ (chart.symm x))) (g x) : ℝ)
    let H := affineShellPressureKernel scale (F t) (center t) profile
    ∃ hk : Summable (periodicSourceKernelWeight H),
      (∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ y)) ((σ * P (chart y, t)) • g (chart y))) =
        (⟪periodicSourceTest zero_lt_one H hk, normalizedFourierSourceAt hu zero_lt_one 0 (clock t)⟫_ℂ).re ∧
      ‖periodicSourceTest zero_lt_one H hk‖ ^ 2 ≤ 360 * (scale : ℝ)⁻¹ ^ 2 *
        (2 * (∫ y, ‖profile y‖) ^ 2 + ∫ y, ‖profile y‖ ^ 2) := by
  intro clock B σ P g profile H
  have hg : Continuous g := continuous_pi fun i =>
    ((hχ.comp chart.symm.contDiff).continuous_fderiv (by simp)).clm_apply continuous_const
  have hprof : Continuous profile := Complex.continuous_ofReal.comp
    (continuous_dotVelocity (complexPacketRealVelocity.continuous.comp (hΨc.comp chart.symm.continuous)) hg)
  have hprofSupp : tsupport profile ⊆ tsupport (χ ∘ chart.symm) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro x hx
    by_contra hx'
    have hzero : fderiv ℝ (χ ∘ chart.symm) x = 0 := fderiv_of_notMem_tsupport ℝ hx'
    exact hx (by simp [profile, g, hzero, dotVelocity])
  obtain ⟨hk, hbound⟩ := exists_affineShellPressureKernel_source_bound hscale (F t) hdet
    (center t) corner hprof (hprofSupp.trans hcell)
  exact ⟨hk, hu.affineCutoffShellPressure_work_eq_normalizedSource hν scale F center ht χ hχ hc D z Ψ hΨc hΨ hmean hk,
    hbound⟩

end NavierStokes
