import PeriodicRecordedAffineAnnularShellContinuity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3600000 in
/-- The plateau shell splits into its exact velocity and pressure works.
    Both are continuous on the chart strip and integrable on its suffixes. -/
theorem SolvesOn.continuousOn_periodicTerminalAnnular_plateauShell_split
    {T ν M origin q b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hqb : q ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc q b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc q b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : Continuous ζ)
    (hPlateau : ∀ x ∈ tsupport (χ ∘ chart.symm), ζ (chart.symm x) = 1)
    (Ψ : V × ℝ → C³) (hΨ : ContinuousOn Ψ (univ ×ˢ Icc q b)) :
    let a := (scale : ℝ)
    let J := Icc q b
    let χS (x : Space) := χ (chart.symm x)
    let ζS (x : Space) := ζ (chart.symm x)
    let clock := physicalTime scale origin
    let par := parabolicFrame (fun _ => scale) F
    let U := affineOneForm clock center par (periodicTerminalAnnularForward O u)
    let P := affinePressure clock center par (periodicTerminalAnnularForwardPressure O u)
    let low (t : ℝ) := parabolicAffineRemainderDrift a (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let velocity (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (fderiv ℝ χS (chart y) (low t (chart y)) • U (chart y, t) -
        ν • affineDiffusionCutoffError (F t) χS U (chart y, t))
    let pressure (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (((a⁻¹ ^ 2) * P (chart y, t)) • (fun i => fderiv ℝ χS (chart y) (basis i)))
    let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u (chart y, t))
    ContinuousOn velocity J ∧ ContinuousOn pressure J ∧
      ∀ t ∈ J, shell t = velocity t + pressure t := by
  intro a J χS ζS clock par U P low velocity pressure shell
  obtain ⟨hShell, hShellInt⟩ := hu.continuousOn_periodicTerminalAnnular_shellSource_work_with_driftCutoff
    hν hM hqb scale O F center hclock hchart χ hχ hc ζ hζ Ψ hΨ
  let vel (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (fderiv ℝ χS (chart y) (low t (chart y)) • U (chart y, t) -
      ν • affineDiffusionCutoffError (F t) χS U (chart y, t))
  let g (x : Space) : Space := fun i => fderiv ℝ χS x (basis i)
  let prs (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (((a⁻¹ ^ 2) * P (chart y, t)) • g (chart y))
  let sh (t : ℝ) (y : V) := dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
    (periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u (chart y, t))
  have hχS : ContDiff ℝ ∞ χS := hχ.comp chart.symm.contDiff
  have hg : Continuous g := continuous_pi fun _ =>
    (hχS.continuous_fderiv (by simp)).clm_apply continuous_const
  have hP : ContinuousOn (fun x : ℝ × V => P (chart x.2, x.1)) (J ×ˢ (univ : Set V)) :=
    (hu.continuousOn_periodicTerminalAnnular_fields hν hM hqb scale O F center hclock hchart).2.1
  have hΨ' : ContinuousOn (fun x : ℝ × V => complexPacketRealVelocity (Ψ (x.2, x.1)))
      (J ×ˢ (univ : Set V)) := complexPacketRealVelocity.continuous.comp_continuousOn
        (hΨ.comp continuous_swap.continuousOn (fun _ hx => ⟨mem_univ _, hx.1⟩))
  have hprs : ContinuousOn (Function.uncurry prs) (J ×ˢ (univ : Set V)) :=
    (continuous_dotVelocity continuous_fst continuous_snd).comp_continuousOn
      (hΨ'.prodMk ((hP.const_mul (a⁻¹ ^ 2)).smul
        ((hg.comp (chart.continuous.comp continuous_snd)).continuousOn)))
  have hZero (t : ℝ) (y : V) (hy : y ∉ tsupport χ) : prs t y = 0 := by
    have hSupp : tsupport χS ⊆ chart.symm ⁻¹' tsupport χ :=
      closure_minimal (fun _ hx => subset_closure hx) ((isClosed_tsupport _).preimage chart.symm.continuous)
    have hx : chart y ∉ tsupport χS := fun h =>
      hy (by simpa only [mem_preimage, chart.symm_apply_apply] using hSupp h)
    simp [prs, g, fderiv_of_notMem_tsupport ℝ hx, dotVelocity]
  have hPressure : ContinuousOn pressure J :=
    continuousOn_integral_of_compact_support hc hprs fun t y _ hy => hZero t y hy
  have hPInt (t : ℝ) (ht : t ∈ J) : Integrable (prs t) := by
    have hslice : ContinuousOn (prs t) (tsupport χ) :=
      hprs.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht, mem_univ _⟩)
    exact integrable_of_compact_continuousOn_zero_off hc hslice (hZero t)
  have hExact (t : ℝ) (y : V) : sh t y = vel t y + prs t y := by
    have h := periodicTerminalAnnularCutoffShellSourceWithDriftCutoff_eq_of_plateau ν M scale origin O F center
      χS ζS u (chart y, t) hPlateau
    change dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u (chart y, t)) = _
    rw [h]
    simp only [vel, prs, g, dotVelocity, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    rfl
  have hSplit (t : ℝ) (ht : t ∈ J) : shell t = velocity t + pressure t := by
    have hS : Integrable (sh t) := hShellInt t ht
    have hV : Integrable (vel t) := (hS.sub (hPInt t ht)).congr
      (Eventually.of_forall fun y => sub_eq_iff_eq_add.mpr (hExact t y))
    change (∫ y : V, sh t y) = (∫ y : V, vel t y) + ∫ y : V, prs t y
    simp_rw [hExact t]
    exact integral_add hV (hPInt t ht)
  have hVelocity : ContinuousOn velocity J := (hShell.sub hPressure).congr fun t ht =>
    (sub_eq_iff_eq_add.mpr (hSplit t ht)).symm
  exact ⟨hVelocity, hPressure, hSplit⟩

#print axioms SolvesOn.continuousOn_periodicTerminalAnnular_plateauShell_split

end NavierStokes
