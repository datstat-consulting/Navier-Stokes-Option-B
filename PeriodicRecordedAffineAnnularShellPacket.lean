import PeriodicRecordedAffineAnnularShellContinuity
import CompactSupportL2PacketConstruction
import AffineBesselDirection
import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxHeartbeats 3200000 in
/-- The actual shell on the preprojected periodic state has a continuous
    spatial packet and an order-minus-three coordinate on its original strip. -/
theorem SolvesOn.exists_periodicTerminalAnnular_shellPacket_with_driftCutoff
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : Continuous ζ) :
    let χS (x : Space) := χ (chart.symm x)
    let ζS (x : Space) := ζ (chart.symm x)
    let shell (q : ℝ × V) :=
      periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center
        χS ζS u (chart q.2, q.1)
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∃ S : ℝ → Packet, ContinuousOn S (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, S t y = complexAffineVelocity (shell (t, y))) ∧
      MemLp (fun t => negativeBesselSnapshot 3 (by norm_num) (S t)) (4 / 3) μ := by
  intro χS ζS shell μ
  let J := Icc a b
  have hShell : ContinuousOn shell (J ×ˢ univ) ∧
      ∀ t ∈ J, ∀ y ∉ tsupport χ, shell (t, y) = 0 :=
    hu.continuousOn_periodicTerminalAnnular_shellSource_with_driftCutoff
      hν hM hab scale O F center hclock hchart χ hχ ζ hζ
  let g (q : ℝ × V) := complexAffineVelocityCLM (shell q)
  have hZero (t : ℝ) (ht : t ∈ J) (y : V) (hy : y ∉ tsupport χ) : g (t, y) = 0 := by
    change complexAffineVelocityCLM (shell (t, y)) = 0
    rw [hShell.2 t ht y hy, map_zero]
  obtain ⟨S, hS, hRep⟩ := exists_continuous_packet_of_joint_continuous_compactSupport
    χ hχc g (complexAffineVelocityCLM.continuous.comp_continuousOn hShell.1) hZero
  refine ⟨S, hS, hRep, ?_⟩
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    rw [Real.volume_Ioc]
    exact ENNReal.ofReal_ne_top)
  have hμ : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono
      (fun _ ht => Ioc_subset_Icc_self ht)
  let N : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)
  let g₃ (t : ℝ) : Packet := N (S t)
  have hCont : ContinuousOn g₃ J := N.continuous.comp_continuousOn hS
  have hMeas : AEStronglyMeasurable g₃ (μ.restrict J) :=
    hCont.aestronglyMeasurable measurableSet_Icc
  rw [Measure.restrict_eq_self_of_ae_mem hμ] at hMeas
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hCont
  exact MemLp.of_bound hMeas C (hμ.mono (fun t ht => hC t ht))

#print axioms SolvesOn.exists_periodicTerminalAnnular_shellPacket_with_driftCutoff

end NavierStokes
