import PeriodicRecordedAffineAnnularLowContinuity
import PeriodicRecordedAffineAnnularShellPacket
import PeriodicLowFrequencyCenterContinuity
import RealFieldComplexPacketPairing

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

private theorem shell_zero_sub_shell_eq_neg_taylor
    (e : Space ≃L[ℝ] Space) (ν σ : ℝ) (χ ζ : Space → ℝ)
    (W : Velocity) (P : Pressure) (low : Space → Space) (z : Spacetime) :
    affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ 0 W P low z -
      affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χ ζ W P low z =
        -spatialFDeriv (fun q => χ q.1 • W q) z (ζ z.1 • low z.1) := by
  simp only [affineLowFrequencyCutoffResidualWithDriftCutoff, Pi.zero_apply,
    sub_zero, one_smul, spatialFDeriv, sub_smul, map_sub]
  abel

set_option maxHeartbeats 4300000 in
/-- On the original preprojected chart, the signed low source and its
    remaining shell have simultaneous physical packets and order-minus-three
    time coordinates for the same two cutoffs. -/
theorem SolvesOn.exists_periodicTerminalAnnular_low_and_shell_packets
    {T ν M origin a b : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M) (hab : a ≤ b)
    (scale : ℝˣ) (O : Finset WaveVector) (F : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
    (hclock : MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T))
    (hchart : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center F (Icc a b))
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (ζ : V → ℝ) (hζ : Continuous ζ) :
    let clock := physicalTime scale origin
    let B := parabolicFrame (fun _ => scale) F
    let W := affineOneForm clock center B (periodicTerminalAnnularForward O u)
    let χS (x : Space) := χ (chart.symm x)
    let ζS (x : Space) := ζ (chart.symm x)
    let Vcut : Velocity := fun z => χS z.1 • W z
    let low (t : ℝ) := parabolicAffineRemainderDrift scale (F t)
      (periodicLowFrequencyVelocity M (fun x => u (x, clock t))) (center t)
    let Rlow (z : Spacetime) := periodicTerminalAnnularCutoffLowError M scale origin O F center χS u z -
      spatialFDeriv Vcut z (ζS z.1 • low z.2 z.1)
    let Rshell := periodicTerminalAnnularCutoffShellSourceWithDriftCutoff ν M scale origin O F center χS ζS u
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∃ L S : ℝ → Packet, ContinuousOn L (Icc a b) ∧ ContinuousOn S (Icc a b) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, L t y = complexAffineVelocity (Rlow (chart y, t))) ∧
      (∀ t ∈ Icc a b, ∀ᵐ y ∂vol, S t y = complexAffineVelocity (Rshell (chart y, t))) ∧
      MemLp (fun t => negativeBesselSnapshot 3 (by norm_num) (L t)) (4 / 3) μ ∧
      MemLp (fun t => negativeBesselSnapshot 3 (by norm_num) (S t)) (4 / 3) μ := by
  intro clock B W χS ζS Vcut low Rlow Rshell μ
  obtain ⟨_, hF, _, _, _⟩ := hu.periodicLowFrequencyChart_frame_regularity
    hν hM hab scale center F hclock hchart
  have hCenter : ContinuousOn center (Icc a b) :=
    fun t ht => (hchart t ht).1.continuousWithinAt
  obtain ⟨E, hE, hErep, hE₃⟩ := hu.exists_terminalAnnularCutoffLowError_packet
    (M := M) hab scale O F center hclock hF hCenter χ hχ.continuous hχc
  obtain ⟨S, hS, hSrep, hS₃⟩ := hu.exists_periodicTerminalAnnular_shellPacket_with_driftCutoff
    hν hM hab scale O F center hclock hchart χ hχ hχc ζ hζ
  obtain ⟨S₀, hS₀, hS₀rep, hS₀₃⟩ := hu.exists_periodicTerminalAnnular_shellPacket_with_driftCutoff
    hν hM hab scale O F center hclock hchart χ hχ hχc (fun _ => 0) continuous_const
  let L (t : ℝ) := E t + S₀ t - S t
  refine ⟨L, S, (hE.add hS₀).sub hS, hS, ?_, hSrep, ?_, hS₃⟩
  · intro t ht
    filter_upwards [Lp.coeFn_sub (E t + S₀ t) (S t), Lp.coeFn_add (E t) (S₀ t),
      hErep t ht, hS₀rep t ht, hSrep t ht] with y hSub hAdd hEy hS₀y hSy
    let pO := affinePressure clock center B (periodicTerminalAnnularForwardPressure O u)
    let z : Spacetime := (chart y, t)
    let e := F t
    let σ := (scale : ℝ)⁻¹ ^ 2
    let err := periodicTerminalAnnularCutoffLowError M scale origin O F center χS u z
    let s₀ := affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χS 0 W pO (low t) z
    let s := affineLowFrequencyCutoffResidualWithDriftCutoff e ν σ χS ζS W pO (low t) z
    change E t y = complexAffineVelocityCLM err at hEy
    change S₀ t y = complexAffineVelocityCLM s₀ at hS₀y
    change S t y = complexAffineVelocityCLM s at hSy
    change (E t + S₀ t - S t) y = complexAffineVelocityCLM (Rlow z)
    rw [hSub, Pi.sub_apply, hAdd, Pi.add_apply, hEy, hS₀y, hSy, ← map_add, ← map_sub]
    congr 1
    have hDiff : s₀ - s = -spatialFDeriv Vcut z (ζS z.1 • low t z.1) :=
      shell_zero_sub_shell_eq_neg_taylor e ν σ χS ζS W pO (low t) z
    change err + s₀ - s = err - spatialFDeriv Vcut z (ζS z.1 • low t z.1)
    rw [add_sub_assoc, hDiff, sub_eq_add_neg]
  · let N : Packet →L[ℝ] Packet :=
      @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) 3 (by norm_num)
    change MemLp (fun t => N (E t + S₀ t - S t)) (4 / 3) μ
    simpa only [map_sub, map_add] using (hE₃.add hS₀₃).sub hS₃

#print axioms SolvesOn.exists_periodicTerminalAnnular_low_and_shell_packets

end NavierStokes
