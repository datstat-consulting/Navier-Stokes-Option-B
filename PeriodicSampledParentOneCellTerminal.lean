import PeriodicSampledParentAnchorGeometry
import PeriodicCollarParentRegisteredOneCellTerminal
import PeriodicAffineCellWidthCutoff
import PeriodicRecordedAffineAnnularCutoffState

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3400000 in
/-- The registered terminal packet can use the center of its selected
    interaction. Its one-cell cutoff and terminal read use that same center,
    the same first hit and the original cluster. -/
theorem SolvesOn.exists_sampledParent_centered_oneCell_terminal
    {T ν reset M lo hi frontier ρ ratio cInput cOutput R : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hu₀ : SmoothPeriodicSolenoidal u₀)
    (hreset : 0 ≤ reset) (hM : 0 ≤ M) (hlo : 0 < lo) (hhi : 0 < hi) (hfrontier : 0 < frontier)
    (hρ : 0 < ρ) (hRatio : 0 ≤ ratio) (hInput : 0 < cInput) (hOutput : 0 < cOutput)
    (sec : AffineSampledCollarSection) (hPhase : 0 ≤ sec.phaseRadius)
    (hReach : 0 ≤ sec.receiverReach + (sec.anchorRadius + sec.phaseRadius * (cInput⁻¹ + cOutput⁻¹)))
    (χ₀ : Space → ℝ) (hχ₀ : ContDiff ℝ 1 χ₀) (hχ₀c : HasCompactSupport χ₀)
    (hχRange : ∀ y, χ₀ y ∈ Icc (0 : ℝ) 1) (hχPlateau : ∀ y, ‖y‖ < ρ → χ₀ y = 1) :
    ∃ C ≥ (1 : ℝ), ∃ radius > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ (∀ ξ ∈ K, radius ≤ ‖ξ‖) ∧
    ∃ A ≥ (1 : ℝ), ∃ Λ ≥ (1 : ℝ),
      ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) → ∀ {receiverScale : ℝ}, 0 < receiverScale →
        (scale : ℝ) ≤ ratio * receiverScale →
      ∀ (d : AffineSampledCollarChart) (events : Finset FloorTaylorEvent) (x : FloorTaylorEvent),
        d.ParentAt sec hu events receiverScale reset ((scale : ℝ) * frontier) R x →
        d.clock receiverScale d.right < T →
        (∀ second : Bool, ∀ a ∈ periodicConvectionActiveGridLabels
          (sec.symbols (if second then 1 else 0)) sec.samples,
          cInput * receiverScale ≤ periodicDyadicScale a.1 ∧
          0 ≤ a.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale a.1 ∧ periodicDyadicScale a.1 ≤ hi * (scale : ℝ)) →
        (∀ t ∈ Ioo d.left d.right, ∀ z ∈ sec.outputAnchors d receiverScale t,
          cOutput * receiverScale ≤ periodicDyadicScale z.1) →
      ∀ (F : Space ≃L[ℝ] Space), LinearMap.det F.toLinearEquiv.toLinearMap = 1 →
        ‖F.toContinuousLinearMap‖ ≤ M → ‖F.symm.toContinuousLinearMap‖ ≤ M →
      ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) → ownershipInputClusterModes x.1 ⊆ O →
        ∃ t ∈ Ioo d.left d.right, ∃ second : Bool,
          let H := sec.inputCollar d receiverScale second t
          let center := d.center t
          let cut (y : V) := scaledCutoff ((scale : ℝ) / C) χ₀ (chart y)
          x.1 = periodicConvectionGridOwnershipInputs H ∧ x.2 ∈ Ioc reset (d.clock receiverScale t) ∧
          Continuous cut ∧ HasCompactSupport cut ∧ (∀ y, cut y ∈ Icc (0 : ℝ) 1) ∧
          (∀ y : Space, ‖y‖ < (ρ / C) * (scale : ℝ) → cut (chart.symm y) = 1) ∧
          tsupport (fun y : Space => cut (chart.symm y)) ⊆ affinePosition (scale : ℝ) center F ⁻¹'
            {z : Space | ∀ i, z i ∈ Ioc (center i - 1 / 2) (center i - 1 / 2 + 1)} ∧
          ∃ (Q : 𝓢(Space, Space)) (U : Packet),
            let φ := A⁻¹ • (terminalChartSchwartzVelocity Q).toLp 2 vol
            φ ∈ annularEuclideanSolenoidalBand K ∧ ‖φ‖ ≤ 1 ∧
            (∀ᵐ y ∂vol, U y = complexAffineVelocity (cut y • ((scale : ℝ)⁻¹ •
              spatialTranspose F.toContinuousLinearMap (periodicTerminalAnnularVelocity O
                (fun z => u (z, x.2)) (affinePosition (scale : ℝ) center F (chart y)))))) ∧
            Real.sqrt frontier / (16 * hi * A) ≤ |⟪U, φ⟫_ℝ| := by
  let L := sec.receiverReach + (sec.anchorRadius + sec.phaseRadius * (cInput⁻¹ + cOutput⁻¹))
  obtain ⟨C, hC, _, _, hCut⟩ := exists_cellWidthCutoffProjectedAdjoint_cap hχ₀ hχ₀c hM
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  obtain ⟨radius, hRadius, K, hK, hKrad, A, hA, Λ₀, hΛ₀, hLift⟩ :=
    hu.exists_collared_registry_terminalPacket_oneCell hν hu₀ hreset hlo hhi
      (show 0 ≤ ratio * L from mul_nonneg hRatio hReach) hM hfrontier (div_pos hρ hC₀)
  let Λ := max C Λ₀
  refine ⟨C, hC, radius, hRadius, K, hK, hKrad, A, hA, Λ, hC.trans (le_max_left _ _), ?_⟩
  intro scale hScale receiverScale hReceiver hCompare d events x hParent hHit hInputs hOutputs F hdet hF hFi O hO hDO
  have hStrict : AffineStrictParentAtLevel hu reset (d.clock receiverScale d.right) ((scale : ℝ) * frontier) x := by
    obtain ⟨_, _, _, _, _, _, h, _⟩ := hParent
    exact h
  obtain ⟨t, ht, second, hCluster, hTime, _, hNear⟩ := hParent.exists_centered_inputCollar
    hReceiver hInput hOutput hPhase (fun j a ha => (hInputs j a ha).1) hOutputs
  let H := sec.inputCollar d receiverScale second t
  let center := d.center t
  let cutS := scaledCutoff ((scale : ℝ) / C) χ₀
  let cut (y : V) := cutS (chart y)
  have hBand : ∀ z ∈ H, 0 ≤ z.1 ∧ lo * (scale : ℝ) ≤ periodicDyadicScale z.1 ∧
      periodicDyadicScale z.1 ≤ hi * (scale : ℝ) := by
    intro z hz
    obtain ⟨anchor, _, hzCollar⟩ := Finset.mem_biUnion.mp hz
    have hzActive := (Finset.mem_filter.mp hzCollar).1
    cases second with
    | false => exact (hInputs false z hzActive).2
    | true => exact (hInputs true z hzActive).2
  have hCenter : ∀ z ∈ H, (scale : ℝ) * ‖periodicPacketGridPoint z.2.1 - torusPoint center‖ ≤ ratio * L := by
    intro z hz
    exact (mul_le_mul_of_nonneg_right hCompare (norm_nonneg _)).trans
      (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hNear z hz).2 hRatio)
  have hEvent : (periodicConvectionGridOwnershipInputs H, x.2) = x := Prod.ext hCluster.symm rfl
  have hStrict' : AffineStrictParentAtLevel hu reset (d.clock receiverScale d.right)
      ((scale : ℝ) * frontier) (periodicConvectionGridOwnershipInputs H, x.2) := hEvent.symm ▸ hStrict
  have hDO' : ownershipInputClusterModes (periodicConvectionGridOwnershipInputs H) ⊆ O := hCluster ▸ hDO
  obtain ⟨hCutSmooth, hCutCompact, hCellFits, _⟩ := hCut (scale : ℝ) ((le_max_left _ _).trans hScale)
  have hCutC : Continuous cut := hCutSmooth.continuous.comp chart.continuous
  have hCutSupport : HasCompactSupport cut := hCutCompact.comp_homeomorph chart.toHomeomorph
  have hRange (y : V) : cut y ∈ Icc (0 : ℝ) 1 := hχRange _
  have hCutPull : (fun y : Space => cut (chart.symm y)) = cutS :=
    funext fun y => congrArg cutS (chart.apply_symm_apply y)
  have hPlateau (y : Space) (hy : ‖y‖ < (ρ / C) * (scale : ℝ)) : cut (chart.symm y) = 1 := by
    rw [show cut (chart.symm y) = cutS y from congrFun hCutPull y]
    exact scaledCutoff_cellWidth_plateau (zero_lt_one.trans_le (hC.trans ((le_max_left _ _).trans hScale)))
      hC₀ hχPlateau y hy
  have hFit := hCellFits (J := univ) (fun _ => F) (fun _ => center) (fun _ _ => hF)
    0 (mem_univ 0)
  have hCell : tsupport (fun y : Space => cut (chart.symm y)) ⊆ affinePosition (scale : ℝ) center F ⁻¹'
      {z : Space | ∀ i, z i ∈ Ioc (center i - 1 / 2) (center i - 1 / 2 + 1)} := by
    rw [hCutPull]
    exact hFit
  obtain ⟨Q, hφBand, hφNorm, hRead⟩ := hLift scale ((le_max_right _ _).trans hScale) F hdet hF hFi
    H hBand center hCenter hHit hStrict'
  have hq : x.2 ∈ Ico 0 T := ⟨hreset.trans hStrict.2.1.1.le, hStrict.2.1.2.trans hHit⟩
  have hClock : MapsTo (physicalTime scale x.2) (Icc (0 : ℝ) 0) (Ico 0 T) := by
    intro r hr
    have hr₀ : r = 0 := le_antisymm hr.2 hr.1
    simpa only [hr₀, physicalTime, mul_zero, zero_add] using hq
  obtain ⟨_, U, _, hU⟩ := hu.exists_periodicTerminalAnnular_cutoff_L2
    (a := 0) (b := 0) le_rfl scale O cut hCutC hCutSupport (fun _ => center) (fun _ => F) hClock
    continuousOn_const continuousOn_const
  have hRep := hU 0 ⟨le_rfl, le_rfl⟩
  simp only [physicalTime, mul_zero, zero_add] at hRep
  have hCut₁ (y : V) : |1 - cut y| ≤ 1 :=
    (abs_of_nonneg (sub_nonneg.mpr (hRange y).2)).trans_le (sub_le_self _ (hRange y).1)
  exact ⟨t, ht, second, hCluster, hTime, hCutC, hCutSupport, hRange, hPlateau, hCell,
    Q, U 0, hφBand, hφNorm, hRep, hRead O hO hDO' cut hCutC hCut₁ hPlateau hCell (U 0) hRep⟩

#print axioms SolvesOn.exists_sampledParent_centered_oneCell_terminal

end NavierStokes
