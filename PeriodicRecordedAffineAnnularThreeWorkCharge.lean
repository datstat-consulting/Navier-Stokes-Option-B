import PeriodicRecordedAffineAnnularShellPayment
import PeriodicRecordedAffineAnnularOwnedHighSource

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8500000 in
/-- A last-lower balance for the exact annular cutoff either pays the shell
    debit or selects a high-source crossing on the same physical interval. -/
theorem SolvesOn.annularAffine_threeWork_charge_of_lastLower
    {K : Set V} (hK : IsCompact K) {T ν Eframe cutCap R K₀ rout C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hE : 0 ≤ Eframe) (hcut : 0 ≤ cutCap) (hR : 0 ≤ R) (hK₀ : 0 ≤ K₀)
    (hrout : 0 ≤ rout) (hball : K ⊆ Metric.closedBall (0 : V) rout)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ) (hχ₁ : ∀ y, |χ y| ≤ 1)
    (hχ' : ∀ i : Fin 3, ∀ y, |fderiv ℝ χ y (EuclideanSpace.basisFun (Fin 3) ℝ i)| ≤ K₀)
    (hsupp : tsupport χ ⊆ Metric.closedBall (0 : V) R)
    (hC : 0 ≤ C) (hsourceBound : CutoffAdjointHighSourceBound K Eframe χ C) :
    ∃ Cp ≥ (0 : ℝ), ∃ Cv ≥ (0 : ℝ),
    ∀ {M origin a b q cap B lower upper floor bound : ℝ},
    ∀ (scale : ℝˣ), 1 ≤ (scale : ℝ) → q ∈ Ioo a b → lower < upper →
    1 ≤ M → M ≤ cutCap * (scale : ℝ) ^ (5 / 9 : ℝ) → floor ≤ M → 0 ≤ cap →
    0 < bound → C * B ≤ bound ^ 2 →
    ∀ (O : Finset WaveVector), (∀ k, -k ∈ O ↔ k ∈ O) →
    ∀ (F : ℝ → Space ≃L[ℝ] Space) (center corner : ℝ → Space)
      (z : ℝ → Packet) (Ψ : V × ℝ → C³) (cell : Space),
    let J := Icc a b
    let clock := physicalTime scale origin
    let χS := χ ∘ chart.symm
    let w (t : ℝ) := affinePhysicalLeray (ContinuousLinearEquiv.refl ℂ C³) (z t)
    let high (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffHigh M scale origin O F center χS u (chart y, t))
    let shell (t : ℝ) := ∫ y : V, dotVelocity (complexPacketRealVelocity (Ψ (y, t)))
      (periodicTerminalAnnularCutoffShellSource ν M scale origin O F center χS u (chart y, t))
    let d := (upper - lower) / 4
    ContinuousOn (fun t => (F t).toContinuousLinearMap) J →
    ContinuousOn (fun t => (F t).symm.toContinuousLinearMap) J → ContinuousOn center J →
    MapsTo clock J (Ico 0 T) → ContinuousOn Ψ (univ ×ˢ J) →
    (∀ t ∈ J, z t ∈ packetFourierBand K) → (∀ t ∈ J, ‖z t‖ ≤ cap) →
    (∀ t ∈ J, (fun y => Ψ (y, t)) =ᵐ[(volume : Measure V)] (w t : V → C³)) →
    (∀ t ∈ J, LinearMap.det (F t).toLinearEquiv.toLinearMap = 1) →
    (∀ t ∈ J, ‖(F t).toContinuousLinearMap‖ ≤ Eframe ∧ ‖(F t).symm.toContinuousLinearMap‖ ≤ Eframe) →
    (∀ t ∈ J, tsupport χS ⊆ affinePosition scale (center t) (F t) ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
    ContinuousOn shell (Icc q b) →
    IntervalIntegrable (fun t => ‖w t‖ ^ 2) volume q b → (∫ t in q..b, ‖w t‖ ^ 2) ≤ B →
    ∀ {terminal crossing leak low : ℝ}, upper ≤ |terminal| → |crossing| = lower →
    terminal - crossing = (∫ t in q..b, high t) + (∫ t in q..b, shell t) + (leak + low) →
    |leak| + |low| < d →
    ((min (ν * (d / 2) / (1 + Real.sqrt (360 * (Cp * cap ^ 2))))
      (ν * (d / 2) ^ 2 / ((b - q) * (1 + 3 * (Cv * cap ^ 2))))) * (scale : ℝ)⁻¹ ≤
      (dissipationMeasure T ν cell u (Ioc (clock q) (clock b))).toReal) ∨
    ∃ g : ℝ → PhysicalPeriodicSource,
      OwnedHighConvectionSourceHitData hu scale origin q b floor bound d high g ∧
      (∀ t m, m.1.1 + m.2.1 ∉ O → physicalPeriodicSourceBasis.repr (g t) m = 0) ∧
      ∃ g₀ : ℝ → PhysicalPeriodicSource, g = physicalAnnularOutputProjection O ∘ g₀ ∧
        ∀ t ∈ J, AffineHighDerivativeSourceBundle scale (F t) (center t)
          (fun x => χS x • complexPacketRealVelocity (Ψ (chart.symm x, t)))
          {n | M < frequencyMagnitude n} (g₀ t) := by
  obtain ⟨Cp, hCp, Cv, hCv, hShell⟩ := hu.annularAffineCutoffShell_charge_pays_dissipation hK hν hmean
    hE hcut hR hK₀ hrout hball χ hχ hc hχ₁ hχ' hsupp
  refine ⟨Cp, hCp, Cv, hCv, ?_⟩
  intro M origin a b q cap B lower upper floor bound scale hscale hq hfront hM hMcut hfloor hcap
    hbound hbudget O hO F center corner z Ψ cell J clock χS w high shell d
    hF hFinv hCenter hClock hΨ hz hzc hrep hdet hFrame hCell hshell hwi hWbudget
    terminal crossing leak low hupper hlower hBalance hsmall
  have hd : 0 < d := div_pos (sub_pos.mpr hfront) (by norm_num)
  have hsub : Icc q b ⊆ J := Icc_subset_Icc_left hq.1.le
  have hq' : q ∈ J := ⟨hq.1.le, hq.2.le⟩
  have hb : b ∈ J := ⟨hq.1.le.trans hq.2.le, le_rfl⟩
  have hl := zero_lt_one.trans_le hscale
  have hgap : upper - lower ≤ |terminal| - |crossing| := by rw [hlower]; exact sub_le_sub_right hupper _
  rcases scalar_threeWork_charge hgap hBalance with hShellHit | hLeak | hHigh
  · left
    have hrs : clock q < clock b :=
      add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hq.2 (sq_pos_of_ne_zero (inv_ne_zero hl.ne'))) le_rfl
    have hNorm (t : ℝ) : normalizedTime scale origin (clock t) = t := by
      dsimp only [normalizedTime, clock, physicalTime]
      field_simp [hl.ne']
      ring
    have hPaid := hShell (M := M) (origin := origin) (r := clock q) (s := clock b) (d := d) (cap := cap)
      (hClock hq').1 hrs (hClock hb).2 hd hcap scale hscale hM hMcut O hO F center corner z Ψ cell
    simp only [hNorm] at hPaid
    exact hPaid (hF.mono hsub) (hCenter.mono hsub) (hΨ.mono fun _ ht => ⟨ht.1, hsub ht.2⟩)
      (fun t ht => hz t (hsub ht)) (fun t ht => hzc t (hsub ht)) (fun t ht => hrep t (hsub ht))
      (fun t ht => hdet t (hsub ht)) (fun t ht => hFrame t (hsub ht)) (fun t ht => hCell t (hsub ht)) hshell hShellHit
  · exact (hsmall.not_ge (hLeak.trans (abs_add_le leak low))).elim
  · right
    exact hu.exists_cutoffAdjoint_owned_annularHighSource_firstCrossing hK hrout hball hE O χ hχ hc hC hsourceBound
      scale hscale hq hfloor F hF hFinv hFrame hdet center hCenter corner hCell hClock
      (fun t ht => (hu.velocityFourierCoeff_zero_eq_initial hν (hClock ht)).trans hmean)
      w (fun t ht => affinePhysicalLeray_mem_packetFourierBand _ K (hz t ht)) Ψ hΨ hrep hwi hWbudget hbound hbudget hd
      (lt_of_lt_of_le (by dsimp only [d]; linarith only [hfront]) hHigh)

#print axioms SolvesOn.annularAffine_threeWork_charge_of_lastLower

end NavierStokes
