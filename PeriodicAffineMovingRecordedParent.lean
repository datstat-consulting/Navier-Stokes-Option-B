import PeriodicAffineMovingOwnershipCharge
import PeriodicAffineRecordedParent

open MeasureTheory Set
open scoped InnerProductSpace

namespace NavierStokes

set_option maxHeartbeats 3500000 in
/-- Every positive retained crossing of a moving affine test carries a
    charged physical ownership bundle before that crossing. -/
theorem SolvesOn.affineMovingFourier_record_ownership
    {T ν origin M duration lower upper v : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hM : 1 ≤ M)
    (horigin : 0 ≤ origin) (hduration : 0 ≤ duration) (hupper : 0 < upper)
    (scale : ℝˣ) (hscale : 0 < (scale : ℝ)) (S : Finset WaveVector) (hS : (0 : WaveVector) ∉ S)
    (center : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (Ψ : ℝ → Space → Space) (K : Set Space) (hK : IsCompact K)
    (hΨsmooth : ∀ t ∈ Icc 0 duration, ContDiff ℝ 1 (Ψ t))
    (hΨsupport : ∀ t ∈ Icc 0 duration, tsupport (Ψ t) ⊆ K)
    (hΨ : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hDΨ : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2) ((Icc 0 duration) ×ˢ (univ : Set Space)))
    (hclock : MapsTo (physicalTime scale origin) (Icc 0 duration) (Ico 0 T))
    (hflow : SolvesAffineChartOn
      (fun t => periodicLowFrequencyVelocity M (fun x => u (x, physicalTime scale origin t)))
      ((scale : ℝ)⁻¹ ^ 2) center e (Icc 0 duration))
    (hrecord : LowerResetUpperHit
      (fun q => |∫ t in (0 : ℝ)..q, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t|)
      0 duration lower upper v) :
    origin < physicalTime scale origin v ∧ physicalTime scale origin v < T ∧
      ∃ bound > (0 : ℝ), ∃ P : Finset OwnershipInteractionPacketIndex,
        P.Nonempty ∧
        (∀ z ∈ P, (ownershipInputPacketModes z.2.1 ∩ annularCutoffModes M).Nonempty ∧
          (ownershipInputPacketModes z.2.2 ∩ S).Nonempty) ∧
        upper ^ 2 / 2 ≤ bound ^ 2 *
          ∑ z ∈ P, ‖∫ t in Ioc origin (physicalTime scale origin v),
            ⟪ownershipInteractionPacketAtom (r := origin) (s := physicalTime scale origin v) z t,
              normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
  obtain ⟨hvI, hvLevel, start, hstart, _, _⟩ := hrecord
  have hv0 : 0 < v := hstart.1.trans_lt hstart.2
  have hmono : StrictMono (physicalTime scale origin) := by
    intro x y hxy
    dsimp only [physicalTime]
    linarith only [mul_lt_mul_of_pos_left hxy (sq_pos_of_pos (inv_pos.mpr hscale))]
  have hzero : physicalTime scale origin 0 = origin := by simp [physicalTime]
  have hphysical : origin < physicalTime scale origin v := hzero.symm.trans_lt (hmono hv0)
  have hphysicalT : physicalTime scale origin v < T := (hclock hvI).2
  have hc : ContinuousOn center (Icc 0 duration) := fun t ht => (hflow t ht).1.continuousWithinAt
  have he : ContinuousOn (fun t => (e t).toContinuousLinearMap) (Icc 0 duration) :=
    fun t ht => (hflow t ht).2.continuousWithinAt
  have htrace := hu.continuousOn_parabolicAffineMovingLowFourierTrace hν hM hduration S scale center e hclock hc he
    Ψ K hK hΨsupport hΨ hDΨ
  have hWi : Integrable (fun t => (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t : ℂ))
      (volume.restrict (Ioc 0 v)) := by
    have hcont := (Complex.continuous_ofReal.comp_continuousOn htrace).mono (Icc_subset_Icc_right hvI.2)
    exact (hcont.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hre : (∫ t in Ioc 0 v, (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t : ℂ)).re =
      ∫ t in (0 : ℝ)..v, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t := by
    rw [intervalIntegral.integral_of_le hv0.le]
    simpa only [Complex.ofReal_re] using (Complex.reCLM.integral_comp_comm hWi).symm
  have hn0 : normalizedTime scale origin origin = 0 := by simp [normalizedTime]
  have hnv : normalizedTime scale origin (physicalTime scale origin v) = v := by
    dsimp only [normalizedTime, physicalTime]
    field_simp [hscale.ne']; ring
  have hwork : upper ≤ |(∫ t in Ioc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin v)),
      (parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t : ℂ)).re| := by
    change |∫ t in (0 : ℝ)..v, parabolicAffineMovingLowFourierTrace S scale origin M u center e Ψ t| = upper at hvLevel
    rw [hn0, hnv, hre, hvLevel]
  have hsub : Icc 0 v ⊆ Icc 0 duration := Icc_subset_Icc_right hvI.2
  have hsubProd : (Icc 0 v ×ˢ (univ : Set Space)) ⊆ (Icc 0 duration ×ˢ (univ : Set Space)) :=
    Set.prod_mono hsub Subset.rfl
  have hcv : ContinuousOn center (Icc (normalizedTime scale origin origin)
      (normalizedTime scale origin (physicalTime scale origin v))) := by
    simpa only [hn0, hnv] using hc.mono hsub
  have hev : ContinuousOn (fun t => (e t).toContinuousLinearMap)
      (Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin v))) := by
    simpa only [hn0, hnv] using he.mono hsub
  have hΨsmoothv : ∀ t ∈ Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin v)),
      ContDiff ℝ 1 (Ψ t) := by
    rw [hn0, hnv]
    exact fun t ht => hΨsmooth t (hsub ht)
  have hΨsupportv : ∀ t ∈ Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin v)),
      tsupport (Ψ t) ⊆ K := by
    rw [hn0, hnv]
    exact fun t ht => hΨsupport t (hsub ht)
  have hΨv : ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin v))) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnv] using hΨ.mono hsubProd
  have hDΨv : ContinuousOn (fun z : ℝ × Space => fderiv ℝ (Ψ z.1) z.2)
      ((Icc (normalizedTime scale origin origin) (normalizedTime scale origin (physicalTime scale origin v))) ×ˢ (univ : Set Space)) := by
    simpa only [hn0, hnv] using hDΨ.mono hsubProd
  exact ⟨hphysical, hphysicalT,
    hu.exists_affineMovingResidual_ownership_charge hν hM horigin hphysical hphysicalT hupper
      scale hscale S hS center e Ψ K hK hcv hev hΨsmoothv hΨsupportv hΨv hDΨv hwork⟩

end NavierStokes
