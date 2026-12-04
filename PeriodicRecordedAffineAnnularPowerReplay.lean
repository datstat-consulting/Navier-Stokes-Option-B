import PeriodicAffineSmoothInputTransposition
import PeriodicAffineHighReceiverWork
import PeriodicRecordedAffineAnnularOwnedHighSource
import PeriodicRecordedAffineAnnularSmoothInputDebit
import AnnularRecurrentOwnership

open Filter MeasureTheory Set
open scoped Classical ContDiff InnerProductSpace

namespace NavierStokes

private theorem annularPowerInputGate_mem_Icc (R : ℝ) (i : PeriodicSourceIndex) :
    (if i ∈ annularCutoffInputPairs R then (1 : ℝ) else 0) ∈ Icc (0 : ℝ) 1 := by
  by_cases hi : i ∈ annularCutoffInputPairs R <;> simp [hi]

/-- Restrict both source frequencies to the power cutoff. -/
noncomputable def physicalAnnularPowerInputProjection (R : ℝ) :
    PhysicalPeriodicSource →L[ℂ] PhysicalPeriodicSource :=
  physicalSourceRealMultiplier (fun i => if i ∈ annularCutoffInputPairs R then 1 else 0)
    (annularPowerInputGate_mem_Icc R)

theorem physicalAnnularPowerInputProjection_eq_cutoffL2 (R : ℝ) (g : PhysicalPeriodicSource) :
    physicalAnnularPowerInputProjection R g = cutoffL2 (annularCutoffInputPairs R).measurableSet g := by
  let D : Set PeriodicSourceIndex := annularCutoffInputPairs R
  let w (i : PeriodicSourceIndex) : ℝ := if i ∈ D then 1 else 0
  have hw (i : PeriodicSourceIndex) : |w i| ≤ 1 := by by_cases hi : i ∈ D <;> simp [w, hi]
  have h₁ := coeFn_realL2Multiplier (measurable_of_countable w) hw g
  have h₂ := ae_cutoffL2_eq (annularCutoffInputPairs R).measurableSet g
  apply Lp.ext
  filter_upwards [h₁, h₂] with i h₁i h₂i
  change realL2Multiplier w (measurable_of_countable w) hw g i = _
  rw [h₁i, h₂i]
  by_cases hi : i ∈ annularCutoffInputPairs R <;> simp [D, w, hi]

theorem physicalAnnularPowerInputProjection_commutes_output (R : ℝ) (O : Finset WaveVector)
    (g : PhysicalPeriodicSource) :
    physicalAnnularPowerInputProjection R (physicalAnnularOutputProjection O g) =
      physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R g) := by
  simp only [physicalAnnularPowerInputProjection_eq_cutoffL2]
  exact cutoffL2_annularOutputProjection_commute (annularCutoffInputPairs R).measurableSet O g

theorem norm_physicalAnnularPowerInputProjection_le (R : ℝ) (g : PhysicalPeriodicSource) :
    ‖physicalAnnularPowerInputProjection R g‖ ≤ ‖g‖ := by
  rw [physicalAnnularPowerInputProjection_eq_cutoffL2]
  exact norm_cutoffL2_le _ _

theorem physicalPeriodicSourceBasis_repr_annularPowerInputProjection (R : ℝ)
    (g : PhysicalPeriodicSource) (i : PeriodicSourceIndex) :
    physicalPeriodicSourceBasis.repr (physicalAnnularPowerInputProjection R g) i =
      if i ∈ annularCutoffInputPairs R then physicalPeriodicSourceBasis.repr g i else 0 := by
  rw [physicalAnnularPowerInputProjection_eq_cutoffL2]
  have h := physicalPeriodicSourceBasis_repr_sub_cutoff (annularCutoffInputPairs R).measurableSet g i
  dsimp only at h
  rw [map_sub] at h
  change physicalPeriodicSourceBasis.repr g i -
    physicalPeriodicSourceBasis.repr (cutoffL2 (annularCutoffInputPairs R).measurableSet g) i = _ at h
  by_cases hi : i ∈ annularCutoffInputPairs R <;> simp only [Finset.mem_coe, hi, if_true, if_false] at h ⊢
  · exact (sub_eq_zero.mp h).symm
  · exact sub_eq_self.mp h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4600000 in
/-- The original physical source projected onto the same output annulus
    and restricted in both input slots reads the signed retained work.
    The first input keeps its original lower bound. -/
theorem SolvesOn.inner_annularPowerInput_affineHighSource_eq_retainedWork
    {T ν t scale M R : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T)
    (hmean : velocityFourierCoeff (fun x => u (x, t)) 0 = 0)
    (O : Finset WaveVector)
    {e : Space ≃L[ℝ] Space} {center : Space} {θ : Space → Space} (hθ : ContDiff ℝ 1 θ) (hc : HasCompactSupport θ)
    {g : PhysicalPeriodicSource} (hg : AffineHighDerivativeSourceBundle scale e center θ {n | M < frequencyMagnitude n} g) :
    let c := velocityFourierCoeff (fun x => u (x, t))
    let first (n : WaveVector) := if M < frequencyMagnitude n then c n else 0
    let v := affineHighOutputReceiver scale e center θ
    ⟪physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R g),
      normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ =
    -periodicBandPairing O v (fullConvection (lowInputModes R first) (lowInputModes R c)) := by
  intro c first v
  let D := annularCutoffModes R
  let J := annularCutoffInputPairs R
  let out (n : WaveVector) : ℝ := if n ∈ O then 1 else 0
  let ins (i : PeriodicSourceIndex) : ℝ := if i ∈ J then 1 else 0
  let w (i : PeriodicSourceIndex) := out (i.1.1 + i.2.1) * ins i
  have hOut (n : WaveVector) : out n ∈ Icc (0 : ℝ) 1 := by by_cases hn : n ∈ O <;> simp [out, hn]
  have hw (i : PeriodicSourceIndex) : w i ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hOut _).1 (annularPowerInputGate_mem_Icc R i).1,
      (mul_le_of_le_one_left (annularPowerInputGate_mem_Icc R i).1 (hOut _).2).trans
        (annularPowerInputGate_mem_Icc R i).2⟩
  have hZero (i : PeriodicSourceIndex) (hi : i ∉ J) : w i = 0 := by simp [w, ins, hi]
  have hInput (i : PeriodicSourceIndex) (hi : i ∈ J) : i.1.1 ≠ 0 ∧ i.2.1 ≠ 0 := by
    obtain ⟨hn, hm⟩ := mem_annularCutoffInputPairs.mp hi
    exact ⟨(mem_annularCutoffModes.mp hn).1, (mem_annularCutoffModes.mp hm).1⟩
  let F := normalizedFourierSourceAt hu zero_lt_one 0 t
  let H (ji : Fin 3 × Fin 3) := affineHighDerivativeKernel scale e center θ {n | M < frequencyMagnitude n} ji.1 ji.2
  have hProj : physicalAnnularOutputProjection O (physicalAnnularPowerInputProjection R g) =
      physicalSourceRealMultiplier w hw g :=
    (physicalSourceRealMultiplier_mul_apply (fun i => hOut (i.1.1 + i.2.1)) (annularPowerInputGate_mem_Icc R) g).symm
  obtain ⟨hH, hg⟩ := hg
  have ht' : physicalTime (1 : ℝ) 0 t ∈ Ico 0 T := by simpa [physicalTime] using ht
  let term (i : PeriodicSourceIndex) := c i.1.1 i.1.2 * c i.2.1 i.2.2
  have hRead : ⟪physicalSourceRealMultiplier w hw g, F⟫_ℂ =
      ∑ i ∈ J, term i * ∑ ji : Fin 3 × Fin 3, (w i : ℂ) * H ji i := by
    rw [hg, map_sum, sum_inner]
    have hPair (ji : Fin 3 × Fin 3) :
        ⟪physicalSourceRealMultiplier w hw (periodicSourceTest zero_lt_one (H ji) (hH ji.1 ji.2)), F⟫_ℂ =
          ∑ i ∈ J, term i * ((w i : ℂ) * H ji i) := by
      rw [physicalSourceRealMultiplier_periodicSourceTest_eq_finite (H ji) (hH ji.1 ji.2) J w hw hZero]
      have hh := hu.inner_finitePeriodicSourceTest_normalizedFourierSourceAt zero_lt_one ht' J hInput
        (fun i => (w i : ℂ) * H ji i)
      simpa only [physicalTime, inv_one, one_pow, one_mul, add_zero, term, c, F] using hh
    change (∑ ji : Fin 3 × Fin 3,
      ⟪physicalSourceRealMultiplier w hw (periodicSourceTest zero_lt_one (H ji) (hH ji.1 ji.2)), F⟫_ℂ) = _
    simp_rw [hPair]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  have hKernel (i : PeriodicSourceIndex) (hi : i ∈ J) :
      (∑ ji : Fin 3 × Fin 3, (w i : ℂ) * H ji i) =
      if M < frequencyMagnitude i.1.1 then
        -((out (i.1.1 + i.2.1) : ℂ) * (frequencyUnit * ((i.1.1 + i.2.1) i.1.2 : ℂ)) *
          star (v (i.1.1 + i.2.1) i.2.2)) else 0 := by
    by_cases hM : M < frequencyMagnitude i.1.1
    · have hOne (ji : Fin 3 × Fin 3) : (w i : ℂ) * H ji i =
          if ji = (i.1.2, i.2.2) then
            -((out (i.1.1 + i.2.1) : ℂ) * (frequencyUnit * ((i.1.1 + i.2.1) i.1.2 : ℂ)) *
              star (v (i.1.1 + i.2.1) i.2.2)) else 0 := by
        rcases ji with ⟨j, l⟩
        by_cases hj : i.1.2 = j <;> by_cases hl : i.2.2 = l
        · subst j l
          simp only [H, affineHighDerivativeKernel, Set.indicator_apply, mem_setOf_eq, hM, and_true,
            if_true, w, ins, hi, mul_one]
          rw [affineScalarFourierTest_affineHighDerivativeProfile_eq_receiver scale e center hθ hc]
          dsimp only [v]
          ring
        · simp [H, affineHighDerivativeKernel, hl, Ne.symm hl]
        · simp [H, affineHighDerivativeKernel, hj, Ne.symm hj]
        · simp [H, affineHighDerivativeKernel, hj, Ne.symm hj]
      simp only [hOne, if_pos hM, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    · simp [H, affineHighDerivativeKernel, hM]
  let a := lowInputModes R first
  let b := lowInputModes R c
  let vO (n : WaveVector) := (out n : ℂ) • v n
  have ha (n : WaveVector) (hn : n ∉ D) : a n = 0 := by
    by_cases h₀ : n = 0
    · simp [a, lowInputModes, first, h₀, show c 0 = 0 from hmean]
    · have hF : ¬ frequencyMagnitude n ≤ R := fun h => hn (mem_annularCutoffModes.mpr ⟨h₀, h⟩)
      simp [a, lowInputModes, hF]
  have hb : b = fun n => if n ∈ D then c n else 0 := by
    funext n
    by_cases h₀ : n = 0
    · simp [b, lowInputModes, D, h₀, show c 0 = 0 from hmean]
    · by_cases hF : frequencyMagnitude n ≤ R <;> simp [b, lowInputModes, D, h₀, hF, mem_annularCutoffModes]
  let E := O ∪ (D.product D).image (fun nm => nm.1 + nm.2)
  have hOSub : O ⊆ E := Finset.subset_union_left
  have hSum (n : WaveVector) (hn : n ∈ D) (m : WaveVector) (hm : m ∈ D) (_ : n + m ≠ 0) : n + m ∈ E :=
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(n,m), Finset.mem_product.mpr ⟨hn,hm⟩, rfl⟩)
  have hRaw : periodicRawConvectionWork E D a b vO = periodicBandPairing O v (fullConvection a b) := by
    unfold periodicRawConvectionWork periodicBandPairing
    rw [← Finset.sum_subset hOSub (fun n _ hn => by simp [vO, out, hn])]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [vO, out, if_pos hn, Complex.ofReal_one, one_smul, fullConvection]
    rw [tsum_eq_sum (s := D) (fun l hl => by simp [convectionSummand, ha l hl])]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm (s := D) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, convectionSummand]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [starRingEnd_apply]
    ring
  rw [hProj, hRead, ← hRaw, hb, periodicRawConvectionWork_eq_sum_input_pairs hSum]
  let f (i : PeriodicSourceIndex) := term i * ∑ ji : Fin 3 × Fin 3, (w i : ℂ) * H ji i
  have hProd : (∑ i ∈ J, f i) = ∑ n ∈ D, ∑ m ∈ D, ∑ j : Fin 3, ∑ i : Fin 3, f ((n,j),(m,i)) := by
    calc
      _ = ∑ p ∈ D.product (Finset.univ : Finset (Fin 3)), ∑ q ∈ D.product (Finset.univ : Finset (Fin 3)), f (p,q) :=
        Finset.sum_product _ _ f
      _ = ∑ n ∈ D, ∑ j : Fin 3, ∑ q ∈ D.product (Finset.univ : Finset (Fin 3)), f ((n,j), q) :=
        Finset.sum_product _ _ (fun p => ∑ q ∈ D.product (Finset.univ : Finset (Fin 3)), f (p,q))
      _ = _ := by
        refine Finset.sum_congr rfl fun n _ => ?_
        have hSum' (j : Fin 3) : (∑ q ∈ D.product (Finset.univ : Finset (Fin 3)), f ((n,j),q)) =
            ∑ m ∈ D, ∑ i : Fin 3, f ((n,j),(m,i)) :=
          Finset.sum_product _ _ (fun q => f ((n,j),q))
        simp_rw [hSum']
        exact Finset.sum_comm
  change (∑ i ∈ J, f i) = _
  rw [hProd]
  dsimp only [f]
  simp only [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  refine Finset.sum_congr rfl fun m hm => ?_
  have hnR := (mem_annularCutoffModes.mp hn).2
  have hkern (j i : Fin 3) := hKernel ((n,j),(m,i)) (mem_annularCutoffInputPairs.mpr ⟨hn,hm⟩)
  simp_rw [hkern]
  by_cases hHigh : M < frequencyMagnitude n
  · simp only [term, hHigh, if_true, a, lowInputModes, if_pos hnR, first, waveDot, Finset.mul_sum,
      Finset.sum_mul, ← Finset.sum_neg_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [vO, Pi.smul_apply, smul_eq_mul, ← starRingEnd_apply, map_mul, Complex.conj_ofReal]
    ring
  · simp [term, a, lowInputModes, first, hHigh, hnR]

#print axioms SolvesOn.inner_annularPowerInput_affineHighSource_eq_retainedWork

end NavierStokes
