import RelativeMomentum
import BranchLedger
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Energy and physical stopping-interval payments

The squared velocity and the viscous dissipation are integrated on a
translated period cell. The energy identity is valid on each closed prefix
of the smooth solution, including the initial time.
-/

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

noncomputable def cellEnergy (a : Space) (u : Space → Space) : ℝ :=
  cellIntegral a (fun x => squaredSpeed (u x))

theorem cellEnergy_nonneg (a : Space) (u : Space → Space) : 0 ≤ cellEnergy a u :=
  integral_nonneg (fun x => squaredSpeed_nonneg (u x))

private noncomputable def gradientSquaredBefore (T : ℝ) (u : Velocity) (z : Spacetime) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, (spacePartial j u z (before T) i) ^ 2

private theorem gradientSquaredBefore_continuousOn {T : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) : ContinuousOn (gradientSquaredBefore T u) (before T) := by
  exact continuousOn_finset_sum _ fun i _ => continuousOn_finset_sum _ fun j _ =>
    (((continuous_apply i).comp_continuousOn (smooth_spacePartial_before hu j).continuousOn).pow 2)

noncomputable def dissipationDensity (T ν : ℝ) (a : Space) (u : Velocity) (t : ℝ) : ℝ :=
  ν * cellIntegral a (fun x => gradientSquaredBefore T u (x, t))

theorem dissipationDensity_nonneg {ν : ℝ} (hν : 0 ≤ ν) (T : ℝ) (a : Space) (u : Velocity)
    (t : ℝ) : 0 ≤ dissipationDensity T ν a u t :=
  mul_nonneg hν (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem dissipationDensity_slice {T t ν : ℝ} {u : Velocity}
    (hu : DifferentiableOn ℝ u (before T)) (ht : t ∈ Ico 0 T) (a : Space) :
    dissipationDensity T ν a u t = ν * cellIntegral a (gradientSquared (fun x => u (x, t))) := by
  unfold dissipationDensity
  congr 2
  funext x
  simp only [gradientSquared, gradientSquaredBefore, coordinateDerivative_vector_slice hu ht]

private theorem scalarTimeDerivative_squaredSpeed {T t : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (ht : t ∈ Ico 0 T) (x : Space) :
    scalarTimeDerivative T (fun z => squaredSpeed (u z)) (x, t) =
      2 * dotVelocity (u (x, t)) (timePartial u (x, t) (before T)) := by
  have hd := time_slice_hasDerivWithinAt
    ((smooth_squaredSpeed.comp_contDiffOn hu).differentiableOn (by simp)) ht x
  have he := hasDerivWithinAt_squaredSpeed (hu.differentiableOn (by simp)) ht x
  exact (hd.derivWithin (uniqueDiffOn_Ico 0 T t ht)).symm.trans
    (he.derivWithin (uniqueDiffOn_Ico 0 T t ht))

/-- Energy equality before the terminal time, with no regularity assumed at the terminal time. -/
theorem periodic_energy_identity {T b ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hb : 0 ≤ b) (hbT : b < T) (a : Space) :
    cellEnergy a (fun x => u (x, b)) + 2 * (∫ t in 0..b, dissipationDensity T ν a u t) =
      cellEnergy a u₀ := by
  have hpoint (t : ℝ) (ht : t ∈ Ico 0 T) :
      cellIntegral a (fun x => scalarTimeDerivative T (fun z => squaredSpeed (u z)) (x, t)) =
        -2 * dissipationDensity T ν a u t := by
    simp_rw [scalarTimeDerivative_squaredSpeed hu.velocitySmooth ht]
    rw [cellIntegral_mul_const, dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht]
    rw [cell_kinetic_work (smooth_space_slice hu.velocitySmooth ht)
      (smooth_space_slice hu.pressureSmooth ht)
      (fun x i => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht) i)
      (fun x i => hu.pressurePeriodic (x, t) ((mem_before (x, t) T).mpr ht) i)
      (fun x => (spatialDivergence_slice (hu.velocitySmooth.differentiableOn (by simp)) ht x).trans
        (hu.solenoidal (x, t) ((mem_before (x, t) T).mpr ht))) a
      (spatial_momentum hu ht)]
    ring
  have he := prefix_cell_time_change hb hbT (smooth_squaredSpeed.comp_contDiffOn hu.velocitySmooth) a
  change cellEnergy a (fun x => u (x, b)) - cellEnergy a (fun x => u (x, 0)) =
    (∫ t in 0..b, cellIntegral a (fun x => scalarTimeDerivative T (fun z => squaredSpeed (u z)) (x, t))) at he
  unfold cellEnergy at he
  simp_rw [hu.initial] at he
  have hInt : (∫ t in 0..b,
      cellIntegral a (fun x => scalarTimeDerivative T (fun z => squaredSpeed (u z)) (x, t))) =
        -2 * (∫ t in 0..b, dissipationDensity T ν a u t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    exact hpoint t ⟨ht.1, ht.2.trans_lt hbT⟩
  rw [hInt] at he
  change cellEnergy a (fun x => u (x, b)) - cellEnergy a u₀ = _ at he
  linarith

theorem cellEnergy_le_initial {T t ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (ht : t ∈ Ico 0 T) (a : Space) :
    cellEnergy a (fun x => u (x, t)) ≤ cellEnergy a u₀ := by
  have h : 0 ≤ ∫ s in 0..t, dissipationDensity T ν a u s :=
    intervalIntegral.integral_nonneg_of_forall ht.1 (dissipationDensity_nonneg hν T a u)
  linarith [periodic_energy_identity hu ht.1 ht.2 a]

theorem dissipationDensity_integrableOn {T b ν : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hbT : b < T) (a : Space) :
    IntegrableOn (dissipationDensity T ν a u) (Icc 0 b) := by
  have hsub : periodicCell a ×ˢ Icc 0 b ⊆ before T :=
    fun z hz => (mem_before z T).mpr ⟨hz.2.1, hz.2.2.trans_lt hbT⟩
  have hInt : IntegrableOn (gradientSquaredBefore T u) (periodicCell a ×ˢ Icc 0 b) :=
    ((gradientSquaredBefore_continuousOn hu).mono hsub).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hInt
  exact hInt.integral_prod_right.const_mul ν

/-- The measure of physical dissipation on regular times. -/
noncomputable def dissipationMeasure (T ν : ℝ) (a : Space) (u : Velocity) : Measure ℝ :=
  ((volume : Measure ℝ).restrict (Ico 0 T)).withDensity (fun t => ENNReal.ofReal (dissipationDensity T ν a u t))

theorem dissipationMeasure_prefix {T b ν : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 ≤ ν) (hb : 0 ≤ b) (hbT : b < T) (a : Space) :
    dissipationMeasure T ν a u (Icc 0 b) = ENNReal.ofReal (∫ t in 0..b, dissipationDensity T ν a u t) := by
  have hsub : Icc (0 : ℝ) b ⊆ Ico 0 T := fun _ ht => ⟨ht.1, ht.2.trans_lt hbT⟩
  rw [dissipationMeasure, withDensity_apply _ measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc,
    inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal (dissipationDensity_integrableOn hu hbT a)
      (Filter.Eventually.of_forall (dissipationDensity_nonneg hν T a u)),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hb]

theorem dissipationMeasure_Ioc {T r s ν : ℝ} {u : Velocity}
    (hu : ContDiffOn ℝ ∞ u (before T)) (hν : 0 ≤ ν)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T) (a : Space) :
    (dissipationMeasure T ν a u (Ioc r s)).toReal = ∫ t in r..s, dissipationDensity T ν a u t := by
  have hsub : Ioc r s ⊆ Ico 0 T := fun _ ht => ⟨hr.trans ht.1.le, ht.2.trans_lt hs⟩
  have hInt := (dissipationDensity_integrableOn (ν := ν) hu hs a).mono_set
    (show Ioc r s ⊆ Icc 0 s from fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩)
  have hnonneg := dissipationDensity_nonneg hν T a u
  rw [dissipationMeasure, withDensity_apply _ measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub, ← ofReal_integral_eq_lintegral_ofReal hInt (Filter.Eventually.of_forall hnonneg),
    ENNReal.toReal_ofReal (integral_nonneg hnonneg), intervalIntegral.integral_of_le hrs]

private theorem terminal_prefix_exhaustion (T : ℝ) :
    ∃ b : ℕ → ℝ, (∀ n, b n < T) ∧ Monotone b ∧ (⋃ n, Icc 0 (b n)) = Ico 0 T := by
  let b (n : ℕ) : ℝ := T - 1 / ((n : ℝ) + 1)
  have hbT (n : ℕ) : b n < T := sub_lt_self T (by positivity : 0 < 1 / ((n : ℝ) + 1))
  have hmono : Monotone b := by
    intro n m hnm
    dsimp [b]
    simp only [one_div]
    exact sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hnm 1)) T
  refine ⟨b, hbT, hmono, ?_⟩
  ext t
  constructor
  · intro ht
    obtain ⟨n, ht⟩ := mem_iUnion.mp ht
    exact ⟨ht.1, ht.2.trans_lt (hbT n)⟩
  · intro ht
    obtain ⟨n, hinv⟩ := exists_nat_one_div_lt (sub_pos.mpr ht.2)
    exact mem_iUnion.mpr ⟨n, ht.1, by dsimp [b]; linarith⟩

theorem dissipationMeasure_univ_le {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (a : Space) :
    dissipationMeasure T ν a u univ ≤ ENNReal.ofReal (cellEnergy a u₀ / 2) := by
  let μ := dissipationMeasure T ν a u
  obtain ⟨b, hbT, hmono, hcover⟩ := terminal_prefix_exhaustion T
  have hprefixMono : Monotone (fun n => Icc 0 (b n)) := fun _ _ hnm => Icc_subset_Icc_right (hmono hnm)
  have hsupp : μ univ = μ (Ico 0 T) := by
    dsimp [μ, dissipationMeasure]
    rw [withDensity_apply _ MeasurableSet.univ, withDensity_apply _ measurableSet_Ico,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ico, inter_self]
  change μ univ ≤ _
  rw [hsupp, ← hcover, hprefixMono.measure_iUnion]
  refine iSup_le fun n => ?_
  by_cases hb : 0 ≤ b n
  · rw [dissipationMeasure_prefix hu.velocitySmooth hν hb (hbT n)]
    have he := periodic_energy_identity hu hb (hbT n) a
    exact ENNReal.ofReal_le_ofReal (by linarith [cellEnergy_nonneg a (fun x => u (x, b n))])
  · rw [Icc_eq_empty hb, measure_empty]
    exact zero_le _

theorem dissipationMeasure_finite {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (a : Space) :
    IsFiniteMeasure (dissipationMeasure T ν a u) :=
  ⟨(dissipationMeasure_univ_le hu hν a).trans_lt ENNReal.ofReal_lt_top⟩

/-- Every positive proposed payment exceeds the total remaining dissipation after some reset. -/
theorem exists_reset_dissipation_lt {T ν floor : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (hT : 0 < T) (hfloor : 0 < floor) (a : Space) :
    ∃ r ∈ Ico 0 T, (dissipationMeasure T ν a u (Ioo r T)).toReal < floor := by
  let μ := dissipationMeasure T ν a u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν a
  obtain ⟨b, hbT, hmono, hcover⟩ := terminal_prefix_exhaustion T
  let tail n := Ioo (max 0 (b n)) T
  have hmonoTail : Antitone tail := fun _ _ hnm => Ioo_subset_Ioo_left (max_le_max_left _ (hmono hnm))
  have hnull : (⋂ n, tail n) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro t ht
    have ht0 := mem_iInter.mp ht 0
    have ht' : t ∈ Ico 0 T := ⟨(le_max_left _ _).trans ht0.1.le, ht0.2⟩
    rw [← hcover] at ht'
    obtain ⟨n, hn⟩ := mem_iUnion.mp ht'
    exact (not_lt_of_ge (hn.2.trans (le_max_right _ _))) (mem_iInter.mp ht n).1
  have hinf := hmonoTail.measure_iInter (μ := μ) (fun _ => measurableSet_Ioo.nullMeasurableSet)
    ⟨0, measure_ne_top μ _⟩
  rw [hnull, measure_empty] at hinf
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp (hinf.symm.trans_lt (ENNReal.ofReal_pos.mpr hfloor))
  refine ⟨max 0 (b n), ⟨le_max_left _ _, max_lt hT (hbT n)⟩, ?_⟩
  simpa only [ENNReal.toReal_ofReal hfloor.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top μ _) ENNReal.ofReal_ne_top).mpr hn

theorem dissipation_ownership_prefix_le {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν) (a : Space)
    (owned : ℕ → Set ℝ) (hmeas : ∀ j, MeasurableSet (owned j)) (N M : ℕ)
    (hoverlap : ∀ t, {j | j < N ∧ t ∈ owned j}.ncard ≤ M) :
    (∑ j ∈ Finset.range N, (dissipationMeasure T ν a u (owned j)).toReal) ≤
      (M : ℝ) * (cellEnergy a u₀ / 2) := by
  let μ := dissipationMeasure T ν a u
  letI : IsFiniteMeasure μ := dissipationMeasure_finite hu hν a
  have h := ENNReal.toReal_mono (by finiteness) (ownership_prefix_le μ owned hmeas N M hoverlap)
  rw [ENNReal.toReal_sum (fun j _ => measure_ne_top μ (owned j)),
    ENNReal.toReal_mul, ENNReal.toReal_natCast] at h
  have htotal := ENNReal.toReal_le_of_le_ofReal (div_nonneg (cellEnergy_nonneg a u₀) (by norm_num : (0 : ℝ) ≤ 2))
    (dissipationMeasure_univ_le hu hν a)
  exact h.trans (mul_le_mul_of_nonneg_left htotal (by positivity))

end NavierStokes
