import AffineCutoffGradientProduct
import AffineStripCutoffGradient
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Weak gradient extraction on ancient strips

The stripwise dissipation bounds give one diagonal weakly convergent
subsequence. The limit agrees across overlaps and its cutoffs are the weak
gradient limits in the localized energy inequalities.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NavierStokes

private theorem exists_diagonal_weak_subsequence_of_bound {H : ℕ → Type*}
    [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℝ (H k)]
    [∀ k, CompleteSpace (H k)] [∀ k, TopologicalSpace.SeparableSpace (H k)]
    (u : ℕ → ∀ k, H k) (C : ℕ → ℝ) (hC : ∀ k, ∀ᶠ n in atTop, ‖u n k‖ ≤ C k) :
    ∃ (φ : ℕ → ℕ) (w : ∀ k, H k), StrictMono φ ∧ ∀ k z,
      Tendsto (fun n => ⟪z, u (φ n) k⟫_ℝ) atTop (𝓝 ⟪z, w k⟫_ℝ) := by
  let d (k : ℕ) (v : H k) : WeakDual ℝ (H k) := WeakDual.toStrongDual.symm (InnerProductSpace.toDual ℝ (H k) v)
  have hlocal (k : ℕ) (s : ℕ → ℕ) (hs : StrictMono s) :
      ∃ p : ℕ → ℕ, StrictMono p ∧ ∃ w : WeakDual ℝ (H k),
        Tendsto (fun n => d k (u (s (p n)) k)) atTop (𝓝 w) := by
    have hmem : ∀ᶠ n in atTop, d k (u (s n) k) ∈
        WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ (H k)) (C k) := by
      filter_upwards [hs.tendsto_atTop.eventually (hC k)] with n hn
      simpa only [mem_preimage, Metric.mem_closedBall, dist_zero_right, d,
        LinearEquiv.apply_symm_apply, LinearIsometryEquiv.norm_map] using hn
    obtain ⟨w, _, p, hp, hlim⟩ :=
      (WeakDual.isSeqCompact_closedBall ℝ (H k) 0 (C k)).subseq_of_frequently_in hmem.frequently
    exact ⟨p, hp, w, hlim⟩
  obtain ⟨φ, hφ, w, hlim⟩ := exists_diagonal_subsequence_of_local_limits (fun n k => d k (u n k)) hlocal
  refine ⟨φ, fun k => (InnerProductSpace.toDual ℝ (H k)).symm (WeakDual.toStrongDual (w k)), hφ, ?_⟩
  intro k z
  have h := ((WeakDual.eval_continuous z).tendsto (w k)).comp (hlim k)
  change Tendsto (fun n => ((InnerProductSpace.toDual ℝ (H k)) (u (φ n) k)) z) atTop
    (𝓝 (WeakDual.toStrongDual (w k) z)) at h
  have htarget : ⟪z, (InnerProductSpace.toDual ℝ (H k)).symm (WeakDual.toStrongDual (w k))⟫_ℝ =
      WeakDual.toStrongDual (w k) z := (real_inner_comm _ _).trans InnerProductSpace.toDual_symm_apply
  change Tendsto (fun n => ⟪z, u (φ n) k⟫_ℝ) atTop
    (𝓝 ⟪z, (InnerProductSpace.toDual ℝ (H k)).symm (WeakDual.toStrongDual (w k))⟫_ℝ)
  rw [htarget]
  simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm] using h

private noncomputable def restrictL2CLM {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ ν : Measure X} (h : μ ≤ ν) : Lp E 2 ν →L[ℝ] Lp E 2 μ where
  toFun := restrictL2 h
  map_add' u v := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (u + v), restrictL2_ae h u, restrictL2_ae h v,
      ae_mono h (Lp.coeFn_add u v), Lp.coeFn_add (restrictL2 h u) (restrictL2 h v)]
      with x hsum hu hv h₁ h₂
    exact hsum.trans (h₁.trans ((congrArg₂ (· + ·) hu hv).symm.trans h₂.symm))
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (c • u), restrictL2_ae h u, ae_mono h (Lp.coeFn_smul c u),
      Lp.coeFn_smul c (restrictL2 h u)] with x hc hu h₁ h₂
    exact hc.trans (h₁.trans ((congrArg (c • ·) hu).symm.trans h₂.symm))
  cont := continuous_restrictL2 h

/-- Restrict weakly convergent time coordinates to a subinterval of the
    same strip. The restricted limits are those of the original fields. -/
theorem tendsto_weakL2_of_le_measure {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ ν : Measure X} (hμ : μ ≤ ν) (u : ℕ → X → E) (w : X → E)
    (hu : ∀ n, MemLp (u n) 2 ν) (hw : MemLp w 2 ν)
    (hWeak : ∀ test : Lp E 2 ν,
      Tendsto (fun n => ⟪test, (hu n).toLp (u n)⟫_ℝ) atTop (𝓝 ⟪test, hw.toLp w⟫_ℝ)) :
    ∀ test : Lp E 2 μ, Tendsto (fun n => ⟪test, ((hu n).mono_measure hμ).toLp (u n)⟫_ℝ)
      atTop (𝓝 ⟪test, (hw.mono_measure hμ).toLp w⟫_ℝ) := by
  let J := restrictL2CLM (E := E) hμ
  have hJ (f : X → E) (hf : MemLp f 2 ν) : J (hf.toLp f) = (hf.mono_measure hμ).toLp f := by
    apply Lp.ext
    filter_upwards [restrictL2_ae hμ (hf.toLp f), ae_mono hμ hf.coeFn_toLp,
      (hf.mono_measure hμ).coeFn_toLp] with x hJx hx hx'
    exact hJx.trans (hx.trans hx'.symm)
  intro test
  have h := hWeak (J.adjoint test)
  simpa only [J.adjoint_inner_left, hJ] using h

set_option maxHeartbeats 950000 in
/-- Uniform `L²` bounds on nested strips give weak limits represented by
    a single measurable field. -/
theorem exists_diagonal_weakL2_field_on_exhaustion {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (μ : Measure X) (A : ℕ → Set X) [∀ k, IsSeparable (μ.restrict (A k))]
    (hA : Monotone A) (hmeas : ∀ k, MeasurableSet (A k))
    (u : ℕ → X → E) (hu : ∀ n k, MemLp (u n) 2 (μ.restrict (A k)))
    (C : ℕ → ℝ) (hC : ∀ k, ∀ᶠ n in atTop, ‖(hu n k).toLp (u n)‖ ≤ C k) :
    ∃ (φ : ℕ → ℕ) (U : X → E), StrictMono φ ∧ StronglyMeasurable U ∧
      ∃ hU : ∀ k, MemLp U 2 (μ.restrict (A k)), ∀ k z,
        Tendsto (fun n => ⟪z, (hu (φ n) k).toLp (u (φ n))⟫_ℝ) atTop (𝓝 ⟪z, (hU k).toLp U⟫_ℝ) := by
  let H (k : ℕ) := Lp E 2 (μ.restrict (A k))
  letI : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  letI (k : ℕ) : SecondCountableTopology (H k) := Lp.SecondCountableTopology
  let f (n k : ℕ) : H k := (hu n k).toLp (u n)
  obtain ⟨φ, w, hφ, hweak⟩ := exists_diagonal_weak_subsequence_of_bound f C hC
  have hcompat (l k : ℕ) (hlk : l ≤ k) : (w l : X → E) =ᵐ[μ.restrict (A l)] (w k : X → E) := by
    have hr : μ.restrict (A l) ≤ μ.restrict (A k) := Measure.restrict_mono_set _ (hA hlk)
    let J : H k →L[ℝ] H l := restrictL2CLM hr
    have hJ (n : ℕ) : J (f n k) = f n l := by
      apply Lp.ext
      filter_upwards [restrictL2_ae hr (f n k), ae_mono hr (hu n k).coeFn_toLp, (hu n l).coeFn_toLp]
        with x hx hk' hl'
      exact hx.trans (hk'.trans hl'.symm)
    have hinner (z : H l) : ⟪z, w l⟫_ℝ = ⟪z, J (w k)⟫_ℝ := by
      have h := hweak k (J.adjoint z)
      rw [J.adjoint_inner_left] at h
      simp only [J.adjoint_inner_left, hJ] at h
      exact tendsto_nhds_unique (hweak l z) h
    have heq : w l = J (w k) := by
      have h := hinner (w l - J (w k))
      have hz : ⟪w l - J (w k), w l - J (w k)⟫_ℝ = 0 := by rw [inner_sub_right, h, sub_self]
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hz)
    rw [heq]
    exact restrictL2_ae hr (w k)
  obtain ⟨U, hUm, hrep⟩ := exists_stronglyMeasurable_of_compatible_L2_exhaustion μ A hmeas w hcompat
  have hU (k : ℕ) : MemLp U 2 (μ.restrict (A k)) := (Lp.memLp (w k)).ae_eq (hrep k)
  refine ⟨φ, U, hφ, hUm, hU, fun k z => ?_⟩
  have heq : (hU k).toLp U = w k := Lp.ext ((hU k).coeFn_toLp.trans (Filter.EventuallyEq.symm (hrep k)))
  rw [heq]
  exact hweak k z

private noncomputable abbrev stripVolume (a b : ℝ) :=
  (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc a b))

set_option maxHeartbeats 1400000 in
/-- Bounds on the full spatial dissipation of the approximants on each
    finite backward strip yield a common tensor field for all weak
    cutoff-gradient limits. -/
theorem exists_coherent_affineCutoffGradient_subsequence_of_strip {w : ℕ → Velocity}
    (hgrad : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (C : ℕ → ℝ) (hC : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k) :
    ∃ (φ : ℕ → ℕ) (g : Spacetime → SpatialGradientTensor), StrictMono φ ∧ Measurable g ∧
      ∀ (s t : ℝ) (ht : t ≤ 0), ∀ {χ : Space → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ),
        (∀ x, |χ x| ≤ 1) → ∃ G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ s t),
          (∀ᵐ z ∂affineCutoffCylinderMeasure χ s t, G z = χ z.1 • g z) ∧ ∀ q,
          Tendsto (fun n => ⟪q, affineCutoffGradientLp_of_strip hχ hχc
            (memLp_affineSpatialGradient_of_ancient_strips (hgrad (φ n)) (a := s) ht)⟫_ℝ)
            atTop (𝓝 ⟪q, G⟫_ℝ) := by
  let μ : Measure Spacetime := (volume : Measure Space).prod (volume : Measure ℝ)
  let A (k : ℕ) : Set Spacetime := (univ : Set Space) ×ˢ Ioc (-(k : ℝ)) 0
  have hA : Monotone A := by
    intro i j hij z hz
    exact ⟨mem_univ _, (neg_le_neg (Nat.cast_le.mpr hij)).trans_lt hz.2.1, hz.2.2⟩
  have hm (k : ℕ) : MeasurableSet (A k) := MeasurableSet.univ.prod measurableSet_Ioc
  have hstrip (k : ℕ) : μ.restrict (A k) = stripVolume (-(k : ℝ)) 0 := by
    change ((volume : Measure Space).prod (volume : Measure ℝ)).restrict
      ((univ : Set Space) ×ˢ Ioc (-(k : ℝ)) 0) = _
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  let grad (n : ℕ) (z : Spacetime) := spatialGradientTensor (spatialFDeriv (w n) z)
  have hg (n k : ℕ) : MemLp (grad n) 2 (μ.restrict (A k)) := by rw [hstrip]; exact hgrad n k
  have hnorm (k : ℕ) : ∀ᶠ n in atTop, ‖(hg n k).toLp (grad n)‖ ≤ C k + 1 := by
    filter_upwards [hC k] with n hn
    have hsq : ‖(hg n k).toLp (grad n)‖ ^ 2 ≤ C k := by
      rw [← integral_sq_norm_lp_eq]
      calc
        _ = ∫ z, ‖grad n z‖ ^ 2 ∂μ.restrict (A k) :=
          integral_congr_ae ((hg n k).coeFn_toLp.mono fun _ hz => congrArg (fun a : SpatialGradientTensor => ‖a‖ ^ 2) hz)
        _ ≤ C k := by rw [hstrip]; exact hn
    nlinarith only [hsq, sq_nonneg (‖(hg n k).toLp (grad n)‖ - 1 / 2)]
  letI (k : ℕ) : IsSeparable (μ.restrict (A k)) := inferInstance
  obtain ⟨φ, g, hφ, hgm, hmem, hweak⟩ :=
    exists_diagonal_weakL2_field_on_exhaustion μ A hA hm grad hg (fun k => C k + 1) hnorm
  refine ⟨φ, g, hφ, hgm.measurable, ?_⟩
  intro s t ht χ hχ hχc hχb
  obtain ⟨k, hk⟩ := exists_nat_ge (-s)
  let ρ := affineCutoffCylinderMeasure χ s t
  have hρ : ρ ≤ μ.restrict (A k) := by
    change ((volume : Measure Space).restrict (tsupport χ)).prod ((volume : Measure ℝ).restrict (Ioc s t)) ≤ _
    rw [Measure.prod_restrict]
    exact Measure.restrict_mono_set _ fun _ hz =>
      ⟨mem_univ _, (neg_le_of_neg_le hk).trans_lt hz.2.1, hz.2.2.trans ht⟩
  let B (z : Spacetime) := χ z.1 • ContinuousLinearMap.id ℝ SpatialGradientTensor
  have hB : AEStronglyMeasurable B ρ := ((hχ.comp continuous_fst).smul continuous_const).aestronglyMeasurable
  have hb : ∀ᵐ z ∂ρ, ‖B z‖ ≤ ‖ContinuousLinearMap.id ℝ SpatialGradientTensor‖ := Eventually.of_forall fun z => by
    rw [show B z = χ z.1 • ContinuousLinearMap.id ℝ SpatialGradientTensor from rfl, norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχb z.1)
  let J := (pointwiseL2Operator B hB (norm_nonneg _) hb).comp (restrictL2CLM hρ)
  have hrep (Y : Lp SpatialGradientTensor 2 (μ.restrict (A k))) : ∀ᵐ z ∂ρ, J Y z = χ z.1 • Y z := by
    filter_upwards [coeFn_pointwiseL2Operator hB (norm_nonneg _) hb (restrictL2 hρ Y), restrictL2_ae hρ Y]
      with z hz hY
    change (pointwiseL2Operator B hB (norm_nonneg _) hb (restrictL2 hρ Y)) z = _
    rw [hz, hY]
    rfl
  let G := J ((hmem k).toLp g)
  refine ⟨G, ?_, ?_⟩
  · filter_upwards [hrep ((hmem k).toLp g), ae_mono hρ (hmem k).coeFn_toLp] with z hz hgz
    exact hz.trans (congrArg (χ z.1 • ·) hgz)
  · have hEq (n : ℕ) : J ((hg (φ n) k).toLp (grad (φ n))) = affineCutoffGradientLp_of_strip hχ hχc
        (memLp_affineSpatialGradient_of_ancient_strips (hgrad (φ n)) (a := s) ht) := by
      apply Lp.ext
      filter_upwards [hrep ((hg (φ n) k).toLp (grad (φ n))), ae_mono hρ (hg (φ n) k).coeFn_toLp,
        ae_affineCutoffGradientLp_of_strip_eq hχ hχc
          (memLp_affineSpatialGradient_of_ancient_strips (hgrad (φ n)) (a := s) ht)] with z hz hgz hcut
      exact hz.trans ((congrArg (χ z.1 • ·) hgz).trans hcut.symm)
    intro q
    simpa only [ContinuousLinearMap.adjoint_inner_left, hEq, G] using hweak k (J.adjoint q)

/-- For smooth approximants the same weak limits use the classical
    cutoff gradient representative. -/
theorem exists_coherent_affineCutoffGradient_subsequence {w : ℕ → Velocity}
    (hw : ∀ n, ContDiff ℝ ∞ (w n))
    (hgrad : ∀ n k : ℕ, MemLp (fun z => spatialGradientTensor (spatialFDeriv (w n) z)) 2
      (stripVolume (-(k : ℝ)) 0))
    (C : ℕ → ℝ) (hC : ∀ k : ℕ, ∀ᶠ n in atTop,
      (∫ z, ‖spatialGradientTensor (spatialFDeriv (w n) z)‖ ^ 2 ∂stripVolume (-(k : ℝ)) 0) ≤ C k) :
    ∃ (φ : ℕ → ℕ) (g : Spacetime → SpatialGradientTensor), StrictMono φ ∧ Measurable g ∧
      ∀ (s t : ℝ), t ≤ 0 → ∀ {χ : Space → ℝ} (hχ : Continuous χ) (hχc : HasCompactSupport χ),
        (∀ x, |χ x| ≤ 1) → ∃ G : Lp SpatialGradientTensor 2 (affineCutoffCylinderMeasure χ s t),
          (∀ᵐ z ∂affineCutoffCylinderMeasure χ s t, G z = χ z.1 • g z) ∧ ∀ q,
          Tendsto (fun n => ⟪q, affineCutoffGradientLp hχ hχc (hw (φ n)) s t⟫_ℝ) atTop (𝓝 ⟪q, G⟫_ℝ) := by
  obtain ⟨φ, g, hφ, hg, hweak⟩ := exists_coherent_affineCutoffGradient_subsequence_of_strip hgrad C hC
  refine ⟨φ, g, hφ, hg, ?_⟩
  intro s t ht χ hχ hχc hχb
  obtain ⟨G, hG, hlimit⟩ := hweak s t ht hχ hχc hχb
  refine ⟨G, hG, fun q => ?_⟩
  have heq (n : ℕ) : affineCutoffGradientLp_of_strip hχ hχc
        (memLp_affineSpatialGradient_of_ancient_strips (hgrad (φ n)) (a := s) ht) =
      affineCutoffGradientLp hχ hχc (hw (φ n)) s t :=
    affineCutoffGradientLp_of_strip_eq_smooth hχ hχc (hw (φ n)) _
  simpa only [heq] using hlimit q

end NavierStokes
