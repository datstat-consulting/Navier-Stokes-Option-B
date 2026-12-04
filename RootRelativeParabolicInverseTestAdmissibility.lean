import RootRelativeParabolicTestAdmissibility
import RootRelativeParabolicTestEquivalence

/-!
# Admissibility of the inverse relative parabolic test transport

A test transported back to the root is a forward test transport for the
inverse scale, coordinate paths and clock.
-/

open Set
open scoped ContDiff

namespace NavierStokes

theorem inverseRelativeParabolicDualTest_eq_forward
    (q origin : ℝ) (hq : q ≠ 0)
    (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (ψ : Velocity) :
    let τ := inverseRelativeParabolicClock q origin
    let Erev (s : ℝ) := (E (τ s)).symm
    let drev (s : ℝ) := -(q⁻¹ • (E (τ s)).symm (d (τ s)))
    inverseRelativeParabolicDualTest q origin E d ψ =
      relativeParabolicDualTest q⁻¹ (-(q ^ 2 * origin)) Erev drev ψ := by
  intro τ Erev drev
  funext z
  let s := q ^ 2 * (z.2 - origin)
  have hclock : inverseRelativeParabolicClock q⁻¹ (-(q ^ 2 * origin)) z.2 = s := by
    rw [inverseRelativeParabolicClock, inv_pow, inv_inv]
    dsimp only [s]
    ring
  have ht : τ s = z.2 := inverseRelativeParabolicClock_at_pullback q hq origin z.2
  have hframe : Erev s = (E z.2).symm := congrArg (fun t => (E t).symm) ht
  have hdisplacement : drev s = -(q⁻¹ • (E z.2).symm (d z.2)) :=
    congrArg (fun t => -(q⁻¹ • (E t).symm (d t))) ht
  simp only [inverseRelativeParabolicDualTest, relativeParabolicDualTest, relativeParabolicSpatialTest,
    hclock, hframe, hdisplacement, ContinuousLinearEquiv.symm_symm, inv_inv]
  simp only [sub_neg_eq_add, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply,
    smul_add, smul_smul, mul_inv_cancel₀ hq, one_smul, s]

/-- Every admissible child test gives an admissible root test on the original
    open time strip, through the exact inverse test map. -/
theorem inverseRelativeParabolicDualTest_admissible
    {q : ℝ} (hq : q ≠ 0) (origin : ℝ) {a b : ℝ}
    {E : ℝ → Space ≃L[ℝ] Space} {d : ℝ → Space} {ψ : Velocity}
    (hE : ContDiff ℝ ∞ (fun t => (E t).toContinuousLinearMap))
    (hEinv : ContDiff ℝ ∞ (fun t => (E t).symm.toContinuousLinearMap))
    (hd : ContDiff ℝ ∞ d) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hdiv : ∀ s y, spatialDivergence (fun x => ψ (x, s)) y = 0)
    (hψs : tsupport ψ ⊆ univ ×ˢ Ioo (q ^ 2 * (a - origin)) (q ^ 2 * (b - origin))) :
    let φ := inverseRelativeParabolicDualTest q origin E d ψ
    ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      (∀ t y, spatialDivergence (fun x => φ (x, t)) y = 0) ∧
      tsupport φ ⊆ univ ×ˢ Ioo a b := by
  let τ := inverseRelativeParabolicClock q origin
  let Erev (s : ℝ) := (E (τ s)).symm
  let drev (s : ℝ) := -(q⁻¹ • (E (τ s)).symm (d (τ s)))
  let rOrigin := -(q ^ 2 * origin)
  have hEq : inverseRelativeParabolicDualTest q origin E d ψ =
      relativeParabolicDualTest q⁻¹ rOrigin Erev drev ψ :=
    inverseRelativeParabolicDualTest_eq_forward q origin hq E d ψ
  have hτ : ContDiff ℝ ∞ τ :=
    (contDiff_const.mul contDiff_id).add contDiff_const
  have hEr : ContDiff ℝ ∞ (fun s => (Erev s).toContinuousLinearMap) :=
    hEinv.comp hτ
  have hErinv : ContDiff ℝ ∞ (fun s => (Erev s).symm.toContinuousLinearMap) := by
    simpa only [Erev, ContinuousLinearEquiv.symm_symm] using hE.comp hτ
  have hdr : ContDiff ℝ ∞ drev :=
    (((hEinv.comp hτ).clm_apply (hd.comp hτ)).const_smul q⁻¹).neg
  have hend (t : ℝ) : (q⁻¹) ^ 2 * (q ^ 2 * (t - origin) - rOrigin) = t := by
    rw [show rOrigin = -(q ^ 2 * origin) from rfl, sub_neg_eq_add, ← mul_add,
      sub_add_cancel, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hq), one_mul]
  have hAdm := relativeParabolicDualTest_admissible (inv_ne_zero hq) rOrigin hEr hErinv hdr hψ hψc hdiv
  have htime := tsupport_relativeParabolicDualTest_subset_timeStrip
    (inv_ne_zero hq) rOrigin hEr.continuous hdr.continuous hψc hψs
  dsimp only
  rw [hEq]
  exact ⟨hAdm.1, hAdm.2.1, hAdm.2.2, by simpa only [hend] using htime⟩

end NavierStokes
