import RootRelativeParabolicChart

open Set

namespace NavierStokes

theorem relativeParabolicTime_hasDerivAt (rootScale childScale : ℝˣ) (rootOrigin childOrigin t : ℝ) :
    HasDerivAt (relativeParabolicTime rootScale childScale rootOrigin childOrigin)
      (((childScale : ℝ) / (rootScale : ℝ)) ^ 2) t := by
  rw [show relativeParabolicTime rootScale childScale rootOrigin childOrigin = _ from
    funext (relativeParabolicTime_eq rootScale childScale rootOrigin childOrigin)]
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id t).sub_const (normalizedTime rootScale rootOrigin childOrigin)).const_mul
      (((childScale : ℝ) / (rootScale : ℝ)) ^ 2))

/-- The derivative of an arbitrary masked child field in the relative
    moving chart. The stretching and drift terms use the derivatives of
    the same frame and offset as the velocity pullback. -/
theorem HasFDerivWithinAt.relativeParabolicOneForm
    {t q : ℝ} {J Jchild : Set ℝ}
    (w : Velocity) (E : ℝ → Space ≃L[ℝ] Space) (d : ℝ → Space) (σ : ℝ → ℝ)
    (y : Space) {E' : Space →L[ℝ] Space} {d' : Space}
    (hE : HasDerivWithinAt (fun s => (E s).toContinuousLinearMap) E' J t)
    (hd : HasDerivWithinAt d d' J t) (hσ : HasDerivWithinAt σ (q ^ 2) J t)
    (hclock : MapsTo σ J Jchild) {D : Spacetime →L[ℝ] Space}
    (hw : HasFDerivWithinAt w D (univ ×ˢ Jchild) (q • E t y + d t, σ t)) :
    let p : Spacetime := (q • E t y + d t, σ t)
    let v := q • E' y + d'
    HasDerivWithinAt (fun s => q • spatialTranspose (E s).toContinuousLinearMap
        (w (q • E s y + d s, σ s)))
      (q • spatialTranspose E' (w p) +
        q • spatialTranspose (E t).toContinuousLinearMap (D (v, 0)) +
        q ^ 3 • spatialTranspose (E t).toContinuousLinearMap (D (0, 1))) J t := by
  intro p v
  have hspace : HasDerivWithinAt (fun s => q • E s y + d s) v J t := by
    have hEy : HasDerivWithinAt (fun s => E s y) (E' y) J t := by
      simpa only [map_zero, add_zero] using hE.clm_apply (hasDerivWithinAt_const t J y)
    exact (hEy.const_smul q).add hd
  have hpath : HasDerivWithinAt (fun s => (q • E s y + d s, σ s)) (v, q ^ 2) J t :=
    hspace.prodMk hσ
  have hmaps : MapsTo (fun s => (q • E s y + d s, σ s)) J (univ ×ˢ Jchild) :=
    fun s hs => ⟨mem_univ _, hclock hs⟩
  have hfield : HasDerivWithinAt (fun s => w (q • E s y + d s, σ s)) (D (v, q ^ 2)) J t :=
    hw.comp_hasDerivWithinAt t hpath hmaps
  have htranspose : HasDerivWithinAt (fun s => spatialTranspose (E s).toContinuousLinearMap)
      (spatialTranspose E') J t := spatialTranspose.hasFDerivAt.comp_hasDerivWithinAt t hE
  have h := (htranspose.clm_apply hfield).const_smul q
  have hv : (v, q ^ 2) = (v, (0 : ℝ)) + q ^ 2 • ((0 : Space), (1 : ℝ)) := by
    ext i <;> simp
  change HasDerivWithinAt _
    (q • (spatialTranspose E' (w p) + spatialTranspose (E t).toContinuousLinearMap (D (v, q ^ 2)))) J t at h
  rw [hv, map_add, map_smul, map_add, map_smul, smul_add, smul_add, smul_smul,
    show q * q ^ 2 = q ^ 3 by ring, ← add_assoc] at h
  exact h

end NavierStokes
