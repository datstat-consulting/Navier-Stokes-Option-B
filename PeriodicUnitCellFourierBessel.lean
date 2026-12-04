import GradientPlancherel

open Filter MeasureTheory Set
open scoped ENNReal

namespace NavierStokes

/-- Fourier coefficient of a function restricted to a half-open unit
    cell. No periodicity of the function is assumed. -/
noncomputable def unitCellFourierCoeff (a : Space) (f : Space → ℂ) (k : WaveVector) : ℂ :=
  ∫ x in {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)}, modeCharacter (-k) x * f x

set_option maxHeartbeats 6000000 in
/-- Parseval on a unit cell for a continuous function, without requiring the
    values on opposite faces to agree. -/
theorem unitCellFourierCoeff_hasSum_sq {f : Space → ℂ} (hf : Continuous f) (a : Space) :
    HasSum (fun k => ‖unitCellFourierCoeff a f k‖ ^ 2)
      (∫ x in {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)}, ‖f x‖ ^ 2) := by
  letI : MeasureSpace (UnitAddTorus (Fin 3)) :=
    @MeasureSpace.pi (Fin 3) (Fin.fintype 3) (fun _ => UnitAddCircle) (fun _ => instMeasureSpaceUnitAddCircle)
  letI : IsFiniteMeasure (volume : Measure (UnitAddTorus (Fin 3))) := ⟨by
    let cell : Set Space := {x | ∀ i, x i ∈ Ioc ((0 : Space) i) ((0 : Space) i + 1)}
    have hmeas : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
    have hm := (UnitAddTorus.measurePreserving_equivPiIoc (0 : Space)).symm
      (UnitAddTorus.measurableEquivPiIoc (0 : Space))
    rw [← hm.map_eq, Measure.map_apply hm.measurable MeasurableSet.univ, preimage_univ]
    change (Measure.comap (Subtype.val : cell → Space) volume) univ < ⊤
    rw [(MeasurableEmbedding.subtype_coe hmeas).comap_apply, image_univ, Subtype.range_coe]
    exact (measure_mono (show cell ⊆ periodicCell 0 from
      fun _ hx => ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩)).trans_lt isCompact_Icc.measure_lt_top⟩
  let cell : Set Space := {x | ∀ i, x i ∈ Ioc (a i) (a i + 1)}
  have hcell : MeasurableSet cell := MeasurableSet.univ_pi' fun _ => measurableSet_Ioc
  let E := UnitAddTorus.measurableEquivPiIoc a
  let g (z : UnitAddTorus (Fin 3)) : ℂ := f (E z).1
  have hg : Measurable g := hf.measurable.comp (measurable_subtype_coe.comp E.measurable)
  have hcellsub : cell ⊆ periodicCell a := fun x hx =>
    ⟨fun i => (hx i).1.le, fun i => (hx i).2⟩
  obtain ⟨C, hC⟩ := (show IsCompact (periodicCell a) from isCompact_Icc).exists_bound_of_continuousOn hf.continuousOn
  have hgbound (z : UnitAddTorus (Fin 3)) : ‖g z‖ ≤ C :=
    hC (E z).1 (hcellsub (E z).2)
  have hmem : MemLp g 2 (volume : Measure (UnitAddTorus (Fin 3))) :=
    MemLp.of_bound hg.aestronglyMeasurable C (Eventually.of_forall hgbound)
  let G := hmem.toLp g
  have hEq (x : Space) (hx : x ∈ cell) : g (torusPoint x) = f x := by
    have h := E.apply_symm_apply ⟨x, hx⟩
    change E (torusPoint x) = ⟨x, hx⟩ at h
    change f (E (torusPoint x)).1 = f x
    rw [h]
  have hcoeff (k : WaveVector) : UnitAddTorus.mFourierCoeff G k = unitCellFourierCoeff a f k := by
    have hG : UnitAddTorus.mFourierCoeff G k = UnitAddTorus.mFourierCoeff g k := by
      unfold UnitAddTorus.mFourierCoeff
      apply integral_congr_ae
      filter_upwards [hmem.coeFn_toLp] with z hz
      rw [hz]
    rw [hG, UnitAddTorus.mFourierCoeff_eq_integral]
    unfold unitCellFourierCoeff
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem hcell] with x hx
    change UnitAddTorus.mFourier (-k) (torusPoint x) • g (torusPoint x) = modeCharacter (-k) x * f x
    have hc : UnitAddTorus.mFourier (-k) (torusPoint x) = modeCharacter (-k) x :=
      (modeCharacter_eq_mFourier (-k) x).symm
    rw [hc, hEq x hx]
    rfl
  have hnorm : (∫ z : UnitAddTorus (Fin 3), ‖G z‖ ^ 2) = ∫ x in cell, ‖f x‖ ^ 2 := by
    calc
      _ = ∫ z : UnitAddTorus (Fin 3), ‖g z‖ ^ 2 := by
        apply integral_congr_ae
        filter_upwards [hmem.coeFn_toLp] with z hz
        rw [hz]
      _ = ∫ x in cell, ‖g (torusPoint x)‖ ^ 2 := UnitAddTorus.integral_preimage _ a
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hcell] with x hx
        rw [hEq x hx]
  have h := UnitAddTorus.hasSum_sq_mFourierCoeff G
  simpa only [hcoeff, hnorm] using h

end NavierStokes
