import FourierModes

/-!
# Continuous periodic data on the unit torus

Coordinate periodicity makes the data constant on the fibres of the covering
projection. The quotient topology supplies the continuous torus function used
to take Fourier coefficients of physical-space initial data.
-/

open Set Function Topology MeasureTheory Filter

namespace NavierStokes

def torusPoint (x : Space) : UnitAddTorus (Fin 3) := fun i => (x i : UnitAddCircle)

theorem isOpenQuotientMap_torusPoint : IsOpenQuotientMap torusPoint := by
  have h (i : Fin 3) : IsOpenQuotientMap (fun r : ℝ => (r : UnitAddCircle)) :=
    QuotientAddGroup.isOpenQuotientMap_mk
  exact IsOpenQuotientMap.piMap h

theorem periodic_integer_translate {E : Type*} {f : Space → E}
    (hf : ∀ x i, f (x + basis i) = f x) (n : WaveVector) (x : Space) :
    f (x + fun i => (n i : ℝ)) = f x := by
  classical
  have hperiod (S : Finset (Fin 3)) : Periodic f (∑ i ∈ S, (n i) • basis i) := by
    induction S using Finset.induction_on with
    | empty => simp [Periodic]
    | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      have h : Periodic f (basis i) := fun y => hf y i
      exact (h.zsmul (n i)).add_period ih
  have he : (∑ i : Fin 3, (n i) • basis i) = fun i => (n i : ℝ) := by
    funext j
    simp only [Finset.sum_apply, Pi.smul_apply]
    rw [Finset.sum_eq_single j]
    · simp [basis]
    · intro i _ hi
      simp [basis, Pi.single_eq_of_ne hi.symm]
    · simp
  rw [← he]
  exact hperiod Finset.univ x

theorem eq_of_torusPoint_eq {E : Type*} {f : Space → E}
    (hf : ∀ x i, f (x + basis i) = f x) {x y : Space} (h : torusPoint x = torusPoint y) :
    f x = f y := by
  have hn (i : Fin 3) : ∃ n : ℤ, (n : ℝ) = y i - x i := by
    have hz : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
      calc
        _ = torusPoint y i - torusPoint x i := AddCircle.coe_sub 1 (y i) (x i)
        _ = 0 := by rw [h, sub_self]
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hz
    exact ⟨n, by simpa using hn⟩
  choose n hn using hn
  have hy : x + (fun i => (n i : ℝ)) = y := by
    funext i
    change x i + (n i : ℝ) = y i
    linarith [hn i]
  rw [← hy]
  exact (periodic_integer_translate hf n x).symm

noncomputable def periodicTorusLift {E : Type*} (f : Space → E) (x : UnitAddTorus (Fin 3)) : E :=
  f (isOpenQuotientMap_torusPoint.surjective x).choose

theorem periodicTorusLift_torusPoint {E : Type*} {f : Space → E}
    (hf : ∀ x i, f (x + basis i) = f x) (x : Space) : periodicTorusLift f (torusPoint x) = f x :=
  eq_of_torusPoint_eq hf (isOpenQuotientMap_torusPoint.surjective (torusPoint x)).choose_spec

theorem continuous_periodicTorusLift {E : Type*} [TopologicalSpace E] {f : Space → E}
    (hf : ∀ x i, f (x + basis i) = f x) (hc : Continuous f) : Continuous (periodicTorusLift f) := by
  apply isOpenQuotientMap_torusPoint.continuous_comp_iff.mp
  convert hc using 1
  exact funext (periodicTorusLift_torusPoint hf)

noncomputable def periodicFourierCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : Space → E) (k : WaveVector) : E := UnitAddTorus.mFourierCoeff (periodicTorusLift f) k

theorem periodicFourierCoeff_eq_cellIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : ∀ x i, f (x + basis i) = f x) (k : WaveVector) (a : Space) :
    periodicFourierCoeff f k =
      ∫ x in {x : Space | ∀ i, x i ∈ Ioc (a i) (a i + 1)}, modeCharacter (-k) x • f x := by
  rw [periodicFourierCoeff, UnitAddTorus.mFourierCoeff_eq_integral _ _ a]
  congr 1
  funext x
  rw [modeCharacter_eq_mFourier]
  change (UnitAddTorus.mFourier (-k)) (torusPoint x) • periodicTorusLift f (torusPoint x) =
    (UnitAddTorus.mFourier (-k)) (torusPoint x) • f x
  rw [periodicTorusLift_torusPoint hf]

theorem periodicFourierCoeff_eq_unitCell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : ∀ x i, f (x + basis i) = f x) (k : WaveVector) :
    periodicFourierCoeff f k = ∫ x in unitCell, modeCharacter (-k) x • f x := by
  rw [periodicFourierCoeff_eq_cellIntegral hf k (0 : Space)]
  apply setIntegral_congr_set
  have hz : ∀ᵐ x : Space ∂volume, ∀ i : Fin 3, x i ≠ 0 := by
    rw [volume_pi, ae_all_iff]
    intro i
    exact Measure.ae_eval_ne (fun _ : Fin 3 => (volume : Measure ℝ)) i 0
  filter_upwards [hz] with x hx
  change (∀ i : Fin 3, x i ∈ Ioc ((0 : Space) i) ((0 : Space) i + 1)) = (x ∈ unitCell)
  apply propext
  simp only [Pi.zero_apply, zero_add, mem_Ioc, unitCell, mem_Icc, Pi.le_def, Pi.one_apply]
  constructor
  · intro h
    exact ⟨fun i => (h i).1.le, fun i => (h i).2⟩
  · rintro ⟨hl, hu⟩ i
    exact ⟨lt_of_le_of_ne (hl i) (Ne.symm (hx i)), hu i⟩

theorem periodicFourierCoeff_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : Space → E} (hf : ∀ x i, f (x + basis i) = f x) :
    periodicFourierCoeff f 0 = ∫ x in unitCell, f x := by
  rw [periodicFourierCoeff_eq_unitCell hf]
  simp [modeCharacter, modePhase_apply]

/-- Absolutely summable torus coefficients reconstruct the continuous periodic data. -/
theorem tsum_periodicFourierCoeff_eq {f : Space → ℂ}
    (hf : ∀ x i, f (x + basis i) = f x) (hc : Continuous f)
    (hs : Summable (periodicFourierCoeff f)) (x : Space) :
    (∑' k, periodicFourierCoeff f k * modeCharacter k x) = f x := by
  let F : C(UnitAddTorus (Fin 3), ℂ) := ⟨periodicTorusLift f, continuous_periodicTorusLift hf hc⟩
  have hsum := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := F) hs (torusPoint x)
  have h := hsum.tsum_eq
  change (∑' k, periodicFourierCoeff f k * UnitAddTorus.mFourier k (torusPoint x)) =
    periodicTorusLift f (torusPoint x) at h
  rw [periodicTorusLift_torusPoint hf] at h
  simpa only [modeCharacter_eq_mFourier] using h

end NavierStokes
