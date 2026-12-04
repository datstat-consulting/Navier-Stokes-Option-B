import PeriodicLocalizedEnergy
import PeriodicFrameKernelBounds

/-!
# The spatial commutator of the periodic anti-Wick mask

Centering the packet modulation makes each Fourier mode carry its own
translation character in the analysis variable. Integration by parts in
that variable gives the exact commutator with the spatial derivative.
-/

open Filter MeasureTheory
open scoped ContDiff ENNReal InnerProductSpace

namespace NavierStokes

private theorem integrable_antiWick_matrix_pair {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}
    (V : H →ₗᵢ[ℂ] Lp ℂ 2 μ) (a : X → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (f h : H) :
    Integrable (fun z => (a z : ℂ) * ((starRingEnd ℂ) (V f z) * V h z)) μ ∧
      ⟪antiWick V a ha ha₁ f, h⟫_ℂ = ∫ z, (a z : ℂ) * ((starRingEnd ℂ) (V f z) * V h z) ∂μ := by
  let F := realL2Multiplier a ha ha₁ (V f)
  have hcoe : (fun z => ⟪F z, V h z⟫_ℂ) =ᶠ[ae μ]
      fun z => (a z : ℂ) * ((starRingEnd ℂ) (V f z) * V h z) := by
    filter_upwards [coeFn_realL2Multiplier ha ha₁ (V f)] with z hz
    rw [RCLike.inner_apply', show F z = _ from hz, map_mul (starRingEnd ℂ), Complex.conj_ofReal]
    ring
  refine ⟨(L2.integrable_inner F (V h)).congr hcoe, ?_⟩
  simp only [antiWick, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    LinearIsometry.coe_toContinuousLinearMap]
  rw [L2.inner_def]
  exact integral_congr_ae hcoe

private theorem periodicFourierCoeff_pullback_eq_character_integral (a : PacketTorus → ℂ) (q : WaveVector) :
    periodicFourierCoeff (a ∘ torusPoint) q =
      ∫ x, a x * UnitAddTorus.mFourier (-q) x ∂periodicTorusMeasure := by
  have hLift : periodicTorusLift (a ∘ torusPoint) = a := by
    funext x
    exact congrArg a (isOpenQuotientMap_torusPoint.surjective x).choose_spec
  rw [periodicFourierCoeff, hLift]
  change (∫ x, UnitAddTorus.mFourier (-q) x * a x ∂periodicTorusMeasure) = _
  exact integral_congr_ae (Eventually.of_forall fun x => mul_comm _ _)

private theorem torusPoint_add_basis (x : Space) (j : Fin 3) : torusPoint (x + basis j) = torusPoint x := by
  funext i
  by_cases hij : i = j
  · subst i
    change ((x j + basis j j : ℝ) : UnitAddCircle) = ↑(x j)
    rw [AddCircle.coe_add, show basis j j = 1 by simp [basis]]
    change (x j : UnitAddCircle) + ((1 : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_period, add_zero]
  · change ((x i + basis j i : ℝ) : UnitAddCircle) = ↑(x i)
    simp [basis, Pi.single_eq_of_ne hij]

private theorem periodic_character_integral_directional_derivative (j : Fin 3) (q : WaveVector)
    (a b : PacketTorus → ℂ) (M : ℂ) (ha : ContDiff ℝ 1 (a ∘ torusPoint))
    (hderiv : ∀ x : Space, fderiv ℝ (a ∘ torusPoint) x (basis j) = M * b (torusPoint x)) :
    M * (∫ x, b x * UnitAddTorus.mFourier (-q) x ∂periodicTorusMeasure) =
      (frequencyUnit * (q j : ℂ)) * (∫ x, a x * UnitAddTorus.mFourier (-q) x ∂periodicTorusMeasure) := by
  have hperiodic (x : Space) (i : Fin 3) : (a ∘ torusPoint) (x + basis i) = (a ∘ torusPoint) x := by
    simp only [Function.comp_apply, torusPoint_add_basis]
  have hibp := periodicFourierCoeff_fderiv_basis ha hperiodic j q
  have hf : (fun x => fderiv ℝ (a ∘ torusPoint) x (basis j)) = (fun z => M * b z) ∘ torusPoint := funext hderiv
  rw [hf, periodicFourierCoeff_pullback_eq_character_integral,
    periodicFourierCoeff_pullback_eq_character_integral] at hibp
  calc
    _ = ∫ x, M * (b x * UnitAddTorus.mFourier (-q) x) ∂periodicTorusMeasure :=
      (integral_const_mul M (fun x : PacketTorus => b x * UnitAddTorus.mFourier (-q) x)).symm
    _ = ∫ x, (M * b x) * UnitAddTorus.mFourier (-q) x ∂periodicTorusMeasure :=
      integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
    _ = _ := hibp

private noncomputable def periodicBandModeResponse (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (n q : WaveVector) : ℂ :=
  if n ∈ S then (p n : ℂ) * (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff g (n - q)) else 0

private theorem centeredPeriodicPacketTransform_band_basis (g : C(PacketTorus, ℂ)) (S : Finset WaveVector)
    (p : WaveVector → ℝ) (n : WaveVector) (z : PacketTorus × WaveVector) :
    centeredPeriodicPacketTransform g (periodicFourierBand S p (UnitAddTorus.mFourierBasis n)) z =
      UnitAddTorus.mFourier n z.1 * periodicBandModeResponse g S p n z.2 := by
  rw [centeredPeriodicPacketTransform_band_eq_inner_atom, ← inner_conj_symm (𝕜 := ℂ),
    ← mFourierCoeff_eq_inner_basis, periodicBandedPacketAtom, mFourierCoeff_periodicFourierBand,
    periodicBandModeResponse]
  by_cases hn : n ∈ S
  · rw [if_pos hn, if_pos hn]
    have hcoeff : UnitAddTorus.mFourierCoeff (periodicContinuousSignal (centeredPeriodicPacketAtom g z)) n =
        UnitAddTorus.mFourier (-n) z.1 * UnitAddTorus.mFourierCoeff g (n - z.2) :=
      (UnitAddTorus.mFourierCoeff_toLp _ _).trans (mFourierCoeff_centeredPeriodicPacketAtom g z n)
    rw [hcoeff, map_mul (starRingEnd ℂ), map_mul (starRingEnd ℂ), Complex.conj_ofReal,
      ← UnitAddTorus.mFourier_neg, neg_neg]
    ring
  · simp [hn]

private theorem periodicPacket_pair_eq_centered (g : C(PacketTorus, ℂ)) (f h : PeriodicSignalL2)
    (z : PacketTorus × WaveVector) :
    (starRingEnd ℂ) (periodicPacketTransform g f z) * periodicPacketTransform g h z =
      (starRingEnd ℂ) (centeredPeriodicPacketTransform g f z) * centeredPeriodicPacketTransform g h z := by
  let χ := UnitAddTorus.mFourier z.2 z.1
  have hχ : (starRingEnd ℂ) χ * χ = 1 := by
    change (starRingEnd ℂ) (UnitAddTorus.mFourier z.2 z.1) * UnitAddTorus.mFourier z.2 z.1 = 1
    rw [← UnitAddTorus.mFourier_neg, ← UnitAddTorus.mFourier_add, neg_add_cancel]
    simp [UnitAddTorus.mFourier_zero]
  change _ = (starRingEnd ℂ) (χ * periodicPacketTransform g f z) * (χ * periodicPacketTransform g h z)
  rw [map_mul]
  calc
    _ = ((starRingEnd ℂ) χ * χ) * ((starRingEnd ℂ) (periodicPacketTransform g f z) * periodicPacketTransform g h z) :=
      by rw [hχ, one_mul]
    _ = _ := by ring

private theorem periodicMultiscaleTransform_basis_pair (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ) (n m : WaveVector) (z : PeriodicFramePhase) :
    (starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n) z) *
      periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m) z =
      ((starRingEnd ℂ) (periodicBandModeResponse (g z.1) (S z.1) (p z.1) n z.2.2) *
        periodicBandModeResponse (g z.1) (S z.1) (p z.1) m z.2.2) * UnitAddTorus.mFourier (m - n) z.2.1 := by
  unfold periodicMultiscaleTransform
  rw [periodicPacket_pair_eq_centered, centeredPeriodicPacketTransform_band_basis,
    centeredPeriodicPacketTransform_band_basis, map_mul, ← UnitAddTorus.mFourier_neg]
  rw [sub_eq_add_neg, UnitAddTorus.mFourier_add]
  ring

private theorem periodicAmbientAntiWick_inner_eq_integral (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1) (f h : PeriodicMeanZeroL2) :
    let A (z : PeriodicFramePhase) := (a z : ℂ) *
      ((starRingEnd ℂ) (periodicMultiscaleTransform g S p f z) * periodicMultiscaleTransform g S p h z)
    Integrable A periodicMultiscaleMeasure ∧
      ⟪periodicAmbientAntiWick g S p hg hp a ha ha₁ f, (h : PeriodicSignalL2)⟫_ℂ =
        ∫ z, A z ∂periodicMultiscaleMeasure := by
  intro A
  let V := periodicMultiscaleIsometry g S p hg hp
  let Q := periodicMultiscaleAntiWick g S p hg hp a ha ha₁
  have hc : (fun z => (a z : ℂ) * ((starRingEnd ℂ) (V f z) * V h z)) =ᶠ[ae periodicMultiscaleMeasure] A := by
    filter_upwards [coeFn_periodicMultiscaleIsometry g S p hg hp f,
      coeFn_periodicMultiscaleIsometry g S p hg hp h] with z hf hh
    rw [show V f z = _ from hf, show V h z = _ from hh]
  have hQ := @integrable_antiWick_matrix_pair PeriodicMeanZeroL2 PeriodicFramePhase _ _ periodicMeanZeroComplete _ _ V a ha ha₁ f h
  refine ⟨hQ.1.congr hc, ?_⟩
  calc
    _ = ⟪(Q f : PeriodicSignalL2), (h : PeriodicSignalL2)⟫_ℂ := by
      rw [periodicAmbientAntiWick_apply_meanZero]
    _ = ⟪Q f, h⟫_ℂ := (Submodule.coe_inner periodicMeanZero _ _).symm
    _ = _ := hQ.2.trans (integral_congr_ae hc)

private noncomputable def periodicMeanZeroFourierMode (n : WaveVector) (hn : n ≠ 0) : PeriodicMeanZeroL2 :=
  ⟨UnitAddTorus.mFourierBasis n, (mem_periodicMeanZero _).mpr (by
    rw [← UnitAddTorus.mFourierBasis_repr, HilbertBasis.repr_self, lp.single_apply]
    simp [Ne.symm hn])⟩

private theorem periodicAmbientAntiWick_matrix_eq_integral (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    {n m : WaveVector} (hn : n ≠ 0) (hm : m ≠ 0) :
    let A (z : PeriodicFramePhase) := (a z : ℂ) *
      ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n) z) *
        periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m) z)
    Integrable A periodicMultiscaleMeasure ∧
      UnitAddTorus.mFourierCoeff (periodicAmbientAntiWick g S p hg hp a ha ha₁ (UnitAddTorus.mFourierBasis m)) n =
        ∫ z, A z ∂periodicMultiscaleMeasure := by
  intro A
  let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
  have hpair := periodicAmbientAntiWick_inner_eq_integral g S p hg hp a ha ha₁
    (periodicMeanZeroFourierMode n hn) (periodicMeanZeroFourierMode m hm)
  refine ⟨hpair.1, ?_⟩
  rw [mFourierCoeff_eq_inner_basis]
  calc
    _ = ⟪Q.adjoint (UnitAddTorus.mFourierBasis n), UnitAddTorus.mFourierBasis m⟫_ℂ :=
      (ContinuousLinearMap.adjoint_inner_left Q _ _).symm
    _ = _ := by
      rw [show Q.adjoint = Q from periodicAmbientAntiWick_adjoint_eq g S p hg hp a ha ha₁]
      exact hpair.2

private theorem unitCircleHaar_eq_volume :
    @volume UnitAddCircle instMeasureSpaceUnitAddCircle = @volume UnitAddCircle (AddCircle.measureSpace 1) := by
  change AddCircle.haarAddCircle = _
  rw [AddCircle.volume_eq_smul_haarAddCircle]
  norm_num

private theorem periodicTorusMeasure_eq_pi_volume :
    periodicTorusMeasure = Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle (AddCircle.measureSpace 1)) := by
  change Measure.pi (fun _ : Fin 3 => @volume UnitAddCircle instMeasureSpaceUnitAddCircle) = _
  simp only [unitCircleHaar_eq_volume]

local instance : IsFiniteMeasure periodicTorusMeasure := by
  rw [periodicTorusMeasure_eq_pi_volume]
  infer_instance

local instance : periodicTorusMeasure.IsAddRightInvariant := by
  rw [periodicTorusMeasure_eq_pi_volume]
  infer_instance

/-- Shift every center of the mask by the same torus translation. -/
def periodicTranslatedMask (x : PacketTorus) (a : PeriodicFramePhase → ℝ) (z : PeriodicFramePhase) : ℝ :=
  a (z.1, (z.2.1 - x, z.2.2))

theorem measurable_periodicTranslatedMask (x : PacketTorus) (a : PeriodicFramePhase → ℝ) (ha : Measurable a) :
    Measurable (periodicTranslatedMask x a) :=
  ha.comp (measurable_fst.prodMk (((measurable_sub_const x).comp measurable_snd.fst).prodMk measurable_snd.snd))

theorem abs_periodicTranslatedMask_le (x : PacketTorus) (a : PeriodicFramePhase → ℝ)
    (ha₁ : ∀ z, |a z| ≤ 1) (z : PeriodicFramePhase) : |periodicTranslatedMask x a z| ≤ 1 :=
  ha₁ (z.1, (z.2.1 - x, z.2.2))

set_option maxHeartbeats 800000 in
/-- Translation of a measurable mask acts by the phase difference on
    each finite Fourier matrix entry. -/
theorem mFourierCoeff_periodicAmbientAntiWick_translate (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (x : PacketTorus) (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    {n m : WaveVector} (hn : n ≠ 0) (hm : m ≠ 0) :
    let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
    let Qx := periodicAmbientAntiWick g S p hg hp (periodicTranslatedMask x a)
      (measurable_periodicTranslatedMask x a ha) (abs_periodicTranslatedMask_le x a ha₁)
    UnitAddTorus.mFourierCoeff (Qx (UnitAddTorus.mFourierBasis m)) n =
      UnitAddTorus.mFourier (m - n) x * UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis m)) n := by
  intro Q Qx
  let A (z : PeriodicFramePhase) := (a z : ℂ) *
    ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n) z) *
      periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m) z)
  let Ax (z : PeriodicFramePhase) := (periodicTranslatedMask x a z : ℂ) *
    ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n) z) *
      periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m) z)
  let shift : PeriodicFramePhase ≃ᵐ PeriodicFramePhase :=
    (MeasurableEquiv.refl ℤ).prodCongr ((MeasurableEquiv.addRight x).prodCongr (MeasurableEquiv.refl WaveVector))
  have hpres : MeasurePreserving shift periodicMultiscaleMeasure periodicMultiscaleMeasure :=
    (MeasurePreserving.id (Measure.count : Measure ℤ)).prod
      ((measurePreserving_add_right periodicTorusMeasure x).prod (MeasurePreserving.id Measure.count))
  have hχ (k : WaveVector) (p q : PacketTorus) :
      UnitAddTorus.mFourier k (p + q) = UnitAddTorus.mFourier k p * UnitAddTorus.mFourier k q := by
    simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
      AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  have hshift (z : PeriodicFramePhase) :
      Ax (shift z) = UnitAddTorus.mFourier (m - n) x * A z := by
    change (a (z.1, (z.2.1 + x - x, z.2.2)) : ℂ) *
      ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n)
        (z.1, (z.2.1 + x, z.2.2))) * periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m)
        (z.1, (z.2.1 + x, z.2.2))) = UnitAddTorus.mFourier (m - n) x * A z
    rw [add_sub_cancel_right]
    dsimp only [A]
    rw [periodicMultiscaleTransform_basis_pair, periodicMultiscaleTransform_basis_pair,
      hχ]
    ring
  calc
    _ = ∫ z, Ax z ∂periodicMultiscaleMeasure :=
      (periodicAmbientAntiWick_matrix_eq_integral g S p hg hp _ _ _ hn hm).2
    _ = ∫ z, Ax (shift z) ∂periodicMultiscaleMeasure := (hpres.integral_comp shift.measurableEmbedding Ax).symm
    _ = UnitAddTorus.mFourier (m - n) x * ∫ z, A z ∂periodicMultiscaleMeasure := by
      simp_rw [hshift]
      exact integral_const_mul _ _
    _ = _ := by
      rw [(periodicAmbientAntiWick_matrix_eq_integral g S p hg hp a ha ha₁ hn hm).2]

private def periodicFrameFrequencyReflection : PeriodicFramePhase ≃ᵐ PeriodicFramePhase :=
  let e : WaveVector ≃ᵐ WaveVector :=
    { toEquiv := Equiv.neg WaveVector
      measurable_toFun := measurable_of_countable _
      measurable_invFun := measurable_of_countable _ }
  (MeasurableEquiv.refl ℤ).prodCongr ((MeasurableEquiv.refl PacketTorus).prodCongr e)

private theorem periodicFrameFrequencyReflection_preserving :
    MeasurePreserving periodicFrameFrequencyReflection periodicMultiscaleMeasure periodicMultiscaleMeasure := by
  have hneg : MeasurePreserving (fun q : WaveVector => -q) Measure.count Measure.count := by
    have hm : Measurable (fun q : WaveVector => -q) := measurable_of_countable _
    refine ⟨hm, Measure.ext_of_singleton fun q => ?_⟩
    rw [Measure.map_apply hm (measurableSet_singleton q)]
    have hset : (fun r : WaveVector => -r) ⁻¹' ({q} : Set WaveVector) = {-q} := by
      ext r
      simp only [Set.mem_preimage, Set.mem_singleton_iff, neg_eq_iff_eq_neg]
    rw [hset, Measure.count_singleton, Measure.count_singleton]
  exact (MeasurePreserving.id (Measure.count : Measure ℤ)).prod
    ((MeasurePreserving.id periodicTorusMeasure).prod hneg)

/-- Reflection of the packet frequency conjugates the Fourier matrix of an
    anti-Wick operator built from real windows and an even mask. -/
theorem mFourierCoeff_periodicAmbientAntiWick_reflect (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (hgR : ∀ k n, UnitAddTorus.mFourierCoeff (g k) (-n) = (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (g k) n))
    (hSR : ∀ k n, -n ∈ S k ↔ n ∈ S k) (hpR : ∀ k n, p k (-n) = p k n)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q))) {n m : WaveVector} (hn : n ≠ 0) (hm : m ≠ 0) :
    let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
    UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis (-m))) (-n) =
      (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis m)) n) := by
  intro Q
  let F (r s : WaveVector) (z : PeriodicFramePhase) := (a z : ℂ) *
    ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis r) z) *
      periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis s) z)
  have hF := periodicAmbientAntiWick_matrix_eq_integral g S p hg hp a ha ha₁ hn hm
  have hFneg := periodicAmbientAntiWick_matrix_eq_integral g S p hg hp a ha ha₁
    (neg_ne_zero.mpr hn) (neg_ne_zero.mpr hm)
  have hresp (k : ℤ) (r q : WaveVector) :
      periodicBandModeResponse (g k) (S k) (p k) (-r) (-q) =
        (starRingEnd ℂ) (periodicBandModeResponse (g k) (S k) (p k) r q) := by
    simp only [periodicBandModeResponse, hSR, hpR]
    by_cases hr : r ∈ S k
    · rw [if_pos hr, if_pos hr, show -r - -q = -(r - q) by abel, hgR]
      simp only [map_mul, Complex.conj_ofReal]
    · simp [hr]
  have hpoint (z : PeriodicFramePhase) :
      F (-n) (-m) (periodicFrameFrequencyReflection z) = (starRingEnd ℂ) (F n m z) := by
    rcases z with ⟨k, x, q⟩
    change F (-n) (-m) (k, (x, -q)) = _
    simp only [F, periodicMultiscaleTransform_basis_pair]
    rw [haR, hresp, hresp, show -m - -n = -(m - n) by abel, UnitAddTorus.mFourier_neg]
    simp only [map_mul, Complex.conj_ofReal]
  calc
    _ = ∫ z, F (-n) (-m) z ∂periodicMultiscaleMeasure := hFneg.2
    _ = ∫ z, F (-n) (-m) (periodicFrameFrequencyReflection z) ∂periodicMultiscaleMeasure :=
      (periodicFrameFrequencyReflection_preserving.integral_comp' (F (-n) (-m))).symm
    _ = ∫ z, (starRingEnd ℂ) (F n m z) ∂periodicMultiscaleMeasure := integral_congr_ae (Eventually.of_forall hpoint)
    _ = (starRingEnd ℂ) (∫ z, F n m z ∂periodicMultiscaleMeasure) :=
      Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hF.1
    _ = _ := congrArg (starRingEnd ℂ) hF.2.symm

/-- The finite Fourier synthesis of a real signal stays Hermitian under a
    frequency-reflection symmetric periodic anti-Wick mask. -/
theorem mFourierCoeff_periodicAmbientAntiWick_synthesis_reflect (g : ℤ → C(PacketTorus, ℂ))
    (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (hgR : ∀ k n, UnitAddTorus.mFourierCoeff (g k) (-n) = (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff (g k) n))
    (hSR : ∀ k n, -n ∈ S k ↔ n ∈ S k) (hpR : ∀ k n, p k (-n) = p k n)
    (a : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (haR : ∀ k x q, a (k, (x, -q)) = a (k, (x, q))) (E : Finset WaveVector)
    (hE : ∀ n, -n ∈ E ↔ n ∈ E) (hE₀ : (0 : WaveVector) ∉ E)
    (c : WaveVector → ℂ) (hc : ∀ n, c (-n) = (starRingEnd ℂ) (c n)) {n : WaveVector} (hn : n ≠ 0) :
    let F := periodicAmbientAntiWick g S p hg hp a ha ha₁ (periodicModeSynthesis E c)
    UnitAddTorus.mFourierCoeff F (-n) = (starRingEnd ℂ) (UnitAddTorus.mFourierCoeff F n) := by
  intro F
  let Q := periodicAmbientAntiWick g S p hg hp a ha ha₁
  let K (r s : WaveVector) := UnitAddTorus.mFourierCoeff (Q (UnitAddTorus.mFourierBasis s)) r
  have hsum (r : WaveVector) : UnitAddTorus.mFourierCoeff F r = ∑ m ∈ E, c m * K r m := by
    change periodicModeFunctional r (Q (periodicModeSynthesis E c)) = _
    simp only [periodicModeSynthesis, map_sum, map_smul, smul_eq_mul, periodicModeFunctional_apply, K]
  calc
    _ = ∑ m ∈ E, c m * K (-n) m := hsum (-n)
    _ = ∑ m ∈ E, c (-m) * K (-n) (-m) :=
      Finset.sum_equiv (Equiv.neg WaveVector) (fun m => (hE m).symm) (fun m _ => by simp)
    _ = ∑ m ∈ E, (starRingEnd ℂ) (c m * K n m) := by
      apply Finset.sum_congr rfl
      intro m hm
      have hK : K (-n) (-m) = (starRingEnd ℂ) (K n m) :=
        mFourierCoeff_periodicAmbientAntiWick_reflect g S p hg hp hgR hSR hpR a ha ha₁ haR hn
          (ne_of_mem_of_not_mem hm hE₀)
      rw [hc, hK, map_mul]
    _ = _ := by rw [← map_sum, hsum]

private theorem integrable_periodic_mask_character (a : PeriodicFramePhase → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (k : ℤ) (q n : WaveVector) :
    Integrable (fun x : PacketTorus => (a (k, (x, q)) : ℂ) * UnitAddTorus.mFourier n x) periodicTorusMeasure := by
  have hmap : Measurable (fun x : PacketTorus => (k, (x, q))) :=
    measurable_const.prodMk (measurable_id.prodMk measurable_const)
  have hcast : Measurable (fun x : PacketTorus => (a (k, (x, q)) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (ha.comp hmap)
  apply Integrable.of_bound ((hcast.mul (UnitAddTorus.mFourier n).continuous.measurable).aestronglyMeasurable) 1
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hf : ‖UnitAddTorus.mFourier n x‖ ≤ 1 :=
    (ContinuousMap.norm_coe_le_norm _ _).trans_eq UnitAddTorus.mFourier_norm
  exact (mul_le_mul (ha₁ _) hf (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)

/-- The derivative of the real symbol on the periodic cover is `M * b`.
    The normalization permits the derivative to be represented by a bounded
    real multiplier in the same frame. -/
structure PeriodicMaskDerivative (a b : PeriodicFramePhase → ℝ) (j : Fin 3) (M : ℝ) : Prop where
  smooth_lift : ∀ (k : ℤ) (q : WaveVector),
    ContDiff ℝ 1 (fun x : Space => (a (k, (torusPoint x, q)) : ℂ))
  derivative_lift : ∀ (k : ℤ) (q : WaveVector) (x : Space),
    fderiv ℝ (fun y : Space => (a (k, (torusPoint y, q)) : ℂ)) x (basis j) = (M : ℂ) * (b (k, (torusPoint x, q)) : ℂ)

/-- A smooth periodic mask with a relative spatial derivative bound has
    measurable normalized derivative masks supported on the same shells. -/
theorem exists_periodicMaskDerivative_of_smooth_lift (K : Finset ℤ)
    (a : PeriodicFramePhase → ℝ) (ha₁ : ∀ z, a z ≤ 1) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k)
    (ha : ∀ (k : ℤ) (q : WaveVector), ContDiff ℝ ∞ (fun x : Space => a (k, (torusPoint x, q))))
    (hgrad : ∀ (j : Fin 3) (k : ℤ) (q : WaveVector) (x : Space),
      |fderiv ℝ (fun y : Space => a (k, (torusPoint y, q))) x (basis j)| ≤ w k * a (k, (torusPoint x, q))) :
    ∃ M : ℝ, ∃ b : Fin 3 → PeriodicFramePhase → ℝ,
      (∀ j, Measurable (b j)) ∧ (∀ j z, |b j z| ≤ 1) ∧
      (∀ j, PeriodicMaskDerivative a (b j) j M) ∧ (∀ j k, k ∉ K → ∀ z, b j (k, z) = 0) ∧
      (∀ j z, |M * b j z| ≤ w z.1 * a z) := by
  let A (k : ℤ) (q : WaveVector) (x : Space) := a (k, (torusPoint x, q))
  let d (j : Fin 3) (k : ℤ) (q : WaveVector) (x : Space) := fderiv ℝ (A k q) x (basis j)
  have hper (j : Fin 3) (k : ℤ) (q : WaveVector) : ∀ x l, d j k q (x + basis l) = d j k q x :=
    periodic_fderiv_basis ((ha k q).differentiable (by simp)) (fun x l => by simp only [torusPoint_add_basis]) j
  let F (j : Fin 3) (z : PeriodicFramePhase) := periodicTorusLift (d j z.1 z.2.2) z.2.1
  have hF (j : Fin 3) (k : ℤ) (q : WaveVector) (x : Space) : F j (k, (torusPoint x, q)) = d j k q x :=
    periodicTorusLift_torusPoint (hper j k q) x
  have hmeas (j : Fin 3) : Measurable (F j) := by
    apply measurable_from_prod_countable_right
    intro k
    apply measurable_from_prod_countable_left
    intro q
    have hc : Continuous (d j k q) := ((ha k q).continuous_fderiv (by simp)).clm_apply continuous_const
    exact (continuous_periodicTorusLift (hper j k q) hc).measurable
  have hbound (j : Fin 3) (z : PeriodicFramePhase) : |F j z| ≤ w z.1 * a z := by
    rcases z with ⟨k, y, q⟩
    obtain ⟨x, rfl⟩ := isOpenQuotientMap_torusPoint.surjective y
    rw [hF]
    exact hgrad j k q x
  let M := 1 + ∑ k ∈ K, w k
  have hM : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => hw k)
  let b (j : Fin 3) (z : PeriodicFramePhase) := F j z / M
  have hzero (j : Fin 3) (k : ℤ) (hk : k ∉ K) (z : PacketTorus × WaveVector) : F j (k, z) = 0 := by
    have h := hbound j (k, z)
    rw [haK k hk z, mul_zero] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  refine ⟨M, b, fun j => (hmeas j).div_const M, ?_, ?_, ?_, ?_⟩
  · intro j z
    change |F j z / M| ≤ 1
    rw [abs_div, abs_of_pos hM, div_le_one hM]
    by_cases hk : z.1 ∈ K
    · exact (hbound j z).trans ((mul_le_of_le_one_right (hw _) (ha₁ z)).trans
        ((Finset.single_le_sum (fun k _ => hw k) hk).trans (le_add_of_nonneg_left zero_le_one)))
    · rcases z with ⟨k, z⟩
      rw [hzero j k hk z, abs_zero]
      exact hM.le
  · intro j
    refine ⟨fun k q => Complex.ofRealCLM.contDiff.comp ((ha k q).of_le (by simp)), ?_⟩
    intro k q x
    have hd := Complex.ofRealCLM.hasFDerivAt.comp x (((ha k q).differentiable (by simp) x).hasFDerivAt)
    calc
      _ = (d j k q x : ℂ) := congrArg (fun L : Space →L[ℝ] ℂ => L (basis j)) hd.fderiv
      _ = _ := by
        change (d j k q x : ℂ) = (M : ℂ) * ((F j (k, (torusPoint x, q)) / M : ℝ) : ℂ)
        rw [hF, Complex.ofReal_div, ← mul_div_assoc, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hM.ne')]
  · intro j k hk z
    change F j (k, z) / M = 0
    rw [hzero j k hk z, zero_div]
  · intro j z
    change |M * (F j z / M)| ≤ _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hM.ne']
    exact hbound j z

/-- Each Fourier matrix entry of the commutator is the corresponding entry
    of the anti-Wick operator of the differentiated mask. -/
theorem mFourierCoeff_periodicAmbientAntiWick_commutator (j : Fin 3) (M : ℝ)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hda : PeriodicMaskDerivative a b j M)
    {n m : WaveVector} (hn : n ≠ 0) (hm : m ≠ 0) :
    (frequencyUnit * ((n j : ℂ) - (m j : ℂ))) *
      UnitAddTorus.mFourierCoeff (periodicAmbientAntiWick g S p hg hp a ha ha₁ (UnitAddTorus.mFourierBasis m)) n =
      (M : ℂ) * UnitAddTorus.mFourierCoeff
        (periodicAmbientAntiWick g S p hg hp b hb hb₁ (UnitAddTorus.mFourierBasis m)) n := by
  let factor := frequencyUnit * ((n j : ℂ) - (m j : ℂ))
  let F (c : PeriodicFramePhase → ℝ) (z : PeriodicFramePhase) := (c z : ℂ) *
    ((starRingEnd ℂ) (periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis n) z) *
      periodicMultiscaleTransform g S p (UnitAddTorus.mFourierBasis m) z)
  let D (z : PeriodicFramePhase) := factor * F a z - (M : ℂ) * F b z
  have hA := periodicAmbientAntiWick_matrix_eq_integral g S p hg hp a ha ha₁ hn hm
  have hB := periodicAmbientAntiWick_matrix_eq_integral g S p hg hp b hb hb₁ hn hm
  have hD (k : ℤ) (q : WaveVector) : (∫ x : PacketTorus, D (k, (x, q)) ∂periodicTorusMeasure) = 0 := by
    let A (x : PacketTorus) := (a (k, (x, q)) : ℂ)
    let B (x : PacketTorus) := (b (k, (x, q)) : ℂ)
    let c := (starRingEnd ℂ) (periodicBandModeResponse (g k) (S k) (p k) n q) * periodicBandModeResponse (g k) (S k) (p k) m q
    let χ := UnitAddTorus.mFourier (m - n)
    have hpoint (x : PacketTorus) : D (k, (x, q)) = (factor * c) * (A x * χ x) - ((M : ℂ) * c) * (B x * χ x) := by
      simp only [D, F, periodicMultiscaleTransform_basis_pair, c, A, B, χ]
      ring
    have hex := periodic_character_integral_directional_derivative j (n - m) A B (M : ℂ)
      (hda.smooth_lift k q) (hda.derivative_lift k q)
    rw [show -(n - m) = m - n by abel, show frequencyUnit * ((n - m) j : ℂ) = factor by
      simp only [factor, Pi.sub_apply, Int.cast_sub]] at hex
    have hiA := (integrable_periodic_mask_character a ha ha₁ k q (m - n)).const_mul (factor * c)
    have hiB := (integrable_periodic_mask_character b hb hb₁ k q (m - n)).const_mul ((M : ℂ) * c)
    calc
      _ = ∫ x : PacketTorus, (factor * c) * (A x * χ x) - ((M : ℂ) * c) * (B x * χ x) ∂periodicTorusMeasure :=
        integral_congr_ae (Eventually.of_forall hpoint)
      _ = (factor * c) * (∫ x : PacketTorus, A x * χ x ∂periodicTorusMeasure) -
          ((M : ℂ) * c) * (∫ x : PacketTorus, B x * χ x ∂periodicTorusMeasure) :=
        (integral_sub hiA hiB).trans (congrArg₂ (· - ·)
          (integral_const_mul (factor * c) (fun x : PacketTorus => A x * χ x))
          (integral_const_mul ((M : ℂ) * c) (fun x : PacketTorus => B x * χ x)))
      _ = c * (factor * (∫ x : PacketTorus, A x * χ x ∂periodicTorusMeasure) -
          (M : ℂ) * (∫ x : PacketTorus, B x * χ x ∂periodicTorusMeasure)) := by ring
      _ = _ := by
        rw [show (M : ℂ) * (∫ x : PacketTorus, B x * χ x ∂periodicTorusMeasure) =
          factor * (∫ x : PacketTorus, A x * χ x ∂periodicTorusMeasure) from hex, sub_self, mul_zero]
  have hAi : Integrable (fun z => factor * F a z) periodicMultiscaleMeasure := hA.1.const_mul _
  have hBi : Integrable (fun z => (M : ℂ) * F b z) periodicMultiscaleMeasure := hB.1.const_mul _
  have hDint : Integrable D ((Measure.count : Measure ℤ).prod periodicPacketMeasure) := hAi.sub hBi
  have hzero : (∫ z, D z ∂periodicMultiscaleMeasure) = 0 := by
    rw [periodicMultiscaleMeasure, integral_prod _ hDint]
    apply integral_eq_zero_of_ae
    filter_upwards [hDint.prod_right_ae] with k hk
    change (∫ z, D (k, z) ∂periodicPacketMeasure) = 0
    have hk' : Integrable (fun z => D (k, z)) (periodicTorusMeasure.prod Measure.count) := hk
    change (∫ z, D (k, z) ∂periodicTorusMeasure.prod Measure.count) = 0
    rw [integral_prod_symm _ hk']
    exact integral_eq_zero_of_ae (Eventually.of_forall (hD k))
  rw [hA.2, hB.2]
  apply sub_eq_zero.mp
  calc
    _ = (∫ z, D z ∂periodicMultiscaleMeasure) :=
      ((integral_sub hAi hBi).trans (congrArg₂ (· - ·)
        (integral_const_mul factor (F a)) (integral_const_mul (M : ℂ) (F b)))).symm
    _ = 0 := hzero

/-- On a finite section containing the bands of the mask and its derivative,
    the diffusion commutator is the anti-Wick operator of the differentiated mask. -/
theorem periodicSpectralDerivative_antiWick_commutator (j : Fin 3) (M : ℝ)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hda : PeriodicMaskDerivative a b j M)
    (K : Set ℤ) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (hbK : ∀ k ∉ K, ∀ z, b (k, z) = 0) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, S k ⊆ E) (hE₀ : (0 : WaveVector) ∉ E) (c : WaveVector → ℂ) :
    let A := periodicAmbientAntiWick g S p hg hp a ha ha₁
    let B := periodicAmbientAntiWick g S p hg hp b hb hb₁
    let D := periodicSpectralDerivative E j
    let F := periodicModeSynthesis E c
    D (A F) - A (D F) = (M : ℂ) • B F := by
  intro A B D F
  apply UnitAddTorus.mFourierBasis.repr.injective
  apply lp.ext
  funext n
  rw [UnitAddTorus.mFourierBasis_repr, UnitAddTorus.mFourierBasis_repr]
  by_cases hn : n ∈ E
  · have hcomm := mFourierCoeff_periodicSpectralDerivative_commutator_synthesis E j A c hn
    change UnitAddTorus.mFourierCoeff (D (A F) - A (D F)) n = _ at hcomm
    rw [hcomm]
    change _ = periodicModeFunctional n ((M : ℂ) • B (periodicModeSynthesis E c))
    simp only [periodicModeSynthesis, map_sum, map_smul, smul_eq_mul, periodicModeFunctional_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m hm
    have hmatrix := mFourierCoeff_periodicAmbientAntiWick_commutator j M g S p hg hp
      a b ha ha₁ hb hb₁ hda (fun h => hE₀ (h ▸ hn)) (fun h => hE₀ (h ▸ hm))
    have hterm : (frequencyUnit * ((n j : ℂ) - (m j : ℂ))) *
        UnitAddTorus.mFourierCoeff (A (UnitAddTorus.mFourierBasis m)) n =
        (M : ℂ) * UnitAddTorus.mFourierCoeff (B (UnitAddTorus.mFourierBasis m)) n := hmatrix
    calc
      _ = c m * ((frequencyUnit * ((n j : ℂ) - (m j : ℂ))) *
          UnitAddTorus.mFourierCoeff (A (UnitAddTorus.mFourierBasis m)) n) := by ring
      _ = _ := by rw [hterm]; ring
  · have hA := periodicAmbientAntiWick_eq_finite_synthesis g S p hg hp a ha ha₁ K haK E hE (D F)
    have hB := periodicAmbientAntiWick_eq_finite_synthesis g S p hg hp b hb hb₁ K hbK E hE F
    change A (D F) = periodicModeSynthesis E (fun m => UnitAddTorus.mFourierCoeff (A (D F)) m) at hA
    change B F = periodicModeSynthesis E (fun m => UnitAddTorus.mFourierCoeff (B F) m) at hB
    have hD : UnitAddTorus.mFourierCoeff (D (A F)) n = 0 := by
      change UnitAddTorus.mFourierCoeff (periodicSpectralDerivative E j (A F)) n = 0
      rw [periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis, if_neg hn]
    have hAn : UnitAddTorus.mFourierCoeff (A (D F)) n = 0 := by
      conv_lhs => rw [hA]
      rw [mFourierCoeff_periodicModeSynthesis, if_neg hn]
    have hBn : UnitAddTorus.mFourierCoeff (B F) n = 0 := by
      conv_lhs => rw [hB]
      rw [mFourierCoeff_periodicModeSynthesis, if_neg hn]
    change periodicModeFunctional n (D (A F) - A (D F)) = periodicModeFunctional n ((M : ℂ) • B F)
    rw [map_sub, map_smul]
    simp only [periodicModeFunctional_apply, hD, hAn, hBn, sub_zero, smul_zero]

/-- Cauchy--Schwarz in the packet variables bounds the diffusion commutator
    through the two weighted frame energies. The weight `w` can vary with the
    shell, as in the choice `w k = 2 ^ k`. -/
theorem norm_periodicSpectralDerivative_antiWick_commutator_inner_le (j : Fin 3) (M : ℝ)
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector) (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a b : PeriodicFramePhase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (hb : Measurable b) (hb₁ : ∀ z, |b z| ≤ 1) (hda : PeriodicMaskDerivative a b j M)
    (K : Set ℤ) (haK : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (hbK : ∀ k ∉ K, ∀ z, b (k, z) = 0) (E : Finset WaveVector)
    (hE : ∀ k ∈ K, S k ⊆ E) (hE₀ : (0 : WaveVector) ∉ E) (c : WaveVector → ℂ)
    (w : ℤ → ℝ) (hw : ∀ k, 0 ≤ w k) (C : ℝ) (hC : 0 ≤ C) (ha₀ : ∀ z, 0 ≤ a z)
    (hweight : ∀ z, |M * b z| ≤ C * w z.1 * a z) :
    let A := periodicAmbientAntiWick g S p hg hp a ha ha₁
    let D := periodicSpectralDerivative E j
    let F := periodicModeSynthesis E c
    let U (z : PeriodicFramePhase) := w z.1 * Real.sqrt (a z) * ‖periodicMultiscaleTransform g S p F z‖
    let V (z : PeriodicFramePhase) := Real.sqrt (a z) * ‖periodicMultiscaleTransform g S p (D F) z‖
    MemLp U (ENNReal.ofReal 2) periodicMultiscaleMeasure →
    MemLp V (ENNReal.ofReal 2) periodicMultiscaleMeasure →
    ‖⟪D (A F) - A (D F), D F⟫_ℂ‖ ≤ C *
      (Real.sqrt (∫ z, U z ^ 2 ∂periodicMultiscaleMeasure) *
        Real.sqrt (∫ z, V z ^ 2 ∂periodicMultiscaleMeasure)) := by
  intro A D F U V hU hV
  let B := periodicAmbientAntiWick g S p hg hp b hb hb₁
  have hcomm : D (A F) - A (D F) = (M : ℂ) • B F :=
    periodicSpectralDerivative_antiWick_commutator j M g S p hg hp a b ha ha₁ hb hb₁ hda
      K haK hbK E hE hE₀ c
  have hF₀ : F ∈ periodicMeanZero := (mem_periodicMeanZero _).mpr (by
    change UnitAddTorus.mFourierCoeff (periodicModeSynthesis E c) 0 = 0
    rw [mFourierCoeff_periodicModeSynthesis, if_neg hE₀])
  have hD₀ : D F ∈ periodicMeanZero := (mem_periodicMeanZero _).mpr (by
    change UnitAddTorus.mFourierCoeff (periodicSpectralDerivative E j F) 0 = 0
    rw [periodicSpectralDerivative_apply, mFourierCoeff_periodicModeSynthesis, if_neg hE₀])
  let G (z : PeriodicFramePhase) := (b z : ℂ) *
    ((starRingEnd ℂ) (periodicMultiscaleTransform g S p F z) * periodicMultiscaleTransform g S p (D F) z)
  have hpair := periodicAmbientAntiWick_inner_eq_integral g S p hg hp b hb hb₁ ⟨F, hF₀⟩ ⟨D F, hD₀⟩
  have hG : Integrable G periodicMultiscaleMeasure := hpair.1
  have hform : ⟪B F, D F⟫_ℂ = ∫ z, G z ∂periodicMultiscaleMeasure := hpair.2
  have hpoint (z : PeriodicFramePhase) : ‖(M : ℂ) * G z‖ ≤ C * (U z * V z) := by
    let u := ‖periodicMultiscaleTransform g S p F z‖
    let v := ‖periodicMultiscaleTransform g S p (D F) z‖
    calc
      _ = |M * b z| * (u * v) := by
        simp only [G, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, abs_mul, u, v]
        ring
      _ ≤ (C * w z.1 * a z) * (u * v) :=
        mul_le_mul_of_nonneg_right (hweight z) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by
        change (C * w z.1 * a z) * (u * v) =
          C * (w z.1 * Real.sqrt (a z) * u * (Real.sqrt (a z) * v))
        conv_lhs => rw [← Real.sq_sqrt (ha₀ z)]
        ring
  have hnonU : ∀ z, 0 ≤ U z := fun z => mul_nonneg (mul_nonneg (hw _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hnonV : ∀ z, 0 ≤ V z := fun z => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hpUV := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall hnonU) (Eventually.of_forall hnonV) hU hV
  simp only [← Real.sqrt_eq_rpow, Real.rpow_two] at hpUV
  have hU₂ : MemLp U 2 periodicMultiscaleMeasure := by simpa using hU
  have hV₂ : MemLp V 2 periodicMultiscaleMeasure := by simpa using hV
  have hUV : Integrable (fun z => U z * V z) periodicMultiscaleMeasure :=
    hU₂.integrable_mul hV₂
  have hCG := (hG.const_mul (M : ℂ)).norm
  have hCUV := hUV.const_mul C
  rw [hcomm, inner_smul_left, Complex.conj_ofReal, hform]
  calc
    _ = ‖∫ z, (M : ℂ) * G z ∂periodicMultiscaleMeasure‖ :=
      congrArg norm (integral_const_mul (M : ℂ) G).symm
    _ ≤ ∫ z, ‖(M : ℂ) * G z‖ ∂periodicMultiscaleMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ z, C * (U z * V z) ∂periodicMultiscaleMeasure :=
      integral_mono_ae hCG hCUV (Eventually.of_forall hpoint)
    _ = C * (∫ z, U z * V z ∂periodicMultiscaleMeasure) := integral_const_mul C _
    _ ≤ _ := mul_le_mul_of_nonneg_left hpUV hC

end NavierStokes
