import OwnershipTimeHaar
import PeriodicDiscretePacketFrame
import PeriodicSourceOwnership

/-!
# Tensor analysis on the ownership source space

The discrete transform keeps both input packet labels and the two velocity
component indices. The time factor is the Haar basis of the particular
physical ownership interval.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal InnerProductSpace Topology

namespace NavierStokes

private noncomputable abbrev CoefficientL2 (ι : Type*) := lp (fun _ : ι => ℂ) 2

private theorem tsum_sq_coefficientL2 {ι : Type*} (a : CoefficientL2 ι) :
    (∑' i, ‖a i‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal (‖a‖ ^ 2) := by
  have hsum : Summable (fun i => ‖a i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have hnorm : ‖a‖ ^ 2 = ∑' i, ‖a i‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) a)
  rw [hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
  simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]

private theorem memℓp_of_tsum_sq_ne_top {ι : Type*} {a : ι → ℂ}
    (h : (∑' i, ‖a i‖ₑ ^ (2 : ℕ)) ≠ ⊤) : Memℓp a 2 := by
  have ht : (∑' i, ((‖a i‖₊ ^ 2 : ℝ≥0) : ℝ≥0∞)) ≠ ⊤ := by
    simp only [ENNReal.coe_pow]
    exact h
  rw [memℓp_gen_iff (by norm_num), ENNReal.toReal_ofNat]
  simpa only [NNReal.coe_pow, coe_nnnorm, Real.rpow_two] using
    (ENNReal.tsum_coe_ne_top_iff_summable_coe.mp ht)

private noncomputable def coefficientIsometry {H ι : Type*} [SeminormedAddCommGroup H] [NormedSpace ℂ H]
    (A : H →ₗ[ℂ] (ι → ℂ)) (hA : ∀ f, (∑' i, ‖A f i‖ₑ ^ (2 : ℕ)) = ENNReal.ofReal (‖f‖ ^ 2)) :
    H →ₗᵢ[ℂ] CoefficientL2 ι where
  toFun f := ⟨A f, memℓp_of_tsum_sq_ne_top ((hA f).trans_ne ENNReal.ofReal_ne_top)⟩
  map_add' f h := Subtype.ext (A.map_add f h)
  map_smul' a f := Subtype.ext (A.map_smul a f)
  norm_map' f := by
    let a : CoefficientL2 ι := ⟨A f, memℓp_of_tsum_sq_ne_top ((hA f).trans_ne ENNReal.ofReal_ne_top)⟩
    change ‖a‖ = ‖f‖
    have h := congrArg ENNReal.toReal ((tsum_sq_coefficientL2 a).symm.trans (hA f))
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h
    simpa only [Real.sqrt_sq (norm_nonneg _)] using congrArg Real.sqrt h

private noncomputable def columnCoefficients {ι κ : Type*} (j : κ) :
    CoefficientL2 (ι × κ) →ₗ[ℂ] CoefficientL2 ι where
  toFun a := ⟨fun i => a (i, j), memℓp_of_tsum_sq_ne_top (ne_top_of_le_ne_top
    (by rw [tsum_sq_coefficientL2]; exact ENNReal.ofReal_ne_top)
    (ENNReal.tsum_comp_le_tsum_of_injective
      (show Function.Injective (fun i : ι => (i, j)) from fun _ _ h => congrArg Prod.fst h)
      (fun z : ι × κ => ‖a z‖ₑ ^ (2 : ℕ))))⟩
  map_add' a b := Subtype.ext rfl
  map_smul' c a := Subtype.ext rfl

private noncomputable def analyzeFirstFactor {ι κ γ : Type*} (V : CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 γ) :
    CoefficientL2 (ι × κ) →ₗᵢ[ℂ] CoefficientL2 (γ × κ) := by
  let A : CoefficientL2 (ι × κ) →ₗ[ℂ] (γ × κ → ℂ) :=
    { toFun := fun a z => V (columnCoefficients z.2 a) z.1
      map_add' := fun a b => funext fun z => by simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c a => funext fun z => by simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  refine coefficientIsometry A fun a => ?_
  change (∑' z : γ × κ, ‖V (columnCoefficients z.2 a) z.1‖ₑ ^ (2 : ℕ)) = _
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
  calc
    _ = ∑' j : κ, ∑' i : ι, ‖a (i, j)‖ₑ ^ (2 : ℕ) := by
      apply tsum_congr
      intro j
      change (∑' i, ‖V (columnCoefficients j a) i‖ₑ ^ (2 : ℕ)) =
        ∑' i, ‖columnCoefficients j a i‖ₑ ^ (2 : ℕ)
      rw [tsum_sq_coefficientL2, V.norm_map, tsum_sq_coefficientL2]
    _ = _ := by
      rw [ENNReal.tsum_comm]
      exact (ENNReal.tsum_prod' (f := fun z : ι × κ => ‖a z‖ₑ ^ (2 : ℕ))).symm.trans (tsum_sq_coefficientL2 a)

private noncomputable def reindexCoefficients {ι κ : Type*} (e : κ ≃ ι) :
    CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 κ :=
  coefficientIsometry
    { toFun := fun a j => a (e j)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (fun a => ((e.tsum_eq fun i => ‖a i‖ₑ ^ (2 : ℕ))).trans (tsum_sq_coefficientL2 a))

private noncomputable def analyzeTwoFactors {ι κ γ η : Type*}
    (V : CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 γ) (W : CoefficientL2 κ →ₗᵢ[ℂ] CoefficientL2 η) :
    CoefficientL2 (ι × κ) →ₗᵢ[ℂ] CoefficientL2 (γ × η) :=
  (reindexCoefficients (Equiv.prodComm γ η)).comp
    ((analyzeFirstFactor W).comp ((reindexCoefficients (Equiv.prodComm κ γ)).comp (analyzeFirstFactor V)))

private theorem analyzeFirstFactor_single_apply {ι κ γ : Type*} [DecidableEq ι] [DecidableEq κ]
    (V : CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 γ) (i : ι) (j : κ) (a : ℂ) (z : γ × κ) :
    analyzeFirstFactor V (lp.single 2 (i, j) a) z = if z.2 = j then V (lp.single 2 i a) z.1 else 0 := by
  change V (columnCoefficients z.2 (lp.single 2 (i, j) a)) z.1 = _
  by_cases hj : z.2 = j
  · have he : columnCoefficients z.2 (lp.single (E := fun _ => ℂ) 2 (i, j) a) = lp.single 2 i a := by
      apply Subtype.ext
      funext k
      change lp.single (E := fun _ => ℂ) 2 (i, j) a (k, z.2) = lp.single (E := fun _ => ℂ) 2 i a k
      by_cases hk : k = i <;> simp [lp.single_apply, Pi.single_apply, Prod.ext_iff, hj, hk]
    rw [he, if_pos hj]
  · have he : columnCoefficients z.2 (lp.single (E := fun _ => ℂ) 2 (i, j) a) = 0 := by
      apply Subtype.ext
      funext k
      change lp.single (E := fun _ => ℂ) 2 (i, j) a (k, z.2) = 0
      simp [lp.single_apply, Prod.ext_iff, hj]
    rw [he, if_neg hj, map_zero]
    rfl

private theorem analyzeTwoFactors_apply_of_rankOne {ι κ γ η : Type*}
    (V : CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 γ) (W : CoefficientL2 κ →ₗᵢ[ℂ] CoefficientL2 η)
    (x : CoefficientL2 (ι × κ)) (a : CoefficientL2 ι) (b : CoefficientL2 κ)
    (hx : ∀ i j, x (i, j) = a i * b j) (z : γ × η) :
    analyzeTwoFactors V W x z = V a z.1 * W b z.2 := by
  let u := analyzeFirstFactor V x
  change W (columnCoefficients z.1 (reindexCoefficients (Equiv.prodComm κ γ) u)) z.2 = _
  have hcol (j : κ) : columnCoefficients j x = b j • a := by
    apply Subtype.ext
    funext i
    change x (i, j) = b j * a i
    rw [hx, mul_comm]
  have he : columnCoefficients z.1 (reindexCoefficients (Equiv.prodComm κ γ) u) = V a z.1 • b := by
    apply Subtype.ext
    funext k
    change V (columnCoefficients k x) z.1 = V a z.1 * b k
    rw [hcol, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [he, map_smul]
  rfl

private theorem analyzeTwoFactors_single_apply {ι κ γ η : Type*} [DecidableEq ι] [DecidableEq κ]
    (V : CoefficientL2 ι →ₗᵢ[ℂ] CoefficientL2 γ) (W : CoefficientL2 κ →ₗᵢ[ℂ] CoefficientL2 η)
    (i : ι) (j : κ) (z : γ × η) :
    analyzeTwoFactors V W (lp.single 2 (i, j) (1 : ℂ)) z =
      V (lp.single 2 i (1 : ℂ)) z.1 * W (lp.single 2 j (1 : ℂ)) z.2 := by
  apply analyzeTwoFactors_apply_of_rankOne
  intro k l
  by_cases hk : k = i <;> by_cases hl : l = j <;> simp [lp.single_apply, Pi.single_apply, Prod.ext_iff, hk, hl]

/-- The zero mode is included as a constant packet so analysis on the entire
    input Fourier space preserves its norm. -/
abbrev OwnershipSpatialPacketIndex := Unit ⊕ PeriodicDiscretePhase periodicDyadicGridSize

private noncomputable def meanZeroCoefficientPart :
    CoefficientL2 WaveVector →ₗ[ℂ] CoefficientL2 WaveVector where
  toFun a := a - lp.single 2 0 (a 0)
  map_add' a b := by
    simp only [lp.coeFn_add, Pi.add_apply, lp.single_add]
    abel
  map_smul' c a := by simp only [lp.coeFn_smul, Pi.smul_apply, lp.single_smul, smul_sub, RingHom.id_apply]

private noncomputable def meanZeroSignalOfCoefficients :
    CoefficientL2 WaveVector →ₗ[ℂ] PeriodicMeanZeroL2 :=
  (UnitAddTorus.mFourierBasis.repr.symm.toLinearEquiv.toLinearMap.comp meanZeroCoefficientPart).codRestrict
    periodicMeanZero fun a => by
      rw [mem_periodicMeanZero, ← UnitAddTorus.mFourierBasis_repr]
      simp only [LinearMap.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe,
        LinearIsometryEquiv.apply_symm_apply]
      change a 0 - (lp.single (E := fun _ : WaveVector => ℂ) 2 0 (a 0)) 0 = 0
      rw [lp.single_apply_self, sub_self]

private theorem norm_sq_split_meanZeroCoefficients (a : CoefficientL2 WaveVector) :
    ‖a‖ ^ 2 = ‖a 0‖ ^ 2 + ‖meanZeroSignalOfCoefficients a‖ ^ 2 := by
  let z : CoefficientL2 WaveVector := lp.single 2 0 (a 0)
  let b := meanZeroCoefficientPart a
  have horth : ⟪z, b⟫_ℂ = 0 := by
    dsimp only [z]
    rw [lp.inner_single_left]
    change ⟪a 0, a 0 - (lp.single (E := fun _ : WaveVector => ℂ) 2 0 (a 0)) 0⟫_ℂ = 0
    rw [lp.single_apply_self, sub_self, inner_zero_right]
  have hadd : z + b = a := by dsimp only [b, meanZeroCoefficientPart]; change z + (a - z) = a; abel
  have hb : ‖meanZeroSignalOfCoefficients a‖ = ‖b‖ :=
    UnitAddTorus.mFourierBasis.repr.symm.norm_map b
  have hz : ‖z‖ = ‖a 0‖ := by
    dsimp only [z]
    apply lp.norm_single
    norm_num
  simpa only [hadd, ← pow_two, ← hb, hz] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero z b horth

private noncomputable def spatialPacketCoefficients :
    CoefficientL2 WaveVector →ₗ[ℂ] (OwnershipSpatialPacketIndex → ℂ) where
  toFun a := Sum.elim (fun _ => a 0) (periodicDyadicDiscreteGaussianIsometry (meanZeroSignalOfCoefficients a))
  map_add' a b := by
    funext z
    cases z <;> simp only [Sum.elim_inl, Sum.elim_inr, map_add] <;> rfl
  map_smul' c a := by
    funext z
    cases z <;> simp [map_smul, lp.coeFn_smul, Pi.smul_apply]

private noncomputable def spatialPacketAnalysis :
    CoefficientL2 WaveVector →ₗᵢ[ℂ] CoefficientL2 OwnershipSpatialPacketIndex := by
  refine coefficientIsometry spatialPacketCoefficients fun a => ?_
  let v := periodicDyadicDiscreteGaussianIsometry (meanZeroSignalOfCoefficients a)
  change (∑' z : OwnershipSpatialPacketIndex, ‖Sum.elim (fun _ => a 0) (⇑v) z‖ₑ ^ (2 : ℕ)) = _
  rw [← (Equiv.sumEquivSigmaBool Unit (PeriodicDiscretePhase periodicDyadicGridSize)).symm.tsum_eq
    (fun z => ‖Sum.elim (fun _ => a 0) (⇑v) z‖ₑ ^ (2 : ℕ)), ENNReal.tsum_sigma', tsum_fintype, Fintype.sum_bool]
  change (∑' z, ‖v z‖ₑ ^ (2 : ℕ)) + (∑' _ : Unit, ‖a 0‖ₑ ^ (2 : ℕ)) = _
  rw [tsum_fintype (f := fun _ : Unit => ‖a 0‖ₑ ^ (2 : ℕ)), Finset.univ_unique, Finset.sum_singleton, tsum_sq_coefficientL2,
    show ‖v‖ = ‖meanZeroSignalOfCoefficients a‖ from periodicDyadicDiscreteGaussianIsometry.norm_map _,
    norm_sq_split_meanZeroCoefficients a, ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg (a 0)) _, ofReal_norm, add_comm]

abbrev OwnershipInputPacketIndex := OwnershipSpatialPacketIndex × Fin 3

abbrev OwnershipSpatialSourceIndex := OwnershipInputPacketIndex × OwnershipInputPacketIndex

private noncomputable def physicalInputPacketAnalysis :
    CoefficientL2 (WaveVector × Fin 3) →ₗᵢ[ℂ] CoefficientL2 OwnershipInputPacketIndex :=
  analyzeFirstFactor spatialPacketAnalysis

noncomputable def physicalSourcePacketAnalysis :
    PhysicalPeriodicSource →ₗᵢ[ℂ] CoefficientL2 OwnershipSpatialSourceIndex :=
  (analyzeTwoFactors physicalInputPacketAnalysis physicalInputPacketAnalysis).comp
    physicalPeriodicSourceBasis.repr.toLinearIsometry

private theorem hasSum_sq_coefficientL2 {ι : Type*} (a : CoefficientL2 ι) :
    HasSum (fun i => ‖a i‖ ^ 2) (‖a‖ ^ 2) := by
  have h := (lp.norm_rpow_eq_tsum (by norm_num) a).symm
  have hs : Summable (fun i => ‖a i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp a)
  have heq : (∑' i, ‖a i‖ ^ 2) = ‖a‖ ^ 2 := by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h
  rw [← heq]
  exact hs.hasSum

/-- Fixed finite physical input support gives a finite spatial packet list
    with uniformly small omitted squared charge. The list works for every
    test with that Fourier support, including tests from different masks. -/
theorem exists_finite_physical_source_packet_tail (D : Finset PeriodicSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ G : PhysicalPeriodicSource, (∀ z ∉ D, physicalPeriodicSourceBasis.repr G z = 0) →
      ∀ P : Finset OwnershipSpatialSourceIndex, Disjoint P J →
        (∑ z ∈ P, ‖physicalSourcePacketAnalysis G z‖ ^ 2) ≤ ε ^ 2 * ‖G‖ ^ 2 := by
  classical
  let V := physicalSourcePacketAnalysis
  let A (i : PeriodicSourceIndex) := V (physicalPeriodicSourceBasis i)
  let δ := ε ^ 2 / ((D.card : ℝ) + 1)
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have htail (i : PeriodicSourceIndex) : ∃ J : Finset OwnershipSpatialSourceIndex,
      ∀ P : Finset OwnershipSpatialSourceIndex, Disjoint P J → (∑ z ∈ P, ‖A i z‖ ^ 2) ≤ δ := by
    have hs := hasSum_sq_coefficientL2 (A i)
    have hnear : ∀ᶠ J : Finset OwnershipSpatialSourceIndex in atTop, ‖A i‖ ^ 2 - δ < ∑ z ∈ J, ‖A i z‖ ^ 2 :=
      hs.eventually (Ioi_mem_nhds (sub_lt_self _ hδ))
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hnear
    refine ⟨J, fun P hP => ?_⟩
    have htotal := (hs.summable.sum_le_tsum (P ∪ J) (fun _ _ => sq_nonneg _)).trans_eq hs.tsum_eq
    rw [Finset.sum_union hP] at htotal
    linarith only [htotal, hJ J le_rfl]
  choose lists hlists using htail
  let J := D.biUnion lists
  refine ⟨J, fun G hG P hP => ?_⟩
  let g := physicalPeriodicSourceBasis.repr G
  have hexpand : (∑ i ∈ D, g i • physicalPeriodicSourceBasis i) = G := by
    have hsum := (physicalPeriodicSourceBasis.hasSum_repr G).tsum_eq
    rw [tsum_eq_sum (s := D) (fun i hi => by rw [hG i hi, zero_smul])] at hsum
    exact hsum
  have hnorm : (∑ i ∈ D, ‖g i‖ ^ 2) ≤ ‖G‖ ^ 2 := by
    have hg := hasSum_sq_coefficientL2 g
    exact ((hg.summable.sum_le_tsum D (fun _ _ => sq_nonneg _)).trans_eq hg.tsum_eq).trans_eq
      (congrArg (fun x : ℝ => x ^ 2) (physicalPeriodicSourceBasis.repr.norm_map G))
  have hpoint (z : OwnershipSpatialSourceIndex) : ‖V G z‖ ^ 2 ≤ ‖G‖ ^ 2 * ∑ i ∈ D, ‖A i z‖ ^ 2 := by
    have hmap : V G z = ∑ i ∈ D, g i * A i z := by
      rw [← hexpand, map_sum, lp.coeFn_sum, Finset.sum_apply]
      simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, A]
    rw [hmap]
    calc
      _ ≤ (∑ i ∈ D, ‖g i‖ * ‖A i z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
        (by simpa only [norm_mul] using norm_sum_le (s := D) (fun i => g i * A i z)) 2
      _ ≤ (∑ i ∈ D, ‖g i‖ ^ 2) * ∑ i ∈ D, ‖A i z‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq D (fun i => ‖g i‖) (fun i => ‖A i z‖)
      _ ≤ _ := mul_le_mul_of_nonneg_right hnorm (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hsum : (∑ i ∈ D, ∑ z ∈ P, ‖A i z‖ ^ 2) ≤ ε ^ 2 := by
    calc
      _ ≤ ∑ _ ∈ D, δ := Finset.sum_le_sum (fun i hi => hlists i P
        (hP.mono_right (fun z hz => Finset.mem_biUnion.mpr ⟨i, hi, hz⟩)))
      _ = (D.card : ℝ) * δ := by simp [nsmul_eq_mul]
      _ ≤ ((D.card : ℝ) + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε ^ 2 := by dsimp only [δ]; field_simp
  calc
    _ ≤ ∑ z ∈ P, ‖G‖ ^ 2 * ∑ i ∈ D, ‖A i z‖ ^ 2 := Finset.sum_le_sum fun z _ => hpoint z
    _ = ‖G‖ ^ 2 * ∑ i ∈ D, ∑ z ∈ P, ‖A i z‖ ^ 2 := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ ‖G‖ ^ 2 * ε ^ 2 := mul_le_mul_of_nonneg_left hsum (sq_nonneg _)
    _ = _ := mul_comm _ _

/-- The physical, frequency-weighted velocity used in each input of the
    bilinear source. -/
private noncomputable def physicalGradientCoefficientsAt {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p) (ht : t ∈ Ico 0 T) :
    CoefficientL2 (WaveVector × Fin 3) :=
  ⟨gradientAmplitude (fun x => u (x, t)), by
    change Memℓp (gradientAmplitude (fun x => u (x, t))) 2
    rw [memℓp_gen_iff (by norm_num), ENNReal.toReal_ofNat]
    simpa only [Real.rpow_two] using
      (gradientAmplitude_hasSum_sq (smooth_space_slice hu.velocitySmooth ht)
        (fun x j => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht) j) 0).summable⟩

noncomputable def SolvesOn.physicalInputPacketCoefficient {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (t : ℝ) (z : OwnershipInputPacketIndex) : ℂ := by
  classical
  exact if ht : t ∈ Ico 0 T then physicalInputPacketAnalysis (physicalGradientCoefficientsAt hu ht) z else 0

theorem SolvesOn.physicalSourcePacketAnalysis_eq_mul {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (t : ℝ) (z : OwnershipSpatialSourceIndex) :
    physicalSourcePacketAnalysis (normalizedFourierSourceAt hu zero_lt_one 0 t) z =
      hu.physicalInputPacketCoefficient t z.1 * hu.physicalInputPacketCoefficient t z.2 := by
  classical
  by_cases ht : t ∈ Ico 0 T
  · simp only [SolvesOn.physicalInputPacketCoefficient, dif_pos ht]
    exact analyzeTwoFactors_apply_of_rankOne _ _ _ _ _ (fun i j => hu.physicalSource_repr_gradientAmplitude ht (i, j)) z
  · have ht' : physicalTime 1 0 t ∉ Ico 0 T := by simpa [physicalTime] using ht
    simp [normalizedFourierSourceAt, SolvesOn.physicalInputPacketCoefficient, ht, ht']
    rfl

private noncomputable def coefficientFunctional {ι : Type*} (j : ι) : CoefficientL2 ι →L[ℂ] ℂ := by
  classical
  exact innerSL ℂ (lp.single 2 j 1)

@[simp] private theorem coefficientFunctional_apply {ι : Type*} (j : ι) (a : CoefficientL2 ι) :
    coefficientFunctional j a = a j := by
  classical
  rw [coefficientFunctional, innerSL_apply_apply, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]

theorem SolvesOn.continuousOn_sq_norm_physicalInputPacketCoefficient {T ν s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (z : OwnershipInputPacketIndex) :
    ContinuousOn (fun t => ‖hu.physicalInputPacketCoefficient t z‖ ^ 2) (Icc 0 s) := by
  let f (t : ℝ) : PhysicalPeriodicSource := normalizedFourierSourceAt hu zero_lt_one 0 t
  have hcont : ContinuousOn (fun t => physicalSourcePacketAnalysis (f t) (z, z)) (Icc 0 s) := by
    let L := (coefficientFunctional (z, z)).comp physicalSourcePacketAnalysis.toContinuousLinearMap
    refine (L.continuous.comp_continuousOn (hu.continuousOn_physicalPeriodicSource hs)).congr fun t _ => ?_
    change _ = coefficientFunctional (z, z) (physicalSourcePacketAnalysis (f t))
    rw [coefficientFunctional_apply]
  refine hcont.norm.congr fun t _ => ?_
  dsimp only [f]
  rw [hu.physicalSourcePacketAnalysis_eq_mul, norm_mul, pow_two]

/-- The square sum for the finite family of input labels of a bundle. -/
noncomputable def SolvesOn.ownershipInputClusterPower {T ν : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (S : Finset OwnershipInputPacketIndex) (t : ℝ) : ℝ :=
  ∑ z ∈ S, ‖hu.physicalInputPacketCoefficient t z‖ ^ 2

theorem SolvesOn.continuousOn_ownershipInputClusterPower {T ν s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hs : s < T) (S : Finset OwnershipInputPacketIndex) : ContinuousOn (hu.ownershipInputClusterPower S) (Icc 0 s) :=
  continuousOn_finset_sum S fun z _ => hu.continuousOn_sq_norm_physicalInputPacketCoefficient hs z

theorem SolvesOn.ownershipInputClusterPower_le_gradientSquared {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (S : Finset OwnershipInputPacketIndex) (a : Space) :
    hu.ownershipInputClusterPower S t ≤ cellIntegral a (gradientSquared (fun x => u (x, t))) := by
  let A := physicalGradientCoefficientsAt hu ht
  let V := physicalInputPacketAnalysis
  have hnorm : ‖A‖ ^ 2 = cellIntegral a (gradientSquared (fun x => u (x, t))) := by
    have hs := gradientAmplitude_hasSum_sq (smooth_space_slice hu.velocitySmooth ht)
      (fun x j => hu.velocityPeriodic (x, t) ((mem_before (x, t) T).mpr ht) j) a
    exact ((by simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using lp.norm_rpow_eq_tsum (by norm_num) A) :
      ‖A‖ ^ 2 = ∑' z, ‖gradientAmplitude (fun x => u (x, t)) z‖ ^ 2).trans hs.tsum_eq
  rw [SolvesOn.ownershipInputClusterPower]
  simp only [SolvesOn.physicalInputPacketCoefficient, dif_pos ht]
  have hs : Summable fun z => ‖V A z‖ ^ 2 := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (V A))
  refine (hs.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq ?_
  have h := lp.norm_rpow_eq_tsum (by norm_num) (V A)
  exact (by simpa only [ENNReal.toReal_ofNat, Real.rpow_two, LinearIsometry.norm_map] using h.symm :
    (∑' z, ‖V A z‖ ^ 2) = ‖A‖ ^ 2).trans hnorm

private theorem lintegral_sq_enorm_eq_ofReal_norm_sq {H : Type*} [NormedAddCommGroup H]
    {μ : Measure ℝ} (f : Lp H 2 μ) : (∫⁻ t, ‖f t‖ₑ ^ (2 : ℕ) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have he (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, Lp.enorm_def,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ENNReal.toReal_ofNat]
  simp only [ENNReal.rpow_two, he]

private theorem integral_sq_norm_eq_norm_sq {H : Type*} [NormedAddCommGroup H]
    {μ : Measure ℝ} (f : Lp H 2 μ) : (∫ t, ‖f t‖ ^ 2 ∂μ) = ‖f‖ ^ 2 := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have h := ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)
  simp only [ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm, lintegral_sq_enorm_eq_ofReal_norm_sq] at h
  have hh := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (integral_nonneg (fun _ => sq_nonneg _))] at hh
  simpa only [ENNReal.toReal_pow, toReal_enorm] using hh

private noncomputable def ownershipTimeCoefficient {H Γ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {r s : ℝ} (V : H →ₗᵢ[ℂ] CoefficientL2 Γ) (j : Γ) :
    Lp H 2 (ownershipTimeMeasure r s) →L[ℂ] OwnershipTimeL2 r s :=
  ((coefficientFunctional j).comp V.toContinuousLinearMap).compLpL 2 (ownershipTimeMeasure r s)

private theorem ownershipTimeCoefficient_ae {H Γ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {r s : ℝ} (V : H →ₗᵢ[ℂ] CoefficientL2 Γ) (j : Γ) (f : Lp H 2 (ownershipTimeMeasure r s)) :
    ⇑(ownershipTimeCoefficient V j f) =ᶠ[ae (ownershipTimeMeasure r s)] fun t => V (f t) j := by
  simpa only [ownershipTimeCoefficient, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    coefficientFunctional_apply] using
    (((coefficientFunctional j).comp V.toContinuousLinearMap).coeFn_compLpL f)

private noncomputable def analyzeOwnershipTime {H Γ : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [Countable Γ] {r s : ℝ} (hrs : r < s) (V : H →ₗᵢ[ℂ] CoefficientL2 Γ) :
    Lp H 2 (ownershipTimeMeasure r s) →ₗᵢ[ℂ] CoefficientL2 (OwnershipTimeHaarIndex × Γ) := by
  let A : Lp H 2 (ownershipTimeMeasure r s) →ₗ[ℂ] (OwnershipTimeHaarIndex × Γ → ℂ) :=
    { toFun := fun f z => (ownershipTimeHaarBasis hrs).repr (ownershipTimeCoefficient V z.2 f) z.1
      map_add' := fun f g => funext fun z => by simp only [map_add, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun a f => funext fun z => by
        simp only [map_smul, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
  refine coefficientIsometry A fun f => ?_
  change (∑' z : OwnershipTimeHaarIndex × Γ,
    ‖(ownershipTimeHaarBasis hrs).repr (ownershipTimeCoefficient V z.2 f) z.1‖ₑ ^ (2 : ℕ)) = _
  rw [ENNReal.tsum_prod', ENNReal.tsum_comm, ← lintegral_sq_enorm_eq_ofReal_norm_sq f]
  calc
    _ = ∑' j : Γ, ∫⁻ t, ‖V (f t) j‖ₑ ^ (2 : ℕ) ∂ownershipTimeMeasure r s := by
      apply tsum_congr
      intro j
      change (∑' i, ‖(ownershipTimeHaarBasis hrs).repr (ownershipTimeCoefficient V j f) i‖ₑ ^ (2 : ℕ)) = _
      rw [tsum_sq_coefficientL2, LinearIsometryEquiv.norm_map, ← lintegral_sq_enorm_eq_ofReal_norm_sq]
      apply lintegral_congr_ae
      filter_upwards [ownershipTimeCoefficient_ae V j f] with t ht
      rw [ht]
    _ = _ := by
      have hm (j : Γ) : AEMeasurable (fun t => ‖V (f t) j‖ₑ ^ (2 : ℕ)) (ownershipTimeMeasure r s) := by
        refine ((Lp.aestronglyMeasurable (ownershipTimeCoefficient V j f)).aemeasurable.enorm.pow_const (2 : ℕ)).congr ?_
        filter_upwards [ownershipTimeCoefficient_ae V j f] with t ht
        rw [ht]
      rw [← lintegral_tsum hm]
      apply lintegral_congr
      intro t
      rw [tsum_sq_coefficientL2, V.norm_map, ENNReal.ofReal_pow (norm_nonneg _) _, ofReal_norm]

abbrev OwnershipInteractionPacketIndex := OwnershipTimeHaarIndex × OwnershipSpatialSourceIndex

/-- The Parseval analysis of physical ownership tests, with one time label
    and a separate spatial packet and component label for each input. -/
noncomputable def ownershipInteractionPacketAnalysis {r s : ℝ} (hrs : r < s) :
    Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s) →ₗᵢ[ℂ] CoefficientL2 OwnershipInteractionPacketIndex :=
  analyzeOwnershipTime hrs physicalSourcePacketAnalysis

private noncomputable def timeTensorAtom {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {r s : ℝ} (v : H) (h : OwnershipTimeL2 r s) : Lp H 2 (ownershipTimeMeasure r s) :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).compLp h

private theorem timeTensorAtom_ae {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {r s : ℝ} (v : H) (h : OwnershipTimeL2 r s) :
    ⇑(timeTensorAtom v h) =ᶠ[ae (ownershipTimeMeasure r s)] fun t => h t • v :=
  (ContinuousLinearMap.toSpanSingleton ℂ v).coeFn_compLp h

noncomputable def physicalSourcePacketAtom (z : OwnershipSpatialSourceIndex) : PhysicalPeriodicSource := by
  classical
  exact physicalSourcePacketAnalysis.toContinuousLinearMap.adjoint (lp.single 2 z (1 : ℂ))

theorem physicalSourcePacketAnalysis_apply (f : PhysicalPeriodicSource) (z : OwnershipSpatialSourceIndex) :
    physicalSourcePacketAnalysis f z = ⟪physicalSourcePacketAtom z, f⟫_ℂ := by
  classical
  rw [physicalSourcePacketAtom, ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left,
    RCLike.inner_apply', map_one, one_mul]
  rfl

/-- The Fourier profile of one spatial packet with one velocity component. -/
noncomputable def ownershipInputPacketFourier (z : OwnershipInputPacketIndex) (i : WaveVector × Fin 3) : ℂ :=
  (starRingEnd ℂ) (analyzeFirstFactor spatialPacketAnalysis (lp.single 2 i (1 : ℂ)) z)

theorem ownershipInputPacketFourier_component (z : OwnershipInputPacketIndex) (i : WaveVector × Fin 3) :
    ownershipInputPacketFourier z i =
      if z.2 = i.2 then (starRingEnd ℂ) (spatialPacketAnalysis (lp.single 2 i.1 (1 : ℂ)) z.1) else 0 := by
  obtain ⟨k, a⟩ := i
  rw [ownershipInputPacketFourier, analyzeFirstFactor_single_apply]
  split_ifs <;> simp

theorem ownershipInputPacketFourier_gaussian (z : PeriodicDiscretePhase periodicDyadicGridSize)
    (a b : Fin 3) (k : WaveVector) :
    ownershipInputPacketFourier (Sum.inr z, a) (k, b) =
      if a = b then UnitAddTorus.mFourierCoeff (periodicDyadicDiscreteGaussianAtom z : PeriodicSignalL2) k else 0 := by
  classical
  rw [ownershipInputPacketFourier_component]
  by_cases h : a = b
  · rw [if_pos h, if_pos h]
    let A : PeriodicSignalL2 := periodicDyadicDiscreteGaussianAtom z
    let e : CoefficientL2 WaveVector := lp.single 2 k (1 : ℂ)
    let B : PeriodicSignalL2 ≃ₗᵢ[ℂ] CoefficientL2 WaveVector := UnitAddTorus.mFourierBasis.repr
    change (starRingEnd ℂ) (periodicDyadicDiscreteGaussianIsometry (meanZeroSignalOfCoefficients e) z) =
      UnitAddTorus.mFourierCoeff A k
    rw [periodicDyadicDiscreteGaussianIsometry_apply]
    change (starRingEnd ℂ) ⟪A, (meanZeroSignalOfCoefficients e : PeriodicSignalL2)⟫_ℂ = _
    have he : B (meanZeroSignalOfCoefficients e : PeriodicSignalL2) = meanZeroCoefficientPart e :=
      B.apply_symm_apply _
    have hzero : B A 0 = 0 := by
      rw [show B A 0 = UnitAddTorus.mFourierCoeff A 0 from UnitAddTorus.mFourierBasis_repr A 0]
      exact (mem_periodicMeanZero A).mp (periodicDyadicDiscreteGaussianAtom z).prop
    have hconstant : ⟪B A, lp.single 2 0 (e 0)⟫_ℂ = 0 := by
      rw [← inner_conj_symm, lp.inner_single_left, hzero, inner_zero_right, map_zero]
    rw [← B.inner_map_map, he]
    change (starRingEnd ℂ) ⟪B A, e - lp.single 2 0 (e 0)⟫_ℂ = _
    rw [inner_sub_right, hconstant, sub_zero, inner_conj_symm, lp.inner_single_left, RCLike.inner_apply',
      map_one, one_mul]
    exact UnitAddTorus.mFourierBasis_repr A k
  · simp only [if_neg h]

/-- The potential Fourier support of a labeled input packet. -/
noncomputable def ownershipInputPacketModes (z : OwnershipInputPacketIndex) : Finset WaveVector :=
  z.1.elim (fun _ => {0}) (fun j => periodicDyadicBandModes j.1)

theorem ownershipInputPacketFourier_eq_zero_of_notMem (z : OwnershipInputPacketIndex) (k : WaveVector)
    (i : Fin 3) (hk : k ∉ ownershipInputPacketModes z) :
    ownershipInputPacketFourier z (k, i) = 0 := by
  obtain ⟨z | z, j⟩ := z
  · have h0 : k ≠ 0 := by simpa [ownershipInputPacketModes] using hk
    rw [ownershipInputPacketFourier_component]
    by_cases h : j = i
    · rw [if_pos h]
      change (starRingEnd ℂ) (lp.single (E := fun _ : WaveVector => ℂ) 2 k 1 0) = 0
      rw [lp.single_apply_ne _ _ _ (Ne.symm h0), map_zero]
    · simp only [if_neg h]
  · rw [ownershipInputPacketFourier_gaussian]
    have hm : k ∉ periodicDyadicBandModes z.1 := hk
    by_cases h : j = i
    · rw [if_pos h]
      change UnitAddTorus.mFourierCoeff (⇑(_ • periodicBandedPacketAtom _ _ _ _ : PeriodicSignalL2)) k = 0
      rw [← periodicModeFunctional_apply, map_smul, periodicModeFunctional_apply, periodicBandedPacketAtom,
        mFourierCoeff_periodicFourierBand, if_neg hm, smul_zero]
    · simp only [if_neg h]

/-- The Fourier band of the complete finite family of selected input
    labels. -/
noncomputable def ownershipInputClusterModes (S : Finset OwnershipInputPacketIndex) : Finset WaveVector :=
  S.biUnion ownershipInputPacketModes

private noncomputable def physicalInputPacketFrequencyAtom (z : OwnershipInputPacketIndex) :
    CoefficientL2 (WaveVector × Fin 3) := by
  classical
  exact physicalInputPacketAnalysis.toContinuousLinearMap.adjoint (lp.single 2 z (1 : ℂ))

private theorem inner_physicalInputPacketFrequencyAtom (z : OwnershipInputPacketIndex)
    (a : CoefficientL2 (WaveVector × Fin 3)) :
    ⟪physicalInputPacketFrequencyAtom z, a⟫_ℂ = physicalInputPacketAnalysis a z := by
  classical
  rw [physicalInputPacketFrequencyAtom, ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left,
    RCLike.inner_apply', map_one, one_mul]
  rfl

private theorem physicalInputPacketFrequencyAtom_apply (z : OwnershipInputPacketIndex)
    (i : WaveVector × Fin 3) : physicalInputPacketFrequencyAtom z i = ownershipInputPacketFourier z i := by
  have h := inner_physicalInputPacketFrequencyAtom z (lp.single 2 i (1 : ℂ))
  have hz := congrArg (starRingEnd ℂ) h
  rw [inner_conj_symm, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul] at hz
  exact hz

/-- A weighted packet coefficient is the finite physical velocity pairing
    with its Fourier window multiplied by the gradient frequency. -/
theorem SolvesOn.physicalInputPacketCoefficient_eq_sum {T ν t : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (ht : t ∈ Ico 0 T) (z : OwnershipInputPacketIndex) (D : Finset WaveVector)
    (hD : ownershipInputPacketModes z ⊆ D) :
    hu.physicalInputPacketCoefficient t z =
      ∑ k ∈ D, ∑ i : Fin 3, (starRingEnd ℂ) ((frequencyMagnitude k : ℂ) *
        ownershipInputPacketFourier z (k, i)) * velocityFourierCoeff (fun x => u (x, t)) k i := by
  classical
  simp only [SolvesOn.physicalInputPacketCoefficient, dif_pos ht, ← inner_physicalInputPacketFrequencyAtom]
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := D ×ˢ (Finset.univ : Finset (Fin 3))), Finset.sum_product]
  · simp only [physicalInputPacketFrequencyAtom_apply, RCLike.inner_apply']
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro i _
    change _ * gradientAmplitude (fun x => u (x, t)) (k, i) = _
    simp only [gradientAmplitude, map_mul, Complex.conj_ofReal]
    ring
  · intro i hi
    have hk : i.1 ∉ D := by simpa using hi
    rw [physicalInputPacketFrequencyAtom_apply, ownershipInputPacketFourier_eq_zero_of_notMem z i.1 i.2
      (fun h => hk (hD h)), inner_zero_left]

/-- Synthesis from the input labels retained by the whole bundle. -/
noncomputable def ownershipInputPacketSynthesis (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (k : WaveVector) : ComplexVelocity :=
  fun i => ∑ z ∈ S, a z * ownershipInputPacketFourier z (k, i)

theorem ownershipInputPacketSynthesis_eq_zero_of_notMem (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) {k : WaveVector} (hk : k ∉ ownershipInputClusterModes S) :
    ownershipInputPacketSynthesis S a k = 0 := by
  funext i
  apply Finset.sum_eq_zero
  intro z hz
  rw [ownershipInputPacketFourier_eq_zero_of_notMem z k i (fun h => hk (Finset.mem_biUnion.mpr ⟨z, hz, h⟩)), mul_zero]

theorem sum_sq_ownershipInputPacketSynthesis_le (S : Finset OwnershipInputPacketIndex)
    (a : OwnershipInputPacketIndex → ℂ) (D : Finset WaveVector) :
    (∑ k ∈ D, ∑ i : Fin 3, ‖ownershipInputPacketSynthesis S a k i‖ ^ 2) ≤ ∑ z ∈ S, ‖a z‖ ^ 2 := by
  classical
  let b : CoefficientL2 OwnershipInputPacketIndex := ∑ z ∈ S, lp.single 2 z (a z)
  let R := physicalInputPacketAnalysis.toContinuousLinearMap.adjoint
  have hnorm : ‖R‖ ≤ 1 := by
    dsimp only [R]
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact physicalInputPacketAnalysis.norm_toContinuousLinearMap_le
  have hcoef (k : WaveVector) (i : Fin 3) : R b (k, i) = ownershipInputPacketSynthesis S a k i := by
    dsimp only [b]
    rw [map_sum, lp.coeFn_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro z _
    have he : lp.single (E := fun _ => ℂ) 2 z (a z) = a z • lp.single 2 z (1 : ℂ) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [he, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    exact congrArg (fun c : ℂ => a z * c) (physicalInputPacketFrequencyAtom_apply z (k, i))
  have hsum : Summable (fun i => ‖R b i‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp (R b))
  calc
    _ = ∑ i ∈ D ×ˢ (Finset.univ : Finset (Fin 3)), ‖R b i‖ ^ 2 := by
      rw [Finset.sum_product]
      simp only [hcoef]
    _ ≤ ∑' i, ‖R b i‖ ^ 2 := hsum.sum_le_tsum _ (fun _ _ => sq_nonneg _)
    _ = ‖R b‖ ^ 2 := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using (lp.norm_rpow_eq_tsum (by norm_num) (R b)).symm
    _ ≤ ‖b‖ ^ 2 := by
      refine pow_le_pow_left₀ (norm_nonneg _) ((R.le_opNorm b).trans ?_) 2
      exact (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)).trans_eq (one_mul _)
    _ = _ := by
      simpa only [b, ENNReal.toReal_ofNat, Real.rpow_two] using
        (lp.norm_sum_single (by norm_num : 0 < (2 : ℝ≥0∞).toReal) a S)

/-- On the physical lattice the spatial source atom is the product of its
    two independent input packet profiles. -/
theorem physicalSourcePacketAtom_fourier (z : OwnershipSpatialSourceIndex) (i : PeriodicSourceIndex) :
    physicalSourcePacketAtom z i = ownershipInputPacketFourier z.1 i.1 * ownershipInputPacketFourier z.2 i.2 := by
  classical
  obtain ⟨i, j⟩ := i
  rw [← physicalPeriodicSourceBasis_repr, HilbertBasis.repr_apply_apply, ← inner_conj_symm,
    ← physicalSourcePacketAnalysis_apply]
  change (starRingEnd ℂ)
    (analyzeTwoFactors (analyzeFirstFactor spatialPacketAnalysis) (analyzeFirstFactor spatialPacketAnalysis)
      (physicalPeriodicSourceBasis.repr (physicalPeriodicSourceBasis (i, j))) z) = _
  rw [HilbertBasis.repr_self, analyzeTwoFactors_single_apply, map_mul]
  rfl

/-- Synthesis of a time label times the two-input spatial packet. -/
noncomputable def ownershipInteractionPacketAtom {r s : ℝ}
    (z : OwnershipInteractionPacketIndex) : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s) :=
  timeTensorAtom (physicalSourcePacketAtom z.2) (ownershipTimeHaar r s z.1)

theorem ownershipInteractionPacketAtom_ae {r s : ℝ} (z : OwnershipInteractionPacketIndex) :
    ⇑(ownershipInteractionPacketAtom (r := r) (s := s) z) =ᶠ[ae (ownershipTimeMeasure r s)]
      fun t => ownershipTimeHaar r s z.1 t • physicalSourcePacketAtom z.2 :=
  timeTensorAtom_ae _ _

/-- Each interaction packet has a Haar time factor and exactly the two
    labeled input packet factors in physical Fourier coordinates. -/
theorem ownershipInteractionPacketAtom_fourier_ae {r s : ℝ} (z : OwnershipInteractionPacketIndex)
    (i : PeriodicSourceIndex) :
    (fun t => ownershipInteractionPacketAtom (r := r) (s := s) z t i) =ᶠ[ae (ownershipTimeMeasure r s)]
      fun t => ownershipTimeHaar r s z.1 t *
        (ownershipInputPacketFourier z.2.1 i.1 * ownershipInputPacketFourier z.2.2 i.2) := by
  filter_upwards [ownershipInteractionPacketAtom_ae (r := r) (s := s) z] with t ht
  rw [ht, ← physicalPeriodicSourceBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    physicalPeriodicSourceBasis_repr, physicalSourcePacketAtom_fourier]

theorem ownershipInteractionPacketAnalysis_apply {r s : ℝ} (hrs : r < s)
    (f : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (z : OwnershipInteractionPacketIndex) :
    ownershipInteractionPacketAnalysis hrs f z = ⟪ownershipInteractionPacketAtom z, f⟫_ℂ := by
  change (ownershipTimeHaarBasis hrs).repr (ownershipTimeCoefficient physicalSourcePacketAnalysis z.2 f) z.1 = _
  rw [HilbertBasis.repr_apply_apply, coe_ownershipTimeHaarBasis, L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ownershipTimeCoefficient_ae physicalSourcePacketAnalysis z.2 f,
    ownershipInteractionPacketAtom_ae (r := r) (s := s) z] with t ht ha
  rw [ht, physicalSourcePacketAnalysis_apply, ha, inner_smul_left, RCLike.inner_apply']

theorem sum_selected_ownership_analysis_sq_le_spatial {r s : ℝ} (hrs : r < s)
    (f : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s))
    (K : Finset OwnershipInteractionPacketIndex) (S : Finset OwnershipSpatialSourceIndex)
    (hS : ∀ z ∈ K, z.2 ∈ S) :
    ∑ z ∈ K, ‖ownershipInteractionPacketAnalysis hrs f z‖ ^ 2 ≤
      ∫ t, ∑ j ∈ S, ‖physicalSourcePacketAnalysis (f t) j‖ ^ 2 ∂ownershipTimeMeasure r s := by
  classical
  let P := K.image Prod.fst
  let V := ownershipInteractionPacketAnalysis hrs
  let F (j : OwnershipSpatialSourceIndex) := ownershipTimeCoefficient physicalSourcePacketAnalysis j f
  have hnorm (j : OwnershipSpatialSourceIndex) :
      ‖F j‖ ^ 2 = ∫ t, ‖physicalSourcePacketAnalysis (f t) j‖ ^ 2 ∂ownershipTimeMeasure r s := by
    rw [← integral_sq_norm_eq_norm_sq]
    apply integral_congr_ae
    filter_upwards [ownershipTimeCoefficient_ae physicalSourcePacketAnalysis j f] with t ht
    rw [show F j t = _ from ht]
  have hInt (j : OwnershipSpatialSourceIndex) :
      Integrable (fun t => ‖physicalSourcePacketAnalysis (f t) j‖ ^ 2) (ownershipTimeMeasure r s) := by
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (F j))).mp (Lp.memLp (F j))).congr ?_
    filter_upwards [ownershipTimeCoefficient_ae physicalSourcePacketAnalysis j f] with t ht
    rw [show F j t = _ from ht]
  have hslice (j : OwnershipSpatialSourceIndex) : ∑ h ∈ P, ‖V f (h, j)‖ ^ 2 ≤ ‖F j‖ ^ 2 := by
    let b := (ownershipTimeHaarBasis hrs).repr (F j)
    have hsum : Summable (fun h => ‖b h‖ ^ 2) := by
      simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
        (memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mp (lp.memℓp b)
    change ∑ h ∈ P, ‖b h‖ ^ 2 ≤ ‖F j‖ ^ 2
    refine (hsum.sum_le_tsum P (fun _ _ => sq_nonneg _)).trans_eq ?_
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, b, LinearIsometryEquiv.norm_map] using
      (lp.norm_rpow_eq_tsum (by norm_num) b).symm
  calc
    ∑ z ∈ K, ‖V f z‖ ^ 2 ≤ ∑ z ∈ P ×ˢ S, ‖V f z‖ ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · exact fun z hz => Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hz, hS z hz⟩
      · exact fun _ _ _ => sq_nonneg _
    _ = ∑ j ∈ S, ∑ h ∈ P, ‖V f (h, j)‖ ^ 2 := by rw [Finset.sum_product, Finset.sum_comm]
    _ ≤ ∑ j ∈ S, ‖F j‖ ^ 2 := Finset.sum_le_sum fun j _ => hslice j
    _ = _ := by rw [integral_finset_sum _ (fun j _ => hInt j)]; exact Finset.sum_congr rfl fun j _ => hnorm j

/-- A finite spatial packet list controls the discarded charge on any
    ownership interval, uniformly over its Haar time labels. -/
theorem exists_finite_ownership_packet_spatial_tail (D : Finset PeriodicSourceIndex) {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {r s : ℝ} (hrs : r < s)
      (f : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ D, physicalPeriodicSourceBasis.repr (f t) z = 0) →
      ∀ P : Finset OwnershipInteractionPacketIndex, (∀ z ∈ P, z.2 ∉ J) →
        (∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hrs f z‖ ^ 2) ≤ ε ^ 2 * ‖f‖ ^ 2 := by
  classical
  obtain ⟨J, hJ⟩ := exists_finite_physical_source_packet_tail D hε
  refine ⟨J, ?_⟩
  intro r s hrs f hf P hP
  let S := P.image Prod.snd
  have hSJ : Disjoint S J := Finset.disjoint_left.mpr fun z hz hzJ => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact hP x hx hzJ
  let μ := ownershipTimeMeasure r s
  let work (t : ℝ) := ∑ j ∈ S, ‖physicalSourcePacketAnalysis (f t) j‖ ^ 2
  have hworkj (j : OwnershipSpatialSourceIndex) : Integrable
      (fun t => ‖physicalSourcePacketAnalysis (f t) j‖ ^ 2) μ := by
    let F := ownershipTimeCoefficient physicalSourcePacketAnalysis j f
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable F)).mp (Lp.memLp F)).congr ?_
    filter_upwards [ownershipTimeCoefficient_ae physicalSourcePacketAnalysis j f] with t ht
    rw [show F t = _ from ht]
  have hwork : Integrable work μ := integrable_finset_sum _ (fun j _ => hworkj j)
  have hnorm : Integrable (fun t => ‖f t‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  calc
    _ ≤ ∫ t, work t ∂μ := sum_selected_ownership_analysis_sq_le_spatial hrs f P S (fun z hz => Finset.mem_image_of_mem _ hz)
    _ ≤ ∫ t, ε ^ 2 * ‖f t‖ ^ 2 ∂μ := by
      apply integral_mono_ae hwork (hnorm.const_mul _)
      exact hf.mono fun t ht => hJ (f t) ht S hSJ
    _ = _ := by rw [integral_const_mul, integral_sq_norm_eq_norm_sq]

private theorem norm_sq_sum_packet_pairing_le {ι : Type*} (P : Finset ι) (g f : CoefficientL2 ι) :
    ‖∑ z ∈ P, ⟪g z, f z⟫_ℂ‖ ^ 2 ≤ (∑ z ∈ P, ‖g z‖ ^ 2) * ∑ z ∈ P, ‖f z‖ ^ 2 := by
  calc
    _ ≤ (∑ z ∈ P, ‖g z‖ * ‖f z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => norm_inner_le_norm _ _)) 2
    _ ≤ _ := Finset.sum_mul_sq_le_sq_mul_sq P (fun z => ‖g z‖) (fun z => ‖f z‖)

/-- Bound a spacetime pairing by the spatial coefficient power on the
    retained list and the uniform bound on its discarded tail. -/
theorem norm_inner_le_of_ownership_spatial_mass {r s A B : ℝ} (hrs : r < s)
    (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (J : Finset OwnershipSpatialSourceIndex)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hkeep : (∫ t, ∑ j ∈ J, ‖physicalSourcePacketAnalysis (G t) j‖ ^ 2 ∂ownershipTimeMeasure r s) ≤ A ^ 2)
    (htail : ∀ Q : Finset OwnershipInteractionPacketIndex, (∀ z ∈ Q, z.2 ∉ J) →
      (∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2) ≤ B ^ 2) :
    ‖⟪G, F⟫_ℂ‖ ≤ (A + B) * ‖F‖ := by
  classical
  let V := ownershipInteractionPacketAnalysis hrs
  let c (z : OwnershipInteractionPacketIndex) := ⟪V G z, V F z⟫_ℂ
  have hs : HasSum c ⟪G, F⟫_ℂ := by
    rw [← V.inner_map_map G F, lp.inner_eq_tsum]
    exact (lp.summable_inner (V G) (V F)).hasSum
  have hbound (P : Finset OwnershipInteractionPacketIndex) {M : ℝ} (hM : 0 ≤ M)
      (hP : ∑ z ∈ P, ‖V G z‖ ^ 2 ≤ M ^ 2) : ‖∑ z ∈ P, c z‖ ≤ M * ‖F‖ := by
    have hF := hasSum_sq_coefficientL2 (V F)
    have hsumF : ∑ z ∈ P, ‖V F z‖ ^ 2 ≤ ‖F‖ ^ 2 :=
      ((hF.summable.sum_le_tsum P (fun _ _ => sq_nonneg _)).trans_eq hF.tsum_eq).trans_eq
        (congrArg (fun x : ℝ => x ^ 2) (V.norm_map F))
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ z ∈ P, ‖V G z‖ ^ 2) * ∑ z ∈ P, ‖V F z‖ ^ 2 := norm_sq_sum_packet_pairing_le P (V G) (V F)
      _ ≤ M ^ 2 * ‖F‖ ^ 2 := mul_le_mul hP hsumF (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  apply le_of_tendsto' hs.norm
  intro P
  let P₁ := P.filter (fun z => z.2 ∈ J)
  let P₂ := P.filter (fun z => z.2 ∉ J)
  have h₁ : ∀ z ∈ P₁, z.2 ∈ J := fun _ hz => (Finset.mem_filter.mp hz).2
  have h₂ : ∀ z ∈ P₂, z.2 ∉ J := fun _ hz => (Finset.mem_filter.mp hz).2
  calc
    ‖∑ z ∈ P, c z‖ = ‖(∑ z ∈ P₁, c z) + ∑ z ∈ P₂, c z‖ :=
      congrArg norm (Finset.sum_filter_add_sum_filter_not P (fun z => z.2 ∈ J) c).symm
    _ ≤ ‖∑ z ∈ P₁, c z‖ + ‖∑ z ∈ P₂, c z‖ := norm_add_le _ _
    _ ≤ A * ‖F‖ + B * ‖F‖ := add_le_add
      (hbound P₁ hA ((sum_selected_ownership_analysis_sq_le_spatial hrs G P₁ J h₁).trans hkeep))
      (hbound P₂ hB (htail P₂ h₂))
    _ = _ := by rw [add_mul]

/-- A common finite spatial list controls the pairing when its retained
    coefficients are uniformly small throughout the ownership interval. -/
theorem exists_ownership_spatial_pairing_bound (D : Finset PeriodicSourceIndex) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {r s M : ℝ}, r < s → 0 ≤ M →
      ∀ (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∈ J, ‖physicalSourcePacketAnalysis (G t) z‖ ≤ M) →
      ‖⟪G, F⟫_ℂ‖ ≤ (Real.sqrt ((J.card : ℝ) * (s - r)) * M + ε * ‖G‖) * ‖F‖ := by
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_tail D hε
  refine ⟨J, ?_⟩
  intro r s M hrs hM G F hsupp hsmall
  let μ := ownershipTimeMeasure r s
  let A := Real.sqrt ((J.card : ℝ) * (s - r)) * M
  have hInt (j : OwnershipSpatialSourceIndex) :
      Integrable (fun t => ‖physicalSourcePacketAnalysis (G t) j‖ ^ 2) μ := by
    let g := ownershipTimeCoefficient physicalSourcePacketAnalysis j G
    refine ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).congr ?_
    filter_upwards [ownershipTimeCoefficient_ae physicalSourcePacketAnalysis j G] with t ht
    rw [show g t = _ from ht]
  have hμ : μ.real univ = s - r := by
    change (volume.restrict (Ioc r s)).real univ = _
    rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hrs.le)]
  have hkeep : (∫ t, ∑ j ∈ J, ‖physicalSourcePacketAnalysis (G t) j‖ ^ 2 ∂μ) ≤ A ^ 2 := by
    calc
      _ ≤ ∫ _ : ℝ, (J.card : ℝ) * M ^ 2 ∂μ := by
        apply integral_mono_ae (integrable_finset_sum _ fun j _ => hInt j) (integrable_const _)
        filter_upwards [hsmall] with t ht
        calc
          _ ≤ ∑ _ ∈ J, M ^ 2 := Finset.sum_le_sum fun z hz => pow_le_pow_left₀ (norm_nonneg _) (ht z hz) 2
          _ = _ := by simp [nsmul_eq_mul]
      _ = A ^ 2 := by
        dsimp only [A]
        rw [integral_const, hμ, smul_eq_mul, mul_pow,
          Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hrs.le))]
        ring
  exact norm_inner_le_of_ownership_spatial_mass hrs G F J (by positivity) (by positivity) hkeep
    (fun Q hQ => by simpa only [mul_pow] using hJ hrs G hsupp Q hQ)

set_option maxHeartbeats 700000 in
/-- The packet list can discard another region whose coefficient power
    fits the error budget along with the Fourier tail. -/
theorem exists_finite_ownership_packet_spatial_registry_of_small_excluded_power (D : Finset PeriodicSourceIndex)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {r s b : ℝ} (hrs : r < s)
      (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      ∀ (A : Set OwnershipSpatialSourceIndex) (η : ℝ), 0 ≤ η →
      (∀ Q : Finset OwnershipInteractionPacketIndex, (∀ z ∈ Q, z.2 ∉ A) →
        (∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2) ≤ η ^ 2) →
      0 < b → b ≤ ‖⟪G, F⟫_ℂ‖ → ε * ‖G‖ * ‖F‖ + η * ‖F‖ ≤ b / 4 →
      ∃ P : Finset OwnershipInteractionPacketIndex, (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∈ A) ∧
        (b / 2) ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hrs F z‖ ^ 2 := by
  classical
  obtain ⟨J, hJ⟩ := exists_finite_ownership_packet_spatial_tail D hε
  refine ⟨J, ?_⟩
  intro r s b hrs G F hsupp A η hη hA hb hcharge herror
  let V := ownershipInteractionPacketAnalysis hrs
  let g := V G
  let f := V F
  let c (z : OwnershipInteractionPacketIndex) := ⟪g z, f z⟫_ℂ
  have hsum : HasSum c ⟪G, F⟫_ℂ := by
    rw [← V.inner_map_map G F, lp.inner_eq_tsum]
    exact (lp.summable_inner g f).hasSum
  have ht : 3 * b / 4 < ‖⟪G, F⟫_ℂ‖ := (by linarith only [hb] : 3 * b / 4 < b).trans_le hcharge
  obtain ⟨K, hK⟩ := ((tendsto_order.mp hsum.norm).1 _ ht).exists
  let P := K.filter (fun z => z.2 ∈ J ∧ z.2 ∈ A)
  let R := K.filter (fun z => z.2 ∈ J ∧ z.2 ∉ A)
  let Q := K.filter (fun z => z.2 ∉ J)
  have hsplit : (∑ z ∈ P, c z) + (∑ z ∈ R, c z) + (∑ z ∈ Q, c z) = ∑ z ∈ K, c z := by
    have hkeep := Finset.sum_filter_add_sum_filter_not (K.filter (fun z => z.2 ∈ J)) (fun z => z.2 ∈ A) c
    have hP : (K.filter (fun z => z.2 ∈ J)).filter (fun z => z.2 ∈ A) = P := by
      ext z; simp [P, and_assoc]
    have hR : (K.filter (fun z => z.2 ∈ J)).filter (fun z => z.2 ∉ A) = R := by
      ext z; simp [R, and_assoc]
    rw [hP, hR] at hkeep
    rw [hkeep]
    exact Finset.sum_filter_add_sum_filter_not K (fun z => z.2 ∈ J) c
  have henergy (x : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s))
      (S : Finset OwnershipInteractionPacketIndex) : ∑ z ∈ S, ‖V x z‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hx := hasSum_sq_coefficientL2 (V x)
    exact ((hx.summable.sum_le_tsum S (fun _ _ => sq_nonneg _)).trans_eq hx.tsum_eq).trans_eq
      (congrArg (fun t : ℝ => t ^ 2) (V.norm_map x))
  have htailG : (∑ z ∈ Q, ‖g z‖ ^ 2) ≤ ε ^ 2 * ‖G‖ ^ 2 :=
    hJ hrs G hsupp Q (fun _ hz => (Finset.mem_filter.mp hz).2)
  have htail : ‖∑ z ∈ Q, c z‖ ≤ ε * ‖G‖ * ‖F‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ z ∈ Q, ‖g z‖ ^ 2) * ∑ z ∈ Q, ‖f z‖ ^ 2 := norm_sq_sum_packet_pairing_le Q g f
      _ ≤ (ε ^ 2 * ‖G‖ ^ 2) * ‖F‖ ^ 2 :=
        mul_le_mul htailG (henergy F Q) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
      _ = _ := by ring
  have hretained : ‖∑ z ∈ R, c z‖ ≤ η * ‖F‖ := by
    have hR : (∑ z ∈ R, ‖g z‖ ^ 2) ≤ η ^ 2 := hA R (fun z hz => (Finset.mem_filter.mp hz).2.2)
    apply le_of_sq_le_sq _ (by positivity)
    calc
      _ ≤ (∑ z ∈ R, ‖g z‖ ^ 2) * ∑ z ∈ R, ‖f z‖ ^ 2 := norm_sq_sum_packet_pairing_le R g f
      _ ≤ η ^ 2 * ‖F‖ ^ 2 := mul_le_mul hR (henergy F R) (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [mul_pow]
  have hkeep : b / 2 ≤ ‖∑ z ∈ P, c z‖ := by
    have hupper : ‖∑ z ∈ K, c z‖ ≤ ‖∑ z ∈ P, c z‖ + b / 4 := by
      calc
        _ = ‖(∑ z ∈ P, c z) + (∑ z ∈ R, c z) + ∑ z ∈ Q, c z‖ := congrArg norm hsplit.symm
        _ ≤ ‖∑ z ∈ P, c z‖ + η * ‖F‖ + ε * ‖G‖ * ‖F‖ :=
          (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hretained)) htail)
        _ ≤ _ := by linarith only [herror]
    linarith only [hK, hupper]
  refine ⟨P, fun _ hz => (Finset.mem_filter.mp hz).2, ?_⟩
  calc
    _ ≤ ‖∑ z ∈ P, c z‖ ^ 2 := pow_le_pow_left₀ (by positivity) hkeep 2
    _ ≤ (∑ z ∈ P, ‖g z‖ ^ 2) * ∑ z ∈ P, ‖f z‖ ^ 2 := norm_sq_sum_packet_pairing_le P g f
    _ ≤ _ := mul_le_mul_of_nonneg_right (henergy G P) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- A Fourier-supported charged test retains packet charge on a finite
    spatial list chosen before the interval, test, and measured source.
    Spatial coordinates on which the test vanishes can also be removed. -/
theorem exists_finite_ownership_packet_spatial_registry (D : Finset PeriodicSourceIndex)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ J : Finset OwnershipSpatialSourceIndex, ∀ {r s b : ℝ} (hrs : r < s)
      (G F : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)),
      (∀ᵐ t ∂ownershipTimeMeasure r s, ∀ z ∉ D, physicalPeriodicSourceBasis.repr (G t) z = 0) →
      ∀ A : Set OwnershipSpatialSourceIndex,
      (∀ z : OwnershipInteractionPacketIndex, z.2 ∉ A → ownershipInteractionPacketAnalysis hrs G z = 0) →
      0 < b → b ≤ ‖⟪G, F⟫_ℂ‖ → ε * ‖G‖ * ‖F‖ ≤ b / 4 →
      ∃ P : Finset OwnershipInteractionPacketIndex, (∀ z ∈ P, z.2 ∈ J ∧ z.2 ∈ A) ∧
        (b / 2) ^ 2 ≤ ‖G‖ ^ 2 * ∑ z ∈ P, ‖ownershipInteractionPacketAnalysis hrs F z‖ ^ 2 := by
  obtain ⟨J, h⟩ := exists_finite_ownership_packet_spatial_registry_of_small_excluded_power D hε
  refine ⟨J, ?_⟩
  intro r s b hrs G F hsupport A hA hb hcharge herror
  refine h hrs G F hsupport A 0 le_rfl (fun Q hQ => ?_) hb hcharge (by simpa using herror)
  rw [show (∑ z ∈ Q, ‖ownershipInteractionPacketAnalysis hrs G z‖ ^ 2) = 0 from
    Finset.sum_eq_zero fun z hz => by simp [hA z (hQ z hz)]]
  positivity

/-- On any measurable part of the ownership interval the entire selected
    charge is bounded by the product of the two input cluster powers. -/
theorem SolvesOn.sum_ownership_packet_charge_sq_on_le_input_powers {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (K : Finset OwnershipInteractionPacketIndex)
    (S₀ S₁ : Finset OwnershipInputPacketIndex) (hS : ∀ z ∈ K, z.2.1 ∈ S₀ ∧ z.2.2 ∈ S₁)
    (E : Set ℝ) (hE : MeasurableSet E) (hEI : E ⊆ Ioc r s) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    (∑ z ∈ K, ‖∫ t in E, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2) ≤
      ∫ t in E, hu.ownershipInputClusterPower S₀ t * hu.ownershipInputClusterPower S₁ t := by
  classical
  intro F
  let μ := ownershipTimeMeasure r s
  have hF : MemLp F 2 μ := hu.memLp_physicalPeriodicSource hr hs
  let f := (hF.indicator hE).toLp (E.indicator F)
  have hf : ⇑f =ᶠ[ae μ] E.indicator F := (hF.indicator hE).coeFn_toLp
  have hcoef (z : OwnershipInteractionPacketIndex) :
      ownershipInteractionPacketAnalysis hrs f z =
        ∫ t in E, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ := by
    rw [ownershipInteractionPacketAnalysis_apply hrs f z, L2.inner_def]
    let g (t : ℝ) := ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ
    calc
      _ = ∫ t, E.indicator g t ∂μ := by
        apply integral_congr_ae
        filter_upwards [hf] with t ht
        rw [ht]
        by_cases h : t ∈ E <;> simp [g, h]
      _ = _ := by rw [integral_indicator hE, Measure.restrict_restrict_of_subset hEI]
  simp only [← hcoef]
  refine (sum_selected_ownership_analysis_sq_le_spatial hrs f K (S₀ ×ˢ S₁)
    (fun j hj => Finset.mem_product.mpr (hS j hj))).trans_eq ?_
  calc
    _ = ∫ t, E.indicator (fun t => hu.ownershipInputClusterPower S₀ t * hu.ownershipInputClusterPower S₁ t) t ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf] with t ht
      rw [ht]
      by_cases h : t ∈ E
      · simp only [indicator_of_mem h, F, hu.physicalSourcePacketAnalysis_eq_mul, norm_mul, mul_pow,
          Finset.sum_product, SolvesOn.ownershipInputClusterPower]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
      · simp only [indicator_of_notMem h, map_zero]
        change (∑ _ ∈ S₀ ×ˢ S₁, ‖(0 : ℂ)‖ ^ 2) = 0
        simp
    _ = _ := by rw [integral_indicator hE, Measure.restrict_restrict_of_subset hEI]

/-- A single cluster that contains both inputs pays the squared power in
    the same charge bound. -/
theorem SolvesOn.sum_ownership_packet_charge_sq_on_le_cluster_power {T ν r s : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T) (K : Finset OwnershipInteractionPacketIndex)
    (S : Finset OwnershipInputPacketIndex) (hS : ∀ z ∈ K, z.2.1 ∈ S ∧ z.2.2 ∈ S)
    (E : Set ℝ) (hE : MeasurableSet E) (hEI : E ⊆ Ioc r s) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    (∑ z ∈ K, ‖∫ t in E, ⟪ownershipInteractionPacketAtom (r := r) (s := s) z t, F t⟫_ℂ‖ ^ 2) ≤
      ∫ t in E, (hu.ownershipInputClusterPower S t) ^ 2 := by
  simpa only [pow_two] using hu.sum_ownership_packet_charge_sq_on_le_input_powers hr hrs hs K S S hS E hE hEI

private theorem ownershipInteractionPacketAnalysis_adjoint_single {r s : ℝ} (hrs : r < s)
    (z : OwnershipInteractionPacketIndex) [DecidableEq OwnershipInteractionPacketIndex] :
    (ownershipInteractionPacketAnalysis hrs).toContinuousLinearMap.adjoint (lp.single 2 z (1 : ℂ)) =
      ownershipInteractionPacketAtom z := by
  let a := (ownershipInteractionPacketAnalysis hrs).toContinuousLinearMap.adjoint (lp.single 2 z (1 : ℂ))
  let b := ownershipInteractionPacketAtom (r := r) (s := s) z
  have he (f : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) : ⟪a, f⟫_ℂ = ⟪b, f⟫_ℂ := by
    dsimp only [a, b]
    rw [ContinuousLinearMap.adjoint_inner_left, lp.inner_single_left, RCLike.inner_apply', map_one, one_mul]
    exact ownershipInteractionPacketAnalysis_apply hrs f z
  have hz : ⟪a - b, a - b⟫_ℂ = 0 := by rw [inner_sub_left, he, sub_self]
  exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hz)

/-- A calibrated test on a physical ownership interval yields a finite
    bundle of charged interaction packets for the actual Navier–Stokes
    source. -/
theorem SolvesOn.exists_finite_ownership_interaction_packet_charge {T ν r s C : ℝ}
    {u₀ : Space → Space} {u : Velocity} {p : Pressure} (hu : SolvesOn (before T) ν u₀ u p)
    (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure r s)) (hG : ‖G‖ = C) :
    let F := normalizedFourierSourceAt hu zero_lt_one 0
    let I := Ioc r s
    0 < ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ →
    ∃ J : Finset OwnershipInteractionPacketIndex, ‖∫ t in I, ⟪G t, F t⟫_ℂ‖ ^ 2 / 2 ≤
      ∑ z ∈ J, ‖∫ t in I, ⟪((C : ℂ) • ownershipInteractionPacketAtom (r := r) (s := s) z) t, F t⟫_ℂ‖ ^ 2 := by
  classical
  intro F I hcharge
  obtain ⟨J, hJ⟩ := hu.exists_finite_frame_charge_of_ownership_test hr hs (ownershipInteractionPacketAnalysis hrs)
    G hG hcharge
  exact ⟨J, by simpa only [ownershipInteractionPacketAnalysis_adjoint_single hrs] using hJ⟩

end NavierStokes
