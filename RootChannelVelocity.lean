import RootChannelEnergy
import AffineFourierDissipation
import AffineSobolevLocalization

/-!
# Root-chart velocity and dissipation

The finite saturated packet mask acts on each velocity component. The
Fourier transform commutes with the coordinate projections, so the
weighted scalar estimates sum to the full Euclidean gradient estimate.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

theorem ae_fourier_vectorL2Coordinates (u : AffinePacketVectorL2) (i : Fin 3) :
    ((𝓕 ((vectorL2Coordinates volume) u i) : Signal) : V → ℂ) =ᵐ[volume] fun ξ => ((𝓕 u) ξ).ofLp i := by
  let P : C³ →L[ℂ] ℂ := EuclideanSpace.proj i
  change ((𝓕 (P.compLpL 2 (volume : Measure V) u) : Signal) : V → ℂ) =ᵐ[volume] _
  rw [fourier_compLpL P u]
  exact P.coeFn_compLpL (𝓕 u)

/-- Assemble the three masked components in the velocity `L²` space. -/
noncomputable def finiteRootVelocity {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : AffinePacketVectorL2) : AffinePacketVectorL2 :=
  (vectorL2Coordinates volume).symm (WithLp.toLp 2 fun i =>
    finiteRootChannel S p hp hb ψ hψ a ha hab ((vectorL2Coordinates volume) u i))

/-- The coherent packet coefficients of a band of the root velocity. -/
noncomputable def rootVelocityPacketAnalysis (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (u : AffinePacketVectorL2) : Lp C³ 2 phaseVolume :=
  (vectorL2Coordinates phaseVolume).symm (WithLp.toLp 2 fun i =>
    shortTimeFourierIsometry ψ hψ (rootFourierBand p hp hb ((vectorL2Coordinates volume) u i)))

private theorem ae_rootFourierBand_coordinate (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (u : AffinePacketVectorL2) (i : Fin 3) :
    ((𝓕 (rootFourierBand p hp hb ((vectorL2Coordinates volume) u i)) : Signal) : V → ℂ) =ᵐ[volume]
      fun ξ => ((p ξ : ℂ) • (𝓕 u) ξ).ofLp i := by
  filter_upwards [ae_fourier_rootFourierBand hp hb ((vectorL2Coordinates volume) u i),
    ae_fourier_vectorL2Coordinates u i] with ξ hξ hi
  exact hξ.trans (congrArg ((p ξ : ℂ) * ·) hi)

/-- The vector multiplier has exactly the sum of the three scalar band energies. -/
theorem integral_sq_norm_rootFourierMultiplier (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (u : AffinePacketVectorL2) :
    let put (ξ : V) := (p ξ : ℂ) • (𝓕 u) ξ
    MemLp put 2 volume ∧
      (∫ ξ, ‖put ξ‖ ^ 2) = ∑ i : Fin 3, ‖rootFourierBand p hp hb ((vectorL2Coordinates volume) u i)‖ ^ 2 := by
  intro put
  let g (i : Fin 3) : Signal := 𝓕 (rootFourierBand p hp hb ((vectorL2Coordinates volume) u i))
  have hFourier (i : Fin 3) : (g i : V → ℂ) =ᵐ[volume] fun ξ => (put ξ).ofLp i :=
    ae_rootFourierBand_coordinate p hp hb u i
  have hInt (i : Fin 3) : Integrable (fun ξ => ‖g i ξ‖ ^ 2) (volume : Measure V) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (g i))).mp (Lp.memLp (g i))
  refine ⟨memLp_piLp_iff.mpr fun i => (Lp.memLp (g i)).ae_eq (hFourier i), ?_⟩
  calc
    _ = ∫ ξ, ∑ i, ‖g i ξ‖ ^ 2 := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr hFourier] with ξ hξ
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hξ i).symm
    _ = ∑ i, ‖g i‖ ^ 2 := by
      simp only [integral_finset_sum Finset.univ (fun i _ => hInt i), integral_sq_norm_lp_eq]
    _ = _ := Finset.sum_congr rfl fun i _ => by
      change ‖(𝓕 (rootFourierBand p hp hb ((vectorL2Coordinates volume) u i)) : Signal)‖ ^ 2 = _
      rw [Lp.norm_fourier_eq]

/-- The full phase mass of the actual root analyser is exactly the mass
    after applying its fixed Fourier multiplier. -/
theorem norm_sq_rootVelocityPacketAnalysis_eq_fourier
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (u : AffinePacketVectorL2) :
    ‖rootVelocityPacketAnalysis p hp hb ψ hψ u‖ ^ 2 =
      ∫ ξ, ‖(p ξ : ℂ) • (𝓕 u) ξ‖ ^ 2 := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) (volume : Measure V)
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let v (i : Fin 3) := rootFourierBand p hp hb (C u i)
  calc
    _ = ‖T.symm (WithLp.toLp 2 fun i => shortTimeFourierIsometry ψ hψ (v i))‖ ^ 2 := rfl
    _ = ∑ i, ‖v i‖ ^ 2 := by
      rw [T.symm.norm_map, PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_congr rfl fun i _ => by
        change ‖shortTimeFourierIsometry ψ hψ (v i)‖ ^ 2 = ‖v i‖ ^ 2
        rw [(shortTimeFourierIsometry ψ hψ).norm_map]
    _ = _ := (integral_sq_norm_rootFourierMultiplier p hp hb u).2.symm

set_option maxHeartbeats 1200000 in
/-- The root band commutes with the spatially constant covector change of
    an affine slice. Its energy lift costs only the matrix operator norm. -/
theorem integral_sq_norm_rootFourierMultiplier_compLpL_le
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (D : C³ →L[ℂ] C³) (u : AffinePacketVectorL2) :
    (∫ ξ : V, ‖(p ξ : ℂ) • (𝓕 (D.compLpL 2 (volume : Measure V) u) : AffinePacketVectorL2) ξ‖ ^ 2) ≤
      ‖D‖ ^ 2 * ∑ i : Fin 3, ‖rootFourierBand p hp hb ((vectorL2Coordinates volume) u i)‖ ^ 2 := by
  let v := D.compLpL 2 (volume : Measure V) u
  have hv := (integral_sq_norm_rootFourierMultiplier p hp hb v).1
  have hu := (integral_sq_norm_rootFourierMultiplier p hp hb u)
  have hvi : Integrable (fun ξ : V => ‖(p ξ : ℂ) • (𝓕 v : AffinePacketVectorL2) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv
  have hui : Integrable (fun ξ : V => ‖(p ξ : ℂ) • (𝓕 u : AffinePacketVectorL2) ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hu.1.aestronglyMeasurable).mp hu.1
  have hpoint : ∀ᵐ ξ ∂(volume : Measure V),
      ‖(p ξ : ℂ) • (𝓕 v : AffinePacketVectorL2) ξ‖ ^ 2 ≤
        ‖D‖ ^ 2 * ‖(p ξ : ℂ) • (𝓕 u : AffinePacketVectorL2) ξ‖ ^ 2 := by
    have h := D.coeFn_compLpL (𝓕 u)
    rw [← fourier_compLpL D u] at h
    filter_upwards [h] with ξ hξ
    change (𝓕 v : AffinePacketVectorL2) ξ = D ((𝓕 u) ξ) at hξ
    rw [hξ, ← map_smul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) 2).trans_eq (mul_pow _ _ _)
  calc
    _ ≤ ∫ ξ : V, ‖D‖ ^ 2 * ‖(p ξ : ℂ) • (𝓕 u : AffinePacketVectorL2) ξ‖ ^ 2 :=
      integral_mono_ae hvi (hui.const_mul _) hpoint
    _ = _ := by rw [integral_const_mul, hu.2]

/-- A tube of the common root field is controlled by the retained
    physical section and by the discarded work through the same multiplier. -/
theorem rootVelocityPacketAnalysis_tube_le_of_fourier_difference
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (u v : AffinePacketVectorL2) (tube : Set (V × V)) :
    (∫ z in tube, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume) ≤
      2 * (‖v‖ ^ 2 + ∫ ξ, ‖(p ξ : ℂ) • (𝓕 (u - v)) ξ‖ ^ 2) := by
  let A := rootVelocityPacketAnalysis p hp hb ψ hψ
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) (volume : Measure V)
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let B := rootFourierBand p hp hb
  let L := shortTimeFourierIsometry ψ hψ
  have hsub : A (u - v) = A u - A v := by
    change T.symm (WithLp.toLp 2 fun i => L (B (C (u - v) i))) =
      T.symm (WithLp.toLp 2 fun i => L (B (C u i))) - T.symm (WithLp.toLp 2 fun i => L (B (C v i)))
    rw [← map_sub]
    congr 1
    apply PiLp.ext
    intro i
    change L (B (C (u - v) i)) = L (B (C u i)) - L (B (C v i))
    simp only [map_sub, PiLp.sub_apply]
  have hB (f : Signal) : ‖B f‖ ≤ ‖f‖ := by
    change ‖rootFourierBand p hp hb f‖ ≤ ‖f‖
    rw [rootFourierBand, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    exact ((Lp.fourierTransformₗᵢ V ℂ).symm.norm_map _).trans_le
      ((norm_realL2Multiplier_apply_le hp hb _).trans ((Lp.fourierTransformₗᵢ V ℂ).norm_map _).le)
  have hV : ‖A v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    change ‖T.symm (WithLp.toLp 2 fun i => L (B (C v i)))‖ ^ 2 ≤ ‖v‖ ^ 2
    rw [T.symm.norm_map, ← C.norm_map v, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ((L.norm_map _).le.trans (hB _)) 2
  have hInt : Integrable (fun z => ‖A u z‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (A u))).mp (Lp.memLp (A u))
  change (∫ z in tube, ‖A u z‖ ^ 2 ∂phaseVolume) ≤ _
  calc
    _ ≤ ∫ z, ‖A u z‖ ^ 2 ∂phaseVolume :=
      setIntegral_le_integral hInt (Eventually.of_forall fun z => sq_nonneg ‖A u z‖)
    _ = ‖A u‖ ^ 2 := integral_sq_norm_lp_eq (A u)
    _ ≤ (‖A (u - v)‖ + ‖A v‖) ^ 2 := by
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [hsub]
      exact norm_le_norm_sub_add _ _
    _ ≤ 2 * (‖A v‖ ^ 2 + ‖A (u - v)‖ ^ 2) := by nlinarith [sq_nonneg (‖A (u - v)‖ - ‖A v‖)]
    _ ≤ _ := by
      rw [norm_sq_rootVelocityPacketAnalysis_eq_fourier p hp hb ψ hψ (u - v)]
      linarith only [hV]

set_option maxHeartbeats 1100000 in
/-- Sum the finite mask estimates over the velocity components. The right
    side is the vector packet mass on the original tube cover. -/
theorem weighted_fourier_finiteRootVelocity_le_tubes {ι κ : Type*} [DecidableEq ι]
    (S : Finset ι) (J : Finset κ) (shell : κ → ι) (T : κ → Set (V × V))
    (hT : ∀ i ∈ J, MeasurableSet (T i)) (hS : ∀ i ∈ J, shell i ∈ S)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ S, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) (ha₀ : ∀ j z, 0 ≤ a j z)
    (hcover : ∀ j ∈ S, ∀ᵐ z ∂phaseVolume,
      a j z ≤ ∑ i ∈ J.filter (fun i => shell i = j), (T i).indicator (fun _ => (1 : ℝ)) z)
    (u : AffinePacketVectorL2) (b : V → ℝ) (hmeas : Measurable b) (hb₀ : ∀ ξ, 0 ≤ b ξ) (d : ι → ℝ)
    (hd : ∀ j ∈ S, 0 ≤ d j) (hs : ∀ j ∈ S, ∀ ξ, p j ξ ≠ 0 → b ξ ≤ d j) :
    let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
    let z (ξ : V) := (b ξ : ℂ) • (𝓕 W) ξ
    MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤
      ∑ i ∈ J, d (shell i) ^ 2 * (∫ η in T i,
        ‖rootVelocityPacketAnalysis (p (shell i)) (hp (shell i)) (hb (shell i)) (ψ (shell i)) (hψ (shell i)) u η‖ ^ 2
          ∂phaseVolume) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) (volume : Measure V)
  let W := finiteRootVelocity S p hp hb ψ hψ a ha hab u
  let Wᵢ (i : Fin 3) := finiteRootChannel S p hp hb ψ hψ a ha hab (C u i)
  let z (ξ : V) : C³ := (b ξ : ℂ) • (𝓕 W) ξ
  let zᵢ (i : Fin 3) (ξ : V) := (b ξ : ℂ) * (𝓕 (Wᵢ i)) ξ
  let v (j : ι) (i : Fin 3) := shortTimeFourierIsometry (ψ j) (hψ j)
    (rootFourierBand (p j) (hp j) (hb j) (C u i))
  let A (j : ι) := rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) u
  change MemLp z 2 volume ∧ (∫ ξ, ‖z ξ‖ ^ 2) ≤ ∑ i ∈ J, d (shell i) ^ 2 * (∫ η in T i, ‖A (shell i) η‖ ^ 2 ∂phaseVolume)
  have hW (i : Fin 3) : C W i = Wᵢ i := by
    change (C (C.symm (WithLp.toLp 2 Wᵢ))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  have hcoord (i : Fin 3) : zᵢ i =ᵐ[volume] fun ξ => (z ξ).ofLp i := by
    have h := ae_fourier_vectorL2Coordinates W i
    change ((𝓕 (C W i) : Signal) : V → ℂ) =ᶠ[ae volume] _ at h
    rw [hW] at h
    filter_upwards [h] with ξ hξ
    change (b ξ : ℂ) * (𝓕 (Wᵢ i)) ξ = (b ξ : ℂ) * ((𝓕 W) ξ).ofLp i
    rw [hξ]
  have hscalar (i : Fin 3) : MemLp (zᵢ i) 2 volume ∧ (∫ ξ, ‖zᵢ i ξ‖ ^ 2) ≤
      ∑ j ∈ J, d (shell j) ^ 2 * (∫ η in T j, ‖v (shell j) i η‖ ^ 2 ∂phaseVolume) :=
    weighted_fourier_finiteRootChannel_le_tubes S J shell T hT hS p hp hb hpartition ψ hψ a ha hab ha₀ hcover
      (C u i) b hmeas hb₀ d hd hs
  refine ⟨memLp_piLp_iff.mpr (fun i => (hscalar i).1.ae_eq (hcoord i)), ?_⟩
  have hZ : (∫ ξ, ‖z ξ‖ ^ 2) = ∑ i, ∫ ξ, ‖zᵢ i ξ‖ ^ 2 := by
    rw [← integral_finset_sum Finset.univ (fun i _ =>
      (memLp_two_iff_integrable_sq_norm (hscalar i).1.aestronglyMeasurable).mp (hscalar i).1)]
    apply integral_congr_ae
    filter_upwards [ae_all_iff.mpr hcoord] with ξ hξ
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => congrArg (fun y : ℂ => ‖y‖ ^ 2) (hξ i).symm
  have hA (j : ι) : ∀ᵐ η ∂phaseVolume, ‖A j η‖ ^ 2 = ∑ i, ‖v j i η‖ ^ 2 := by
    have h := ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 (v j))
    filter_upwards [h] with η hη
    change A j η = WithLp.toLp 2 (fun i => v j i η) at hη
    rw [hη, EuclideanSpace.norm_sq_eq]
  calc
    _ = ∑ i, ∫ ξ, ‖zᵢ i ξ‖ ^ 2 := hZ
    _ ≤ ∑ i, ∑ j ∈ J, d (shell j) ^ 2 * (∫ η in T j, ‖v (shell j) i η‖ ^ 2 ∂phaseVolume) :=
      Finset.sum_le_sum fun i _ => (hscalar i).2
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum, ← integral_finset_sum Finset.univ (fun i _ =>
        ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v (shell j) i))).mp
          (Lp.memLp (v (shell j) i))).integrableOn)]
      exact congrArg (d (shell j) ^ 2 * ·)
        (integral_congr_ae (Filter.EventuallyEq.symm (ae_restrict_of_ae (hA (shell j)))))

set_option maxHeartbeats 650000 in
/-- For a smooth root-chart velocity, the radial Fourier tube estimate
    and the Carleson budgets give the physical strip dissipation bound. -/
theorem memLp_and_integral_rootVelocity_gradient_le_carleson
    {s t : ℝ} {w : Velocity} (hw : ContDiff ℝ ∞ w) {u : ℝ → AffinePacketVectorL2}
    (hrep : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t), ∀ᵐ x ∂volume,
      u r x = complexAffineVelocity (w (chart x, r)))
    {scale : ℕ → ℝ} {n C M : ℕ} {R D : ℝ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j)
    (hsummable : Summable fun j => (scale j)⁻¹) (hn : FutureMinimum scale n)
    (hM : ∀ m, shellOccupation scale R n m ≤ M) (hD : 0 ≤ D)
    (J : Finset ℕ) (hJ : ∀ j ∈ J, n ≤ j) (tube : ℕ → Fin C → ℝ → ℝ)
    (htube : ∀ j ∈ J, ∀ i, IntegrableOn (tube j i) (Ioc s t))
    (hbudget : ∀ j ∈ J, ∀ i, (∫ r in Ioc s t, tube j i r) ≤ D * (scale n / scale j))
    (hweighted : ∀ᵐ r ∂(volume : Measure ℝ).restrict (Ioc s t),
      MemLp (radialFourierGradient (u r)) 2 volume ∧
        (∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2) ≤ ∑ j ∈ J, ∑ i, tube j i r) :
    let μ := (volume : Measure Space).prod ((volume : Measure ℝ).restrict (Ioc s t))
    let grad (z : Spacetime) := spatialGradientTensor (spatialFDeriv w z)
    MemLp grad 2 μ ∧
      (∫ z, ‖grad z‖ ^ 2 ∂μ) ≤ (C : ℝ) * D * ((M : ℝ) / (1 - R⁻¹)) := by
  let μ := (volume : Measure ℝ).restrict (Ioc s t)
  let energy (r : ℝ) := ∫ ξ, ‖radialFourierGradient (u r) ξ‖ ^ 2
  let density (z : Spacetime) := ‖spatialGradientTensor (spatialFDeriv w z)‖ ^ 2
  have hd : Continuous density := (spatialGradientTensor.continuous.comp (contDiff_spatialFDeriv hw).continuous).norm.pow 2
  have hs : AEStronglyMeasurable (fun r => ∫ x : Space, density (x, r)) μ :=
    (hd.comp continuous_swap).aestronglyMeasurable.integral_prod_right'
  have hae : (fun r => ∫ x : Space, density (x, r)) =ᵐ[μ] energy := by
    filter_upwards [hrep, hweighted] with r hr hwr
    exact (integrable_and_integral_spatialGradientTensor_eq_radialFourierGradient hw r hr hwr.1).2
  have he : ∀ᵐ r ∂μ, 0 ≤ energy r ∧ energy r ≤ ∑ j ∈ J, ∑ i, tube j i r :=
    hweighted.mono fun _ hr => ⟨integral_nonneg fun _ => sq_nonneg _, hr.2⟩
  obtain ⟨hi, hbound⟩ := integrable_and_integral_rootChannel_energy_le_carleson hscale hR hpos hsummable hn hM hD
    J hJ (hs.congr hae) tube htube hbudget he
  obtain ⟨hg, heq⟩ := memLp_and_integral_spatialGradientTensor_eq_radialFourierGradient hw hrep (hweighted.mono fun _ h => h.1) hi
  exact ⟨hg, heq.trans_le hbound⟩

end NavierStokes
