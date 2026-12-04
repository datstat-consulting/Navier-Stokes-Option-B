import AffineMovingBesselAntiWick
import AffineBesselDirection

/-!
# Nonaffine drift in Fourier Sobolev coordinates

For a spatially cut-off drift, move its directional derivative to the
test using the divergence of a flux and the derivative of the
coefficient. This realizes the commutator on a negative Sobolev
coordinate with bounds on the drift components and their divergence.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private noncomputable abbrev basisDirection := EuclideanSpace.basisFun (Fin 3) ℝ

private theorem velocityScalarTower : IsScalarTower ℝ ℂ C³ :=
  IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable abbrev snapshot :=
  @negativeBesselSnapshotCLM C³ _ _ _ velocityScalarTower

private noncomputable abbrev fluxDivergence :=
  @besselFluxDivergence C³ _ _ _ velocityScalarTower

private noncomputable def driftMultiplier (a : 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) : Packet →L[ℝ] Packet :=
  pointwiseL2Operator (fun x => a x • ContinuousLinearMap.id ℝ C³)
    (a.continuous.smul continuous_const).aestronglyMeasurable hM
    (Eventually.of_forall fun x => by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (ha x))

private theorem coeFn_driftMultiplier (a : 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) (u : Packet) :
    (driftMultiplier a hM ha u : V → C³) =ᵐ[vol] fun x => a x • u x := by
  unfold driftMultiplier
  exact coeFn_pointwiseL2Operator _ _ _ u

private theorem driftMultiplier_eq_of_bounds (a : 𝓢(V, ℝ)) {M N : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N) (ha : ∀ x, |a x| ≤ M) (ha' : ∀ x, |a x| ≤ N) :
    driftMultiplier a hM ha = driftMultiplier a hN ha' := by
  apply ContinuousLinearMap.ext
  intro u
  exact Lp.ext ((coeFn_driftMultiplier a hM ha u).trans (coeFn_driftMultiplier a hN ha' u).symm)

private theorem norm_driftMultiplier_le (a : 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) : ‖driftMultiplier a hM ha‖ ≤ M := by
  unfold driftMultiplier
  exact norm_pointwiseL2Operator_le _ _ _

private theorem norm_driftMultiplier_sub_le (a b : 𝓢(V, ℝ)) {M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ha : ∀ x, |a x| ≤ M) (hb : ∀ x, |b x| ≤ N) :
    ‖driftMultiplier a hM ha - driftMultiplier b hN hb‖ ≤ SchwartzMap.seminorm ℝ 0 0 (a - b) := by
  unfold driftMultiplier
  refine norm_pointwiseL2Operator_sub_le _ _ hM hN (apply_nonneg _ _) _ _ ?_
  refine Eventually.of_forall fun x => ?_
  change ‖a x • ContinuousLinearMap.id ℝ C³ - b x • ContinuousLinearMap.id ℝ C³‖ ≤ _
  have heq : a x • ContinuousLinearMap.id ℝ C³ - b x • ContinuousLinearMap.id ℝ C³ =
      (a x - b x) • ContinuousLinearMap.id ℝ C³ :=
    (sub_smul (a x) (b x) (ContinuousLinearMap.id ℝ C³)).symm
  rw [heq, norm_smul, Real.norm_eq_abs]
  refine (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans ?_
  simpa only [Real.norm_eq_abs, SchwartzMap.sub_apply] using SchwartzMap.norm_le_seminorm ℝ (a - b) x

private theorem continuous_driftMultiplier {X : Type*} [TopologicalSpace X]
    {a : X → 𝓢(V, ℝ)} (ha : Continuous a) {M : X → ℝ} (hM : ∀ t, 0 ≤ M t)
    (hbound : ∀ t x, |a t x| ≤ M t) :
    Continuous (fun t => driftMultiplier (a t) (hM t) (hbound t)) := by
  have hc : Continuous (SchwartzMap.seminorm ℝ 0 0 : 𝓢(V, ℝ) → ℝ) :=
    (schwartz_withSeminorms ℝ V ℝ).continuous_seminorm (0, 0)
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim : Tendsto (fun s => SchwartzMap.seminorm ℝ 0 0 (a s - a t)) (𝓝 t) (𝓝 0) := by
    simpa only [Function.comp_apply, sub_self, map_zero] using
      (hc.comp (ha.sub (continuous_const (y := a t)))).tendsto t
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (Eventually.of_forall fun s => norm_driftMultiplier_sub_le (a s) (a t) (hM s) (hM t)
      (hbound s) (hbound t)) hlim

/-- Spatial divergence of the cutoff drift. -/
noncomputable def schwartzDriftDivergence (ρ : Fin 3 → 𝓢(V, ℝ)) : 𝓢(V, ℝ) :=
  ∑ i : Fin 3, ∂ₛ (basisDirection i) (ρ i)

private noncomputable def driftFlux (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i x, |ρ i x| ≤ M) : Packet →L[ℝ] (Fin 3 → Packet) :=
  ContinuousLinearMap.pi fun i => driftMultiplier (ρ i) hM (hρ i)

private theorem norm_driftFlux_le (ρ : Fin 3 → 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (hρ : ∀ i x, |ρ i x| ≤ M) : ‖driftFlux ρ hM hρ‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro u
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM (norm_nonneg _))).mpr
  intro i
  exact (driftMultiplier (ρ i) hM (hρ i)).le_of_opNorm_le (norm_driftMultiplier_le (ρ i) hM (hρ i)) u

/-- Transport from physical `L²` to the negative Bessel coordinate. -/
noncomputable def besselSchwartzDrift (σ : ℝ) (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    Packet →L[ℝ] Packet :=
  (fluxDivergence σ hσ).comp (driftFlux ρ hM hρ) -
    (snapshot σ (zero_le_one.trans hσ)).comp (driftMultiplier (schwartzDriftDivergence ρ) hB hdiv)

private theorem besselSchwartzDrift_eq_of_bounds (σ : ℝ) (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B N D : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (hρ' : ∀ i x, |ρ i x| ≤ N) (hdiv' : ∀ x, |schwartzDriftDivergence ρ x| ≤ D) :
    besselSchwartzDrift σ hσ ρ hM hB hρ hdiv = besselSchwartzDrift σ hσ ρ hN hD hρ' hdiv' := by
  have hflux : driftFlux ρ hM hρ = driftFlux ρ hN hρ' := by
    apply ContinuousLinearMap.ext
    intro u
    funext i
    exact congrArg (fun A : Packet →L[ℝ] Packet => A u)
      (driftMultiplier_eq_of_bounds (ρ i) hM hN (hρ i) (hρ' i))
  unfold besselSchwartzDrift
  rw [hflux, driftMultiplier_eq_of_bounds _ hB hD hdiv hdiv']

theorem norm_besselSchwartzDrift_le {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    ‖besselSchwartzDrift σ hσ ρ hM hB hρ hdiv‖ ≤ (3 * (2 * Real.pi)) * M + B := by
  let T := (fluxDivergence σ hσ).comp (driftFlux ρ hM hρ)
  let R := (snapshot σ (zero_le_one.trans hσ)).comp
    (driftMultiplier (schwartzDriftDivergence ρ) hB hdiv)
  have hflux : ‖fluxDivergence σ hσ‖ ≤ 3 * (2 * Real.pi) :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (@norm_besselFluxDivergence_le C³ _ _ _ velocityScalarTower σ hσ)
  have hT : ‖T‖ ≤ (3 * (2 * Real.pi)) * M :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hflux (norm_driftFlux_le ρ hM hρ) (norm_nonneg _) (by positivity))
  have hR : ‖R‖ ≤ B := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    simpa only [one_mul] using mul_le_mul
      (@norm_negativeBesselSnapshotCLM_le_one C³ _ _ _ velocityScalarTower σ (zero_le_one.trans hσ))
      (norm_driftMultiplier_le (schwartzDriftDivergence ρ) hB hdiv) (norm_nonneg _) zero_le_one
  exact (norm_sub_le T R).trans (add_le_add hT hR)

/-- Strong continuity with pointwise bounds on the Schwartz coefficients
    and their spatial divergence. -/
theorem continuous_besselSchwartzDrift_apply_of_pointwise_bounds {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {ρ : X → Fin 3 → 𝓢(V, ℝ)} (hρ : Continuous ρ)
    {M B : X → ℝ} (hM : ∀ t, 0 ≤ M t) (hB : ∀ t, 0 ≤ B t)
    (hbound : ∀ t i x, |ρ t i x| ≤ M t) (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B t)
    {u : X → Packet} (hu : Continuous u) :
    Continuous (fun t => besselSchwartzDrift σ hσ (ρ t) (hM t) (hB t) (hbound t) (hdiv t) (u t)) := by
  have hflux : Continuous (fun t => driftFlux (ρ t) (hM t) (hbound t) (u t)) := by
    apply continuous_pi
    intro i
    exact (continuous_driftMultiplier ((continuous_apply i).comp hρ) hM
      (fun t x => hbound t i x)).clm_apply hu
  have hD : Continuous (fun t => schwartzDriftDivergence (ρ t)) := by
    unfold schwartzDriftDivergence
    apply continuous_finset_sum
    intro i _
    exact (LineDeriv.lineDerivOpCLM ℝ (𝓢(V, ℝ)) (basisDirection i)).continuous.comp
      ((continuous_apply i).comp hρ)
  have hdiv' := (continuous_driftMultiplier hD hB hdiv).clm_apply hu
  exact ((fluxDivergence σ hσ).continuous.comp hflux).sub
    ((snapshot σ (zero_le_one.trans hσ)).continuous.comp hdiv')

/-- Strong continuity of the drift operator with common coefficient bounds. -/
theorem continuous_besselSchwartzDrift_apply {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {ρ : X → Fin 3 → 𝓢(V, ℝ)} (hρ : Continuous ρ)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hbound : ∀ t i x, |ρ t i x| ≤ M) (hdiv : ∀ t x, |schwartzDriftDivergence (ρ t) x| ≤ B)
    {u : X → Packet} (hu : Continuous u) :
    Continuous (fun t => besselSchwartzDrift σ hσ (ρ t) hM hB (hbound t) (hdiv t) (u t)) :=
  continuous_besselSchwartzDrift_apply_of_pointwise_bounds hσ hρ (fun _ => hM) (fun _ => hB) hbound hdiv hu

/-- Multiplication of a Schwartz velocity by a real Schwartz coefficient. -/
noncomputable def schwartzCoefficientMul (a : 𝓢(V, ℝ)) :
    𝓢(V, C³) →L[ℝ] 𝓢(V, C³) :=
  SchwartzMap.smulLeftCLM C³ (⇑a)

theorem schwartzCoefficientMul_apply (a : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) (x : V) :
    schwartzCoefficientMul a f x = a x • f x :=
  SchwartzMap.smulLeftCLM_apply_apply a.hasTemperateGrowth f x

private theorem driftMultiplier_schwartz (a : 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) (f : 𝓢(V, C³)) :
    driftMultiplier a hM ha (f.toLp 2 vol) = (schwartzCoefficientMul a f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [coeFn_driftMultiplier a hM ha (f.toLp 2 vol), f.coeFn_toLp 2 vol,
    (schwartzCoefficientMul a f).coeFn_toLp 2 vol] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, schwartzCoefficientMul_apply]

/-- A real Schwartz coefficient acts on physical velocities in `L²`. -/
noncomputable def schwartzRealL2Multiplier (a : 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  driftMultiplier a (apply_nonneg _ _) fun x => by
    rw [← Real.norm_eq_abs]
    exact SchwartzMap.norm_le_seminorm ℝ a x

theorem coeFn_schwartzRealL2Multiplier (a : 𝓢(V, ℝ)) (u : Packet) :
    (schwartzRealL2Multiplier a u : V → C³) =ᵐ[vol] fun x => a x • u x :=
  coeFn_driftMultiplier a _ _ u

theorem schwartzRealL2Multiplier_schwartz (a : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    schwartzRealL2Multiplier a (f.toLp 2 vol) = (schwartzCoefficientMul a f).toLp 2 vol :=
  driftMultiplier_schwartz a _ _ f

theorem continuous_schwartzRealL2Multiplier {X : Type*} [TopologicalSpace X]
    {a : X → 𝓢(V, ℝ)} (ha : Continuous a) :
    Continuous fun t => schwartzRealL2Multiplier (a t) := by
  exact continuous_driftMultiplier ha (fun _ => apply_nonneg _ _) fun t x => by
    rw [← Real.norm_eq_abs]
    exact SchwartzMap.norm_le_seminorm ℝ (a t) x

theorem lineDerivOp_schwartzCoefficientMul (a : 𝓢(V, ℝ)) (f : 𝓢(V, C³)) (d : V) :
    ∂ₛ d (schwartzCoefficientMul a f) =
      schwartzCoefficientMul a (∂ₛ d f) + schwartzCoefficientMul (∂ₛ d a) f := by
  apply SchwartzMap.ext
  intro x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.add_apply,
    schwartzCoefficientMul_apply, schwartzCoefficientMul_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have heq : (⇑(schwartzCoefficientMul a f)) = fun y => a y • f y :=
    funext fun y => schwartzCoefficientMul_apply a f y
  rw [heq]
  have h := (a.differentiable x).hasFDerivAt.smul (f.differentiable x).hasFDerivAt
  exact congrArg (fun L : V →L[ℝ] C³ => L d) h.fderiv

/-- The physical transport of a Schwartz field by the cutoff drift. -/
noncomputable def schwartzDriftTransport (ρ : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³)) : 𝓢(V, C³) :=
  ∑ i : Fin 3, schwartzCoefficientMul (ρ i) (∂ₛ (basisDirection i) f)

private theorem schwartzDrift_flux_divergence (ρ : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    (∑ i : Fin 3, ∂ₛ (basisDirection i) (schwartzCoefficientMul (ρ i) f)) =
      schwartzDriftTransport ρ f + schwartzCoefficientMul (schwartzDriftDivergence ρ) f := by
  simp only [lineDerivOp_schwartzCoefficientMul, Finset.sum_add_distrib, schwartzDriftTransport]
  congr 1
  apply SchwartzMap.ext
  intro x
  simp only [SchwartzMap.sum_apply, schwartzCoefficientMul_apply, schwartzDriftDivergence]
  exact (Finset.sum_smul (f := fun i : Fin 3 => (∂ₛ (basisDirection i) (ρ i)) x)
    (s := Finset.univ) (x := f x)).symm

theorem besselSchwartzDrift_apply_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |ρ i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) (f : 𝓢(V, C³)) :
    besselSchwartzDrift σ hσ ρ hM hB hρ hdiv (f.toLp 2 vol) =
      negativeBesselSnapshot σ (zero_le_one.trans hσ) ((schwartzDriftTransport ρ f).toLp 2 vol) := by
  let T := SchwartzMap.toLpCLM ℝ C³ 2 vol
  let J := snapshot σ (zero_le_one.trans hσ)
  let q (i : Fin 3) := schwartzCoefficientMul (ρ i) f
  have hq : driftFlux ρ hM hρ (T f) = fun i => T (q i) :=
    funext fun i => driftMultiplier_schwartz (ρ i) hM (hρ i) f
  have hD : fluxDivergence σ hσ (fun i => T (q i)) =
    J (T (∑ i : Fin 3, ∂ₛ (basisDirection i) (q i))) :=
    @besselFluxDivergence_schwartz C³ _ _ _ velocityScalarTower σ hσ q
  change fluxDivergence σ hσ (driftFlux ρ hM hρ (T f)) -
      J (driftMultiplier (schwartzDriftDivergence ρ) hB hdiv (f.toLp 2 vol)) =
    J (T (schwartzDriftTransport ρ f))
  rw [hq, hD, driftMultiplier_schwartz, ← map_sub]
  change J (T (∑ i, ∂ₛ (basisDirection i) (q i)) -
    T (schwartzCoefficientMul (schwartzDriftDivergence ρ) f)) = _
  rw [← map_sub]
  have heq :
      (∑ i, ∂ₛ (basisDirection i) (q i)) =
        schwartzDriftTransport ρ f + schwartzCoefficientMul (schwartzDriftDivergence ρ) f :=
    schwartzDrift_flux_divergence ρ f
  rw [heq, add_sub_cancel_right]

/-- Physical transport of the field represented by a positive Fourier coordinate. -/
noncomputable def physicalBesselSchwartzDrift (σ : ℝ) (hσ : 1 ≤ σ)
    (ρ : Fin 3 → 𝓢(V, ℝ)) : Packet →L[ℝ] Packet :=
  ∑ i, (driftMultiplier (ρ i) (apply_nonneg (SchwartzMap.seminorm ℝ 0 0) (ρ i))
    (fun x => (Real.norm_eq_abs (ρ i x)) ▸ SchwartzMap.norm_le_seminorm ℝ (ρ i) x)).comp
      (@physicalBesselDirectionalDerivative C³ _ _ _ velocityScalarTower σ hσ (basisDirection i))

theorem physicalBesselSchwartzDrift_apply_schwartz {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    (f : 𝓢(V, C³)) {z : Packet} (hz : RepresentsFourierSobolev σ (f.toLp 2 vol) z) :
    physicalBesselSchwartzDrift σ hσ ρ z = (schwartzDriftTransport ρ f).toLp 2 vol := by
  let T := SchwartzMap.toLpCLM ℝ C³ 2 vol
  change physicalBesselSchwartzDrift σ hσ ρ z = T (schwartzDriftTransport ρ f)
  simp only [physicalBesselSchwartzDrift, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply, schwartzDriftTransport, map_sum,
    @physicalBesselDirectionalDerivative_schwartz C³ _ _ _ velocityScalarTower σ hσ _ f z hz,
    driftMultiplier_schwartz]
  rfl

/-- The negative-order weak transport is the negative Fourier coordinate
    of the physical transport when its input has positive Sobolev regularity. -/
theorem besselSchwartzDrift_eq_snapshot_physical {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |ρ i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    {u z : Packet} (hz : RepresentsFourierSobolev σ u z) :
    besselSchwartzDrift σ hσ ρ hM hB hρ hdiv u =
      negativeBesselSnapshot σ (zero_le_one.trans hσ) (physicalBesselSchwartzDrift σ hσ ρ z) := by
  let hs := zero_le_one.trans hσ
  let R := @physicalFourierSobolevCLM C³ _ _ _ velocityScalarTower σ hs
  let J := snapshot σ hs
  let W := (besselSchwartzDrift σ hσ ρ hM hB hρ hdiv).comp R
  let D := J.comp (physicalBesselSchwartzDrift σ hσ ρ)
  have heq : {v : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev σ (f.toLp 2 vol) v} ⊆
      {v : Packet | W v = D v} := by
    rintro v ⟨f, hf⟩
    change besselSchwartzDrift σ hσ ρ hM hB hρ hdiv (R v) =
      J (physicalBesselSchwartzDrift σ hσ ρ v)
    have hphys : R v = f.toLp 2 vol := (hf.eq_physical hs).symm
    rw [hphys, besselSchwartzDrift_apply_schwartz hσ ρ hM hB hρ hdiv f,
      physicalBesselSchwartzDrift_apply_schwartz hσ ρ f hf]
    rfl
  have h : W z = D z :=
    closure_minimal heq (isClosed_eq W.continuous D.continuous)
      (dense_fourierSobolevCoordinates_schwartz σ z)
  have hphys : u = R z := hz.eq_physical hs
  rw [hphys]
  exact h

/-- The drift commutator acts on physical `L²` with values in negative
    Sobolev coordinates. The two realizations of the localization
    operator act on their respective spaces. -/
noncomputable def besselDriftCommutator (T Q₀ Qσ : Packet →L[ℝ] Packet) : Packet →L[ℝ] Packet :=
  T.comp Q₀ - Qσ.comp T

theorem norm_besselDriftCommutator_le (T Q₀ Qσ : Packet →L[ℝ] Packet) :
    ‖besselDriftCommutator T Q₀ Qσ‖ ≤ (‖Q₀‖ + ‖Qσ‖) * ‖T‖ := by
  calc
    _ ≤ ‖T.comp Q₀‖ + ‖Qσ.comp T‖ := norm_sub_le _ _
    _ ≤ ‖T‖ * ‖Q₀‖ + ‖Qσ‖ * ‖T‖ :=
      add_le_add (ContinuousLinearMap.opNorm_comp_le _ _) (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = _ := by ring

private theorem driftMultiplier_inner_symm (a : 𝓢(V, ℝ)) {M : ℝ} (hM : 0 ≤ M)
    (ha : ∀ x, |a x| ≤ M) (u v : Packet) :
    ⟪driftMultiplier a hM ha u, v⟫_ℂ = ⟪u, driftMultiplier a hM ha v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_driftMultiplier a hM ha u, coeFn_driftMultiplier a hM ha v] with x hu hv
  rw [hu, hv]
  have hc (w : C³) : a x • w = (a x : ℂ) • w := by
    apply PiLp.ext
    intro j
    change a x • w j = (a x : ℂ) * w j
    exact Complex.real_smul
  rw [hc (u x), hc (v x), inner_smul_left, inner_smul_right]
  exact congrArg (fun c : ℂ => c * ⟪u x, v x⟫_ℂ) (Complex.conj_ofReal (a x))

/-- The formal test adjoint of the cutoff drift. -/
noncomputable def schwartzDriftTestAdjoint (ρ : Fin 3 → 𝓢(V, ℝ)) (g : 𝓢(V, C³)) : 𝓢(V, C³) :=
  -schwartzDriftTransport ρ g - schwartzCoefficientMul (schwartzDriftDivergence ρ) g

theorem real_inner_besselSchwartzDrift_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (u : Packet) (g : 𝓢(V, C³)) {z : Packet} (hz : RepresentsFourierSobolev σ (g.toLp 2 vol) z) :
    (⟪besselSchwartzDrift σ hσ ρ hM hB hρ hdiv u, z⟫_ℂ).re =
      (⟪u, (schwartzDriftTestAdjoint ρ g).toLp 2 vol⟫_ℂ).re := by
  let q := driftFlux ρ hM hρ u
  let Bdiv := driftMultiplier (schwartzDriftDivergence ρ) hB hdiv
  let J := snapshot σ (zero_le_one.trans hσ)
  let T := SchwartzMap.toLpCLM ℝ C³ 2 vol
  have hf := @affineBesselTimeDerivative_schwartz C³ _ _ _ velocityScalarTower σ hσ q 0 0 g z hz
  simp only [affineBesselTimeDerivative, map_zero, add_zero, inner_zero_left, Complex.zero_re] at hf
  have hb : ⟪J (Bdiv u), z⟫_ℂ = ⟪Bdiv u, g.toLp 2 vol⟫_ℂ :=
    @inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _ velocityScalarTower _ _ _ _ _ hz
      (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) (Bdiv u))
  have hdiv' : ⟪Bdiv u, g.toLp 2 vol⟫_ℂ = ⟪u, (schwartzCoefficientMul (schwartzDriftDivergence ρ) g).toLp 2 vol⟫_ℂ := by
    dsimp only [Bdiv]
    rw [driftMultiplier_inner_symm, driftMultiplier_schwartz]
  have hq (i : Fin 3) : ⟪q i, (∂ₛ (basisDirection i) g).toLp 2 vol⟫_ℂ =
      ⟪u, T (schwartzCoefficientMul (ρ i) (∂ₛ (basisDirection i) g))⟫_ℂ := by
    change ⟪driftMultiplier (ρ i) hM (hρ i) u, (∂ₛ (basisDirection i) g).toLp 2 vol⟫_ℂ = _
    rw [driftMultiplier_inner_symm, driftMultiplier_schwartz]
    rfl
  change (⟪fluxDivergence σ hσ q - J (Bdiv u), z⟫_ℂ).re =
    (⟪u, T (schwartzDriftTestAdjoint ρ g)⟫_ℂ).re
  rw [inner_sub_left, Complex.sub_re, hf, hb, hdiv']
  simp only [hq, schwartzDriftTestAdjoint, schwartzDriftTransport, map_sub, map_neg, map_sum,
    inner_sub_right, inner_neg_right, inner_sum, Complex.sub_re, Complex.neg_re, Complex.re_sum]
  rfl

/-- The negative Sobolev commutator has the weak transport pairing on
    Schwartz tests. -/
theorem besselDriftCommutator_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (Q₀ Qσ : Packet →L[ℝ] Packet)
    (hQ : ∀ u, Qσ (negativeBesselSnapshot σ (zero_le_one.trans hσ) u) =
      negativeBesselSnapshot σ (zero_le_one.trans hσ) (Q₀ u))
    (f g : 𝓢(V, C³)) {z : Packet} (hz : RepresentsFourierSobolev σ (g.toLp 2 vol) z) :
    (⟪besselDriftCommutator (besselSchwartzDrift σ hσ ρ hM hB hρ hdiv) Q₀ Qσ (f.toLp 2 vol), z⟫_ℂ).re =
      (⟪Q₀ (f.toLp 2 vol), (schwartzDriftTestAdjoint ρ g).toLp 2 vol⟫_ℂ -
        ⟪Q₀ ((schwartzDriftTransport ρ f).toLp 2 vol), g.toLp 2 vol⟫_ℂ).re := by
  simp only [besselDriftCommutator, ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply,
    inner_sub_left, Complex.sub_re, real_inner_besselSchwartzDrift_schwartz hσ ρ hM hB hρ hdiv _ g hz,
    besselSchwartzDrift_apply_schwartz, hQ]
  rw [@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _ velocityScalarTower _ _ _ _ _ hz
    (represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) _)]

/-- The projected anti-Wick operator in physical coordinates. -/
noncomputable def affineProjectedShortTimeAntiWick (G : C³ ≃L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ z, |a z| ≤ 1) : Packet →L[ℝ] Packet :=
  let P := affinePhysicalLeray G
  P.comp ((vectorShortTimeAntiWick ψ hψ a ha haB).comp P)

/-- The projected anti-Wick operator on a negative Bessel coordinate. -/
noncomputable def affineProjectedNegativeBesselAntiWick (G : C³ ≃L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ z, |a z| ≤ 1) : Packet →L[ℝ] Packet :=
  let P := affineBesselLerayCoordinate G
  P.comp ((vectorNegativeBesselAntiWick ψ hψ s hs a ha haB).comp P)

theorem affineProjectedNegativeBesselAntiWick_snapshot (G : C³ ≃L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ z, |a z| ≤ 1) (u : Packet) :
    affineProjectedNegativeBesselAntiWick G ψ hψ s hs a ha haB (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (affineProjectedShortTimeAntiWick G ψ hψ a ha haB u) := by
  simp only [affineProjectedNegativeBesselAntiWick, affineProjectedShortTimeAntiWick,
    ContinuousLinearMap.comp_apply, affineBesselLerayCoordinate_negativeBesselSnapshot,
    vectorNegativeBesselAntiWick_apply_snapshot]

theorem norm_affineProjectedShortTimeAntiWick_le (G : C³ ≃L[ℂ] C³)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (haB : ∀ z, |a z| ≤ 1) :
    ‖affineProjectedShortTimeAntiWick G ψ hψ a ha haB‖ ≤
      (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) ^ 2 := by
  let P := affinePhysicalLeray G
  let Q := vectorShortTimeAntiWick ψ hψ a ha haB
  let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
  have hP : ‖P‖ ≤ K := norm_affinePhysicalLeray_le G
  have hQ : ‖Q‖ ≤ 1 := norm_vectorShortTimeAntiWick_le_one ψ hψ a ha haB
  change ‖P.comp (Q.comp P)‖ ≤ K ^ 2
  calc
    _ ≤ ‖P‖ * ‖Q.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ K * (1 * K) := mul_le_mul hP ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hQ hP (norm_nonneg _) zero_le_one)) (norm_nonneg _) ((norm_nonneg _).trans hP)
    _ = _ := by rw [one_mul, pow_two]

/-- The drift commutator for the moving projected closure mask. -/
noncomputable def transportedAffineBesselDriftCommutator (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B) :
    Packet →L[ℝ] Packet :=
  let W := affineAntiWickWindow A ψ
  let hW := affineAntiWickWindow_normalized A hdet ψ hψ
  let a := affineExpandingAntiWickMask A m
  let ha := measurable_affineExpandingAntiWickMask A m
  let haB := abs_affineExpandingAntiWickMask_le A m
  besselDriftCommutator (besselSchwartzDrift σ hσ ρ hM hB hρ hdiv)
    (affineProjectedShortTimeAntiWick G W hW a ha haB)
    (affineProjectedNegativeBesselAntiWick G W hW σ (zero_le_one.trans hσ) a ha haB)

/-- Coefficient and divergence bounds certify the same drift operator. -/
theorem transportedAffineBesselDriftCommutator_eq_of_bounds {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B N D : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hN : 0 ≤ N) (hD : 0 ≤ D)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (hρ' : ∀ i x, |ρ i x| ≤ N) (hdiv' : ∀ x, |schwartzDriftDivergence ρ x| ≤ D) :
    transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hM hB hρ hdiv =
      transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hN hD hρ' hdiv' := by
  unfold transportedAffineBesselDriftCommutator
  rw [besselSchwartzDrift_eq_of_bounds σ hσ ρ hM hB hN hD hρ hdiv hρ' hdiv']

theorem transportedAffineBesselDriftCommutator_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |ρ i x| ≤ M) (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B)
    (f g : 𝓢(V, C³)) {z : Packet} (hz : RepresentsFourierSobolev σ (g.toLp 2 vol) z) :
    let Q := affineProjectedShortTimeAntiWick G (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    (⟪transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hM hB hρ hdiv
      (f.toLp 2 vol), z⟫_ℂ).re =
      (⟪Q (f.toLp 2 vol), (schwartzDriftTestAdjoint ρ g).toLp 2 vol⟫_ℂ -
        ⟪Q ((schwartzDriftTransport ρ f).toLp 2 vol), g.toLp 2 vol⟫_ℂ).re := by
  exact besselDriftCommutator_schwartz hσ ρ hM hB hρ hdiv _ _
    (affineProjectedNegativeBesselAntiWick_snapshot G _ _ σ (zero_le_one.trans hσ) _ _ _)
    f g hz

/-- The drift commutator bound is uniform in the mask index. The two
    affine pullback bounds and the Leray bound specify its frame dependence. -/
theorem exists_norm_transportedAffineBesselDriftCommutator_le {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1) :
    ∃ C : ℝ≥0, ∀ (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
      (G : C³ ≃L[ℂ] C³) (m : ℕ) (ρ : Fin 3 → 𝓢(V, ℝ)) (M B : ℝ)
      (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |ρ i x| ≤ M)
      (hdiv : ∀ x, |schwartzDriftDivergence ρ x| ≤ B),
      ‖transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ ρ hM hB hρ hdiv‖ ≤
        (‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖) ^ 2 *
          (1 + affineBesselPullbackBound σ A * (C * affineBesselPullbackBound σ A.symm)) *
          ((3 * (2 * Real.pi)) * M + B) := by
  have hs := zero_le_one.trans hσ
  obtain ⟨C, hC⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ σ hs
  refine ⟨C, fun A hdet G m ρ M B hM hB hρ hdiv => ?_⟩
  let W := affineAntiWickWindow A ψ
  let hW := affineAntiWickWindow_normalized A hdet ψ hψ
  let a := affineExpandingAntiWickMask A m
  let ha := measurable_affineExpandingAntiWickMask A m
  let haB := abs_affineExpandingAntiWickMask_le A m
  let P := affineBesselLerayCoordinate G
  let Q₀ := affineProjectedShortTimeAntiWick G W hW a ha haB
  let Qneg := vectorNegativeBesselAntiWick W hW σ hs a ha haB
  let Qσ := affineProjectedNegativeBesselAntiWick G W hW σ hs a ha haB
  let K := ‖G.symm.toContinuousLinearMap‖ * ‖G.toContinuousLinearMap‖
  let E := affineBesselPullbackBound σ A * ((C : ℝ) * affineBesselPullbackBound σ A.symm)
  let T := besselSchwartzDrift σ hσ ρ hM hB hρ hdiv
  let R := (3 * (2 * Real.pi)) * M + B
  have hP : ‖P‖ ≤ K := norm_affineBesselLerayCoordinate_le G
  have hK : 0 ≤ K := (norm_nonneg _).trans hP
  have h₀ : ‖Q₀‖ ≤ K ^ 2 := norm_affineProjectedShortTimeAntiWick_le G W hW a ha haB
  have he : movingVectorNegativeBesselAntiWick ψ hψ σ hs A hdet m = Qneg :=
    movingVectorNegativeBesselAntiWick_eq_transported ψ hψ σ hs A hdet m
  have hneg : ‖Qneg‖ ≤ E := by
    rw [← he]
    exact (norm_movingVectorNegativeBesselAntiWick_le ψ hψ σ hs A hdet m).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hC m) (by
        unfold affineBesselPullbackBound
        positivity)) (by unfold affineBesselPullbackBound; positivity))
  have hE : 0 ≤ E := (norm_nonneg _).trans hneg
  have hσ' : ‖Qσ‖ ≤ K ^ 2 * E := by
    change ‖P.comp (Qneg.comp P)‖ ≤ _
    calc
      _ ≤ ‖P‖ * ‖Qneg.comp P‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ K * (E * K) := mul_le_mul hP ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul hneg hP (norm_nonneg _) hE)) (norm_nonneg _) hK
      _ = _ := by ring
  have hT : ‖T‖ ≤ R := norm_besselSchwartzDrift_le hσ ρ hM hB hρ hdiv
  change ‖besselDriftCommutator T Q₀ Qσ‖ ≤ K ^ 2 * (1 + E) * R
  calc
    _ ≤ (‖Q₀‖ + ‖Qσ‖) * ‖T‖ := norm_besselDriftCommutator_le T Q₀ Qσ
    _ ≤ (K ^ 2 + K ^ 2 * E) * R :=
      mul_le_mul (add_le_add h₀ hσ') hT (norm_nonneg _)
        (add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hE))
    _ = _ := by ring

/-- A smooth drift multiplied by a compactly supported spatial cutoff. -/
noncomputable def schwartzCutoffDrift (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    (i : Fin 3) : 𝓢(V, ℝ) :=
  hc.mul_right.toSchwartzMap (hχ.mul ((EuclideanSpace.proj i).contDiff.comp hρ))

/-- Bounds on the drift and its spatial derivatives on the support of
    the cutoff suffice to bound the cutoff transport commutator. -/
theorem schwartzCutoffDrift_bounds (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (ρ : V → V) (hρ : ContDiff ℝ ∞ ρ)
    {M N K : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hK : 0 ≤ K)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ i : Fin 3, ∀ x, |fderiv ℝ χ x (basisDirection i)| ≤ K)
    (hρ₀ : ∀ x ∈ tsupport χ, ∀ i : Fin 3, |ρ x i| ≤ M)
    (hρ₁ : ∀ x ∈ tsupport χ, ∀ i : Fin 3,
      |fderiv ℝ (fun y => ρ y i) x (basisDirection i)| ≤ N) :
    let q := schwartzCutoffDrift χ hχ hc ρ hρ
    (∀ i x, |q i x| ≤ M) ∧ (∀ x, |schwartzDriftDivergence q x| ≤ 3 * (N + K * M)) := by
  let q := schwartzCutoffDrift χ hχ hc ρ hρ
  have hval (i : Fin 3) (x : V) : q i x = χ x * ρ x i := rfl
  have hder (i : Fin 3) (x : V) :
      (∂ₛ (basisDirection i) (q i)) x =
        χ x * fderiv ℝ (fun y => ρ y i) x (basisDirection i) +
          ρ x i * fderiv ℝ χ x (basisDirection i) := by
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change fderiv ℝ (fun y => χ y * ρ y i) x (basisDirection i) = _
    have h := ((hχ.differentiable (by simp) x).hasFDerivAt).mul
      ((((EuclideanSpace.proj i).contDiff.comp hρ).differentiable (by simp) x).hasFDerivAt)
    exact congrArg (fun L : V →L[ℝ] ℝ => L (basisDirection i)) h.fderiv
  refine ⟨fun i x => ?_, fun x => ?_⟩
  · rw [hval, abs_mul]
    by_cases hx : x ∈ tsupport χ
    · exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ x)).trans (hρ₀ x hx i)
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero, zero_mul]
      exact hM
  · change |schwartzDriftDivergence q x| ≤ _
    rw [schwartzDriftDivergence, SchwartzMap.sum_apply]
    calc
      _ ≤ ∑ i : Fin 3, |(∂ₛ (basisDirection i) (q i)) x| :=
        Finset.abs_sum_le_sum_abs (fun i : Fin 3 => (∂ₛ (basisDirection i) (q i)) x) Finset.univ
      _ ≤ ∑ _i : Fin 3, (N + K * M) := by
        apply Finset.sum_le_sum
        intro i _
        rw [hder]
        by_cases hx : x ∈ tsupport χ
        · refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          exact add_le_add
            ((mul_le_of_le_one_left (abs_nonneg _) (hχ₁ x)).trans (hρ₁ x hx i))
            ((mul_le_mul (hρ₀ x hx i) (hχ' i x) (abs_nonneg _) hM).trans_eq (mul_comm _ _))
        · rw [image_eq_zero_of_notMem_tsupport hx, fderiv_of_notMem_tsupport ℝ hx]
          simp only [zero_mul, ContinuousLinearMap.zero_apply, mul_zero, add_zero, abs_zero]
          exact add_nonneg hN (mul_nonneg hK hM)
      _ = _ := by simp [nsmul_eq_mul]; ring

end NavierStokes
