import NegativeBesselAntiWick
import RootChannelVelocity
import AffineInternalProjection
import AffineBesselDiffusionCommutator

/-!
# Vector anti-Wick exhaustion and the internal projection error

The scalar weighted operators act on the three velocity components
through the Hilbert sum isometry. Their bounds and strong convergence
therefore apply in the negative Sobolev coordinate of the projected
stress divergence.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Signal" => SignalL2 V
local notation "Packet" => AffinePacketVectorL2
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp

private noncomputable def packetAsRealMap {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] (A : E →L[ℂ] F) : E →L[ℝ] F :=
  A.restrictScalars ℝ

private theorem packetComponentsScalarTower : IsScalarTower ℝ ℂ AffinePacketComponents :=
  IsScalarTower.restrictScalars ℝ ℂ AffinePacketComponents

private theorem packetVelocityScalarTower : IsScalarTower ℝ ℂ Packet :=
  IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem packetSignalScalarTower : IsScalarTower ℝ ℂ Signal :=
  IsScalarTower.restrictScalars ℝ ℂ Signal

private noncomputable def componentwisePacketOperator (A : Signal →L[ℝ] Signal) : Packet →L[ℝ] Packet :=
  (@packetAsRealMap AffinePacketComponents Packet _ _ _ _ packetComponentsScalarTower packetVelocityScalarTower
    affinePacketVectorEquiv.toContinuousLinearMap).comp
    ((ContinuousLinearMap.pi fun i : Fin 3 => A.comp (ContinuousLinearMap.proj i)).comp
      (@packetAsRealMap Packet AffinePacketComponents _ _ _ _ packetVelocityScalarTower packetComponentsScalarTower
        affinePacketVectorEquiv.symm.toContinuousLinearMap))

private theorem componentwisePacketOperator_apply (A : Signal →L[ℝ] Signal) (u : Packet) :
    componentwisePacketOperator A u = affinePacketVectorEquiv (fun i => A (affinePacketVectorEquiv.symm u i)) :=
  rfl

private theorem vectorL2Coordinates_componentwisePacketOperator
    (A : Signal →L[ℝ] Signal) (u : Packet) (i : Fin 3) :
    (vectorL2Coordinates volume (componentwisePacketOperator A u)) i =
      A (vectorL2Coordinates volume u i) := by
  rw [componentwisePacketOperator_apply]
  change (vectorL2Coordinates volume
    ((vectorL2Coordinates volume).symm (WithLp.toLp 2 (fun j => A (vectorL2Coordinates volume u j))))) i = _
  rw [LinearIsometryEquiv.apply_symm_apply]

private theorem norm_componentwisePacketOperator_le {A : Signal →L[ℝ] Signal}
    {C : ℝ} (hC : 0 ≤ C) (hA : ‖A‖ ≤ C) : ‖componentwisePacketOperator A‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound _ hC
  intro u
  let w := affinePacketVectorEquiv.symm u
  have hu : ‖u‖ = Real.sqrt (∑ i, ‖w i‖ ^ 2) := by
    rw [← norm_affinePacketVectorEquiv, affinePacketVectorEquiv.apply_symm_apply]
  calc
    _ = Real.sqrt (∑ i, ‖A (w i)‖ ^ 2) := by
      rw [componentwisePacketOperator_apply, norm_affinePacketVectorEquiv]
    _ ≤ Real.sqrt (∑ i, (C * ‖w i‖) ^ 2) := Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (A.le_of_opNorm_le hA (w i)) 2)
    _ = _ := by simp only [mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC, hu]

private theorem tendsto_componentwisePacketOperator {X : Type*} {l : Filter X}
    {A : X → Signal →L[ℝ] Signal} (hA : ∀ w : Signal, Tendsto (fun n => A n w) l (𝓝 w))
    (u : Packet) : Tendsto (fun n => componentwisePacketOperator (A n) u) l (𝓝 u) := by
  let w := affinePacketVectorEquiv.symm u
  have hw : Tendsto (fun n i => A n (w i)) l (𝓝 w) := tendsto_pi_nhds.mpr fun i => hA (w i)
  have h := (affinePacketVectorEquiv.continuous.tendsto w).comp hw
  simpa only [Function.comp_apply, w, affinePacketVectorEquiv.apply_symm_apply, componentwisePacketOperator_apply] using h

private theorem vectorL2Coordinates_negativeBesselSnapshot (s : ℝ) (hs : 0 ≤ s)
    (u : Packet) (i : Fin 3) :
    vectorL2Coordinates volume (negativeBesselSnapshot s hs u) i =
      negativeBesselSnapshot s hs (vectorL2Coordinates volume u i) := by
  let z := negativeBesselSnapshot s hs u
  have hz : RepresentsFourierSobolev (-s) u z := represents_negativeBesselSnapshot s hs u
  have hcoords : RepresentsFourierSobolev (-s) (vectorL2Coordinates volume u i)
      (vectorL2Coordinates volume z i) := by
    filter_upwards [ae_vectorL2Coordinates volume z i, ae_fourier_vectorL2Coordinates u i, hz] with
      ξ hξ hFξ hzξ
    change vectorL2Coordinates volume z i ξ =
      annularSobolevWeight (-s) ξ • (𝓕 (vectorL2Coordinates volume u i)) ξ
    rw [hξ, hFξ]
    exact congrArg (fun v : C³ => v i) hzξ
  exact hcoords.unique (represents_negativeBesselSnapshot s hs (vectorL2Coordinates volume u i))

/-- The original vector anti-Wick mask on square-integrable velocities. -/
noncomputable def vectorShortTimeAntiWick (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1) : Packet →L[ℝ] Packet :=
  componentwisePacketOperator (@packetAsRealMap Signal Signal _ _ _ _ packetSignalScalarTower
    packetSignalScalarTower (shortTimeAntiWick ψ hψ a ha hbound))

theorem norm_vectorShortTimeAntiWick_le_one (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1) :
    ‖vectorShortTimeAntiWick ψ hψ a ha hbound‖ ≤ 1 := by
  apply norm_componentwisePacketOperator_le zero_le_one
  letI : IsScalarTower ℝ ℂ Signal := packetSignalScalarTower
  have h := ContinuousLinearMap.norm_restrictScalars (𝕜' := ℝ) (shortTimeAntiWick ψ hψ a ha hbound)
  exact h.le.trans (norm_antiWick_le_one (shortTimeFourierIsometry ψ hψ) ha hbound)

private theorem vectorL2Coordinates_compLpL (D : C³ →L[ℂ] C³) (u : Packet) (i : Fin 3) :
    vectorL2Coordinates vol (D.compLpL 2 vol u) i =
      ∑ j : Fin 3, (D (EuclideanSpace.basisFun (Fin 3) ℂ j) i) • vectorL2Coordinates vol u j := by
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  let f (j : Fin 3) : Signal := (D (e j) i) • vectorL2Coordinates vol u j
  have hsum (S : Finset (Fin 3)) :
      ((∑ j ∈ S, f j : Signal) : V → ℂ) =ᵐ[vol] fun x => ∑ j ∈ S, f j x := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := ℂ))
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [ih, Lp.coeFn_add (f j) (∑ k ∈ S, f k)] with x hx hsum
      simpa only [Finset.sum_insert hj, Pi.add_apply, hx] using hsum
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates vol (D.compLpL 2 vol u) i,
    D.coeFn_compLpL (p := 2) (μ := vol) u, hsum Finset.univ,
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (D (e j) i) (vectorL2Coordinates vol u j)),
    ae_all_iff.mpr (ae_vectorL2Coordinates vol u)] with x hi hD hs hsmul hu
  change (vectorL2Coordinates vol (D.compLpL 2 vol u) i) x = (∑ j : Fin 3, f j) x
  rw [hi, hD, hs]
  calc
    (D (u x)) i = (D (∑ j : Fin 3, (u x j) • e j)) i := by
      rw [show (∑ j : Fin 3, (u x j) • e j) = u x by
        simpa only [EuclideanSpace.basisFun_repr] using e.sum_repr (u x)]
    _ = ∑ j : Fin 3, (D (e j) i) * (u x j) := by
      simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
        Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = ∑ j : Fin 3, f j x := by
      apply Finset.sum_congr rfl
      intro j _
      rw [show f j x = (D (e j) i) • vectorL2Coordinates vol u j x from hsmul j, hu j]
      rfl

/-- A constant complex matrix commutes with the same anti-Wick operator
    acting on each velocity component. -/
theorem vectorShortTimeAntiWick_compLpL (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    vectorShortTimeAntiWick ψ hψ a ha hb (D.compLpL 2 vol u) =
      D.compLpL 2 vol (vectorShortTimeAntiWick ψ hψ a ha hb u) := by
  apply (vectorL2Coordinates vol).injective
  apply WithLp.ofLp_injective 2
  funext i
  change vectorL2Coordinates vol (vectorShortTimeAntiWick ψ hψ a ha hb (D.compLpL 2 vol u)) i =
    vectorL2Coordinates vol (D.compLpL 2 vol (vectorShortTimeAntiWick ψ hψ a ha hb u)) i
  simp only [vectorShortTimeAntiWick, vectorL2Coordinates_componentwisePacketOperator,
    vectorL2Coordinates_compLpL, packetAsRealMap, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (shortTimeAntiWick ψ hψ a ha hb).map_smul _ _

/-- The same mask on the vector negative Bessel coordinate. -/
noncomputable def vectorNegativeBesselAntiWick (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (s : ℝ) (hs : 0 ≤ s) (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1) :
    Packet →L[ℝ] Packet :=
  componentwisePacketOperator (negativeBesselAntiWick ψ hψ s hs a ha hbound)

theorem vectorL2Coordinates_vectorNegativeBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1) (u : Packet) (i : Fin 3) :
    vectorL2Coordinates volume (vectorNegativeBesselAntiWick ψ hψ s hs a ha hbound u) i =
      negativeBesselAntiWick ψ hψ s hs a ha hbound (vectorL2Coordinates volume u i) :=
  vectorL2Coordinates_componentwisePacketOperator _ u i

theorem vectorNegativeBesselAntiWick_apply_snapshot (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1) (u : Packet) :
    vectorNegativeBesselAntiWick ψ hψ s hs a ha hbound (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (vectorShortTimeAntiWick ψ hψ a ha hbound u) := by
  apply (vectorL2Coordinates volume).injective
  apply WithLp.ofLp_injective 2
  funext i
  change vectorL2Coordinates volume (vectorNegativeBesselAntiWick ψ hψ s hs a ha hbound
      (negativeBesselSnapshot s hs u)) i =
    vectorL2Coordinates volume (negativeBesselSnapshot s hs (vectorShortTimeAntiWick ψ hψ a ha hbound u)) i
  simp only [vectorNegativeBesselAntiWick, vectorShortTimeAntiWick, vectorL2Coordinates_componentwisePacketOperator,
    vectorL2Coordinates_negativeBesselSnapshot, negativeBesselAntiWick_apply_snapshot]
  rfl

theorem exists_norm_vectorNegativeBesselAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C ≥ (0 : ℝ), ∀ (a : V × V → ℝ) (ha : Measurable a) (hbound : ∀ p, |a p| ≤ 1),
      ‖vectorNegativeBesselAntiWick ψ hψ s hs a ha hbound‖ ≤ C := by
  obtain ⟨C, hC, hQ⟩ := exists_norm_negativeBesselAntiWick_le ψ hψ s hs
  exact ⟨C, hC, fun a ha hbound => norm_componentwisePacketOperator_le hC (hQ a ha hbound)⟩

/-- The manuscript's expanding closure masks on the vector negative
    Bessel coordinate. -/
noncomputable def expandingVectorNegativeBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) (m : ℕ) : Packet →L[ℝ] Packet :=
  vectorNegativeBesselAntiWick ψ hψ s hs (expandingAntiWickMask m) (measurable_expandingAntiWickMask m)
    (fun p => abs_le.mpr ⟨by linarith [(expandingAntiWickMask_mem_Icc m p).1],
      (expandingAntiWickMask_mem_Icc m p).2⟩)

theorem exists_norm_expandingVectorNegativeBesselAntiWick_le (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) :
    ∃ C : ℝ≥0, ∀ m, ‖expandingVectorNegativeBesselAntiWick ψ hψ s hs m‖ ≤ (C : ℝ) := by
  obtain ⟨C, hC, hQ⟩ := exists_norm_vectorNegativeBesselAntiWick_le ψ hψ s hs
  exact ⟨⟨C, hC⟩, fun m => hQ _ _ _⟩

theorem tendsto_expandingVectorNegativeBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s) (u : Packet) :
    Tendsto (fun m => expandingVectorNegativeBesselAntiWick ψ hψ s hs m u) atTop (𝓝 u) :=
  tendsto_componentwisePacketOperator (tendsto_negativeBesselAntiWick_expanding ψ hψ s hs) u

/-- The diffusion commutator from order one to order `-σ` for affine
    velocity vectors. -/
noncomputable def vectorAffineExpandingBesselDiffusion (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) : Packet →L[ℝ] Packet :=
  componentwisePacketOperator (affineExpandingBesselDiffusion σ hσ A m ψ hψ)

theorem exists_norm_vectorAffineExpandingBesselDiffusion_le :
    ∃ C > (0 : ℝ), ∀ (σ : ℝ) (hσ : 1 ≤ σ) (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ))
      (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1),
      ‖vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ‖ ≤
        C / antiWickMaskRadius m * ‖A.symm.toContinuousLinearMap‖ := by
  obtain ⟨C, hC, h⟩ := exists_norm_affineExpandingBesselDiffusion_le
  refine ⟨C, hC, fun σ hσ A m ψ hψ => ?_⟩
  exact norm_componentwisePacketOperator_le ((norm_nonneg _).trans (h σ hσ A m ψ hψ))
    (h σ hσ A m ψ hψ)

theorem continuous_vectorAffineExpandingBesselDiffusion {X : Type*} [TopologicalSpace X]
    {σ : ℝ} (hσ : 1 ≤ σ) {A : X → V ≃L[ℝ] V}
    (hdet : ∀ x, LinearMap.det (A x).toLinearEquiv.toLinearMap = 1)
    (hA : Continuous (fun x => (A x).toContinuousLinearMap))
    (hI : Continuous (fun x => (A x).symm.toContinuousLinearMap))
    (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ x : V, ‖ψ x‖ₑ ^ (2 : ℕ) = 1) {z : X → Packet}
    (hz : Continuous z) :
    Continuous (fun x => vectorAffineExpandingBesselDiffusion σ hσ (A x) m
      (affineAntiWickWindow (A x) ψ) (affineAntiWickWindow_normalized (A x) (hdet x) ψ hψ) (z x)) := by
  have hcomp (i : Fin 3) : Continuous (fun x => affinePacketVectorEquiv.symm (z x) i) :=
    (continuous_apply i).comp (affinePacketVectorEquiv.symm.continuous.comp hz)
  simp only [vectorAffineExpandingBesselDiffusion, componentwisePacketOperator_apply]
  exact affinePacketVectorEquiv.continuous.comp
    (continuous_pi fun i => continuous_affineExpandingBesselDiffusion hσ hdet hA hI m ψ hψ (hcomp i))

private noncomputable abbrev schwartzComponent (i : Fin 3) :=
  SchwartzMap.postcompCLM (EuclideanSpace.proj i : C³ →L[ℂ] ℂ) (E := V)

private theorem vectorL2Coordinates_toLp (f : 𝓢(V, C³)) (i : Fin 3) :
    vectorL2Coordinates vol (f.toLp 2 vol) i = (schwartzComponent i f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates vol (f.toLp 2 vol) i, f.coeFn_toLp 2 vol,
    (schwartzComponent i f).coeFn_toLp 2 vol] with x h₁ h₂ h₃
  rw [h₁, h₂, h₃, SchwartzMap.postcompCLM_apply]
  rfl

private theorem representsFourierSobolev_vectorComponent {s : ℝ} {u z : Packet}
    (h : RepresentsFourierSobolev s u z) (i : Fin 3) :
    RepresentsFourierSobolev s (vectorL2Coordinates vol u i) (vectorL2Coordinates vol z i) := by
  filter_upwards [ae_vectorL2Coordinates vol z i, ae_fourier_vectorL2Coordinates u i, h] with
    ξ hξ hFξ hzξ
  change vectorL2Coordinates vol z i ξ =
    annularSobolevWeight s ξ • (𝓕 (vectorL2Coordinates vol u i)) ξ
  rw [hξ, hFξ]
  exact congrArg (fun v : C³ => v i) hzξ

private theorem schwartzComponent_lineDerivOp (f : 𝓢(V, C³)) (i : Fin 3) (d : V) :
    schwartzComponent i (∂ₛ d f) = ∂ₛ d (schwartzComponent i f) := by
  ext x
  rw [SchwartzMap.postcompCLM_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  let P : C³ →L[ℂ] ℂ := EuclideanSpace.proj i
  let L := @packetAsRealMap C³ ℂ _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    (IsScalarTower.restrictScalars ℝ ℂ ℂ) P
  change L (fderiv ℝ (⇑f) x d) = fderiv ℝ (⇑L ∘ ⇑f) x d
  have h := L.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt
  exact (congrArg (fun T : V →L[ℝ] ℂ => T d) h.fderiv).symm

private theorem schwartzComponent_affineSchwartzDiffusion (A : V ≃L[ℝ] V) (f : 𝓢(V, C³))
    (i : Fin 3) :
    schwartzComponent i (affineSchwartzDiffusion A f) =
      affineSchwartzDiffusion A (schwartzComponent i f) := by
  simp only [affineSchwartzDiffusion, map_sum, schwartzComponent_lineDerivOp]

private theorem inner_vector_eq_sum (u v : Packet) :
    ⟪u, v⟫_ℂ = ∑ i : Fin 3, ⟪vectorL2Coordinates vol u i, vectorL2Coordinates vol v i⟫_ℂ := by
  rw [← (vectorL2Coordinates vol).inner_map_map u v, PiLp.inner_apply]

/-- The vector operator gives the physical diffusion commutator on
    Schwartz velocity and test fields. -/
theorem vectorAffineExpandingBesselDiffusion_schwartz {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (m : ℕ) (ψ : 𝓢(V, ℂ)) (f g : 𝓢(V, C³))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {u v : Packet}
    (hu : RepresentsFourierSobolev 1 (f.toLp 2 vol) u)
    (hv : RepresentsFourierSobolev σ (g.toLp 2 vol) v) :
    let Q := vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    (⟪vectorAffineExpandingBesselDiffusion σ hσ A m ψ hψ u, v⟫_ℂ).re =
      (⟪Q (f.toLp 2 vol), (affineSchwartzDiffusion A g).toLp 2 vol⟫_ℂ -
        ⟪Q ((affineSchwartzDiffusion A f).toLp 2 vol), g.toLp 2 vol⟫_ℂ).re := by
  dsimp only
  simp only [inner_vector_eq_sum, ← Finset.sum_sub_distrib, Complex.re_sum,
    vectorAffineExpandingBesselDiffusion, vectorShortTimeAntiWick,
    vectorL2Coordinates_componentwisePacketOperator, packetAsRealMap,
    vectorL2Coordinates_toLp, schwartzComponent_affineSchwartzDiffusion]
  apply Finset.sum_congr rfl
  intro i _
  have hfi := representsFourierSobolev_vectorComponent hu i
  have hgi := representsFourierSobolev_vectorComponent hv i
  rw [vectorL2Coordinates_toLp] at hfi hgi
  exact affineExpandingBesselDiffusion_schwartz hσ A m ψ (schwartzComponent i f)
    (schwartzComponent i g) hψ hfi hgi

private theorem vectorShortTimeAntiWick_inner_symm (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (a : V × V → ℝ)
    (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) (u v : Packet) :
    ⟪vectorShortTimeAntiWick ψ hψ a ha hb u, v⟫_ℂ =
      ⟪u, vectorShortTimeAntiWick ψ hψ a ha hb v⟫_ℂ := by
  simp only [inner_vector_eq_sum, vectorShortTimeAntiWick, vectorL2Coordinates_componentwisePacketOperator,
    packetAsRealMap]
  apply Finset.sum_congr rfl
  intro i _
  let Q := shortTimeAntiWick ψ hψ a ha hb
  have hQ : Q.adjoint = Q := antiWick_adjoint_eq (shortTimeFourierIsometry ψ hψ) ha hb
  have h := ContinuousLinearMap.adjoint_inner_left Q (vectorL2Coordinates vol v i)
    (vectorL2Coordinates vol u i)
  rwa [hQ] at h

/-- The anti-Wick operator on the positive Fourier Sobolev coordinate,
    obtained by duality with the negative coordinate. -/
noncomputable def vectorPositiveBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) : Packet →L[ℝ] Packet := by
  let I : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
  letI : InnerProductSpace ℝ Packet := I
  exact (vectorNegativeBesselAntiWick ψ hψ s hs a ha hb).adjoint

theorem physical_vectorPositiveBesselAntiWick (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (s : ℝ) (hs : 0 ≤ s)
    (a : V × V → ℝ) (ha : Measurable a) (hb : ∀ p, |a p| ≤ 1) (u : Packet) :
    physicalFourierSobolev s hs (vectorPositiveBesselAntiWick ψ hψ s hs a ha hb u) =
      vectorShortTimeAntiWick ψ hψ a ha hb (physicalFourierSobolev s hs u) := by
  let I : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
  letI : InnerProductSpace ℝ Packet := I
  let Q := vectorShortTimeAntiWick ψ hψ a ha hb
  let N := vectorNegativeBesselAntiWick ψ hψ s hs a ha hb
  let R := physicalFourierSobolev (F := C³) s hs
  let J := negativeBesselSnapshot (F := C³) s hs
  have hpair (q z : Packet) : (⟪q, R z⟫_ℂ).re = (⟪J q, z⟫_ℂ).re :=
    congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ _ _ (represents_physicalFourierSobolev s hs z)
      (represents_negativeBesselSnapshot s hs q)).symm
  apply ext_inner_left ℝ
  intro q
  let U := vectorPositiveBesselAntiWick ψ hψ s hs a ha hb
  change (⟪q, R (U u)⟫_ℂ).re = (⟪q, Q (R u)⟫_ℂ).re
  calc
    _ = (⟪J q, U u⟫_ℂ).re := hpair q _
    _ = (⟪N (J q), u⟫_ℂ).re :=
      @ContinuousLinearMap.adjoint_inner_right ℝ Packet Packet _ _ _ I I _ _ N (J q) u
    _ = (⟪J (Q q), u⟫_ℂ).re :=
      congrArg (fun w : Packet => (⟪w, u⟫_ℂ).re)
        (vectorNegativeBesselAntiWick_apply_snapshot ψ hψ s hs a ha hb q)
    _ = (⟪Q q, R u⟫_ℂ).re := (hpair (Q q) u).symm
    _ = _ := congrArg Complex.re (vectorShortTimeAntiWick_inner_symm ψ hψ a ha hb q (R u))

/-- The internal projection error for the expanding vector anti-Wick
    operators. The essential velocity bound may be supplied by the
    annular cutoff and weighted Fourier tail. -/
theorem eventually_uniform_expandingAntiWick_internal_projection_error
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {s : ℝ} (hs : 1 ≤ s) {K : Set Packet} (hK : IsCompact K)
    {M : ℝ≥0} (hM : ∀ u ∈ K, ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ (M : ℝ))
    {G : Set ((C³ →L[ℂ] C³) × (C³ →L[ℂ] C³))} (hG : IsCompact G)
    (hvalid : ∀ a ∈ G, Function.LeftInverse a.2 a.1 ∧ Function.RightInverse a.2 a.1) :
    ∃ S : K → Lp ComplexPressureStress 2 (volume : Measure V),
      (∀ u : K, (S u : V → ComplexPressureStress) =ᵐ[volume]
        fun x => velocityPressureStress (u.val x) (u.val x)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (D : C³ ≃L[ℂ] C³),
        (D.toContinuousLinearMap, D.symm.toContinuousLinearMap) ∈ G → ∀ u : K,
        let z := affineBesselStressDivergence D s hs (S u)
        ‖z - expandingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs) n z‖ < ε := by
  let Q := expandingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs)
  obtain ⟨C, hC⟩ := exists_norm_expandingVectorNegativeBesselAntiWick_le ψ hψ s (zero_le_one.trans hs)
  exact eventually_uniform_affineBessel_internal_projection_error hs hK hM hG hvalid Q hC
    (tendsto_expandingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs))

/-- Uniform weighted annular tails supply the essential bound needed
    for the internal projection estimate on spatially cut off fields. -/
theorem eventually_uniform_expandingAntiWick_internal_projection_error_of_annular_tails
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {s : ℝ} (hs : 1 ≤ s) {K : Set Packet} (hK : IsCompact K)
    {B : Set V} (hB : IsCompact B) (p : 𝓢(V, ℂ)) (hp : ∀ ξ ∉ B, p ξ = 0)
    {E : ℝ} (hE : 0 ≤ E)
    (hTail : ∀ u ∈ K,
      let g (ξ : V) := ((annularSobolevWeight 2 ξ : ℂ) * (1 - p ξ)) • (𝓕 u) ξ
      MemLp g 2 volume ∧ (eLpNorm g 2 volume).toReal ≤ E)
    {G : Set ((C³ →L[ℂ] C³) × (C³ →L[ℂ] C³))} (hG : IsCompact G)
    (hvalid : ∀ a ∈ G, Function.LeftInverse a.2 a.1 ∧ Function.RightInverse a.2 a.1) :
    ∃ S : K → Lp ComplexPressureStress 2 (volume : Measure V),
      (∀ u : K, (S u : V → ComplexPressureStress) =ᵐ[volume]
        fun x => velocityPressureStress (u.val x) (u.val x)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ (D : C³ ≃L[ℂ] C³),
        (D.toContinuousLinearMap, D.symm.toContinuousLinearMap) ∈ G → ∀ u : K,
        let z := affineBesselStressDivergence D s hs (S u)
        ‖z - expandingVectorNegativeBesselAntiWick ψ hψ s (zero_le_one.trans hs) n z‖ < ε := by
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (continuous_id : Continuous (id : Packet → Packet)).continuousOn
  let C := Real.sqrt ((volume : Measure V) B).toReal * SchwartzMap.seminorm ℂ 0 0 p
  have hC : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (apply_nonneg _ _)
  have hInv : 0 ≤ inverseBesselWeightTwoNorm := ENNReal.toReal_nonneg
  let M : ℝ≥0 := ⟨C * max A 0 + inverseBesselWeightTwoNorm * E,
    add_nonneg (mul_nonneg hC (le_max_right _ _)) (mul_nonneg hInv hE)⟩
  have hM (u : Packet) (hu : u ∈ K) : ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ (M : ℝ) := by
    obtain ⟨hg, hgnorm⟩ := hTail u hu
    filter_upwards [ae_norm_le_of_annular_fourier_tail hB p hp u hg] with x hx
    exact hx.trans (add_le_add (mul_le_mul_of_nonneg_left ((hA u hu).trans (le_max_left _ _)) hC)
      (mul_le_mul_of_nonneg_left hgnorm hInv))
  exact eventually_uniform_expandingAntiWick_internal_projection_error ψ hψ hs hK hM hG hvalid

end NavierStokes
