import AffineAnnularEnergyTest

/-!
# Affine transport across the outer annular cutoff

On Schwartz fields the commutator with the complementary cutoff has
the Fourier symbol obtained by differentiating the cutoff along the
transpose of the linear transport field.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "Field" => 𝓢(V, C³)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol

noncomputable local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem innerLinearWeight_hasTemperateGrowth (a : V) :
    Function.HasTemperateGrowth (fun x : V => ⟪x, a⟫_ℝ) := by
  have h : (fun x : V => ⟪x, a⟫_ℝ) = (innerSL ℝ a : V →L[ℝ] ℝ) :=
    funext fun x => (real_inner_comm x a).symm
  rw [h]
  exact (innerSL ℝ a).hasTemperateGrowth

private noncomputable def schwartzLinearWeight (a : V) : Field → Field :=
  SchwartzMap.smulLeftCLM C³ (fun x : V => ⟪x, a⟫_ℝ)

private theorem schwartzLinearWeight_apply (a : V) (f : Field) (x : V) :
    schwartzLinearWeight a f x = ⟪x, a⟫_ℝ • f x :=
  SchwartzMap.smulLeftCLM_apply_apply (innerLinearWeight_hasTemperateGrowth a) f x

private noncomputable def schwartzRankOneTransport (a b : V) (f : Field) : Field :=
  schwartzLinearWeight a (∂ₛ b f)

private theorem fourier_schwartzRankOneTransport (a b : V) (f : Field) :
    (𝓕 (schwartzRankOneTransport a b f) : Field) = -∂ₛ a (schwartzLinearWeight b (𝓕 f)) := by
  let c : ℂ := 2 * Real.pi * Complex.I
  have hc : c ≠ 0 := by dsimp [c]; simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h := SchwartzMap.lineDerivOp_fourier_eq (∂ₛ b f) a
  rw [SchwartzMap.fourier_lineDerivOp_eq, LineDeriv.lineDerivOp_smul] at h
  change c • ∂ₛ a (schwartzLinearWeight b (𝓕 f)) =
    𝓕 ((-c) • schwartzRankOneTransport a b f) at h
  simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_smul] at h
  change c • ∂ₛ a (schwartzLinearWeight b (𝓕 f)) =
    (-c) • (𝓕 (schwartzRankOneTransport a b f) : Field) at h
  have he := congrArg (fun f' : Field => c⁻¹ • f') h
  simp only [neg_smul, smul_neg, smul_smul, inv_mul_cancel₀ hc, one_smul] at he
  rw [he, neg_neg]

private noncomputable def schwartzMultiply (p : 𝓢(V, ℂ)) : Field →L[ℂ] Field :=
  SchwartzMap.smulLeftCLM C³ (⇑p)

private theorem schwartzMultiply_apply (p : 𝓢(V, ℂ)) (f : Field) (ξ : V) :
    schwartzMultiply p f ξ = p ξ • f ξ :=
  SchwartzMap.smulLeftCLM_apply_apply p.hasTemperateGrowth f ξ

private theorem lineDeriv_schwartzMultiply (a : V) (p : 𝓢(V, ℂ)) (f : Field) :
    ∂ₛ a (schwartzMultiply p f) =
      schwartzMultiply p (∂ₛ a f) + schwartzMultiply (∂ₛ a p) f := by
  apply SchwartzMap.ext
  intro ξ
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.add_apply, schwartzMultiply_apply,
    schwartzMultiply_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (⇑(schwartzMultiply p f)) = fun z => p z • f z :=
    funext fun z => schwartzMultiply_apply p f z
  rw [he]
  have h := @HasFDerivAt.smul ℝ _ V _ _ C³ _ _ (⇑f) (fderiv ℝ (⇑f) ξ) ξ
    ℂ _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) (⇑p) (fderiv ℝ (⇑p) ξ)
    (p.hasFDerivAt ξ) (f.hasFDerivAt ξ)
  exact congrArg (fun L : V →L[ℝ] C³ => L a) h.fderiv

private theorem schwartzLinearWeight_multiply (a : V) (p : 𝓢(V, ℂ)) (f : Field) :
    schwartzLinearWeight a (schwartzMultiply p f) = schwartzMultiply p (schwartzLinearWeight a f) := by
  apply SchwartzMap.ext
  intro ξ
  simp only [schwartzLinearWeight_apply, schwartzMultiply_apply]
  exact smul_comm _ _ _

/-- The physical outer annular multiplier on Schwartz fields. -/
noncomputable def schwartzAnnularCutoff (p : 𝓢(V, ℂ)) (f : Field) : Field :=
  𝓕⁻ (schwartzMultiply p (𝓕 f))

private theorem fourier_schwartzAnnularCutoff (p : 𝓢(V, ℂ)) (f : Field) :
    (𝓕 (schwartzAnnularCutoff p f) : Field) = schwartzMultiply p (𝓕 f) :=
  FourierInvPair.fourier_fourierInv_eq _

private theorem fourier_rankOne_complement_commutator (a b : V) (p : 𝓢(V, ℂ)) (f : Field) (ξ : V) :
    (𝓕 (schwartzAnnularCutoff p (schwartzRankOneTransport a b f) -
      schwartzRankOneTransport a b (schwartzAnnularCutoff p f)) : Field) ξ =
      (⟪ξ, b⟫_ℝ • (∂ₛ a p) ξ) • (𝓕 f : Field) ξ := by
  rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub]
  simp only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.sub_apply]
  rw [fourier_schwartzAnnularCutoff, fourier_schwartzRankOneTransport,
    fourier_schwartzRankOneTransport, fourier_schwartzAnnularCutoff, schwartzLinearWeight_multiply,
    lineDeriv_schwartzMultiply]
  simp only [map_neg, SchwartzMap.neg_apply, SchwartzMap.add_apply,
    schwartzMultiply_apply, schwartzLinearWeight_apply]
  have h : (∂ₛ a p) ξ • (⟪ξ, b⟫_ℝ • (𝓕 f : Field) ξ) =
      (⟪ξ, b⟫_ℝ • (∂ₛ a p) ξ) • (𝓕 f : Field) ξ := by
    exact (smul_comm ⟪ξ, b⟫_ℝ ((∂ₛ a p) ξ) ((𝓕 f : Field) ξ)).symm.trans
      (smul_assoc ⟪ξ, b⟫_ℝ ((∂ₛ a p) ξ) ((𝓕 f : Field) ξ)).symm
  rw [h]
  abel

private noncomputable abbrev axis (i : Fin 3) : V := EuclideanSpace.basisFun (Fin 3) ℝ i

private theorem inner_axis (z : V) (i : Fin 3) : ⟪z, axis i⟫_ℝ = z i := by
  have h : ⟪axis i, z⟫_ℝ = z i := by
    simpa only [axis, EuclideanSpace.basisFun_apply, map_one, one_mul] using
      (EuclideanSpace.inner_single_left (𝕜 := ℝ) i 1 z)
  exact (real_inner_comm z (axis i)).symm.trans h

private theorem sum_inner_axis_smul (z : V) : ∑ i : Fin 3, ⟪z, axis i⟫_ℝ • axis i = z := by
  simp only [inner_axis]
  simpa only [EuclideanSpace.basisFun_repr, axis] using
    (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr z

/-- The linear spatial transport with velocity `x ↦ B x`. -/
noncomputable def schwartzAffineLinearTransport (B : V →L[ℝ] V) (f : Field) : Field :=
  ∑ i : Fin 3, schwartzRankOneTransport (B.adjoint (axis i)) (axis i) f

theorem schwartzAffineLinearTransport_apply (B : V →L[ℝ] V) (f : Field) (x : V) :
    schwartzAffineLinearTransport B f x = fderiv ℝ (⇑f) x (B x) := by
  simp only [schwartzAffineLinearTransport, schwartzRankOneTransport, SchwartzMap.sum_apply,
    schwartzLinearWeight_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have h (i : Fin 3) : ⟪x, B.adjoint (axis i)⟫_ℝ = ⟪B x, axis i⟫_ℝ :=
    (ContinuousLinearMap.adjoint_inner_right B x (axis i))
  simp only [h]
  conv_rhs => rw [← sum_inner_axis_smul (B x), map_sum]
  simp only [map_smul]

/-- The Fourier symbol of the commutator with the complementary outer
    cutoff. It has the sign corresponding to `[T, I - P] = P T - T P`. -/
noncomputable def schwartzAffineAnnularTransportSymbol (B : V →L[ℝ] V) (p : 𝓢(V, ℂ)) : 𝓢(V, ℂ) :=
  ∑ i : Fin 3, SchwartzMap.smulLeftCLM ℂ (fun ξ : V => ⟪ξ, axis i⟫_ℝ)
    (∂ₛ (B.adjoint (axis i)) p)

theorem schwartzAffineAnnularTransportSymbol_apply (B : V →L[ℝ] V) (p : 𝓢(V, ℂ)) (ξ : V) :
    schwartzAffineAnnularTransportSymbol B p ξ = fderiv ℝ (⇑p) ξ (B.adjoint ξ) := by
  have h (i : Fin 3) := SchwartzMap.smulLeftCLM_apply_apply
    (innerLinearWeight_hasTemperateGrowth (axis i)) (∂ₛ (B.adjoint (axis i)) p) ξ
  simp only [schwartzAffineAnnularTransportSymbol, SchwartzMap.sum_apply, h,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : (∑ i : Fin 3, ⟪ξ, axis i⟫_ℝ • B.adjoint (axis i)) = B.adjoint ξ := by
    calc
      _ = B.adjoint (∑ i : Fin 3, ⟪ξ, axis i⟫_ℝ • axis i) := by
        rw [map_sum]
        simp only [map_smul]
      _ = _ := congrArg B.adjoint (sum_inner_axis_smul ξ)
  conv_rhs => rw [← he, map_sum]
  simp only [map_smul]
  rfl

private theorem schwartzAffineLinearTransport_sub (B : V →L[ℝ] V) (f g : Field) :
    schwartzAffineLinearTransport B (f - g) = schwartzAffineLinearTransport B f -
      schwartzAffineLinearTransport B g := by
  have h (a : V) : ∂ₛ a (f - g) = ∂ₛ a f - ∂ₛ a g := by
    apply SchwartzMap.ext
    intro x
    simp only [SchwartzMap.sub_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
    exact congrArg (fun L : V →L[ℝ] C³ => L a) ((f.hasFDerivAt x).sub (g.hasFDerivAt x)).fderiv
  simp only [schwartzAffineLinearTransport, schwartzRankOneTransport, h,
    schwartzLinearWeight, map_sub, Finset.sum_sub_distrib]

/-- The exact affine transport contribution to the collar commutator. -/
theorem fourier_schwartzAffineLinearTransport_annularCollar (B : V →L[ℝ] V)
    (p : 𝓢(V, ℂ)) (f : Field) (ξ : V) :
    (𝓕 (schwartzAffineLinearTransport B (f - schwartzAnnularCutoff p f) -
      (schwartzAffineLinearTransport B f -
        schwartzAnnularCutoff p (schwartzAffineLinearTransport B f))) : Field) ξ =
      schwartzAffineAnnularTransportSymbol B p ξ • (𝓕 f : Field) ξ := by
  rw [schwartzAffineLinearTransport_sub,
    show schwartzAffineLinearTransport B f - schwartzAffineLinearTransport B (schwartzAnnularCutoff p f) -
        (schwartzAffineLinearTransport B f - schwartzAnnularCutoff p (schwartzAffineLinearTransport B f)) =
      schwartzAnnularCutoff p (schwartzAffineLinearTransport B f) -
        schwartzAffineLinearTransport B (schwartzAnnularCutoff p f) by abel]
  rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub]
  simp only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.sub_apply]
  rw [fourier_schwartzAnnularCutoff]
  simp only [schwartzAffineLinearTransport, FourierTransform.fourier_sum, map_sum, SchwartzMap.sum_apply,
    ← Finset.sum_sub_distrib]
  have h (i : Fin 3) := fourier_rankOne_complement_commutator (B.adjoint (axis i)) (axis i) p f ξ
  simp only [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sub] at h
  simp only [SchwartzMap.fourierTransformCLM_apply, SchwartzMap.sub_apply, fourier_schwartzAnnularCutoff] at h
  simp only [h, schwartzAffineAnnularTransportSymbol, SchwartzMap.sum_apply,
    fun i : Fin 3 => SchwartzMap.smulLeftCLM_apply_apply
      (innerLinearWeight_hasTemperateGrowth (axis i)) (∂ₛ (B.adjoint (axis i)) p) ξ, Finset.sum_smul]
  rfl

/-- The affine commutator symbol vanishes wherever the cutoff is
    constant on a neighborhood. -/
theorem schwartzAffineAnnularTransportSymbol_eq_zero_of_eqOn
    (B : V →L[ℝ] V) (p : 𝓢(V, ℂ)) {O : Set V} (hO : IsOpen O) {c : ℂ}
    (hp : EqOn p (fun _ => c) O) : EqOn (schwartzAffineAnnularTransportSymbol B p) (fun _ => 0) O := by
  intro ξ hξ
  have hmem : ∀ᶠ z in 𝓝 ξ, z ∈ O := hO.mem_nhds hξ
  have hlocal : (⇑p : V → ℂ) =ᶠ[𝓝 ξ] fun _ => c := hmem.mono fun z hz => hp hz
  change schwartzAffineAnnularTransportSymbol B p ξ = 0
  rw [schwartzAffineAnnularTransportSymbol_apply, hlocal.fderiv_eq (𝕜 := ℝ),
    (hasFDerivAt_const (x := ξ) (c := c)).fderiv, ContinuousLinearMap.zero_apply]

/-- The Schwartz cutoff agrees with the physical `L²` Fourier multiplier. -/
theorem schwartzAnnularCutoff_toLp (p : 𝓢(V, ℂ)) (f : Field) :
    (schwartzAnnularCutoff p f).toLp 2 vol = affineAnnularVelocity p (f.toLp 2 vol) := by
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 ((schwartzAnnularCutoff p f).toLp 2 vol) : Packet) =
    𝓕 (affineAnnularVelocity p (f.toLp 2 vol))
  have h (u : Packet) : (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  rw [SchwartzMap.toLp_fourier_eq, fourier_schwartzAnnularCutoff, h, SchwartzMap.toLp_fourier_eq]
  apply Lp.ext
  filter_upwards [(schwartzMultiply p (𝓕 f)).coeFn_toLp 2 vol, (𝓕 f : Field).coeFn_toLp 2 vol,
    coeFn_schwartzCutoffL2 p ((𝓕 f : Field).toLp 2 vol)] with ξ h₁ h₂ h₃
  rw [h₁, h₃, h₂, schwartzMultiply_apply]

/-- On Schwartz fields the affine commutator is realized by a bounded
    scalar multiplier on the physical `L²` space. -/
theorem schwartzAffineLinearTransport_annularCollar_toLp
    (B : V →L[ℝ] V) (p : 𝓢(V, ℂ)) (f : Field) :
    (schwartzAffineLinearTransport B (f - schwartzAnnularCutoff p f) -
      (schwartzAffineLinearTransport B f -
        schwartzAnnularCutoff p (schwartzAffineLinearTransport B f))).toLp 2 vol =
      affineAnnularVelocity (schwartzAffineAnnularTransportSymbol B p) (f.toLp 2 vol) := by
  rw [← schwartzAnnularCutoff_toLp]
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (_ : Packet) : Packet) = 𝓕 ((schwartzAnnularCutoff _ f).toLp 2 vol)
  rw [SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, fourier_schwartzAnnularCutoff]
  apply congrArg (fun g : Field => g.toLp 2 vol)
  apply SchwartzMap.ext
  intro ξ
  rw [fourier_schwartzAffineLinearTransport_annularCollar, schwartzMultiply_apply]

set_option maxHeartbeats 500000 in
/-- The projected affine commutator extends as an order-zero operator on
    physical `L²`. Its bound uses the cutoff and its weighted first derivative. -/
theorem norm_affineAnnularProjectedTransportCommutator_le
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) (u : Packet) :
    ‖affineAnnularVelocity p (affineAnnularVelocity (schwartzAffineAnnularTransportSymbol B p) u)‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 p * SchwartzMap.seminorm ℂ 1 1 p) * ‖B.adjoint‖ * ‖u‖ := by
  let L := SchwartzMap.seminorm ℂ 1 1 p
  let P := SchwartzMap.seminorm ℂ 0 0 p
  have hL : 0 ≤ L := apply_nonneg _ _
  have hP : 0 ≤ P := apply_nonneg _ _
  let q := schwartzAffineAnnularTransportSymbol B p
  have hq : SchwartzMap.seminorm ℂ 0 0 q ≤ L * ‖B.adjoint‖ := by
    apply SchwartzMap.seminorm_le_bound ℂ 0 0 q (mul_nonneg hL (norm_nonneg _))
    intro ξ
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero]
    have hbound : ‖ξ‖ * ‖fderiv ℝ (⇑p) ξ‖ ≤ L := by
      simpa only [pow_one, norm_iteratedFDeriv_one] using SchwartzMap.le_seminorm ℂ 1 1 p ξ
    rw [show q ξ = fderiv ℝ (⇑p) ξ (B.adjoint ξ) from schwartzAffineAnnularTransportSymbol_apply B p ξ]
    calc
      _ ≤ ‖fderiv ℝ (⇑p) ξ‖ * ‖B.adjoint ξ‖ := (fderiv ℝ (⇑p) ξ).le_opNorm _
      _ ≤ ‖fderiv ℝ (⇑p) ξ‖ * (‖B.adjoint‖ * ‖ξ‖) :=
        mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm ξ) (norm_nonneg _)
      _ = (‖ξ‖ * ‖fderiv ℝ (⇑p) ξ‖) * ‖B.adjoint‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  calc
    _ ≤ P * ‖affineAnnularVelocity q u‖ := norm_affineAnnularVelocity_le p _
    _ ≤ P * (SchwartzMap.seminorm ℂ 0 0 q * ‖u‖) :=
      mul_le_mul_of_nonneg_left (norm_affineAnnularVelocity_le q _) hP
    _ ≤ P * ((L * ‖B.adjoint‖) * ‖u‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hq (norm_nonneg _)) hP
    _ = _ := by change _ = (P * L) * ‖B.adjoint‖ * ‖u‖; ring

theorem norm_projectedAffineTransportAnnularCollar_le
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) (f : Field) :
    ‖affineAnnularVelocity p ((schwartzAffineLinearTransport B (f - schwartzAnnularCutoff p f) -
      (schwartzAffineLinearTransport B f -
        schwartzAnnularCutoff p (schwartzAffineLinearTransport B f))).toLp 2 vol)‖ ≤
      (SchwartzMap.seminorm ℂ 0 0 p * SchwartzMap.seminorm ℂ 1 1 p) * ‖B.adjoint‖ * ‖f.toLp 2 vol‖ := by
  rw [schwartzAffineLinearTransport_annularCollar_toLp]
  exact norm_affineAnnularProjectedTransportCommutator_le p B (f.toLp 2 vol)

end NavierStokes
