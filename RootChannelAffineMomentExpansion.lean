import RootChannelGradientMoment
import AffineAnnularTransport

open scoped InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private theorem sum_coordinate_smul_basis (x : V) : ∑ i, x i • e i = x := by
  simpa only [EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x

/-- Each scalar component of the affine drift is a finite sum of the
fixed-coordinate spatial gradient moments. -/
theorem postcomp_schwartzAffineLinearTransport_eq_sum_spatialGradientMoment
    (B : V →L[ℝ] V) (w : 𝓢(V, C³)) (P : C³ →L[ℂ] ℂ) (x : V) :
    P (schwartzAffineLinearTransport B w x) = ∑ i : Fin 3, ∑ j : Fin 3,
      (B (e j)) i • rootChannelSpatialGradientMoment (e i) (e j) (w.postcompCLM P) x := by
  let u := w.postcompCLM P
  let D : V →L[ℝ] ℂ := fderiv ℝ (u : V → ℂ) x
  let P₀ : C³ →L[ℝ] ℂ :=
    { toFun := P
      map_add' := P.map_add
      map_smul' := fun r y => by
        change P (r • y) = r • P y
        simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using P.map_smul (r : ℂ) y
      cont := P.continuous }
  have hu : (u : V → ℂ) = fun y => P (w y) := funext (SchwartzMap.postcompCLM_apply P w)
  have hD : D = P₀.comp (fderiv ℝ (w : V → C³) x) := by
    change fderiv ℝ (u : V → ℂ) x = _
    rw [hu]
    exact (P₀.hasFDerivAt.comp x (w.hasFDerivAt x)).fderiv
  have hCoordinate (i : Fin 3) : (B x) i = ∑ j : Fin 3, x j * (B (e j)) i := by
    let E : V →L[ℝ] ℝ := (EuclideanSpace.proj i).comp B
    change E x = _
    conv_lhs => rw [← sum_coordinate_smul_basis x]
    simp [map_sum, E, map_smul, smul_eq_mul]
  have hMoment (i j : Fin 3) : rootChannelSpatialGradientMoment (e i) (e j) u x = x j • D (e i) := by
    have hTemperate : Function.HasTemperateGrowth (fun y : V => ⟪e j, y⟫_ℝ) :=
      (innerSL ℝ (e j)).hasTemperateGrowth
    rw [rootChannelSpatialGradientMoment, SchwartzMap.smulLeftCLM_apply_apply hTemperate,
      SchwartzMap.lineDerivOp_apply_eq_fderiv]
    change ⟪e j, x⟫_ℝ • D (e i) = _
    exact congrArg (fun r : ℝ => r • D (e i)) (EuclideanSpace.basisFun_inner (𝕜 := ℝ) (ι := Fin 3) x j)
  rw [schwartzAffineLinearTransport_apply]
  calc
    _ = D (B x) := congrArg (fun A : V →L[ℝ] ℂ => A (B x)) hD.symm
    _ = ∑ i : Fin 3, (B x) i • D (e i) := by
      conv_lhs => rw [← sum_coordinate_smul_basis (B x)]
      simp only [map_sum, map_smul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      rw [hCoordinate]
      let L : ℝ →L[ℝ] ℂ := ContinuousLinearMap.toSpanSingleton ℝ (D (e i))
      change L (∑ j : Fin 3, x j * (B (e j)) i) = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro j _
      change ((x j * (B (e j)) i) : ℝ) • D (e i) =
        (B (e j)) i • rootChannelSpatialGradientMoment (e i) (e j) u x
      rw [hMoment]
      simp only [Complex.real_smul, Complex.ofReal_mul]
      ring

end NavierStokes
