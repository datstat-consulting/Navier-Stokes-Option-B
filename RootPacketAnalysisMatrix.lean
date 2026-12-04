import RootChannelVelocity

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol
local notation "Signal" => Lp ℂ 2 vol
local notation "PhasePacket" => Lp C³ 2 phaseVolume

private theorem vectorL2Coordinates_compLpL_matrix {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (D : C³ →L[ℂ] C³) (u : Lp C³ 2 μ) (i : Fin 3) :
    vectorL2Coordinates μ (D.compLpL 2 μ u) i =
      ∑ j : Fin 3, (D (EuclideanSpace.basisFun (Fin 3) ℂ j) i) • vectorL2Coordinates μ u j := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) μ
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  let f (j : Fin 3) : Lp ℂ 2 μ := (D (e j) i) • C u j
  have hsum (S : Finset (Fin 3)) :
      ((∑ j ∈ S, f j : Lp ℂ 2 μ) : X → ℂ) =ᵐ[μ] fun x => ∑ j ∈ S, f j x := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := μ) (p := 2) (E := ℂ))
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [ih, Lp.coeFn_add (f j) (∑ k ∈ S, f k)] with x hx h
      simpa only [Finset.sum_insert hj, Pi.add_apply, hx] using h
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates μ (D.compLpL 2 μ u) i,
    D.coeFn_compLpL (p := 2) (μ := μ) u, hsum Finset.univ,
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (D (e j) i) (C u j)),
    ae_all_iff.mpr (ae_vectorL2Coordinates μ u)] with x hi hD hs hsmul hu
  change (C (D.compLpL 2 μ u) i) x = (∑ j : Fin 3, f j) x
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
      rw [show f j x = (D (e j) i) • C u j x from hsmul j, hu j]
      rfl

/-- A matrix that is constant on a spatial slice acts by the same matrix
    on the three packet coefficients at every phase point. -/
theorem rootVelocityPacketAnalysis_compLpL (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    rootVelocityPacketAnalysis p hp hb ψ hψ (D.compLpL 2 vol u) =
      D.compLpL 2 phaseVolume (rootVelocityPacketAnalysis p hp hb ψ hψ u) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let P := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let A := (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.comp (rootFourierBand p hp hb)
  let W := rootVelocityPacketAnalysis p hp hb ψ hψ
  have hW (v : Packet) (i : Fin 3) : P (W v) i = A (C v i) := by
    change P (P.symm (WithLp.toLp 2 fun j => A (C v j))) i = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  apply P.injective
  apply WithLp.ofLp_injective 2
  funext i
  change P (W (D.compLpL 2 vol u)) i = P (D.compLpL 2 phaseVolume (W u)) i
  rw [hW, vectorL2Coordinates_compLpL_matrix, vectorL2Coordinates_compLpL_matrix, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hW]

theorem integral_sq_rootVelocityPacketAnalysis_compLpL_le
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (D : C³ →L[ℂ] C³) (u : Packet) (T : Set (V × V)) :
    (∫ z in T, ‖rootVelocityPacketAnalysis p hp hb ψ hψ (D.compLpL 2 vol u) z‖ ^ 2 ∂phaseVolume) ≤
      ‖D‖ ^ 2 * ∫ z in T, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  rw [rootVelocityPacketAnalysis_compLpL, ← integral_const_mul]
  let v := rootVelocityPacketAnalysis p hp hb ψ hψ u
  let w := D.compLpL 2 phaseVolume v
  have hi (f : PhasePacket) : Integrable (fun z => ‖f z‖ ^ 2) phaseVolume :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  apply integral_mono_ae (hi w).integrableOn ((hi v).const_mul _).integrableOn
  filter_upwards [ae_restrict_of_ae (D.coeFn_compLpL v)] with z hz
  change ‖w z‖ ^ 2 ≤ ‖D‖ ^ 2 * ‖v z‖ ^ 2
  rw [show w z = D (v z) from hz, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) _

#print axioms rootVelocityPacketAnalysis_compLpL
#print axioms integral_sq_rootVelocityPacketAnalysis_compLpL_le

end NavierStokes
