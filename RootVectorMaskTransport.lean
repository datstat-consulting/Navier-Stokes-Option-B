import RootChannelVelocity

/-!
# Transport of a finite root collar

A scalar intertwining identity for each actual shell gives an identity for
the finite velocity sum. A constant matrix on the velocity components can
be included in the transport.
-/

open Filter MeasureTheory
open scoped ENNReal SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

private noncomputable abbrev coordinates :=
  vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol

/-- Apply the same spatial operator to every velocity component. -/
noncomputable def rootVectorSignalTransport
    (U : Signal →L[ℂ] Signal) (u : Packet) : Packet :=
  coordinates.symm (WithLp.toLp 2 fun i => U (coordinates u i))

theorem vectorL2Coordinates_rootVectorSignalTransport
    (U : Signal →L[ℂ] Signal) (u : Packet) (i : Fin 3) :
    coordinates (rootVectorSignalTransport U u) i = U (coordinates u i) := by
  rw [rootVectorSignalTransport, LinearIsometryEquiv.apply_symm_apply]

private theorem coordinates_constant_matrix (D : C³ →L[ℂ] C³) (u : Packet) (i : Fin 3) :
    coordinates (D.compLpL 2 vol u) i =
      ∑ j : Fin 3, (D (EuclideanSpace.basisFun (Fin 3) ℂ j) i) • coordinates u j := by
  let e := EuclideanSpace.basisFun (Fin 3) ℂ
  let f (j : Fin 3) : Signal := (D (e j) i) • coordinates u j
  have hsum (S : Finset (Fin 3)) :
      ((∑ j ∈ S, f j : Signal) : V → ℂ) =ᵐ[vol] fun x => ∑ j ∈ S, f j x := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := ℂ))
    | insert j S hj ih =>
      rw [Finset.sum_insert hj]
      filter_upwards [ih, Lp.coeFn_add (f j) (∑ k ∈ S, f k)] with x hx h
      simpa only [Finset.sum_insert hj, Pi.add_apply, hx] using h
  apply Lp.ext
  filter_upwards [ae_vectorL2Coordinates vol (D.compLpL 2 vol u) i,
    D.coeFn_compLpL (p := 2) (μ := vol) u, hsum Finset.univ,
    ae_all_iff.mpr (fun j => Lp.coeFn_smul (D (e j) i) (coordinates u j)),
    ae_all_iff.mpr (ae_vectorL2Coordinates vol u)] with x hi hD hs hsmul hu
  change (coordinates (D.compLpL 2 vol u) i) x = (∑ j : Fin 3, f j) x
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
      rw [show f j x = (D (e j) i) • coordinates u j x from hsmul j, hu j]
      rfl

theorem rootVectorSignalTransport_compLpL
    (U : Signal →L[ℂ] Signal) (D : C³ →L[ℂ] C³) (u : Packet) :
    rootVectorSignalTransport U (D.compLpL 2 vol u) =
      D.compLpL 2 vol (rootVectorSignalTransport U u) := by
  apply coordinates.injective
  apply WithLp.ofLp_injective 2
  funext i
  change coordinates (rootVectorSignalTransport U (D.compLpL 2 vol u)) i =
    coordinates (D.compLpL 2 vol (rootVectorSignalTransport U u)) i
  simp only [vectorL2Coordinates_rootVectorSignalTransport, coordinates_constant_matrix, map_sum, map_smul]

private noncomputable def finiteRootChannelMap {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1) :
    Signal →L[ℂ] Signal :=
  ∑ j ∈ S, (rootFourierBand (p j) (hp j) (hb j)).comp
    ((shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j)).comp
      (rootFourierBand (p j) (hp j) (hb j)))

private theorem finiteRootChannelMap_apply {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : Signal) :
    finiteRootChannelMap S p hp hb ψ hψ a ha hab u = finiteRootChannel S p hp hb ψ hψ a ha hab u := by
  simp only [finiteRootChannelMap, finiteRootChannel, ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.comp_apply]

private theorem finiteRootVelocity_eq_transport {ι : Type*} (S : Finset ι)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (u : Packet) :
    finiteRootVelocity S p hp hb ψ hψ a ha hab u =
      rootVectorSignalTransport (finiteRootChannelMap S p hp hb ψ hψ a ha hab) u := by
  simp only [finiteRootVelocity, rootVectorSignalTransport, finiteRootChannelMap_apply]

/-- Transport the actual finite collar when each banded anti-Wick factor
    intertwines with the same spatial operator. The input velocity and its
    masked output are transformed by the same constant covector map. -/
theorem finiteRootVelocity_transport_of_matched_channels {ι : Type*} (S : Finset ι)
    (p pRoot : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpRoot : ∀ j, Measurable (pRoot j)) (hbRoot : ∀ j ξ, |pRoot j ξ| ≤ 1)
    (ψ ψRoot : ι → 𝓢(V, ℂ))
    (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (hψRoot : ∀ j, (∫⁻ y : V, ‖ψRoot j y‖ₑ ^ (2 : ℕ)) = 1)
    (a aRoot : ι → V × V → ℝ)
    (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (haRoot : ∀ j, Measurable (aRoot j)) (habRoot : ∀ j z, |aRoot j z| ≤ 1)
    (U : Signal →L[ℂ] Signal) (D : C³ →L[ℂ] C³)
    (hmatch : ∀ j ∈ S, ∀ w : Signal,
      let B := rootFourierBand (p j) (hp j) (hb j)
      let BRoot := rootFourierBand (pRoot j) (hpRoot j) (hbRoot j)
      let Q := shortTimeAntiWick (ψ j) (hψ j) (a j) (ha j) (hab j)
      let QRoot := shortTimeAntiWick (ψRoot j) (hψRoot j) (aRoot j) (haRoot j) (habRoot j)
      BRoot (QRoot (BRoot (U w))) = U (B (Q (B w)))) (u : Packet) :
    finiteRootVelocity S pRoot hpRoot hbRoot ψRoot hψRoot aRoot haRoot habRoot
        (D.compLpL 2 vol (rootVectorSignalTransport U u)) =
      D.compLpL 2 vol
        (rootVectorSignalTransport U (finiteRootVelocity S p hp hb ψ hψ a ha hab u)) := by
  simp only [finiteRootVelocity_eq_transport, rootVectorSignalTransport_compLpL]
  apply congrArg (D.compLpL 2 vol)
  apply coordinates.injective
  apply WithLp.ofLp_injective 2
  funext i
  change coordinates (rootVectorSignalTransport
    (finiteRootChannelMap S pRoot hpRoot hbRoot ψRoot hψRoot aRoot haRoot habRoot)
    (rootVectorSignalTransport U u)) i =
    coordinates (rootVectorSignalTransport U
      (rootVectorSignalTransport (finiteRootChannelMap S p hp hb ψ hψ a ha hab) u)) i
  simp only [vectorL2Coordinates_rootVectorSignalTransport, finiteRootChannelMap_apply,
    finiteRootChannel, map_sum]
  exact Finset.sum_congr rfl fun j hj => hmatch j hj (coordinates u i)

end NavierStokes
