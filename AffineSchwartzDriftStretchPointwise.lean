import AffineSchwartzDriftStretch

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private theorem ae_packet_sum {ι : Type*} (S : Finset ι) (f : ι → Packet) :
    ((∑ j ∈ S, f j : Packet) : V → C³) =ᵐ[vol] fun y => ∑ j ∈ S, f j y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [ih, Lp.coeFn_add (f j) (∑ i ∈ S, f i)] with y hy hsum
    simpa only [Finset.sum_insert hj, Pi.add_apply, hy] using hsum

/-- The packet operator is pointwise multiplication by the Jacobian of
    the drift, with the input component contracted against its derivative. -/
theorem coeFn_schwartzDriftGradientStretch (ρ : Fin 3 → 𝓢(V, ℝ)) (u : Packet) :
    ∀ᵐ y ∂vol, schwartzDriftGradientStretch ρ u y =
      ∑ i : Fin 3, ∑ j : Fin 3,
        (∂ₛ (e i) (ρ j)) y • (affineDriftMatrixUnit i j (u y)) := by
  let f (i j : Fin 3) : Packet :=
    schwartzRealL2Multiplier (∂ₛ (e i) (ρ j)) (affineMatrixLpLift (affineDriftMatrixUnit i j) u)
  have houter := ae_packet_sum (Finset.univ : Finset (Fin 3)) (fun i => ∑ j : Fin 3, f i j)
  have hinner : ∀ᵐ y ∂vol, ∀ i : Fin 3, (∑ j : Fin 3, f i j : Packet) y = ∑ j : Fin 3, f i j y :=
    ae_all_iff.mpr fun i => ae_packet_sum (Finset.univ : Finset (Fin 3)) (f i)
  have hterms : ∀ᵐ y ∂vol, ∀ i j : Fin 3,
      f i j y = (∂ₛ (e i) (ρ j)) y • affineDriftMatrixUnit i j (u y) := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    filter_upwards [coeFn_schwartzRealL2Multiplier (∂ₛ (e i) (ρ j))
      (affineMatrixLpLift (affineDriftMatrixUnit i j) u),
      (affineDriftMatrixUnit i j).coeFn_compLpL (p := 2) (μ := vol) u] with y hmul hunit
    exact hmul.trans (congrArg (fun z : C³ => (∂ₛ (e i) (ρ j)) y • z) hunit)
  filter_upwards [houter, hinner, hterms] with y ho hi ht
  change (∑ i : Fin 3, ∑ j : Fin 3, f i j : Packet) y = _
  rw [ho]
  apply Finset.sum_congr rfl
  intro i _
  rw [hi i]
  exact Finset.sum_congr rfl (fun j _ => ht i j)

end NavierStokes
