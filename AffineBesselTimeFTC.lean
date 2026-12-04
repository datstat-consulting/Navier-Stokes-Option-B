import AffineBesselDirection

open Filter MeasureTheory Set
open scoped InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [IsScalarTower ℝ ℂ F]

set_option maxHeartbeats 1000000 in
/-- An integrable negative Bessel coordinate of the derivative gives the
    weak momentum increment. The right derivative yields the identity
    up to both endpoints of the closed strip. -/
theorem weak_momentum_of_negativeBesselDerivative
    {s a b : ℝ} (hs : 0 ≤ s) (hab : a ≤ b)
    {u du g : ℝ → L² F} (hd : ∀ t ∈ Icc a b, HasDerivWithinAt u (du t) (Icc a b) t)
    (hg : IntervalIntegrable g volume a b)
    (hCoordinate : (fun t => negativeBesselSnapshot s hs (du t)) =ᵐ[volume.restrict (Ioc a b)] g)
    (φ : 𝓢(V, F)) {z : L² F} (hz : RepresentsFourierSobolev s (φ.toLp 2 volume) z) :
    (⟪u b - u a, φ.toLp 2 volume⟫_ℂ).re = ∫ t in a..b, (⟪g t, z⟫_ℂ).re := by
  let N := negativeBesselSnapshotCLM (F := F) s hs
  have hdu : IntervalIntegrable (fun t => N (du t)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hg).congr hCoordinate.symm
  have hc : ContinuousOn (fun t => N (u t)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    exact N.continuous.comp_continuousOn (fun t ht => (hd t ht).continuousWithinAt)
  have hFTC : (∫ t in a..b, N (du t)) = N (u b) - N (u a) := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right hc ?_ hdu
    intro t ht
    rw [min_eq_left hab, max_eq_right hab] at ht
    have hAt := (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
    exact N.hasFDerivAt.comp_hasDerivWithinAt t hAt.hasDerivWithinAt
  have hInc : N (u b - u a) = ∫ t in a..b, g t := by
    rw [map_sub, ← hFTC, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
    exact integral_congr_ae hCoordinate
  have hPair := (realSobolevResidualPairing.flip z).intervalIntegral_comp_comm hg
  change (∫ t in a..b, (⟪g t, z⟫_ℂ).re) = (⟪∫ t in a..b, g t, z⟫_ℂ).re at hPair
  have hInner : (⟪N (u b - u a), z⟫_ℂ).re = (⟪u b - u a, φ.toLp 2 volume⟫_ℂ).re :=
    congrArg Complex.re (inner_eq_of_opposite_fourierSobolevCoordinates hz
      (represents_negativeBesselSnapshot s hs (u b - u a)))
  rw [hInc] at hInner
  exact hInner.symm.trans hPair.symm

#print axioms weak_momentum_of_negativeBesselDerivative

end NavierStokes
