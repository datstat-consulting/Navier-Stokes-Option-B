import AffineBesselLeray
import Mathlib.Topology.UniformSpace.Ascoli

/-!
# The internal projection error on a compact snapshot family

The quadratic stress varies continuously in the spatial `L²` norm on
uniformly bounded snapshots. Compact stress and frame families then
give a compact set in the negative Sobolev coordinate. Strong
convergence of uniformly bounded closure operators is uniform there.
-/

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "L²" F:max => Lp F 2 (volume : Measure V)

/-- The quadratic stress is Lipschitz in the spatial L² distance on
    snapshots with a common essential supremum bound. -/
theorem exists_lipschitz_quadraticStress {K : Set (L² C³)} {M : ℝ≥0}
    (hM : ∀ u ∈ K, ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ (M : ℝ)) :
    ∃ S : K → L² ComplexPressureStress, LipschitzWith (2 * M) S ∧
      ∀ u : K, (S u : V → ComplexPressureStress) =ᵐ[volume]
        fun x => velocityPressureStress (u.val x) (u.val x) := by
  have h (u : K) : ∃ A : L² ComplexPressureStress, (A : V → ComplexPressureStress) =ᵐ[volume]
      fun x => velocityPressureStress (u.val x) (u.val x) := by
    obtain ⟨A, _, hA, _, _, _⟩ := exists_velocityPressureStress_of_bounded_factor
      (Lp.aestronglyMeasurable u.val) u.val M.property (hM u.val u.property)
    exact ⟨A, hA⟩
  choose S hS using h
  refine ⟨S, LipschitzWith.of_dist_le_mul ?_, hS⟩
  intro u v
  let w := u.val - v.val
  obtain ⟨A, _, hA, _, hAnorm, _⟩ := exists_velocityPressureStress_of_bounded_factor
    (Lp.aestronglyMeasurable u.val) w M.property (hM u.val u.property)
  obtain ⟨_, B, _, hB, _, hBnorm⟩ := exists_velocityPressureStress_of_bounded_factor
    (Lp.aestronglyMeasurable v.val) w M.property (hM v.val v.property)
  have he : S u - S v = A + B := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (S u) (S v), Lp.coeFn_add A B, hS u, hS v, hA, hB,
      Lp.coeFn_sub u.val v.val] with x hsub hadd hu hv hAx hBx hw
    rw [hsub, hadd, Pi.sub_apply, Pi.add_apply, hu, hv, hAx, hBx]
    change w x = u.val x - v.val x at hw
    rw [hw]
    apply PiLp.ext
    rintro ⟨i, j⟩
    change u.val x i * u.val x j - v.val x i * v.val x j =
      u.val x i * (u.val x j - v.val x j) + (u.val x i - v.val x i) * v.val x j
    ring
  rw [dist_eq_norm, he, Subtype.dist_eq, dist_eq_norm]
  calc
    _ ≤ ‖A‖ + ‖B‖ := norm_add_le _ _
    _ ≤ (M : ℝ) * ‖w‖ + (M : ℝ) * ‖w‖ := add_le_add hAnorm hBnorm
    _ = _ := by push_cast; change _ = 2 * (M : ℝ) * ‖w‖; ring

/-- Uniformly bounded operators that converge strongly to the identity
    converge uniformly on compact sets. -/
theorem eventually_uniformly_small_projection_error {E X : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter X}
    {C : Set E} (hC : IsCompact C) (Q : X → E →L[ℝ] E) {M : ℝ≥0}
    (hM : ∀ n, ‖Q n‖ ≤ (M : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) l (𝓝 z)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ z ∈ C, ‖z - Q n z‖ < ε := by
  letI : CompactSpace C := isCompact_iff_compactSpace.mp hC
  let f (n : X) (z : C) := Q n z.val
  let g (z : C) := z.val
  have hLip (n : X) : LipschitzWith M (f n) := by
    have h := (((Q n).lipschitz.weaken (show ‖Q n‖₊ ≤ M from hM n)).comp (LipschitzWith.subtype_val C))
    simpa only [mul_one] using h
  have hEq := (LipschitzWith.uniformEquicontinuous f M hLip).equicontinuous
  have hstrong : Tendsto f l (𝓝 g) := tendsto_pi_nhds.mpr fun z => hQ z.val
  have hu : TendstoUniformly f g l :=
    UniformFun.tendsto_iff_tendstoUniformly.mp ((hEq.tendsto_uniformFun_iff_pi l g).mpr hstrong)
  intro ε hε
  exact ((Metric.tendstoUniformly_iff.mp hu) ε hε).mono fun n hn z hz =>
    (dist_eq_norm z (Q n z)) ▸ hn ⟨z, hz⟩

/-- The internal projection error vanishes uniformly over compact velocity
    snapshots with a common essential bound and compact frame coefficients. -/
theorem eventually_uniform_affineBessel_internal_projection_error
    {X : Type*} {l : Filter X} {σ : ℝ} (hσ : 1 ≤ σ) {K : Set (L² C³)} (hK : IsCompact K)
    {M : ℝ≥0} (hM : ∀ u ∈ K, ∀ᵐ x ∂(volume : Measure V), ‖u x‖ ≤ (M : ℝ))
    {G : Set ((C³ →L[ℂ] C³) × (C³ →L[ℂ] C³))} (hG : IsCompact G)
    (hvalid : ∀ a ∈ G, Function.LeftInverse a.2 a.1 ∧ Function.RightInverse a.2 a.1)
    (Q : X → L² C³ →L[ℝ] L² C³) {M_Q : ℝ≥0}
    (hMQ : ∀ n, ‖Q n‖ ≤ (M_Q : ℝ)) (hQ : ∀ z, Tendsto (fun n => Q n z) l (𝓝 z)) :
    ∃ S : K → L² ComplexPressureStress,
      (∀ u : K, (S u : V → ComplexPressureStress) =ᵐ[volume]
        fun x => velocityPressureStress (u.val x) (u.val x)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ n in l, ∀ (D : C³ ≃L[ℂ] C³),
        (D.toContinuousLinearMap, D.symm.toContinuousLinearMap) ∈ G → ∀ u : K,
        let z := affineBesselStressDivergence D σ hσ (S u)
        ‖z - Q n z‖ < ε := by
  obtain ⟨S, hS, hrep⟩ := exists_lipschitz_quadraticStress hM
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hstress : IsCompact (range S) := isCompact_range hS.continuous
  obtain ⟨C, hC, hmem⟩ := exists_compact_affineBesselStressDivergence_of_compact_families
    hσ hstress hG hvalid
  refine ⟨S, hrep, fun ε hε => ?_⟩
  exact (eventually_uniformly_small_projection_error hC Q hMQ hQ ε hε).mono fun n hn D hD u =>
    hn _ (hmem D hD (S u) ⟨u, rfl⟩)

end NavierStokes
