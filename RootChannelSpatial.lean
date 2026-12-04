import RootChannelVelocity
import ShortTimeFourierAtoms
import RestrictedPacketSynthesis

/-!
# Compactness of finite root-chart synthesis

Each fixed shell with bounded coefficient mass and compact phase support
has compact synthesis closure. Small mask mass outside finitely many
shells lets these compact sets approximate the entire root-chart family.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)
private noncomputable abbrev Phase := Lp ℂ 2 phaseVolume

/-- On each bounded phase set, the short-time Fourier adjoint maps bounded
    supported coefficient fields to a precompact set of signals. -/
theorem isCompact_closure_shortTimeFourierAdjoint_of_phase_support (ψ : 𝓢(V, ℂ))
    (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) {K : Set (V × V)} (hK : IsCompact K) (B : ℝ) :
    IsCompact (closure ((shortTimeFourierIsometry ψ hψ).toContinuousLinearMap.adjoint ''
      {g : Phase | ‖g‖ ≤ B ∧ ∀ᵐ z ∂phaseVolume, z ∉ K → g z = 0})) :=
  isCompact_closure_restricted_packet_adjoint hK (shortTimeFourierIsometry ψ hψ).toContinuousLinearMap
    (continuous_shortTimeFourierAtom ψ).continuousOn
    (fun f => ae_restrict_of_ae (ae_shortTimeFourierIsometry_eq_inner_atom ψ hψ f)) B

set_option maxHeartbeats 1250000 in
/-- Finite root-chart masks with uniform compact phase support on each
    shell and uniformly small mass on the omitted shells give a compact
    closure of synthesized snapshots. -/
theorem isCompact_closure_finiteRootChannel_of_mask_tails {ι I : Type*} [DecidableEq ι]
    (S : I → Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ r ξ, ∑ j ∈ S r, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : I → ι → V × V → ℝ) (ha : ∀ r j, Measurable (a r j)) (hab : ∀ r j z, |a r j z| ≤ 1)
    (ha₀ : ∀ r j z, 0 ≤ a r j z) (u : I → Signal)
    (K : ι → Set (V × V)) (hK : ∀ j, IsCompact (K j)) (B : ℝ)
    (hsupp : ∀ r j, j ∈ S r → ∀ᵐ z ∂phaseVolume, z ∉ K j → a r j z = 0)
    (hbound : ∀ r j, j ∈ S r → ‖realL2Multiplier (a r j) (ha r j) (hab r j)
      (shortTimeFourierIsometry (ψ j) (hψ j) (rootFourierBand (p j) (hp j) (hb j) (u r)))‖ ≤ B)
    (htail : ∀ ε > (0 : ℝ), ∃ T : Finset ι, ∀ r,
      (∑ j ∈ S r \ T, ∫ z, a r j z * ‖shortTimeFourierIsometry (ψ j) (hψ j)
        (rootFourierBand (p j) (hp j) (hb j) (u r)) z‖ ^ 2 ∂phaseVolume) ≤ ε ^ 2) :
    IsCompact (closure (range fun r => finiteRootChannel (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (u r))) := by
  classical
  let Vj (j : ι) := shortTimeFourierIsometry (ψ j) (hψ j)
  let P (j : ι) := rootFourierBand (p j) (hp j) (hb j)
  let c (r : I) (j : ι) : Phase := realL2Multiplier (a r j) (ha r j) (hab r j) (Vj j (P j (u r)))
  let F (r : I) (j : ι) := P j ((Vj j).toContinuousLinearMap.adjoint (c r j))
  let A (j : ι) := closure ((Vj j).toContinuousLinearMap.adjoint ''
    {g : Phase | ‖g‖ ≤ B ∧ ∀ᵐ z ∂phaseVolume, z ∉ K j → g z = 0})
  let D (j : ι) := insert (0 : Signal) (P j '' A j)
  have hD (j : ι) : IsCompact (D j) :=
    ((isCompact_closure_shortTimeFourierAdjoint_of_phase_support (ψ j) (hψ j) (hK j) B).image (P j).continuous).insert 0
  have hF (r : I) (j : ι) (hj : j ∈ S r) : F r j ∈ D j := by
    have hs : ∀ᵐ z ∂phaseVolume, z ∉ K j → c r j z = 0 := by
      filter_upwards [hsupp r j hj, coeFn_realL2Multiplier (ha r j) (hab r j) (Vj j (P j (u r)))] with z hz hc hnot
      change c r j z = _ at hc
      rw [hc, hz hnot, Complex.ofReal_zero, zero_mul]
    exact mem_insert_of_mem _ ⟨_, subset_closure ⟨c r j, ⟨hbound r j hj, hs⟩, rfl⟩, rfl⟩
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  obtain ⟨T, hT⟩ := htail (ε / 4) (by positivity)
  let low (r : I) (j : ι) := if j ∈ S r then F r j else 0
  let G (r : I) := ∑ j ∈ T, low r j
  let W (r : I) := finiteRootChannel (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (u r)
  have hcompact : IsCompact ((fun f : ι → Signal => ∑ j ∈ T, f j) '' {f | ∀ j, f j ∈ D j}) :=
    (isCompact_pi_infinite hD).image (continuous_finset_sum T fun j _ => continuous_apply j)
  have hG (r : I) : G r ∈ (fun f : ι → Signal => ∑ j ∈ T, f j) '' {f | ∀ j, f j ∈ D j} := by
    refine ⟨low r, fun j => ?_, rfl⟩
    by_cases hj : j ∈ S r
    · simpa only [low, if_pos hj] using hF r j hj
    · simp only [low, if_neg hj, D, mem_insert_iff, true_or]
  have herror (r : I) : ‖W r - G r‖ ≤ ε / 4 := by
    have hsplit : W r - G r = finiteRootChannel (S r \ T) p hp hb ψ hψ (a r) (ha r) (hab r) (u r) := by
      change (∑ j ∈ S r, F r j) - (∑ j ∈ T, low r j) = ∑ j ∈ S r \ T, F r j
      have heq : S r \ (S r ∩ T) = S r \ T := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hfilter : T.filter (fun j => j ∈ S r) = S r ∩ T := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      have hlow : (∑ j ∈ T, low r j) = ∑ j ∈ S r ∩ T, F r j := by
        rw [← hfilter, Finset.sum_filter]
      have hsum := Finset.sum_sdiff (Finset.inter_subset_left : S r ∩ T ⊆ S r) (f := F r)
      rw [heq] at hsum
      rw [hlow]
      exact sub_eq_iff_eq_add.mpr hsum.symm
    rw [hsplit]
    have hpart (ξ : V) : ∑ j ∈ S r \ T, p j ξ ^ 2 ≤ 1 :=
      (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (fun _ _ _ => sq_nonneg _)).trans (hpartition r ξ)
    have h := (weighted_fourier_finiteRootChannel_le (S r \ T) p hp hb hpart ψ hψ (a r) (ha r) (hab r) (ha₀ r)
      (u r) (fun _ => 1) measurable_const (fun _ => zero_le_one) (fun _ => 1) (fun _ _ => zero_le_one)
      (fun _ _ _ _ => le_rfl)).2
    have hn : ‖finiteRootChannel (S r \ T) p hp hb ψ hψ (a r) (ha r) (hab r) (u r)‖ ^ 2 ≤
        ∑ j ∈ S r \ T, ∫ z, a r j z * ‖Vj j (P j (u r)) z‖ ^ 2 ∂phaseVolume := by
      simpa only [Complex.ofReal_one, one_mul, one_pow, integral_sq_norm_lp_eq, Lp.norm_fourier_eq] using h
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hn.trans (hT r))
  obtain ⟨centers, hcenters, hcover⟩ := Metric.totallyBounded_iff.mp hcompact.totallyBounded (ε / 2) (by positivity)
  refine ⟨centers, hcenters, ?_⟩
  rintro v ⟨r, rfl⟩
  obtain ⟨c₀, hc, hdist⟩ := mem_iUnion₂.mp (hcover (hG r))
  refine mem_iUnion₂.mpr ⟨c₀, hc, Metric.mem_ball.mpr ?_⟩
  have herr : dist (W r) (G r) ≤ ε / 4 := by rw [dist_eq_norm]; exact herror r
  exact ((dist_triangle _ (G r) _).trans_lt (add_lt_add_of_le_of_lt herr (Metric.mem_ball.mp hdist))).trans (by linarith)

set_option maxHeartbeats 720000 in
/-- The compact closure of the synthesized components gives a common
    compact set of vector velocity snapshots. -/
theorem isCompact_closure_finiteRootVelocity_of_mask_tails {ι I : Type*} [DecidableEq ι]
    (S : I → Finset ι) (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ r ξ, ∑ j ∈ S r, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : I → ι → V × V → ℝ) (ha : ∀ r j, Measurable (a r j)) (hab : ∀ r j z, |a r j z| ≤ 1)
    (ha₀ : ∀ r j z, 0 ≤ a r j z) (u : I → AffinePacketVectorL2)
    (K : ι → Set (V × V)) (hK : ∀ j, IsCompact (K j)) (B : ℝ)
    (hsupp : ∀ r j, j ∈ S r → ∀ᵐ z ∂phaseVolume, z ∉ K j → a r j z = 0)
    (hbound : ∀ (i : Fin 3) r j, j ∈ S r → ‖realL2Multiplier (a r j) (ha r j) (hab r j)
      (shortTimeFourierIsometry (ψ j) (hψ j)
        (rootFourierBand (p j) (hp j) (hb j) ((vectorL2Coordinates volume) (u r) i)))‖ ≤ B)
    (htail : ∀ (i : Fin 3) ε, 0 < ε → ∃ T : Finset ι, ∀ r,
      (∑ j ∈ S r \ T, ∫ z, a r j z * ‖shortTimeFourierIsometry (ψ j) (hψ j)
        (rootFourierBand (p j) (hp j) (hb j) ((vectorL2Coordinates volume) (u r) i)) z‖ ^ 2 ∂phaseVolume) ≤ ε ^ 2) :
    IsCompact (closure (range fun r => finiteRootVelocity (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (u r))) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) (volume : Measure V)
  let W (i : Fin 3) (r : I) := finiteRootChannel (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (C (u r) i)
  have hW (i : Fin 3) : IsCompact (closure (range (W i))) :=
    isCompact_closure_finiteRootChannel_of_mask_tails S p hp hb hpartition ψ hψ a ha hab ha₀
      (fun r => C (u r) i) K hK B hsupp (hbound i) (htail i)
  let assemble (f : Fin 3 → Signal) := C.symm ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)).symm f)
  have hc : Continuous assemble := C.symm.continuous.comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)).symm.continuous
  refine ((isCompact_pi_infinite hW).image hc).closure_of_subset ?_
  rintro _ ⟨r, rfl⟩
  exact ⟨fun i => W i r, fun i => subset_closure (mem_range_self r), rfl⟩

end NavierStokes
