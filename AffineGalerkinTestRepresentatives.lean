import AffineBandlimitedRegularity

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem ae_packet_sum {ι : Type*} (S : Finset ι) (f : ι → Packet) :
    ((∑ j ∈ S, f j : Packet) : V → C³) =ᵐ[vol] fun y => ∑ j ∈ S, f j y := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (Lp.coeFn_zero (μ := vol) (p := 2) (E := C³))
  | insert j S hj ih =>
    rw [Finset.sum_insert hj]
    filter_upwards [ih, Lp.coeFn_add (f j) (∑ i ∈ S, f i)] with y hy hsum
    simpa only [Finset.sum_insert hj, Pi.add_apply, hy] using hsum

/-- A finite Galerkin section has a single set of smooth spatial profiles
    and continuous linear coefficients representing every packet in it. -/
theorem exists_finiteGalerkin_smooth_profiles {K : Set V} (hK : IsCompact K)
    (W : Submodule ℝ Packet) [FiniteDimensional ℝ W] (hW : W ≤ packetFourierBand K) :
    ∃ (n : ℕ) (c : Fin n → Packet →L[ℝ] ℝ) (f : Fin n → V → C³),
      (∀ i, ContDiff ℝ ∞ (f i)) ∧
      ∀ v ∈ W, (fun y => ∑ i, c i v • f i y) =ᵐ[vol] (v : V → C³) := by
  classical
  let b := Module.finBasis ℝ W
  choose f hf using fun i => packetFourierBand_compact_exists_smoothRepresentative hK (hW (b i).property)
  let c (i : Fin (Module.finrank ℝ W)) : Packet →L[ℝ] ℝ :=
    ((b.coord i).toContinuousLinearMap).comp W.orthogonalProjection
  refine ⟨Module.finrank ℝ W, c, f, fun i => (hf i).1, ?_⟩
  intro v hv
  have hdecomp : (∑ i, c i v • ((b i : W) : Packet)) = v := by
    have h := congrArg (fun w : W => (w : Packet)) (b.sum_repr (W.orthogonalProjection v))
    have hp : W.starProjection v = v := (Submodule.starProjection_eq_self_iff).2 hv
    change (↑(W.orthogonalProjection v) : Packet) = v at hp
    have hcoord (i : Fin (Module.finrank ℝ W)) :
        c i v = b.repr (W.orthogonalProjection v) i := rfl
    simpa only [hcoord, Submodule.coe_sum, Submodule.coe_smul, hp] using h
  have hsum := ae_packet_sum (Finset.univ : Finset (Fin (Module.finrank ℝ W)))
    (fun i => c i v • ((b i : W) : Packet))
  have hterm : ∀ᵐ y ∂vol, ∀ i, (c i v • ((b i : W) : Packet)) y = c i v • f i y := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (c i v) ((b i : W) : Packet), (hf i).2] with y hmul hfi
    rw [hmul, Pi.smul_apply, ← hfi]
    rfl
  filter_upwards [hsum, hterm] with y hsum hterm
  rw [hdecomp] at hsum
  calc
    (∑ i, c i v • f i y) = ∑ i, (c i v • ((b i : W) : Packet)) y := by
      apply Finset.sum_congr rfl
      intro i _
      exact (hterm i).symm
    _ = v y := hsum.symm

/-- Differentiable Galerkin trajectories have a jointly continuous
    spatial representative and a jointly continuous time derivative.
    Both representatives are formed from the same finite profile family. -/
theorem exists_finiteGalerkin_trajectory_representatives {K : Set V} (hK : IsCompact K)
    (W : Submodule ℝ Packet) [FiniteDimensional ℝ W] (hW : W ≤ packetFourierBand K)
    (I : Set ℝ) (u u' : ℝ → Packet) (hu : ContinuousOn u I) (hu' : ContinuousOn u' I)
    (hderiv : ∀ t ∈ I, HasDerivWithinAt u (u' t) I t) (hmem : ∀ t ∈ I, u t ∈ W) :
    ∃ Φ Φ' : V × ℝ → C³,
      ContinuousOn Φ (univ ×ˢ I) ∧ ContinuousOn Φ' (univ ×ˢ I) ∧
      (∀ y t, t ∈ I → HasDerivWithinAt (fun s => Φ (y, s)) (Φ' (y, t)) I t) ∧
      (∀ t ∈ I, (fun y => Φ (y, t)) =ᵐ[vol] (u t : V → C³)) ∧
      (∀ t ∈ I, u' t ∈ W → (fun y => Φ' (y, t)) =ᵐ[vol] (u' t : V → C³)) := by
  obtain ⟨n, c, f, hf, hrep⟩ := exists_finiteGalerkin_smooth_profiles hK W hW
  let Φ (q : V × ℝ) : C³ := ∑ i, c i (u q.2) • f i q.1
  let Φ' (q : V × ℝ) : C³ := ∑ i, c i (u' q.2) • f i q.1
  have hcontinuous (z : ℝ → Packet) (hz : ContinuousOn z I) :
      ContinuousOn (fun q : V × ℝ => ∑ i, c i (z q.2) • f i q.1) (univ ×ˢ I) := by
    apply continuousOn_finset_sum
    intro i _
    have htime : ContinuousOn (fun q : V × ℝ => z q.2) (univ ×ˢ I) :=
      hz.comp continuous_snd.continuousOn (fun q hq => hq.2)
    have hscalar := Complex.continuous_ofReal.comp_continuousOn
      ((c i).continuous.comp_continuousOn htime)
    have hproduct := hscalar.smul (((hf i).continuous.comp continuous_fst).continuousOn)
    simpa only [RCLike.real_smul_eq_coe_smul (K := ℂ)] using hproduct
  refine ⟨Φ, Φ', hcontinuous u hu, hcontinuous u' hu', ?_, ?_, ?_⟩
  · intro y t ht
    apply HasDerivWithinAt.fun_sum
    intro i _
    exact ((c i).hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht)).smul_const (𝕜' := ℝ) (f i y)
  · intro t ht
    exact hrep (u t) (hmem t ht)
  · intro t ht hmem'
    exact hrep (u' t) hmem'

end NavierStokes
