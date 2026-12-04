import AffineAnnularDiffusionOperator

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- A bounded operator realizes a real scalar Fourier symbol on a band. -/
def IsCompactBandSymbol (K : Set V) (D : Packet →L[ℝ] Packet) (m : V → ℝ) : Prop :=
  ∀ u ∈ packetFourierBand K, ∀ᵐ ξ ∂vol,
    (𝓕 (D u) : Packet) ξ = m ξ • (𝓕 u : Packet) ξ

theorem IsCompactBandSymbol.zero (K : Set V) :
    IsCompactBandSymbol K 0 (fun _ => 0) := by
  intro u hu
  simp only [ContinuousLinearMap.zero_apply, FourierTransform.fourier_zero]
  filter_upwards [Lp.coeFn_zero C³ (2 : ℝ≥0∞) vol] with ξ hξ
  change (0 : Packet) ξ = (0 : C³) at hξ
  exact hξ.trans (zero_smul ℝ ((𝓕 u : Packet) ξ)).symm

theorem IsCompactBandSymbol.add {K : Set V} {D E : Packet →L[ℝ] Packet} {m n : V → ℝ}
    (hD : IsCompactBandSymbol K D m) (hE : IsCompactBandSymbol K E n) :
    IsCompactBandSymbol K (D + E) (fun ξ => m ξ + n ξ) := by
  intro u hu
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hF : (𝓕 ((D + E) u) : Packet) = 𝓕 (D u) + 𝓕 (E u) := by
    change T (D u + E u) = T (D u) + T (E u)
    exact map_add T _ _
  rw [hF]
  filter_upwards [Lp.coeFn_add (𝓕 (D u) : Packet) (𝓕 (E u) : Packet), hD u hu, hE u hu] with ξ hsum hd he
  rw [hsum]
  change (𝓕 (D u) : Packet) ξ + (𝓕 (E u) : Packet) ξ = (m ξ + n ξ) • (𝓕 u : Packet) ξ
  rw [hd, he]
  exact (add_smul (m ξ) (n ξ) ((𝓕 u : Packet) ξ)).symm

theorem IsCompactBandSymbol.smul {K : Set V} {D : Packet →L[ℝ] Packet} {m : V → ℝ}
    (hD : IsCompactBandSymbol K D m) (c : ℝ) :
    IsCompactBandSymbol K (c • D) (fun ξ => c * m ξ) := by
  intro u hu
  let T := (Lp.fourierTransformₗᵢ V C³).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  have hF : (𝓕 ((c • D) u) : Packet) = c • (𝓕 (D u) : Packet) := by
    change T (c • D u) = c • T (D u)
    exact map_smul T c (D u)
  rw [hF]
  filter_upwards [Lp.coeFn_smul c (𝓕 (D u) : Packet), hD u hu] with ξ hs hd
  rw [hs]
  change c • (𝓕 (D u) : Packet) ξ = (c * m ξ) • (𝓕 u : Packet) ξ
  rw [hd]
  exact smul_smul c (m ξ) ((𝓕 u : Packet) ξ)

theorem IsCompactBandSymbol.sum {ι : Type*} (s : Finset ι) {K : Set V}
    (D : ι → Packet →L[ℝ] Packet) (m : ι → V → ℝ)
    (hD : ∀ i ∈ s, IsCompactBandSymbol K (D i) (m i)) :
    IsCompactBandSymbol K (∑ i ∈ s, D i) (fun ξ => ∑ i ∈ s, m i ξ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using IsCompactBandSymbol.zero K
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hD j (Finset.mem_insert_of_mem hj))
    have hi' := hD i (Finset.mem_insert_self i s)
    simpa only [Finset.sum_insert hi] using hi'.add hs

set_option maxHeartbeats 4000000 in
/-- One fixed collection of band operators represents every finite linear
    combination of a prescribed finite family of continuous symbols. -/
theorem exists_compactBand_finiteSymbol_family {ι : Type*} [Fintype ι]
    {K : Set V} (hK : IsCompact K) (m : ι → V → ℝ) (hm : ∀ i, Continuous (m i)) :
    ∃ D : ι → Packet →L[ℝ] Packet,
      (∀ i, IsCompactBandSymbol K (D i) (m i)) ∧
      ∀ c : ι → ℝ, IsCompactBandSymbol K (∑ i, c i • D i) (fun ξ => ∑ i, c i * m i ξ) := by
  classical
  choose D hD using fun i => exists_compactBand_scalarFourierOperator hK (m i) (hm i)
  have hsymbol (i : ι) : IsCompactBandSymbol K (D i) (m i) := by
    intro u hu
    filter_upwards [hD i u hu] with ξ hξ
    exact hξ
  refine ⟨D, hsymbol, ?_⟩
  intro c
  simpa using IsCompactBandSymbol.sum Finset.univ (fun i => c i • D i)
    (fun i ξ => c i * m i ξ) (fun i _ => (hsymbol i).smul (c i))

end NavierStokes
