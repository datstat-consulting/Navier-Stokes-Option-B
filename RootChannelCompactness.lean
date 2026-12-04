import RootChannelSpatial

/-!
# Compactness from root-channel tube budgets

The collar cover supplies the phase support of each shell. Bounded shell
occupation gives a uniform coefficient bound and a geometric bound for
the mask mass outside finitely many dyadic shells.
-/

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
private noncomputable abbrev phaseVolume := (volume : Measure V).prod (volume : Measure V)

set_option maxHeartbeats 1450000 in
/-- The bounded-occupation tube estimates give compact closure of the
    finite root-chart velocities, uniformly over the finite depths. -/
theorem isCompact_closure_finiteRootVelocity_of_tube_budgets {I : Type*}
    {scale : ℕ → ℝ} {R U E : ℝ} {M C : ℕ} {L : ℤ}
    (hscale : Tendsto scale atTop atTop) (hR : 1 < R) (hpos : ∀ j, 0 < scale j) (hU : 0 < U) (hE : 0 ≤ E)
    (root : I → ℕ) (hn : ∀ r, FutureMinimum scale (root r))
    (hM : ∀ r k, shellOccupation scale R (root r) k ≤ M)
    (S : I → Finset ℤ) (J : I → Finset ℕ) (hJ : ∀ r j, j ∈ J r → root r ≤ j)
    (shell : I → ℕ × Fin C → ℤ) (T : I → ℕ × Fin C → Set (V × V))
    (hS : ∀ r i, i ∈ J r ×ˢ Finset.univ → shell r i ∈ S r)
    (hT : ∀ r i, i ∈ J r ×ˢ Finset.univ → MeasurableSet (T r i))
    (hdyadic : ∀ r i, i ∈ J r ×ˢ Finset.univ →
      L ≤ shell r i ∧ (2 : ℝ) ^ shell r i ≤ U * (scale i.1 / scale (root r)))
    (K : ℤ → Set (V × V)) (hK : ∀ j, IsCompact (K j))
    (hcontain : ∀ r i, i ∈ J r ×ˢ Finset.univ → T r i ⊆ K (shell r i))
    (p : ℤ → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ r ξ, ∑ j ∈ S r, p j ξ ^ 2 ≤ 1)
    (ψ : ℤ → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : I → ℤ → V × V → ℝ) (ha : ∀ r j, Measurable (a r j)) (hab : ∀ r j z, |a r j z| ≤ 1)
    (ha₀ : ∀ r j z, 0 ≤ a r j z)
    (hcover : ∀ r j, j ∈ S r → ∀ᵐ z ∂phaseVolume,
      a r j z ≤ ∑ i ∈ (J r ×ˢ Finset.univ).filter (fun i => shell r i = j), (T r i).indicator (fun _ => (1 : ℝ)) z)
    (u : I → AffinePacketVectorL2)
    (hbudget : ∀ r i, i ∈ J r ×ˢ Finset.univ → (∫ z in T r i,
      ‖rootVelocityPacketAnalysis (p (shell r i)) (hp (shell r i)) (hb (shell r i))
        (ψ (shell r i)) (hψ (shell r i)) (u r) z‖ ^ 2 ∂phaseVolume) ≤ E * (scale (root r) / scale i.1)) :
    IsCompact (closure (range fun r => finiteRootVelocity (S r) p hp hb ψ hψ (a r) (ha r) (hab r) (u r))) := by
  classical
  let collars (r : I) := J r ×ˢ (Finset.univ : Finset (Fin C))
  let coords := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) (volume : Measure V)
  let coeff (r : I) (j : ℤ) (i : Fin 3) := shortTimeFourierIsometry (ψ j) (hψ j)
    (rootFourierBand (p j) (hp j) (hb j) (coords (u r) i))
  let packet (r : I) (j : ℤ) := rootVelocityPacketAnalysis (p j) (hp j) (hb j) (ψ j) (hψ j) (u r)
  let e (r : I) (i : Fin 3) (j : ℤ) := ∫ z, a r j z * ‖coeff r j i z‖ ^ 2 ∂phaseVolume
  let mass (r : I) (q : ℕ × Fin C) := ∫ z in T r q, ‖packet r (shell r q) z‖ ^ 2 ∂phaseVolume
  let B := (C : ℝ) * E * ((M : ℝ) / (1 - R⁻¹))
  have hRpos : 0 < R := zero_lt_one.trans hR
  have hq : R⁻¹ < 1 := (inv_lt_one₀ hRpos).mpr hR
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Nat.cast_nonneg C) hE)
    (div_nonneg (Nat.cast_nonneg M) (sub_nonneg.mpr hq.le))
  have hsupp (r : I) (j : ℤ) (hj : j ∈ S r) : ∀ᵐ z ∂phaseVolume, z ∉ K j → a r j z = 0 := by
    filter_upwards [hcover r j hj] with z hz hnot
    have hzsum : (∑ i ∈ (collars r).filter (fun i => shell r i = j), (T r i).indicator (fun _ => (1 : ℝ)) z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      obtain ⟨hic, hieq⟩ := Finset.mem_filter.mp hi
      refine indicator_of_notMem (fun hzi => hnot ?_) _
      rw [← hieq]
      exact hcontain r i hic hzi
    exact le_antisymm (hz.trans_eq hzsum) (ha₀ r j z)
  have hcoeff (r : I) (j : ℤ) (i : Fin 3) : ∀ᵐ z ∂phaseVolume, ‖coeff r j i z‖ ^ 2 ≤ ‖packet r j z‖ ^ 2 := by
    have h := ae_vectorL2Coordinates_symm phaseVolume (WithLp.toLp 2 (coeff r j))
    filter_upwards [h] with z hz
    change packet r j z = WithLp.toLp 2 (fun i => coeff r j i z) at hz
    rw [hz, EuclideanSpace.norm_sq_eq]
    exact Finset.single_le_sum (fun l _ => sq_nonneg ‖coeff r j l z‖) (Finset.mem_univ i)
  have hmass (r : I) (i : Fin 3) (j : ℕ × Fin C) :
      (∫ z in T r j, ‖coeff r (shell r j) i z‖ ^ 2 ∂phaseVolume) ≤ mass r j := by
    have hc := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (coeff r (shell r j) i))).mp
      (Lp.memLp (coeff r (shell r j) i))
    have hpkt := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (packet r (shell r j)))).mp
      (Lp.memLp (packet r (shell r j)))
    exact integral_mono_ae hc.integrableOn hpkt.integrableOn (ae_restrict_of_ae (hcoeff r (shell r j) i))
  have hmask (r : I) (i : Fin 3) (P : ℤ → Prop) [DecidablePred P] :
      (∑ j ∈ (S r).filter P, e r i j) ≤ ∑ q ∈ (collars r).filter (fun q => P (shell r q)), mass r q := by
    let d (j : ℤ) : ℝ := if P j then 1 else 0
    have h := weighted_maskMass_le_tubeMass (S r) (collars r) (shell r) (T r) (hT r) (hS r)
      (a r) (ha r) (hab r) (fun j => coeff r j i) d (hcover r)
    have h₀ : (∑ j ∈ (S r).filter P, e r i j) = ∑ j ∈ S r, d j ^ 2 * e r i j := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ => by by_cases hpj : P j <;> simp [d, hpj]
    rw [h₀]
    refine h.trans ?_
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun q _ => ?_
    by_cases hq' : P (shell r q)
    · simpa only [d, if_pos hq', one_pow, one_mul] using hmass r i q
    · simp [d, hq']
  have hsum (r : I) (k : ℕ) {A : Finset (ℕ × Fin C)} (hA : A ⊆ collars r)
      (hHigh : ∀ i ∈ A, R ^ k * scale (root r) ≤ scale i.1) :
      (∑ i ∈ A, mass r i) ≤ B * (R⁻¹) ^ k := by
    let Jhigh := (J r).filter (fun j => R ^ k * scale (root r) ≤ scale j)
    let high := Jhigh ×ˢ (Finset.univ : Finset (Fin C))
    have hsub : A ⊆ high := fun i hi => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_product.mp (hA hi)).1, hHigh i hi⟩, Finset.mem_univ _⟩
    have hcut := root_collar_mass_le_of_shellOccupation (K := k) hscale hR hpos (hn r) (hM r) hE Jhigh
      (fun j hj => hJ r j (Finset.mem_filter.mp hj).1) (fun j hj => (Finset.mem_filter.mp hj).2) (mass r)
      (fun i hi => hbudget r i (Finset.mem_product.mpr
        ⟨(Finset.mem_filter.mp (Finset.mem_product.mp hi).1).1, Finset.mem_univ _⟩))
    have hnonneg (i : ℕ × Fin C) : 0 ≤ mass r i := integral_nonneg fun _ => sq_nonneg _
    exact ((Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hnonneg i)).trans hcut).trans_eq
      (by simp only [B, mul_assoc])
  refine isCompact_closure_finiteRootVelocity_of_mask_tails S p hp hb hpartition ψ hψ a ha hab ha₀ u K hK
    (Real.sqrt B) hsupp ?_ ?_
  · intro i r j hj
    have hfull : (∑ k ∈ S r, e r i k) ≤ ∑ q ∈ collars r, mass r q := by
      simpa using hmask r i (fun _ => True)
    have hcap : (∑ q ∈ collars r, mass r q) ≤ B := by
      have h := hsum r 0 (A := collars r) (fun _ hi => hi) (fun q hq' => by
        simpa only [pow_zero, one_mul] using hn r q.1 (hJ r q.1 (Finset.mem_product.mp hq').1))
      simpa only [pow_zero, mul_one] using h
    have he : e r i j ≤ B := (Finset.single_le_sum (fun k _ =>
      integral_nonneg fun z => mul_nonneg (ha₀ r k z) (sq_nonneg _)) hj).trans (hfull.trans hcap)
    have hnorm := norm_sq_realL2Multiplier_le_maskMass (ha r j) (hab r j) (ha₀ r j) (coeff r j i)
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hB]
    exact hnorm.trans he
  · intro i ε hε
    have hlim : Tendsto (fun k : ℕ => B * (R⁻¹) ^ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hRpos.le) hq).const_mul B
    obtain ⟨k, hk⟩ := (hlim.eventually (eventually_lt_nhds (sq_pos_of_pos hε))).exists
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (U * R ^ k) (by norm_num : (1 : ℝ) < 2)
    let low := Finset.Icc L (N : ℤ)
    refine ⟨low, fun r => ?_⟩
    let high := (collars r).filter (fun q => shell r q ∉ low)
    have hhigh (q : ℕ × Fin C) (hq' : q ∈ high) : R ^ k * scale (root r) ≤ scale q.1 := by
      obtain ⟨hc, hnot⟩ := Finset.mem_filter.mp hq'
      obtain ⟨hl, hu⟩ := hdyadic r q hc
      have hnq : (N : ℤ) ≤ shell r q := by
        by_contra! h
        exact hnot (Finset.mem_Icc.mpr ⟨hl, h.le⟩)
      have hle : (2 : ℝ) ^ N ≤ (2 : ℝ) ^ shell r q := by
        simpa only [zpow_natCast] using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hnq
      exact ((lt_div_iff₀ (hpos (root r))).mp (lt_of_mul_lt_mul_left ((hN.trans_le hle).trans_le hu) hU.le)).le
    have heq : S r \ low = (S r).filter (fun j => j ∉ low) := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_filter]
    rw [heq]
    exact (hmask r i (fun j => j ∉ low)).trans ((hsum r k (Finset.filter_subset _ _) hhigh).trans hk.le)

end NavierStokes
