import AffinePolarization
import VectorPacketL2

/-!
# Polarization of the terminal (L^2) trace

Strong convergence carries the spectral covariance bounds to the terminal
packet. The transverse frames can vary with the approximating sequence.
-/

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace Matrix Topology

namespace NavierStokes

theorem transverseGram_floors_of_tendsto {α E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {l : Filter α} [l.NeBot]
    {p : α → Fin 2 → E} {q : Fin 2 → E} {δ lower : ℝ} (hlower : 0 < lower)
    (h : ∀ i, Tendsto (fun n => p n i) l (𝓝 (q i)))
    (henergy : ∀ᶠ n in l, lower ≤ transverseEnergy (transverseGram (p n)))
    (hdet : ∀ᶠ n in l, δ ≤ transverseDet (normalizedTransverseCovariance (transverseGram (p n)))) :
    lower ≤ transverseEnergy (transverseGram q) ∧
      δ ≤ transverseDet (normalizedTransverseCovariance (transverseGram q)) := by
  have hentry (i j : Fin 2) : Tendsto (fun n => transverseGram (p n) i j) l (𝓝 (transverseGram q i j)) :=
    (continuous_inner.tendsto (q i, q j)).comp ((h i).prodMk_nhds (h j))
  have htrace : Tendsto (fun n => transverseEnergy (transverseGram (p n))) l
      (𝓝 (transverseEnergy (transverseGram q))) := by
    simpa only [transverseEnergy, Matrix.trace_fin_two] using
      (Complex.continuous_re.tendsto _).comp ((hentry 0 0).add (hentry 1 1))
  have hrawdet : Tendsto (fun n => transverseDet (transverseGram (p n))) l
      (𝓝 (transverseDet (transverseGram q))) := by
    simpa only [transverseDet, Matrix.det_fin_two] using
      (Complex.continuous_re.tendsto _).comp (((hentry 0 0).mul (hentry 1 1)).sub ((hentry 0 1).mul (hentry 1 0)))
  have hfloor := ge_of_tendsto htrace henergy
  refine ⟨hfloor, ge_of_tendsto ?_ hdet⟩
  simpa only [transverseDet_normalized] using
    hrawdet.div (htrace.pow 2) (pow_ne_zero _ (hlower.trans_le hfloor).ne')

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "L²" => Lp ℂ 2 (volume : Measure V)

/-- Orthonormal frames remain orthonormal in a subsequential limit. -/
theorem exists_subseq_tendsto_affine_orthonormalFrame (B : ℕ → V ≃ₗᵢ[ℝ] V) :
    ∃ (φ : ℕ → ℕ) (Blim : V ≃ₗᵢ[ℝ] V), StrictMono φ ∧
      ∀ x, Tendsto (fun n => B (φ n) x) atTop (𝓝 (Blim x)) := by
  let F (n : ℕ) := (B n).toLinearIsometry.toContinuousLinearMap
  have hball (n : ℕ) : F n ∈ Metric.closedBall (0 : V →L[ℝ] V) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (B n).toLinearIsometry.norm_toContinuousLinearMap_le
  obtain ⟨A, _, φ, hφ, hA⟩ := (isCompact_closedBall (0 : V →L[ℝ] V) 1).tendsto_subseq hball
  have happly (x : V) : Tendsto (fun n => B (φ n) x) atTop (𝓝 (A x)) :=
    ((ContinuousLinearMap.apply ℝ V x).continuous.tendsto A).comp hA
  have hnorm (x : V) : ‖A x‖ = ‖x‖ := by
    have h : Tendsto (fun _ : ℕ => ‖x‖) atTop (𝓝 ‖A x‖) := by
      simpa only [LinearIsometryEquiv.norm_map] using (happly x).norm
    exact tendsto_nhds_unique h tendsto_const_nhds
  let I : V →ₗᵢ[ℝ] V := { A.toLinearMap with norm_map' := hnorm }
  have hsur : Function.Surjective I.toLinearMap := LinearMap.injective_iff_surjective.mp I.injective
  exact ⟨φ, LinearIsometryEquiv.ofSurjective I hsur, hφ, happly⟩

set_option maxHeartbeats 600000 in
/-- A strong spatial limit retains the transverse energy and determinant
    thresholds in a limiting orthonormal frame. -/
theorem exists_affineTransverseGram_floors_of_tendsto
    {u : ℕ → AffinePacketComponents} {w : AffinePacketComponents}
    (hu : Tendsto u atTop (𝓝 w)) (B : ℕ → V ≃ₗᵢ[ℝ] V)
    {δ lower : ℝ} (hlower : 0 < lower)
    (henergy : ∀ n, lower ≤ transverseEnergy (affineTransverseGram (B n) (u n)))
    (hdet : ∀ n, δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram (B n) (u n)))) :
    ∃ Blim : V ≃ₗᵢ[ℝ] V, lower ≤ transverseEnergy (affineTransverseGram Blim w) ∧
      δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram Blim w)) := by
  obtain ⟨φ, Blim, hφ, hB⟩ := exists_subseq_tendsto_affine_orthonormalFrame B
  let axis (i : Fin 2) : V := EuclideanSpace.single i.castSucc 1
  let p (n : ℕ) (i : Fin 2) : L² := affineDirectionComponent (B (φ n) (axis i)) (u (φ n))
  let q (i : Fin 2) : L² := affineDirectionComponent (Blim (axis i)) w
  have huv : Tendsto (fun n => u (φ n)) atTop (𝓝 w) := hu.comp hφ.tendsto_atTop
  have h (i : Fin 2) : Tendsto (fun n => p n i) atTop (𝓝 (q i)) := by
    let readout : V × AffinePacketComponents → L² := fun z => affineDirectionComponent z.1 z.2
    let data (n : ℕ) : V × AffinePacketComponents := (B (φ n) (axis i), u (φ n))
    let limit : V × AffinePacketComponents := (Blim (axis i), w)
    have hd : Tendsto data atTop (𝓝 limit) := (hB (axis i)).prodMk_nhds huv
    have hr : Continuous readout := continuous_affineDirectionComponent
    have hcomp := (hr.tendsto limit).comp hd
    change Tendsto (readout ∘ data) atTop (𝓝 (readout limit))
    exact hcomp
  have hE (n : ℕ) : lower ≤ transverseEnergy (transverseGram (p n)) := henergy (φ n)
  have hpol (n : ℕ) : δ ≤ transverseDet (normalizedTransverseCovariance (transverseGram (p n))) := hdet (φ n)
  refine ⟨Blim, ?_⟩
  change lower ≤ transverseEnergy (transverseGram q) ∧
    δ ≤ transverseDet (normalizedTransverseCovariance (transverseGram q))
  exact transverseGram_floors_of_tendsto (p := p) (q := q) hlower h
    (Eventually.of_forall hE) (Eventually.of_forall hpol)

/-- Componentwise spatial and Fourier tails give a compact set of vector
    snapshots. -/
theorem isCompact_closure_affinePacketComponents_of_phaseSpace_tight {ι : Type*}
    {u : ι → AffinePacketComponents} {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ i j, ‖u i j‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ i j, (∫ x in Kᶜ, ‖u i j x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ i j, (∫ x in Kᶜ, ‖(𝓕 (u i j)) x‖ ^ 2) ≤ ε ^ 2) :
    IsCompact (closure (range u)) := by
  let S (j : Fin 3) := range (fun i => u i j)
  have hS (j : Fin 3) : IsCompact (closure (S j)) := by
    refine isCompact_closure_of_phaseSpace_tight (A := S j) hM ?_ ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact hbound i j
    · intro ε hε
      obtain ⟨K, hK, ht⟩ := hspace ε hε
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ht i j
    · intro ε hε
      obtain ⟨K, hK, ht⟩ := hfreq ε hε
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ht i j
  refine (isCompact_pi_infinite hS).closure_of_subset ?_
  rintro _ ⟨i, rfl⟩
  change ∀ j : Fin 3, u i j ∈ closure (S j)
  intro j
  exact subset_closure (mem_range_self (f := fun n => u n j) i)

/-- Phase-space tightness and the weak time derivative bound give uniform
    strong convergence on a backward window and preserve (F.37). -/
theorem exists_uniform_polarized_terminal_trace_of_phaseSpace_tight
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b M D : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {j : AffinePacketComponents → H} (hj : Continuous j) (hinj : Function.Injective j)
    (u : ℕ → ℝ → AffinePacketComponents) (hbound : ∀ n t, t ∈ Icc a b → ∀ k, ‖u n t k‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc a b →
      ∀ k, (∫ x in Kᶜ, ‖u n t k x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc a b →
      ∀ k, (∫ x in Kᶜ, ‖(𝓕 (u n t k)) x‖ ^ 2) ≤ ε ^ 2)
    (g : ℕ → ℝ → H)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal D)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (u n t) - j (u n s) = ∫ r in s..t, g n r)
    (B : ℕ → V ≃ₗᵢ[ℝ] V) {e δ lower : ℝ} (he : 0 < e) (hlower : 0 < lower)
    (hmass : ∀ n, e ≤ Real.sqrt (∑ k, ‖u n b k‖ ^ 2))
    (henergy : ∀ n, lower ≤ transverseEnergy (affineTransverseGram (B n) (u n b)))
    (hdet : ∀ n, δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram (B n) (u n b)))) :
    ∃ (φ : ℕ → ℕ) (w : C(Icc a b, AffinePacketComponents)) (Blim : V ≃ₗᵢ[ℝ] V),
      StrictMono φ ∧ TendstoUniformly (fun n (t : Icc a b) => u (φ n) t) w atTop ∧
      let terminal : Icc a b := ⟨b, hab, le_rfl⟩
      e ≤ Real.sqrt (∑ k, ‖w terminal k‖ ^ 2) ∧ w terminal ≠ 0 ∧
        lower ≤ transverseEnergy (affineTransverseGram Blim (w terminal)) ∧
        δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram Blim (w terminal))) := by
  let snapshots (p : ℕ × Icc a b) := u p.1 p.2
  let K := closure (range snapshots)
  have hK : IsCompact K := by
    refine isCompact_closure_affinePacketComponents_of_phaseSpace_tight (u := snapshots) hM
      (fun p k => hbound p.1 p.2 p.2.2 k) ?_ ?_
    · intro ε hε
      obtain ⟨S, hS, ht⟩ := hspace ε hε
      exact ⟨S, hS, fun p k => ht p.1 p.2 p.2.2 k⟩
    · intro ε hε
      obtain ⟨S, hS, ht⟩ := hfreq ε hε
      exact ⟨S, hS, fun p k => ht p.1 p.2 p.2.2 k⟩
  have hu (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : u n t ∈ K :=
    subset_closure (mem_range_self (f := snapshots) (n, ⟨t, ht⟩))
  obtain ⟨φ, hφ, w, hconv, _⟩ :=
    compact_snapshots_uniform_subsequence_of_L43_derivative hD hK hj hinj u hu g hgm hg hincrement
  let terminal : Icc a b := ⟨b, hab, le_rfl⟩
  have htrace : Tendsto (fun n => u (φ n) b) atTop (𝓝 (w terminal)) := hconv.tendsto_at terminal
  obtain ⟨Blim, hE, hpol⟩ := exists_affineTransverseGram_floors_of_tendsto htrace (B ∘ φ) hlower
    (fun n => henergy (φ n)) (fun n => hdet (φ n))
  have hmasslim : e ≤ Real.sqrt (∑ k, ‖w terminal k‖ ^ 2) := by
    have hcoord (k : Fin 3) := ((continuous_apply k).tendsto (w terminal)).comp htrace
    have hsum := tendsto_finset_sum Finset.univ (fun k _ => (hcoord k).norm.pow 2)
    exact ge_of_tendsto ((Real.continuous_sqrt.tendsto _).comp hsum) (Eventually.of_forall (fun n => hmass (φ n)))
  have hnonzero : w terminal ≠ 0 := by
    intro hz
    exact he.not_ge (by simpa [hz] using hmasslim)
  exact ⟨φ, w, Blim, hφ, hconv, hmasslim, hnonzero, hE, hpol⟩

set_option maxHeartbeats 600000 in
/-- The terminal compactness statement in the vector `L²` energy space. -/
theorem exists_uniform_polarized_vector_terminal_trace
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {a b M D : ℝ} (hab : a ≤ b) (hM : 0 ≤ M) (hD : 0 ≤ D)
    {j : AffinePacketVectorL2 → H} (hj : Continuous j) (hinj : Function.Injective j)
    (u : ℕ → ℝ → AffinePacketVectorL2)
    (hbound : ∀ n t, t ∈ Icc a b → ‖u n t‖ ≤ M)
    (hspace : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc a b →
      ∀ k, (∫ x in Kᶜ, ‖affinePacketVectorEquiv.symm (u n t) k x‖ ^ 2) ≤ ε ^ 2)
    (hfreq : ∀ ε > (0 : ℝ), ∃ K : Set V, IsCompact K ∧ ∀ n t, t ∈ Icc a b →
      ∀ k, (∫ x in Kᶜ, ‖(𝓕 (affinePacketVectorEquiv.symm (u n t) k)) x‖ ^ 2) ≤ ε ^ 2)
    (g : ℕ → ℝ → H)
    (hgm : ∀ n, AEStronglyMeasurable (g n) (volume.restrict (Ioc a b)))
    (hg : ∀ n, eLpNorm (g n) (4 / 3) (volume.restrict (Ioc a b)) ≤ ENNReal.ofReal D)
    (hincrement : ∀ n s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      j (u n t) - j (u n s) = ∫ r in s..t, g n r)
    (B : ℕ → V ≃ₗᵢ[ℝ] V) {e δ lower : ℝ} (he : 0 < e) (hlower : 0 < lower)
    (hmass : ∀ n, e ≤ ‖u n b‖)
    (henergy : ∀ n, lower ≤ transverseEnergy (affineTransverseGram (B n) (affinePacketVectorEquiv.symm (u n b))))
    (hdet : ∀ n, δ ≤ transverseDet (normalizedTransverseCovariance
      (affineTransverseGram (B n) (affinePacketVectorEquiv.symm (u n b))))) :
    ∃ (φ : ℕ → ℕ) (w : C(Icc a b, AffinePacketVectorL2)) (Blim : V ≃ₗᵢ[ℝ] V),
      StrictMono φ ∧ TendstoUniformly (fun n (t : Icc a b) => u (φ n) t) w atTop ∧
      let terminal : Icc a b := ⟨b, hab, le_rfl⟩
      e ≤ ‖w terminal‖ ∧ w terminal ≠ 0 ∧
        lower ≤ transverseEnergy (affineTransverseGram Blim (affinePacketVectorEquiv.symm (w terminal))) ∧
        δ ≤ transverseDet (normalizedTransverseCovariance
          (affineTransverseGram Blim (affinePacketVectorEquiv.symm (w terminal)))) := by
  let E := affinePacketVectorEquiv
  let v (n : ℕ) (t : ℝ) := E.symm (u n t)
  have hpack (n : ℕ) (t : ℝ) : E (v n t) = u n t := E.apply_symm_apply _
  have hvnorm (n : ℕ) (t : ℝ) : Real.sqrt (∑ k, ‖v n t k‖ ^ 2) = ‖u n t‖ :=
    (norm_affinePacketVectorEquiv (v n t)).symm.trans (congrArg norm (hpack n t))
  have hvbound (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (k : Fin 3) : ‖v n t k‖ ≤ M := by
    apply le_trans ?_ ((hvnorm n t).trans_le (hbound n t ht))
    exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun i _ => sq_nonneg ‖v n t i‖) (Finset.mem_univ k))
  have hvinc (n : ℕ) (s t : ℝ) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      (j ∘ E) (v n t) - (j ∘ E) (v n s) = ∫ r in s..t, g n r := by
    simpa only [Function.comp_apply, hpack] using hincrement n s t hs ht hst
  obtain ⟨φ, z, Blim, hφ, hlim, hmasslim, hnonzero, hE, hpol⟩ :=
    exists_uniform_polarized_terminal_trace_of_phaseSpace_tight hab hM hD (hj.comp E.continuous)
      (hinj.comp E.injective) v hvbound hspace hfreq g hgm hg hvinc B he hlower
      (fun n => (hvnorm n b).symm ▸ hmass n) henergy hdet
  let w : C(Icc a b, AffinePacketVectorL2) := ⟨fun t => E (z t), E.continuous.comp z.continuous⟩
  have hw : TendstoUniformly (fun n (t : Icc a b) => u (φ n) t) w atTop := by
    have hv := E.toContinuousLinearMap.uniformContinuous.comp_tendstoUniformly hlim
    change TendstoUniformly (fun n (t : Icc a b) => E (v (φ n) t)) w atTop at hv
    simp only [hpack] at hv
    exact hv
  let terminal : Icc a b := ⟨b, hab, le_rfl⟩
  have hback : E.symm (w terminal) = z terminal := E.symm_apply_apply _
  have hwne : w terminal ≠ 0 := fun hz => hnonzero (E.injective (hz.trans E.map_zero.symm))
  refine ⟨φ, w, Blim, hφ, hw, ?_, hwne, ?_, ?_⟩
  · exact hmasslim.trans_eq (norm_affinePacketVectorEquiv (z terminal)).symm
  · change lower ≤ transverseEnergy (affineTransverseGram Blim (E.symm (w terminal)))
    rw [hback]
    exact hE
  · change δ ≤ transverseDet (normalizedTransverseCovariance (affineTransverseGram Blim (E.symm (w terminal))))
    rw [hback]
    exact hpol

end NavierStokes
