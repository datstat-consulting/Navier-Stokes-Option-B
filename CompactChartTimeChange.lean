import PeriodicTime

open Filter MeasureTheory Set
open scoped Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "volV" => (volume : Measure V)
local notation "volR" => (volume : Measure ℝ)

set_option maxHeartbeats 5000000 in
/-- A pointwise time equation on a compact spatial set integrates to a
    weak time equation. The spatial integral is over the fixed cutoff
    support, and all endpoint contributions are retained. -/
theorem compactChart_integral_time_change
    {K : Set V} (hK : IsCompact K) {a b : ℝ} (hab : a ≤ b)
    (f g : V × ℝ → ℝ)
    (hf : ContinuousOn f (K ×ˢ Icc a b))
    (hg : ContinuousOn g (K ×ˢ Icc a b))
    (hderiv : ∀ x ∈ K, ∀ t ∈ Icc a b,
      HasDerivWithinAt (fun s => f (x, s)) (g (x, t)) (Icc a b) t) :
    (∫ x in K, f (x, b) ∂volV) - (∫ x in K, f (x, a) ∂volV) =
      ∫ t in a..b, ∫ x in K, g (x, t) := by
  have hsliceF (t : ℝ) (ht : t ∈ Icc a b) : IntegrableOn (fun x => f (x, t)) K volV := by
    have hc : ContinuousOn (fun x : V => (x, t)) K :=
      (continuous_id.prodMk continuous_const).continuousOn
    exact (hf.comp hc (fun x hx => ⟨hx, ht⟩)).integrableOn_compact hK
  have hFTC (x : V) (hx : x ∈ K) :
      (∫ t in a..b, g (x, t)) = f (x, b) - f (x, a) := by
    have hc : Continuous (fun t : ℝ => (x, t)) := continuous_const.prodMk continuous_id
    have hmap : MapsTo (fun t : ℝ => (x, t)) (Icc a b) (K ×ˢ Icc a b) :=
      fun t ht => ⟨hx, ht⟩
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hf.comp hc.continuousOn hmap) ?_
      ((hg.comp hc.continuousOn hmap).intervalIntegrable_of_Icc hab)
    intro t ht
    have hn : Icc a b ∈ 𝓝 t := mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Ioo_subset_Icc_self
    exact (hderiv x hx t ⟨ht.1.le, ht.2.le⟩).hasDerivAt hn
  have hInt : IntegrableOn g (K ×ˢ Icc a b) ((volume : Measure V).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]
    exact hg.integrableOn_compact (hK.prod isCompact_Icc)
  calc
    _ = ∫ x in K, (f (x, b) - f (x, a)) ∂volV :=
      (integral_sub (hsliceF b ⟨hab, le_rfl⟩) (hsliceF a ⟨le_rfl, hab⟩)).symm
    _ = ∫ x in K, ∫ t in a..b, g (x, t) := by
      apply setIntegral_congr_fun hK.isClosed.measurableSet
      intro x hx
      exact (hFTC x hx).symm
    _ = ∫ x in K, ∫ t in Icc a b, g (x, t) := by
      simp_rw [intervalIntegral.integral_of_le hab, integral_Icc_eq_integral_Ioc]
    _ = ∫ z in K ×ˢ Icc a b, g z ∂(volume : Measure V).prod (volume : Measure ℝ) := (setIntegral_prod _ hInt).symm
    _ = ∫ z in Icc a b ×ˢ K, g z.swap ∂(volume : Measure ℝ).prod (volume : Measure V) :=
      (setIntegral_prod_swap _ _ _).symm
    _ = ∫ t in a..b, ∫ x in K, g (x, t) := by
      rw [setIntegral_prod (fun z : ℝ × V => g z.swap) hInt.swap,
        intervalIntegral.integral_of_le hab]
      simp [integral_Icc_eq_integral_Ioc]

end NavierStokes
