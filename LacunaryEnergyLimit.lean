import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import AncientRigidity
import LacunaryCompactness

/-!
# Dissipation in the lacunary limit

In the affine one-form coordinates, dissipation is the squared `L²` norm
after applying the inverse frame to both indices of the gradient. The
estimates below pass the energy balance to weak gradient limits when these
frame operators converge in norm.
-/

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

namespace NavierStokes

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K] [CompleteSpace K]

/-- A strongly convergent sequence of metric operators preserves the weak
    convergence of bounded gradients. The operators can act on a whole
    space-time cylinder, so the frame may depend on time. -/
theorem tendsto_inner_metric_gradient {v : ℕ → H} {w : H}
    {A : ℕ → H →L[ℝ] K} {B : H →L[ℝ] K} {C : ℝ}
    (hweak : ∀ z, Tendsto (fun n => ⟪z, v n⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ))
    (hbound : ∀ᶠ n in atTop, ‖v n‖ ≤ C) (hA : Tendsto A atTop (𝓝 B)) (z : K) :
    Tendsto (fun n => ⟪z, A n (v n)⟫_ℝ) atTop (𝓝 ⟪z, B w⟫_ℝ) := by
  have hfixed : Tendsto (fun n => ⟪z, B (v n)⟫_ℝ) atTop (𝓝 ⟪z, B w⟫_ℝ) := by
    simpa only [ContinuousLinearMap.adjoint_inner_left] using hweak (B.adjoint z)
  have hnorm : Tendsto (fun n => ‖A n - B‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hA
  have herr : Tendsto (fun n => ⟪z, A n (v n)⟫_ℝ - ⟪z, B (v n)⟫_ℝ) atTop (𝓝 0) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simp only [sub_zero, Real.norm_eq_abs, ← inner_sub_right]
    refine squeeze_zero' (g := fun n => ‖z‖ * (‖A n - B‖ * C))
      (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
    · filter_upwards [hbound] with n hn
      calc
        |⟪z, A n (v n) - B (v n)⟫_ℝ| ≤ ‖z‖ * ‖(A n - B) (v n)‖ :=
          abs_real_inner_le_norm _ _
        _ ≤ ‖z‖ * (‖A n - B‖ * ‖v n‖) := by
          gcongr
          exact (A n - B).le_opNorm (v n)
        _ ≤ ‖z‖ * (‖A n - B‖ * C) := by gcongr
    · simpa only [zero_mul, mul_zero] using (hnorm.mul_const C).const_mul ‖z‖
  have hsum := herr.add hfixed
  simp only [sub_add_cancel, zero_add] at hsum
  exact hsum

/-- The affine metric energy inequality survives the weak gradient limit.
    The endpoint energies converge strongly and the balance error vanishes. -/
theorem energy_balance_of_weak_metric_gradient {v : ℕ → H} {w : H}
    {A : ℕ → H →L[ℝ] K} {B : H →L[ℝ] K} {C ν E₀ E₁ : ℝ}
    {initial terminal error : ℕ → ℝ} (hν : 0 ≤ ν)
    (hweak : ∀ z, Tendsto (fun n => ⟪z, v n⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ))
    (hbound : ∀ᶠ n in atTop, ‖v n‖ ≤ C) (hA : Tendsto A atTop (𝓝 B))
    (h₀ : Tendsto initial atTop (𝓝 E₀)) (h₁ : Tendsto terminal atTop (𝓝 E₁))
    (herr : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ᶠ n in atTop,
      terminal n + ν * ‖A n (v n)‖ ^ 2 ≤ initial n + error n) :
    E₁ + ν * ‖B w‖ ^ 2 ≤ E₀ := by
  have hinner := tendsto_inner_metric_gradient hweak hbound hA (B w)
  have hleft : Tendsto (fun n => terminal n + ν * (2 * ⟪B w, A n (v n)⟫_ℝ - ‖B w‖ ^ 2))
      atTop (𝓝 (E₁ + ν * ‖B w‖ ^ 2)) := by
    have hl := h₁.add (((hinner.const_mul (2 : ℝ)).sub_const (‖B w‖ ^ 2)).const_mul ν)
    rw [real_inner_self_eq_norm_sq, show 2 * ‖B w‖ ^ 2 - ‖B w‖ ^ 2 = ‖B w‖ ^ 2 by ring] at hl
    exact hl
  have hr : Tendsto (fun n => initial n + error n) atTop (𝓝 E₀) := by
    simpa only [add_zero] using h₀.add herr
  apply le_of_tendsto_of_tendsto hleft hr
  filter_upwards [hbalance] with n hn
  have hsq := sq_nonneg ‖B w - A n (v n)‖
  rw [norm_sub_sq_real] at hsq
  have hle : 2 * ⟪B w, A n (v n)⟫_ℝ - ‖B w‖ ^ 2 ≤ ‖A n (v n)‖ ^ 2 := by linarith
  exact (add_le_add_right (mul_le_mul_of_nonneg_left hle hν) (terminal n)).trans hn

/-- On a root cylinder the squared norm of the metric gradient is the
    integral of the limiting dissipation density. -/
theorem cylinder_energy_balance_of_weak_metric_gradient {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {v : ℕ → H} {w : H} {A : ℕ → H →L[ℝ] Lp K 2 μ}
    {B : H →L[ℝ] Lp K 2 μ} {d : X → ℝ} {C ν E₀ E₁ : ℝ} {initial terminal error : ℕ → ℝ}
    (hν : 0 ≤ ν) (hweak : ∀ z, Tendsto (fun n => ⟪z, v n⟫_ℝ) atTop (𝓝 ⟪z, w⟫_ℝ))
    (hbound : ∀ᶠ n in atTop, ‖v n‖ ≤ C) (hA : Tendsto A atTop (𝓝 B))
    (hd : (fun x => ‖B w x‖ ^ 2) =ᵐ[μ] d)
    (h₀ : Tendsto initial atTop (𝓝 E₀)) (h₁ : Tendsto terminal atTop (𝓝 E₁))
    (herr : Tendsto error atTop (𝓝 0))
    (hbalance : ∀ᶠ n in atTop,
      terminal n + ν * ‖A n (v n)‖ ^ 2 ≤ initial n + error n) :
    Integrable d μ ∧ E₁ + ν * (∫ x, d x ∂μ) ≤ E₀ := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (B w))).mp (Lp.memLp (B w))
  refine ⟨hi.congr hd, ?_⟩
  rw [← integral_congr_ae hd, integral_sq_norm_lp_eq]
  exact energy_balance_of_weak_metric_gradient hν hweak hbound hA h₀ h₁ herr hbalance

/-- Bounds for the nonnegative dissipation on nested root cylinders give
    integrability on their union and preserve the same endpoint budget. -/
theorem integrable_and_energy_balance_of_local_dissipation {X : Type*}
    [MeasurableSpace X] {μ : Measure X} {U : ℕ → Set X} {d : X → ℝ} {ν E₀ E₁ : ℝ}
    (hν : 0 < ν) (hm : ∀ j, MeasurableSet (U j)) (hU : Monotone U) (hcover : ⋃ j, U j = univ)
    (hd : Measurable d) (hnonneg : ∀ x, 0 ≤ d x)
    (hint : ∀ j, IntegrableOn d (U j) μ)
    (hbalance : ∀ j, E₁ + ν * (∫ x in U j, d x ∂μ) ≤ E₀) :
    Integrable d μ ∧ E₁ + ν * (∫ x, d x ∂μ) ≤ E₀ := by
  let D (x : X) := ENNReal.ofReal (d x)
  have hD : Measurable D := hd.ennreal_ofReal
  have hlocal (j : ℕ) : (∫⁻ x in U j, D x ∂μ) ≤ ENNReal.ofReal ((E₀ - E₁) / ν) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hint j) (Eventually.of_forall hnonneg)]
    exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hν).2 (by linarith [hbalance j]))
  have hsup : (fun x => ⨆ j, (U j).indicator D x) = D := by
    funext x
    have hx : x ∈ ⋃ j, U j := by rw [hcover]; exact mem_univ x
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    refine le_antisymm (iSup_le fun i => ?_) ?_
    · exact (indicator_le_self' (s := U i) (f := D) fun _ _ => zero_le _) x
    · exact (indicator_of_mem hj D).symm.le.trans (le_iSup (fun i => (U i).indicator D x) j)
  have hglobal : (∫⁻ x, D x ∂μ) ≤ ENNReal.ofReal ((E₀ - E₁) / ν) := by
    rw [← hsup, lintegral_iSup (fun j => hD.indicator (hm j))]
    · exact iSup_le fun j => by rw [lintegral_indicator (hm j)]; exact hlocal j
    · intro i j hij x
      exact indicator_le_indicator_of_subset (hU hij) (fun _ => zero_le _) x
  have hi : Integrable d μ := ⟨hd.aestronglyMeasurable, (hasFiniteIntegral_iff_norm d).2 (by
    simp only [Real.norm_eq_abs, abs_of_nonneg (hnonneg _)]
    exact hglobal.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hi, ?_⟩
  have hlim := tendsto_setIntegral_of_monotone hm hU (by rw [hcover]; exact hi.integrableOn)
  rw [hcover, setIntegral_univ] at hlim
  exact le_of_tendsto ((hlim.const_mul ν).const_add E₁) (Eventually.of_forall hbalance)

/-- Exhaust the spatial domain at fixed time endpoints and recover the
    time-integrated global dissipation from the cylinder balances. -/
theorem interval_energy_balance_of_local_dissipation {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {R : ℕ → Set X} {d : ℝ × X → ℝ} {ν E₀ E₁ s t : ℝ}
    (hst : s ≤ t) (hν : 0 < ν) (hm : ∀ j, MeasurableSet (R j)) (hR : Monotone R)
    (hcover : ⋃ j, R j = univ) (hd : Measurable d) (hnonneg : ∀ z, 0 ≤ d z)
    (hint : ∀ j, IntegrableOn d (univ ×ˢ R j) ((volume.restrict (Ioc s t)).prod μ))
    (hbalance : ∀ j, E₁ + ν *
      (∫ z in univ ×ˢ R j, d z ∂(volume.restrict (Ioc s t)).prod μ) ≤ E₀) :
    IntervalIntegrable (fun r => ∫ x, d (r, x) ∂μ) volume s t ∧
      E₁ + ν * (∫ r in s..t, ∫ x, d (r, x) ∂μ) ≤ E₀ := by
  have hrect : ⋃ j, (univ : Set ℝ) ×ˢ R j = univ := by
    rw [← prod_iUnion, hcover, univ_prod_univ]
  obtain ⟨hi, hb⟩ := integrable_and_energy_balance_of_local_dissipation hν
    (fun j => MeasurableSet.univ.prod (hm j)) (fun _ _ hj => prod_mono_right (hR hj))
    hrect hd hnonneg hint hbalance
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hst).2 hi.integral_prod_left, ?_⟩
  rwa [intervalIntegral.integral_of_le hst, ← integral_prod d hi]

/-- Once the compact ancient orbit and the limiting cylinder balances are
    available, gradient probes that separate the velocity snapshots suffice
    to force the entire orbit to vanish. -/
theorem ancient_zero_of_local_metric_energy {E X ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [Nonempty ι] [MeasurableSpace X]
    {μ : Measure X} [SFinite μ] {R : ℕ → Set X} {u : ℝ → E} {energy : ℝ → ℝ}
    {d : ℝ × X → ℝ} {ν c C B : ℝ}
    (hν : 0 < ν) (hc : 0 < c) (hu : Measurable u)
    (hcompact : IsCompact (closure (u '' Iic 0)))
    (hm : ∀ j, MeasurableSet (R j)) (hR : Monotone R) (hcover : ⋃ j, R j = univ)
    (hd : Measurable d) (hnonneg : ∀ z, 0 ≤ d z)
    (test : ι → E →L[ℝ] ℝ) (hsep : ∀ x, (∀ i, test i x = 0) → x = 0)
    (htest : ∀ᵐ r ∂volume, ∀ i, (test i (u r)) ^ 2 ≤ ∫ x, d (r, x) ∂μ)
    (henergy : ∀ r ≤ 0, c * ‖u r‖ ^ 2 ≤ energy r ∧ energy r ≤ C * ‖u r‖ ^ 2 ∧ energy r ≤ B)
    (hint : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j,
      IntegrableOn d (univ ×ˢ R j) ((volume.restrict (Ioc s t)).prod μ))
    (hbalance : ∀ s t : ℝ, s ≤ t → t ≤ 0 → ∀ j, energy t + ν *
      (∫ z in univ ×ˢ R j, d z ∂(volume.restrict (Ioc s t)).prod μ) ≤ energy s) :
    ∀ t ≤ 0, u t = 0 := by
  have hglobal (s t : ℝ) (hs : s ≤ t) (ht : t ≤ 0) :=
    interval_energy_balance_of_local_dissipation hs hν hm hR hcover hd hnonneg
      (hint s t hs ht) (hbalance s t hs ht)
  exact ancient_zero_of_separating_tests hν hc hu hcompact test hsep htest henergy
    (fun s t hs ht => (hglobal s t hs ht).1) (fun s t hs ht => (hglobal s t hs ht).2)

end NavierStokes
