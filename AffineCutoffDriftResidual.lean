import AffineDriftTimeResidual
import AffineLowFourierHessian

/-!
# Local drift bounds on the time strip

A spatial cutoff lets the drift estimates use bounds only on its compact
support. Smooth space-time coefficients give a continuous family of
Schwartz cutoffs, which supplies the time measurability of the commutator.
-/

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

private theorem continuous_schwartz_of_common_support {X : Type*} [TopologicalSpace X]
    {q : X → 𝓢(V, ℝ)} {K : Set V} (hK : IsCompact K)
    (hsupp : ∀ t, tsupport (⇑(q t)) ⊆ K)
    (hsmooth : ∀ t, ContDiff ℝ ∞ (⇑(q t)))
    (hcont : ∀ j : ℕ, Continuous (fun p : X × V => iteratedFDeriv ℝ j (⇑(q p.1)) p.2)) :
    Continuous q := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply ((schwartz_withSeminorms ℝ V ℝ).tendsto_nhds q (q t)).mpr
  rintro ⟨k, j⟩ ε hε
  let D (p : X × V) :=
    ‖p.2‖ ^ k * ‖iteratedFDeriv ℝ j (⇑(q p.1)) p.2 - iteratedFDeriv ℝ j (⇑(q t)) p.2‖
  have hD : Continuous D :=
    (continuous_snd.norm.pow k).mul
      (((hcont j).sub (((hsmooth t).continuous_iteratedFDeriv
        (WithTop.coe_le_coe.mpr le_top)).comp continuous_snd)).norm)
  let U : Set (X × V) := {p | D p < ε / 2}
  have hOpen : IsOpen U := isOpen_lt hD continuous_const
  have hSlice : ({t} : Set X) ×ˢ K ⊆ U := by
    rintro ⟨s, x⟩ ⟨hs, _⟩
    have heq : s = t := hs
    subst s
    simpa only [U, mem_setOf_eq, D, sub_self, norm_zero, mul_zero] using half_pos hε
  obtain ⟨W, Z, hW, _, htW, hKZ, hWZ⟩ := generalized_tube_lemma isCompact_singleton hK hOpen hSlice
  filter_upwards [hW.mem_nhds (htW (mem_singleton t))] with s hs
  refine lt_of_le_of_lt (SchwartzMap.seminorm_le_bound ℝ k j (q s - q t) (half_pos hε).le ?_)
    (half_lt_self hε)
  intro x
  by_cases hx : x ∈ K
  · have h := hWZ (show (s, x) ∈ W ×ˢ Z from ⟨hs, hKZ hx⟩)
    change ‖x‖ ^ k * ‖iteratedFDeriv ℝ j ((⇑(q s)) - (⇑(q t))) x‖ ≤ ε / 2
    rw [iteratedFDeriv_sub_apply ((hsmooth s).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      ((hsmooth t).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt]
    exact (show D (s, x) < ε / 2 from h).le
  · have hsupport : tsupport (⇑(q s - q t)) ⊆ K :=
      (tsupport_sub _ _).trans (union_subset (hsupp s) (hsupp t))
    have hsupport' : tsupport (iteratedFDeriv ℝ j (⇑(q s - q t))) ⊆ K :=
      (tsupport_iteratedFDeriv_subset (𝕜 := ℝ) (f := ⇑(q s - q t)) j).trans hsupport
    have hd := image_eq_zero_of_notMem_tsupport (fun hx' => hx (hsupport' hx'))
    rw [hd, norm_zero, mul_zero]
    exact (half_pos hε).le

private theorem continuous_spatial_iteratedFDeriv_of_smooth {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : Y × V → ℝ}
    (hf : ContDiff ℝ ∞ f) (j : ℕ) :
    Continuous (fun p : Y × V => iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2) := by
  let J := ContinuousLinearMap.inr ℝ Y V
  let C := ContinuousMultilinearMap.compContinuousLinearMapL (fun _ : Fin j => J)
    (F := ℝ)
  have heq (p : Y × V) :
      iteratedFDeriv ℝ j (fun x => f (p.1, x)) p.2 = C (iteratedFDeriv ℝ j f p) := by
    let a : Y × V := (p.1, 0)
    let g (q : Y × V) := f (a + q)
    have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
    have h := J.iteratedFDeriv_comp_right hg p.2 (i := j) (WithTop.coe_le_coe.mpr le_top)
    change iteratedFDeriv ℝ j (fun x => f (a + J x)) p.2 =
      (iteratedFDeriv ℝ j (fun q => f (a + q)) (J p.2)).compContinuousLinearMap (fun _ => J) at h
    rw [iteratedFDeriv_comp_add_left] at h
    have ha (x : V) : a + J x = (p.1, x) := by simp [a, J]
    simpa only [ha, Prod.mk.eta] using h
  simp_rw [heq]
  exact C.continuous.comp (hf.continuous_iteratedFDeriv (WithTop.coe_le_coe.mpr le_top))

private theorem smooth_spatialSlice {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : Y × V → V} (hf : ContDiff ℝ ∞ f) (t : Y) :
    ContDiff ℝ ∞ (fun x => f (t, x)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

/-- Smooth dependence on spatial and auxiliary parameters gives
    Schwartz-continuous cutoff coefficients along any continuous parameter path. -/
theorem continuous_schwartzCutoffDrift {X Y : Type*} [TopologicalSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {τ : X → Y} (hτ : Continuous τ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {ρ : Y × V → V} (hρ : ContDiff ℝ ∞ ρ) :
    Continuous (fun t => schwartzCutoffDrift χ hχ hc (fun x => ρ (τ t, x))
      (smooth_spatialSlice hρ (τ t))) := by
  apply continuous_pi
  intro i
  let q (t : X) := schwartzCutoffDrift χ hχ hc (fun x => ρ (τ t, x))
    (smooth_spatialSlice hρ (τ t)) i
  have hsmooth (t : X) : ContDiff ℝ ∞ (⇑(q t)) :=
    hχ.mul ((EuclideanSpace.proj i).contDiff.comp (smooth_spatialSlice hρ (τ t)))
  refine continuous_schwartz_of_common_support (q := q) hc ?_ hsmooth ?_
  · intro t
    change tsupport (fun x => χ x * ρ (τ t, x) i) ⊆ tsupport χ
    exact tsupport_mul_subset_left
  · intro j
    let f (p : Y × V) := χ p.2 * ρ p i
    have hi : ContDiff ℝ ∞ (fun p : Y × V => ρ p i) := by
      let π : V →L[ℝ] ℝ := EuclideanSpace.proj i
      change ContDiff ℝ ∞ (π ∘ ρ)
      exact π.contDiff.comp hρ
    have hf : ContDiff ℝ ∞ f := (hχ.comp contDiff_snd).mul hi
    exact (continuous_spatial_iteratedFDeriv_of_smooth hf j).comp
      ((hτ.comp continuous_fst).prodMk continuous_snd)

private theorem schwartzCutoffDrift_bounds_of_opNorm (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) {ρ : V → V} (hρ : ContDiff ℝ ∞ ρ)
    {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hvalue : ∀ x ∈ tsupport χ, ‖ρ x‖ ≤ D)
    (hderiv : ∀ x ∈ tsupport χ, ‖fderiv ℝ ρ x‖ ≤ D) :
    let q := schwartzCutoffDrift χ hχ hc ρ hρ
    (∀ i x, |q i x| ≤ D) ∧ (∀ x, |schwartzDriftDivergence q x| ≤ 3 * (D + K * D)) := by
  refine schwartzCutoffDrift_bounds χ hχ hc ρ hρ hD hD hK hχ₁ ?_ ?_ ?_
  · intro i x
    simpa only [Real.norm_eq_abs, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] using
      (fderiv ℝ χ x).le_of_opNorm_le (hχ' x) (e i)
  · intro x hx i
    exact (Real.norm_eq_abs (ρ x i) ▸ PiLp.norm_apply_le (ρ x) i).trans (hvalue x hx)
  · intro x hx i
    let π : V →L[ℝ] ℝ := EuclideanSpace.proj i
    have he := (π.hasFDerivAt.comp x
      (hρ.differentiable (by simp) x).hasFDerivAt).fderiv
    change |fderiv ℝ (π ∘ ρ) x (e i)| ≤ D
    rw [he]
    have hv := (fderiv ℝ ρ x).le_of_opNorm_le (hderiv x hx) (e i)
    rw [(EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one] at hv
    change |fderiv ℝ ρ x (e i) i| ≤ D
    exact (Real.norm_eq_abs (fderiv ℝ ρ x (e i) i) ▸
      PiLp.norm_apply_le (fderiv ℝ ρ x (e i)) i).trans hv

/-- Subtracting the value and derivative at the chart center leaves a
    quadratic velocity remainder and a linear derivative remainder. -/
theorem affineTaylorDrift_closedBall_bounds {b : V → V}
    (hb : Differentiable ℝ b) (hDb : Differentiable ℝ (fderiv ℝ b))
    {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hessian : ∀ x ∈ Metric.closedBall (0 : V) R, ‖fderiv ℝ (fderiv ℝ b) x‖ ≤ H) :
    let ρ (x : V) := b x - b 0 - fderiv ℝ b 0 x
    ∀ x ∈ Metric.closedBall (0 : V) R,
      ‖ρ x‖ ≤ H * R ^ 2 ∧ ‖fderiv ℝ ρ x‖ ≤ H * R := by
  intro ρ
  have h0 : (0 : V) ∈ Metric.closedBall 0 R := Metric.mem_closedBall_self hR
  have hc := convex_closedBall (0 : V) R
  have hρ (x : V) : HasFDerivAt ρ (fderiv ℝ b x - fderiv ℝ b 0) x :=
    ((hb x).hasFDerivAt.sub_const (b 0)).sub (fderiv ℝ b 0).hasFDerivAt
  have hderiv (x : V) (hx : x ∈ Metric.closedBall (0 : V) R) : ‖fderiv ℝ ρ x‖ ≤ H * R := by
    rw [(hρ x).fderiv]
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hDb x) hessian hc h0 hx
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx) hH)
  intro x hx
  refine ⟨?_, hderiv x hx⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hρ y).differentiableAt) hderiv hc h0 hx
  have hρ₀ : ρ 0 = 0 := by simp [ρ]
  rw [hρ₀, sub_zero, sub_zero] at h
  calc
    _ ≤ H * R * ‖x‖ := h
    _ ≤ H * R * R :=
      mul_le_mul_of_nonneg_left (by simpa only [Metric.mem_closedBall, dist_zero_right] using hx) (mul_nonneg hH hR)
    _ = _ := by ring

/-- The low-velocity remainder in the translating, linearly rescaled
    coordinates, with the constant and linear Taylor terms removed. -/
noncomputable def affineTaylorDrift {Y : Type*} (b : Y × V → V) (p : Y × V) : V :=
  b p - b (p.1, 0) - fderiv ℝ (fun x => b (p.1, x)) 0 p.2

theorem smooth_affineTaylorDrift {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y × V → V} (hb : ContDiff ℝ ∞ b) :
    ContDiff ℝ ∞ (affineTaylorDrift b) := by
  let J := ContinuousLinearMap.inr ℝ Y V
  let C := (ContinuousLinearMap.compL ℝ V (Y × V) V).flip J
  have hDb := (contDiff_infty_iff_fderiv.mp hb).2
  have h0 : ContDiff ℝ ∞ (fun p : Y × V => (p.1, (0 : V))) :=
    contDiff_fst.prodMk contDiff_const
  have hpartial (t : Y) : fderiv ℝ (fun x => b (t, x)) 0 = C (fderiv ℝ b (t, 0)) := by
    have hpos (x : V) : ((t, 0) : Y × V) + J x = (t, x) := by simp [J]
    have hJ : HasFDerivAt (fun x : V => (t, x)) J 0 := by
      simpa only [hpos] using (J.hasFDerivAt (x := 0)).const_add ((t, 0) : Y × V)
    exact (((hb.differentiable (by simp) (t, 0)).hasFDerivAt).comp 0 hJ).fderiv
  have hlinear : ContDiff ℝ ∞ (fun p : Y × V => (C (fderiv ℝ b (p.1, 0))) p.2) :=
    (C.contDiff.comp (hDb.comp h0)).clm_apply contDiff_snd
  unfold affineTaylorDrift
  simp only [hpartial]
  exact (hb.sub (hb.comp h0)).sub hlinear

/-- The cutoff Taylor commutator realized using the order-zero Schwartz
    seminorms. Any bounds on the same coefficients give the same operator. -/
noncomputable def transportedCutoffTaylorDriftCommutator {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (σ : ℝ) (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (b : Y × V → V) (hb : ContDiff ℝ ∞ b) (t : Y) : Packet →L[ℝ] Packet :=
  let q := schwartzCutoffDrift χ hχ hc (fun x => affineTaylorDrift b (t, x))
    (smooth_spatialSlice (smooth_affineTaylorDrift hb) t)
  let p := SchwartzMap.seminorm ℝ 0 0 (E := V) (F := ℝ)
  transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ q
    (Finset.sum_nonneg fun i _ => apply_nonneg p (q i)) (apply_nonneg p (schwartzDriftDivergence q))
    (fun i x => by
      rw [← Real.norm_eq_abs]
      exact (SchwartzMap.norm_le_seminorm ℝ (q i) x).trans
        (Finset.single_le_sum (fun j _ => apply_nonneg p (q j)) (Finset.mem_univ i)))
    (fun x => by
      rw [← Real.norm_eq_abs]
      exact SchwartzMap.norm_le_seminorm ℝ (schwartzDriftDivergence q) x)

private theorem transportedCutoffTaylorDriftCommutator_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (b : Y × V → V) (hb : ContDiff ℝ ∞ b) (t : Y) :
    let q := schwartzCutoffDrift χ hχ hc (fun x => affineTaylorDrift b (t, x))
      (smooth_spatialSlice (smooth_affineTaylorDrift hb) t)
    ∀ {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B) (hρ : ∀ i x, |q i x| ≤ M)
      (hdiv : ∀ x, |schwartzDriftDivergence q x| ≤ B),
      transportedCutoffTaylorDriftCommutator σ hσ A hdet G m ψ hψ χ hχ hc b hb t =
        transportedAffineBesselDriftCommutator σ hσ A hdet G m ψ hψ q hM hB hρ hdiv := by
  intro q M B hM hB hρ hdiv
  unfold transportedCutoffTaylorDriftCommutator
  apply transportedAffineBesselDriftCommutator_eq_of_bounds

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2400 in
/-- Testing the cutoff Taylor commutator moves the derivative in its
    first term onto the smooth test and the cutoff coefficients. -/
theorem transportedCutoffTaylorDriftCommutator_schwartz {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (m : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (b : Y × V → V) (hb : ContDiff ℝ ∞ b) (t : Y)
    (f g : 𝓢(V, C³)) {v : Packet} (hv : RepresentsFourierSobolev σ (g.toLp 2 volume) v) :
    let q := schwartzCutoffDrift χ hχ hc (fun x => affineTaylorDrift b (t, x))
      (smooth_spatialSlice (smooth_affineTaylorDrift hb) t)
    let Q := affineProjectedShortTimeAntiWick G (affineAntiWickWindow A ψ)
      (affineAntiWickWindow_normalized A hdet ψ hψ) (affineExpandingAntiWickMask A m)
      (measurable_affineExpandingAntiWickMask A m) (abs_affineExpandingAntiWickMask_le A m)
    (⟪transportedCutoffTaylorDriftCommutator σ hσ A hdet G m ψ hψ χ hχ hc b hb t
        (f.toLp 2 volume), v⟫_ℂ).re =
      (⟪Q (f.toLp 2 volume), (schwartzDriftTestAdjoint q g).toLp 2 volume⟫_ℂ -
        ⟪Q ((schwartzDriftTransport q f).toLp 2 volume), g.toLp 2 volume⟫_ℂ).re := by
  intro q Q
  unfold transportedCutoffTaylorDriftCommutator
  exact transportedAffineBesselDriftCommutator_schwartz hσ A hdet G m ψ hψ q _ _ _ _ f g hv

/-- A uniform bound on the spatial Hessian supplies the local velocity and
    first derivative bounds of the cutoff drift, in the same chart. -/
theorem affineTaylorDrift_local_bounds {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : Y × V → V} (hb : ContDiff ℝ ∞ b) (t : Y)
    {R H : ℝ} (hR : 0 ≤ R) (hH : 0 ≤ H)
    (hessian : ∀ x ∈ Metric.closedBall (0 : V) R,
      ‖fderiv ℝ (fderiv ℝ (fun y => b (t, y))) x‖ ≤ H)
    {x : V} (hx : x ∈ Metric.closedBall (0 : V) R) :
    ‖affineTaylorDrift b (t, x)‖ ≤ H * (R ^ 2 + R) ∧
      ‖fderiv ℝ (fun y => affineTaylorDrift b (t, y)) x‖ ≤ H * (R ^ 2 + R) := by
  obtain ⟨hd, hD⟩ := contDiff_infty_iff_fderiv.mp (smooth_spatialSlice hb t)
  obtain ⟨hv, hg⟩ := affineTaylorDrift_closedBall_bounds hd (hD.differentiable (by simp)) hR hH hessian x hx
  exact ⟨hv.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hR) hH),
    hg.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg R)) hH)⟩

set_option maxHeartbeats 550000 in
set_option maxRecDepth 2000 in
/-- Local (W^{1,\infty}) decay on the support of a fixed cutoff gives
    (L^{4/3}) decay of the projected cutoff drift in the weak momentum
    equation. The mask index may vary independently of the drift. -/
theorem tendsto_cutoffDriftResidual_of_local_derivative_bound
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {τ : X → ℝ} (hτ : Continuous τ) {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hI : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {L I P : ℝ}
    (hL : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hInv : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGbound : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    (m : ℕ → ℕ) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K : ℝ} (hK : 0 ≤ K) (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    {ρ : ℕ → ℝ × V → V} (hρ : ∀ n, ContDiff ℝ ∞ (ρ n))
    {D : ℕ → ℝ} (hD : ∀ n, 0 ≤ D n) (hDlim : Tendsto D atTop (𝓝 0))
    (hvalue : ∀ n t x, x ∈ tsupport χ → ‖ρ n (τ t, x)‖ ≤ D n)
    (hderiv : ∀ n t x, x ∈ tsupport χ → ‖fderiv ℝ (fun y => ρ n (τ t, y)) x‖ ≤ D n)
    {z : ℕ → X → Packet} (hz : ∀ n, MemLp (z n) 2 μ)
    {E : ℝ≥0} (hE : ∀ n, eLpNorm (z n) 2 μ ≤ (E : ℝ≥0∞)) :
    let q (n : ℕ) (t : X) := schwartzCutoffDrift χ hχ hc (fun x => ρ n (τ t, x))
      (smooth_spatialSlice (hρ n) (τ t))
    let B (n : ℕ) := 3 * (D n + K * D n)
    ∃ (hbound : ∀ n t i x, |q n t i x| ≤ D n)
      (hdiv : ∀ n t x, |schwartzDriftDivergence (q n t) x| ≤ B n),
      let R (n : ℕ) (t : X) := transportedAffineBesselDriftCommutator σ hσ (A n t) (hdet n t)
        (G n t) (m n) ψ hψ (q n t) (hD n)
        (mul_nonneg (by norm_num) (add_nonneg (hD n) (mul_nonneg hK (hD n))))
        (hbound n t) (hdiv n t) (z n t)
      (∀ n, MemLp (R n) (4 / 3) μ) ∧
        Tendsto (fun n => (eLpNorm (R n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro q B
  have hbounds (n : ℕ) (t : X) :
      (∀ i x, |q n t i x| ≤ D n) ∧ (∀ x, |schwartzDriftDivergence (q n t) x| ≤ B n) :=
    schwartzCutoffDrift_bounds_of_opNorm χ hχ hc (smooth_spatialSlice (hρ n) (τ t))
      (hD n) hK hχ₁ hχ' (hvalue n t) (hderiv n t)
  have hB (n : ℕ) : 0 ≤ B n :=
    mul_nonneg (by norm_num) (add_nonneg (hD n) (mul_nonneg hK (hD n)))
  have hBlim : Tendsto B atTop (𝓝 0) := by
    simpa only [B, mul_zero, add_zero] using (hDlim.add (hDlim.const_mul K)).const_mul 3
  refine ⟨fun n t => (hbounds n t).1, fun n t => (hbounds n t).2, ?_⟩
  exact tendsto_eLpNorm_transportedAffineBesselDriftCommutator_of_memLp_two (ρ := q) (M := D) (B := B) hσ ψ hψ
    hdet hA hI hG hGi hL hInv hGbound m (fun n => continuous_schwartzCutoffDrift hτ χ hχ hc (hρ n))
    hD hB (fun n t => (hbounds n t).1) (fun n t => (hbounds n t).2) hDlim hBlim hz hE

set_option maxHeartbeats 550000 in
set_option maxRecDepth 2000 in
/-- Uniform decay of the low velocity's spatial Hessian on the cutoff
    ball gives decay of the cutoff Taylor drift in the momentum time norm. -/
theorem tendsto_cutoffTaylorDriftResidual_of_local_hessian
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {τ : X → ℝ} (hτ : Continuous τ) {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    {A : ℕ → X → V ≃L[ℝ] V} (hdet : ∀ n t, LinearMap.det (A n t).toLinearEquiv.toLinearMap = 1)
    (hA : ∀ n, Continuous (fun t => (A n t).toContinuousLinearMap))
    (hI : ∀ n, Continuous (fun t => (A n t).symm.toContinuousLinearMap))
    {G : ℕ → X → C³ ≃L[ℂ] C³}
    (hG : ∀ n, Continuous (fun t => (G n t).toContinuousLinearMap))
    (hGi : ∀ n, Continuous (fun t => (G n t).symm.toContinuousLinearMap))
    {L I P : ℝ}
    (hL : ∀ n t, ‖(A n t).toContinuousLinearMap‖ ≤ L)
    (hInv : ∀ n t, ‖(A n t).symm.toContinuousLinearMap‖ ≤ I)
    (hGbound : ∀ n t, ‖(G n t).symm.toContinuousLinearMap‖ * ‖(G n t).toContinuousLinearMap‖ ≤ P)
    (m : ℕ → ℕ) (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R)
    {b : ℕ → ℝ × V → V} (hb : ∀ n, ContDiff ℝ ∞ (b n))
    {H : ℕ → ℝ} (hH : ∀ n, 0 ≤ H n) (hHlim : Tendsto H atTop (𝓝 0))
    (hessian : ∀ n t x, x ∈ Metric.closedBall (0 : V) R →
      ‖fderiv ℝ (fderiv ℝ (fun y => b n (τ t, y))) x‖ ≤ H n)
    {z : ℕ → X → Packet} (hz : ∀ n, MemLp (z n) 2 μ)
    {E : ℝ≥0} (hE : ∀ n, eLpNorm (z n) 2 μ ≤ (E : ℝ≥0∞)) :
    let q (n : ℕ) (t : X) := schwartzCutoffDrift χ hχ hc (fun x => affineTaylorDrift (b n) (τ t, x))
      (smooth_spatialSlice (smooth_affineTaylorDrift (hb n)) (τ t))
    let D (n : ℕ) := H n * (R ^ 2 + R)
    let B (n : ℕ) := 3 * (D n + K * D n)
    let hD (n : ℕ) := mul_nonneg (hH n) (add_nonneg (sq_nonneg R) hR)
    ∃ (hbound : ∀ n t i x, |q n t i x| ≤ D n)
      (hdiv : ∀ n t x, |schwartzDriftDivergence (q n t) x| ≤ B n),
      let Q (n : ℕ) (t : X) := transportedAffineBesselDriftCommutator σ hσ (A n t) (hdet n t)
        (G n t) (m n) ψ hψ (q n t) (hD n)
        (mul_nonneg (by norm_num) (add_nonneg (hD n) (mul_nonneg hK (hD n))))
        (hbound n t) (hdiv n t) (z n t)
      (∀ n, MemLp (Q n) (4 / 3) μ) ∧
        Tendsto (fun n => (eLpNorm (Q n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro q D B hD
  have hDlim : Tendsto D atTop (𝓝 0) := by
    simpa only [D, zero_mul] using hHlim.mul_const (R ^ 2 + R)
  have hlocal (n : ℕ) (t : X) (x : V) (hx : x ∈ tsupport χ) :
      ‖affineTaylorDrift (b n) (τ t, x)‖ ≤ D n ∧
        ‖fderiv ℝ (fun y => affineTaylorDrift (b n) (τ t, y)) x‖ ≤ D n :=
    affineTaylorDrift_local_bounds (hb n) (τ t) hR (hH n) (hessian n t) (hsupp hx)
  exact tendsto_cutoffDriftResidual_of_local_derivative_bound (D := D)
    (ρ := fun n => affineTaylorDrift (b n)) hτ hσ ψ hψ hdet hA hI hG hGi hL hInv hGbound
    m χ hχ hc hK hχ₁ hχ' (fun n => smooth_affineTaylorDrift (hb n)) hD hDlim
    (fun n t x hx => (hlocal n t x hx).1) (fun n t x hx => (hlocal n t x hx).2) hz hE

set_option maxHeartbeats 600000 in
set_option maxRecDepth 2400 in
/-- An (L^2) time bound on the local spatial Hessian controls the
    cutoff Taylor residual in (L^{4/3}) for energy-bounded velocities.
    The estimate retains the small multiplier in the Hessian bound and
    is uniform over frames satisfying the common operator norm bounds. -/
theorem exists_memLp_eLpNorm_cutoffTaylorDriftResidual_le_of_local_hessian
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I P : ℝ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) :
    ∃ C ≥ (0 : ℝ), ∀ {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      {τ : X → Y} (_ : Continuous τ) {A : X → V ≃L[ℝ] V}
      (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (_ : Continuous (fun t => (A t).symm.toContinuousLinearMap))
      {G : X → C³ ≃L[ℂ] C³}
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
      (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ P)
      (m : ℕ) (b : Y × V → V) (hb : ContDiff ℝ ∞ b)
      (η : ℝ) (_ : 0 ≤ η) (H : X → ℝ) (_ : ∀ t, 0 ≤ H t) (_ : MemLp H 2 μ)
      (_ : ∀ t x, x ∈ Metric.closedBall (0 : V) R →
        ‖fderiv ℝ (fderiv ℝ (fun y => b (τ t, y))) x‖ ≤ η * H t)
      (z : X → Packet) (_ : MemLp z ⊤ μ),
      let Q (t : X) := transportedCutoffTaylorDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        χ hχ hc b hb (τ t) (z t)
      MemLp Q (4 / 3) μ ∧
        eLpNorm Q (4 / 3) μ ≤ ENNReal.ofReal (C * η) * eLpNorm H 2 μ * eLpNorm z ⊤ μ := by
  obtain ⟨C₀, hC₀, hOp⟩ := exists_uniform_norm_transportedAffineBesselDriftCommutator_le hσ ψ hψ L I P
  let C₁ := C₀ * ((3 * (2 * Real.pi)) + 3 * (1 + K)) * (R ^ 2 + R)
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  let Vtime : ℝ≥0∞ := μ univ ^ (1 / 4 : ℝ)
  have hVtime : Vtime ≠ ⊤ :=
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (measure_ne_top _ _)).ne
  let C := C₁ * Vtime.toReal
  refine ⟨C, mul_nonneg hC₁ ENNReal.toReal_nonneg, ?_⟩
  intro Y _ _ τ hτ A hdet hA hI G hG hGi hL hInv hGbound m b hb η hη H hH hHlp hessian z hz Q
  let q (t : X) := schwartzCutoffDrift χ hχ hc (fun x => affineTaylorDrift b (τ t, x))
    (smooth_spatialSlice (smooth_affineTaylorDrift hb) (τ t))
  let M (t : X) := (η * H t) * (R ^ 2 + R)
  let B (t : X) := 3 * (M t + K * M t)
  have hM (t : X) : 0 ≤ M t :=
    mul_nonneg (mul_nonneg hη (hH t)) (add_nonneg (sq_nonneg R) hR)
  have hB (t : X) : 0 ≤ B t :=
    mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (add_nonneg (hM t) (mul_nonneg hK (hM t)))
  have hlocal (t : X) (x : V) (hx : x ∈ tsupport χ) :
      ‖affineTaylorDrift b (τ t, x)‖ ≤ M t ∧
        ‖fderiv ℝ (fun y => affineTaylorDrift b (τ t, y)) x‖ ≤ M t :=
    affineTaylorDrift_local_bounds hb (τ t) hR (mul_nonneg hη (hH t)) (hessian t) (hsupp hx)
  have hbounds (t : X) : (∀ i x, |q t i x| ≤ M t) ∧
      (∀ x, |schwartzDriftDivergence (q t) x| ≤ B t) :=
    schwartzCutoffDrift_bounds_of_opNorm χ hχ hc (smooth_spatialSlice (smooth_affineTaylorDrift hb) (τ t))
      (hM t) hK hχ₁ hχ' (fun x hx => (hlocal t x hx).1) (fun x hx => (hlocal t x hx).2)
  let hbound (t : X) := (hbounds t).1
  let hdiv (t : X) := (hbounds t).2
  let residual (t : X) := transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
    (q t) (hM t) (hB t) (hbound t) (hdiv t) (z t)
  have heq : Q = residual := by
    funext t
    exact congrArg (fun T : Packet →L[ℝ] Packet => T (z t))
      (transportedCutoffTaylorDriftCommutator_eq hσ (A t) (hdet t) (G t) m ψ hψ
        χ hχ hc b hb (τ t) (hM t) (hB t) (hbound t) (hdiv t))
  rw [heq]
  let D (t : X) := (C₁ * η) * H t
  have hD : MemLp D 2 μ := hHlp.const_smul (C₁ * η)
  have hD₀ (t : X) : 0 ≤ D t := mul_nonneg (mul_nonneg hC₁ hη) (hH t)
  have hOp' : ∀ᵐ t ∂μ,
      ‖transportedAffineBesselDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        (q t) (hM t) (hB t) (hbound t) (hdiv t)‖ ≤ |D t| := by
    refine Eventually.of_forall fun t => ?_
    rw [abs_of_nonneg (hD₀ t)]
    refine (hOp (A t) (hdet t) (G t) m (q t) (M t) (B t) (hM t) (hB t) (hbound t) (hdiv t)
      (hL t) (hInv t) (hGbound t)).trans_eq ?_
    dsimp only [D, C₁, M, B]
    ring
  letI : ENNReal.HolderTriple (2 : ℝ≥0∞) ⊤ 2 := ⟨by simp⟩
  have hq : Continuous q := continuous_schwartzCutoffDrift hτ χ hχ hc (smooth_affineTaylorDrift hb)
  obtain ⟨hQ, hnorm⟩ := memLp_eLpNorm_transportedAffineBesselDriftCommutator_le_of_holder
    (p := 2) (q := ⊤) (r := 2) hσ hdet hA hI hG hGi hL hInv m ψ hψ hq
    hM hB hbound hdiv hD hz hOp'
  have hp : (4 / 3 : ℝ≥0∞) ≤ 2 := by
    apply (ENNReal.toReal_le_toReal (ENNReal.div_ne_top (by simp) (by norm_num)) (by simp)).mp
    norm_num [ENNReal.toReal_div]
  refine ⟨hQ.mono_exponent hp, ?_⟩
  have hpower : 1 / (4 / 3 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = (1 / 4 : ℝ) := by
    norm_num [ENNReal.toReal_div]
  have htime := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hQ.aestronglyMeasurable
  rw [hpower] at htime
  have hDnorm : eLpNorm D 2 μ = ENNReal.ofReal (C₁ * η) * eLpNorm H 2 μ := by
    change eLpNorm ((C₁ * η) • H) 2 μ = _
    rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hC₁ hη)]
  calc
    eLpNorm residual (4 / 3) μ ≤ eLpNorm residual 2 μ * Vtime := htime
    _ ≤ eLpNorm D 2 μ * eLpNorm z ⊤ μ * Vtime := mul_le_mul_left hnorm _
    _ = _ := by
      rw [hDnorm, show C * η = (C₁ * η) * Vtime.toReal by dsimp [C]; ring,
        ENNReal.ofReal_mul (mul_nonneg hC₁ hη), ENNReal.ofReal_toReal hVtime]
      ac_rfl

set_option maxHeartbeats 650000 in
set_option maxRecDepth 2400 in
/-- For a smooth reconstruction of the low Fourier projection, the cutoff
    Taylor residual is bounded by the squared spectral radius times the
    time-integrated energy of the unprojected input, uniformly over the
    mask indices and the admissible frames. -/
theorem exists_memLp_eLpNorm_cutoffTaylorDriftResidual_le_of_low_projection
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {μ : Measure X} [IsFiniteMeasure μ] {τ : X → ℝ} (hτ : Continuous τ) {σ : ℝ} (hσ : 1 ≤ σ)
    (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (L I P : ℝ)
    (χ : V → ℝ) (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    {K R : ℝ} (hK : 0 ≤ K) (hR : 0 ≤ R)
    (hχ₁ : ∀ x, |χ x| ≤ 1) (hχ' : ∀ x, ‖fderiv ℝ χ x‖ ≤ K)
    (hsupp : tsupport χ ⊆ Metric.closedBall 0 R) (E : C³ →L[ℝ] V) :
    ∃ C ≥ (0 : ℝ), ∀ {A : X → V ≃L[ℝ] V}
      (hdet : ∀ t, LinearMap.det (A t).toLinearEquiv.toLinearMap = 1)
      (_ : Continuous (fun t => (A t).toContinuousLinearMap))
      (_ : Continuous (fun t => (A t).symm.toContinuousLinearMap))
      {G : X → C³ ≃L[ℂ] C³}
      (_ : Continuous (fun t => (G t).toContinuousLinearMap))
      (_ : Continuous (fun t => (G t).symm.toContinuousLinearMap))
      (_ : ∀ t, ‖(A t).toContinuousLinearMap‖ ≤ L)
      (_ : ∀ t, ‖(A t).symm.toContinuousLinearMap‖ ≤ I)
      (_ : ∀ t, ‖(G t).symm.toContinuousLinearMap‖ * ‖(G t).toContinuousLinearMap‖ ≤ P)
      (m : ℕ) (r : ℝ) (_ : 0 ≤ r) (_ : r ≤ 1)
      (u : X → Packet) (_ : MemLp u 2 μ) (b : ℝ × V → V) (hb : ContDiff ℝ ∞ b)
      (_ : ∀ t x, b (τ t, x) = E ((𝓕⁻ (affineLowSpectrum r (u t) : V → C³)) x))
      (z : X → Packet) (_ : MemLp z ⊤ μ),
      let Q (t : X) := transportedCutoffTaylorDriftCommutator σ hσ (A t) (hdet t) (G t) m ψ hψ
        χ hχ hc b hb (τ t) (z t)
      MemLp Q (4 / 3) μ ∧
        eLpNorm Q (4 / 3) μ ≤ ENNReal.ofReal (C * r ^ 2) * eLpNorm u 2 μ * eLpNorm z ⊤ μ := by
  obtain ⟨C₀, hC₀, hres⟩ := exists_memLp_eLpNorm_cutoffTaylorDriftResidual_le_of_local_hessian
    (μ := μ) hσ ψ hψ L I P χ hχ hc hK hR hχ₁ hχ' hsupp
  let c := (2 * Real.pi) ^ 2 * Real.sqrt ((volume : Measure V) (Metric.closedBall 0 1)).toReal * ‖E‖
  have hc₀ : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨C₀ * c, mul_nonneg hC₀ hc₀, ?_⟩
  intro A hdet hA hI G hG hGi hL hInv hGbound m r hr hr₁ u hu b hb hb_low z hz Q
  let a (t : X) := affineLowSpectrum r (u t)
  have ha : MemLp a 2 μ := hu.of_le
    ((continuous_affineLowSpectrum r).comp_aestronglyMeasurable hu.aestronglyMeasurable)
    (Eventually.of_forall fun t => norm_affineLowSpectrum_le r (u t))
  let H (t : X) := c * ‖a t‖
  obtain ⟨hHlp, hH₀, hessian⟩ := memLp_and_inverseFourier_hessian_bound_of_low_spectrum E ha hr hr₁
    (fun t => ae_affineLowSpectrum_eq_zero r (u t))
  have hH : ∀ t, 0 ≤ H t := hH₀
  have hlocal (t : X) (x : V) : ‖fderiv ℝ (fderiv ℝ (fun y => b (τ t, y))) x‖ ≤ r ^ 2 * H t := by
    rw [show (fun y => b (τ t, y)) = (fun y => E ((𝓕⁻ (a t : V → C³)) y)) from funext (hb_low t)]
    exact hessian t x
  obtain ⟨hQ, hQnorm⟩ := hres hτ hdet hA hI hG hGi hL hInv hGbound
    m b hb (r ^ 2) (sq_nonneg _) H hH hHlp (fun t x _ => hlocal t x) z hz
  have hHnorm : eLpNorm H 2 μ ≤ ENNReal.ofReal c * eLpNorm u 2 μ := by
    have hmajor : ∀ᵐ t ∂μ, ‖H t‖ ≤ ‖(c • fun t => ‖u t‖) t‖ := by
      refine Eventually.of_forall fun t => ?_
      rw [Real.norm_of_nonneg (hH t), Pi.smul_apply, smul_eq_mul,
        Real.norm_of_nonneg (mul_nonneg hc₀ (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_affineLowSpectrum_le r (u t)) hc₀
    have h := eLpNorm_mono_ae (p := 2) hmajor
    rwa [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg hc₀, eLpNorm_norm] at h
  refine ⟨hQ, ?_⟩
  calc
    eLpNorm Q (4 / 3) μ ≤ ENNReal.ofReal (C₀ * r ^ 2) * eLpNorm H 2 μ * eLpNorm z ⊤ μ := hQnorm
    _ ≤ ENNReal.ofReal (C₀ * r ^ 2) * (ENNReal.ofReal c * eLpNorm u 2 μ) * eLpNorm z ⊤ μ :=
      mul_le_mul_left (mul_le_mul_right hHnorm _) _
    _ = _ := by
      rw [show C₀ * c * r ^ 2 = (C₀ * r ^ 2) * c by ring, ENNReal.ofReal_mul (mul_nonneg hC₀ (sq_nonneg _))]
      ac_rfl

end NavierStokes
