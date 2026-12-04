import RootRetainedCollarDetector
import AffineBandlimitedEnvelope
import PhaseSpaceCompactness
import PeriodicCollarParentChartL2
import RootForceFourierMultiplier

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Signal" => Lp ℂ 2 vol
private noncomputable abbrev phaseVolume := (vol).prod vol
local notation "PhasePacket" => Lp C³ 2 phaseVolume

private theorem norm_sq_phaseCutoff {B : Set (V × V)} (hB : MeasurableSet B) (u : PhasePacket) :
    ‖cutoffL2 hB u‖ ^ 2 = ∫ z in B, ‖u z‖ ^ 2 ∂phaseVolume := by
  rw [← integral_sq_norm_lp_eq, ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [ae_cutoffL2_eq hB u] with z hz
  rw [hz]
  by_cases h : z ∈ B <;> simp [h]

private theorem inner_phaseCutoff_split {B : Set (V × V)} (hB : MeasurableSet B) (v u : PhasePacket) :
    ⟪v, u⟫_ℂ = ⟪v, cutoffL2 hB u⟫_ℂ + ⟪cutoffL2 hB.compl v, u⟫_ℂ := by
  let f (z : V × V) : ℂ := ⟪v z, cutoffL2 hB u z⟫_ℂ
  let g (z : V × V) : ℂ := ⟪cutoffL2 hB.compl v z, u z⟫_ℂ
  have hf : Integrable f phaseVolume := L2.integrable_inner (𝕜 := ℂ) v (cutoffL2 hB u)
  have hg : Integrable g phaseVolume := L2.integrable_inner (𝕜 := ℂ) (cutoffL2 hB.compl v) u
  calc
    ⟪v, u⟫_ℂ = ∫ z, ⟪v z, u z⟫_ℂ ∂phaseVolume := L2.inner_def _ _
    _ = ∫ z, (f z + g z) ∂phaseVolume := by
      apply integral_congr_ae
      filter_upwards [ae_cutoffL2_eq hB u, ae_cutoffL2_eq hB.compl v] with z hu hv
      dsimp only [f, g]
      rw [hu, hv]
      by_cases h : z ∈ B <;> simp [h]
    _ = (∫ z, f z ∂phaseVolume) + ∫ z, g z ∂phaseVolume := integral_add hf hg
    _ = _ := congrArg₂ (· + ·) (L2.inner_def (𝕜 := ℂ) v (cutoffL2 hB u)).symm
      (L2.inner_def (𝕜 := ℂ) (cutoffL2 hB.compl v) u).symm

private theorem rootFourierBand_coordinate_eq_of_supported
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) {v : Packet} (hv : v ∈ packetFourierBand K) (i : Fin 3) :
    rootFourierBand p hp hb ((vectorL2Coordinates vol) v i) = (vectorL2Coordinates vol) v i := by
  let f : Signal := (vectorL2Coordinates vol) v i
  change rootFourierBand p hp hb f = f
  apply (Lp.fourierTransformₗᵢ V ℂ).injective
  apply Lp.ext
  filter_upwards [ae_fourier_rootFourierBand hp hb f, ae_fourier_vectorL2Coordinates v i, hv] with ξ hP hf hzero
  change (𝓕 (rootFourierBand p hp hb f) : Signal) ξ = (𝓕 f : Signal) ξ
  rw [hP]
  by_cases h : ξ ∈ K
  · simp [hOne ξ h]
  · rw [show (𝓕 f : Signal) ξ = 0 by simpa only [hzero h] using hf, mul_zero]

theorem norm_rootDetectorAnalysis_le
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (u : Packet) :
    ‖rootVelocityPacketAnalysis p hp hb ψ hψ u‖ ≤ ‖u‖ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P := rootFourierBand p hp hb
  let A := shortTimeFourierIsometry ψ hψ
  change ‖T.symm (WithLp.toLp 2 fun i => A (P (C u i)))‖ ≤ ‖u‖
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [T.symm.norm_map, ← C.norm_map u, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((A.norm_map _).le.trans (norm_rootFourierBand_apply_le p hp hb (C u i))) 2

theorem inner_rootDetectorAnalysis_eq_of_supported
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) {v : Packet} (hv : v ∈ packetFourierBand K) (u : Packet) :
    ⟪rootVelocityPacketAnalysis p hp hb ψ hψ v, rootVelocityPacketAnalysis p hp hb ψ hψ u⟫_ℂ = ⟪v, u⟫_ℂ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P := rootFourierBand p hp hb
  let A := shortTimeFourierIsometry ψ hψ
  change ⟪T.symm (WithLp.toLp 2 fun i => A (P (C v i))),
      T.symm (WithLp.toLp 2 fun i => A (P (C u i)))⟫_ℂ = ⟪v, u⟫_ℂ
  rw [T.symm.inner_map_map, ← C.inner_map_map v u, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪A (P (C v i)), A (P (C u i))⟫_ℂ = ⟪C v i, C u i⟫_ℂ
  have hfix : P (C v i) = C v i := rootFourierBand_coordinate_eq_of_supported p hp hb hOne hv i
  rw [A.inner_map_map, hfix, ← P.adjoint_inner_left, rootFourierBand_adjoint p hp hb, hfix]

private theorem phaseMass_of_localized_pairing {B : Set (V × V)} (hB : MeasurableSet B)
    (a b : PhasePacket) {d M : ℝ} (hd : 0 < d) (hM : 0 < M) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ M)
    (hpair : d ≤ ‖⟪a, b⟫_ℂ‖) (htail : (∫ z in Bᶜ, ‖a z‖ ^ 2 ∂phaseVolume) ≤ (d / (2 * M)) ^ 2) :
    (d / 2) ^ 2 ≤ ∫ z in B, ‖b z‖ ^ 2 ∂phaseVolume := by
  have hcut : ‖cutoffL2 hB.compl a‖ ≤ d / (2 * M) := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [norm_sq_phaseCutoff]
    exact htail
  have hfirst : ‖⟪a, cutoffL2 hB b⟫_ℂ‖ ≤ ‖cutoffL2 hB b‖ :=
    (norm_inner_le_norm a (cutoffL2 hB b)).trans (mul_le_of_le_one_left (norm_nonneg _) ha)
  have hsecond : ‖⟪cutoffL2 hB.compl a, b⟫_ℂ‖ ≤ d / 2 := by
    calc
      _ ≤ ‖cutoffL2 hB.compl a‖ * ‖b‖ := norm_inner_le_norm _ _
      _ ≤ (d / (2 * M)) * M := mul_le_mul hcut hb (norm_nonneg _) (by positivity)
      _ = d / 2 := by field_simp
  rw [inner_phaseCutoff_split hB] at hpair
  have hLower : d / 2 ≤ ‖cutoffL2 hB b‖ := by
    have h := hpair.trans (norm_add_le _ _)
    linarith only [h, hfirst, hsecond]
  rw [← norm_sq_phaseCutoff hB b]
  exact pow_le_pow_left₀ (half_pos hd).le hLower 2

/-- A localized test with a small exterior analysis tail gives a quadratic
    lower bound on the same channel's phase mass over the plateau. The
    channel symbol must equal one on the actual detector's support. -/
theorem rootVelocityPacketMass_of_localizedDetector
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hOne : ∀ ξ ∈ K, p ξ = 1) {B : Set (V × V)} (hB : MeasurableSet B)
    {v u : Packet} (hv : v ∈ packetFourierBand K) (hvNorm : ‖v‖ ≤ 1) {d M : ℝ}
    (hd : 0 < d) (hM : 0 < M) (hu : ‖u‖ ≤ M) (hpair : d ≤ ‖⟪v, u⟫_ℂ‖)
    (htail : (∫ z in Bᶜ, ‖rootVelocityPacketAnalysis p hp hb ψ hψ v z‖ ^ 2 ∂phaseVolume) ≤ (d / (2 * M)) ^ 2) :
    (d / 2) ^ 2 ≤ ∫ z in B, ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  rw [← inner_rootDetectorAnalysis_eq_of_supported p hp hb ψ hψ hOne hv u] at hpair
  exact phaseMass_of_localized_pairing hB _ _ hd hM
    ((norm_rootDetectorAnalysis_le p hp hb ψ hψ v).trans hvNorm)
    ((norm_rootDetectorAnalysis_le p hp hb ψ hψ u).trans hu) hpair htail

private theorem continuous_rootDetectorAnalysis
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) :
    Continuous (rootVelocityPacketAnalysis p hp hb ψ hψ) := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P := rootFourierBand p hp hb
  let A := shortTimeFourierIsometry ψ hψ
  apply (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
  intro u v
  have hsub : rootVelocityPacketAnalysis p hp hb ψ hψ (u - v) =
      rootVelocityPacketAnalysis p hp hb ψ hψ u - rootVelocityPacketAnalysis p hp hb ψ hψ v := by
    change T.symm (WithLp.toLp 2 fun i => A (P (C (u - v) i))) =
      T.symm (WithLp.toLp 2 fun i => A (P (C u i))) - T.symm (WithLp.toLp 2 fun i => A (P (C v i)))
    rw [← map_sub]
    congr 1
    apply PiLp.ext
    intro i
    change A (P (C (u - v) i)) = A (P (C u i)) - A (P (C v i))
    simp only [map_sub, PiLp.sub_apply]
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← hsub]
  exact norm_rootDetectorAnalysis_le p hp hb ψ hψ (u - v)

private theorem tendsto_integral_compl_detectorBalls {X : Type*} [SeminormedAddCommGroup X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} {g : X → ℝ}
    (hg : Integrable g μ) :
    Tendsto (fun n : ℕ => ∫ x in (Metric.closedBall (0 : X) (n + 1 : ℝ))ᶜ, g x ∂μ) atTop (𝓝 0) := by
  let S (n : ℕ) := Metric.closedBall (0 : X) (n + 1 : ℝ)
  let f (n : ℕ) := (S n)ᶜ.indicator g
  have hm (n : ℕ) : MeasurableSet (S n)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  have hc := tendsto_integral_filter_of_dominated_convergence (l := atTop) (F := f)
    (f := fun _ : X => (0 : ℝ)) (fun x => ‖g x‖)
    (Eventually.of_forall fun n => hg.aestronglyMeasurable.indicator (hm n)) ?_ hg.norm ?_
  · rw [integral_zero] at hc
    exact hc.congr fun n => integral_indicator (hm n)
  · exact Eventually.of_forall fun n => Eventually.of_forall fun x => by
      by_cases hx : x ∈ (S n)ᶜ <;> simp [f, hx]
  · refine Eventually.of_forall fun x => tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt ‖x‖
    refine eventually_atTop.mpr ⟨N, fun n hn => ?_⟩
    have hcast : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    have hx : x ∈ S n := by
      change dist x 0 ≤ (n : ℝ) + 1
      rw [dist_zero_right]
      linarith
    exact (indicator_of_notMem (show x ∉ (S n)ᶜ from by simpa using hx) g).symm

private theorem exists_phaseTail_ball_of_compact {W : Set PhasePacket} (hW : IsCompact W)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ w ∈ W, (∫ z in (Metric.closedBall (0 : V × V) (n + 1 : ℝ))ᶜ,
      ‖w z‖ ^ 2 ∂phaseVolume) ≤ ε ^ 2 := by
  classical
  let S (n : ℕ) := Metric.closedBall (0 : V × V) (n + 1 : ℝ)
  have hm (n : ℕ) : MeasurableSet (S n)ᶜ := Metric.isClosed_closedBall.measurableSet.compl
  let U (n : ℕ) : Set PhasePacket := {w | ‖cutoffL2 (hm n) w‖ ^ 2 < ε ^ 2}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_lt ((continuous_cutoffL2 (F := C³) (μ := phaseVolume) (hm n)).norm.pow 2) continuous_const
  have hcov : W ⊆ ⋃ n, U n := by
    intro w _
    have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
    have ht := (tendsto_integral_compl_detectorBalls hi).eventually_lt_const (sq_pos_of_pos hε)
    obtain ⟨n, hn⟩ := ht.exists
    refine mem_iUnion.mpr ⟨n, ?_⟩
    change ‖cutoffL2 (hm n) w‖ ^ 2 < ε ^ 2
    rwa [norm_sq_phaseCutoff]
  obtain ⟨I, hI⟩ := hW.elim_finite_subcover U hU hcov
  refine ⟨I.sup id, fun w hw => ?_⟩
  obtain ⟨n, hn, hwn⟩ := mem_iUnion₂.mp (hI hw)
  have hN : n ≤ I.sup id := Finset.le_sup (f := id) hn
  have hsub : S n ⊆ S (I.sup id) := Metric.closedBall_subset_closedBall
    (add_le_add (Nat.cast_le.mpr hN) le_rfl)
  have hmass : (∫ z in (S n)ᶜ, ‖w z‖ ^ 2 ∂phaseVolume) < ε ^ 2 := by
    change ‖cutoffL2 (hm n) w‖ ^ 2 < ε ^ 2 at hwn
    rwa [norm_sq_phaseCutoff] at hwn
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable w)).mp (Lp.memLp w)
  exact (setIntegral_mono_set hi.integrableOn (ae_of_all _ fun _ => sq_nonneg _)
    (ae_of_all _ (compl_subset_compl.mpr hsub))).trans hmass.le

theorem exists_rootDetectorPhaseTail_ball {ι : Type*}
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K)
    (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K) (hNorm : ∀ j, ‖v j‖ ≤ 1)
    (g : V → ℝ) (hg : Integrable g vol) (hDom : ∀ j, ∀ᵐ x ∂vol, ‖v j x‖ ^ 2 ≤ g x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, ∀ j, (∫ z in (Metric.closedBall (0 : V × V) (n + 1 : ℝ))ᶜ,
      ‖rootVelocityPacketAnalysis p hp hb ψ hψ (v j) z‖ ^ 2 ∂phaseVolume) ≤ ε ^ 2 := by
  let A := rootVelocityPacketAnalysis p hp hb ψ hψ
  have hcompact : IsCompact (closure (range v)) := by
    apply isCompact_closure_of_phaseSpace_tight (M := 1) zero_le_one
    · rintro _ ⟨j, rfl⟩
      exact hNorm j
    · intro ε hε
      obtain ⟨n, hn⟩ := ((tendsto_integral_compl_detectorBalls hg).eventually_lt_const (sq_pos_of_pos hε)).exists
      let S := Metric.closedBall (0 : V) (n + 1 : ℝ)
      refine ⟨S, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v j))).mp (Lp.memLp (v j))
      exact (integral_mono_ae hi.integrableOn hg.integrableOn
        ((hDom j).filter_mono (ae_mono Measure.restrict_le_self))).trans hn.le
    · intro ε _
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hz : ∀ᵐ ξ ∂vol, ξ ∉ K → (𝓕 (v j) : Packet) ξ = 0 := hv j
      have hzero : (∫ ξ in Kᶜ, ‖(𝓕 (v j) : Packet) ξ‖ ^ 2 ∂vol) = 0 := by
        apply integral_eq_zero_of_ae
        filter_upwards [ae_restrict_mem hK.isClosed.measurableSet.compl,
          hz.filter_mono (ae_mono Measure.restrict_le_self)] with ξ hξ hzero
        simp [hzero hξ]
      rw [hzero]
      exact sq_nonneg _
  have hphase : IsCompact (A '' closure (range v)) := hcompact.image (continuous_rootDetectorAnalysis p hp hb ψ hψ)
  obtain ⟨n, hn⟩ := exists_phaseTail_ball_of_compact hphase hε
  exact ⟨n, fun j => hn (A (v j)) ⟨v j, subset_closure (mem_range_self j), rfl⟩⟩

/-- A bounded annular detector family with a common integrable spatial
    envelope admits one phase ball capturing a fixed lower mass from every
    detector hit. The ball is chosen before any of the tested velocities. -/
theorem exists_rootVelocityPacketMass_ball_of_localizedDetectors {ι : Type*}
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hOne : ∀ ξ ∈ K, p ξ = 1)
    (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K) (hNorm : ∀ j, ‖v j‖ ≤ 1)
    (g : V → ℝ) (hg : Integrable g vol) (hDom : ∀ j, ∀ᵐ x ∂vol, ‖v j x‖ ^ 2 ≤ g x)
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ n : ℕ, ∀ j u, ‖u‖ ≤ M → d ≤ ‖⟪v j, u⟫_ℂ‖ →
      (d / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  obtain ⟨n, hn⟩ := exists_rootDetectorPhaseTail_ball p hp hb ψ hψ hK v hv hNorm g hg hDom
    (div_pos hd (by positivity : 0 < 2 * M))
  refine ⟨n, fun j u hu hpair => ?_⟩
  exact rootVelocityPacketMass_of_localizedDetector p hp hb ψ hψ hOne measurableSet_closedBall
    (hv j) (hNorm j) hd hM hu hpair (hn j)

/-- A fixed finite family of banded detectors yields a common phase
    plateau at its own norm scale. The envelope is the sum of the
    normalized detectors' squared profiles. -/
theorem exists_rootVelocityPacketMass_ball_of_finiteDetectors {ι : Type*} [Fintype ι]
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hOne : ∀ ξ ∈ K, p ξ = 1)
    (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K)
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    let B := 1 + ∑ j, ‖v j‖
    ∃ n : ℕ, ∀ j u, ‖u‖ ≤ M → d ≤ |(⟪u, v j⟫_ℂ).re| →
      (d / B / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  classical
  intro B
  letI : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
  have hB : 0 < B := by dsimp only [B]; positivity
  let w (j : ι) : Packet := (B⁻¹ : ℂ) • v j
  have hw (j : ι) : w j ∈ packetFourierBand K := by
    have hScale : w j = (B⁻¹ : ℝ) • v j := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      exact congrArg (fun z : ℂ => z • v j) (Complex.ofReal_inv B).symm
    rw [hScale]
    exact (packetFourierBand K).smul_mem _ (hv j)
  have hNorm (j : ι) : ‖w j‖ ≤ 1 := by
    have h : ‖v j‖ ≤ ∑ k, ‖v k‖ := Finset.single_le_sum (fun k _ => norm_nonneg (v k)) (Finset.mem_univ j)
    change ‖(((B : ℂ)⁻¹) • v j)‖ ≤ 1
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le, ← div_eq_inv_mul]
    apply (div_le_iff₀ hB).mpr
    rw [one_mul]
    dsimp only [B]
    linarith only [h]
  let g (y : V) := ∑ j, ‖w j y‖ ^ 2
  have hg : Integrable g vol := integrable_finset_sum _ fun j _ =>
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (w j))).mp (Lp.memLp (w j))
  have hDom (j : ι) : ∀ᵐ y ∂vol, ‖w j y‖ ^ 2 ≤ g y :=
    Eventually.of_forall fun y => Finset.single_le_sum (fun k _ => sq_nonneg ‖w k y‖) (Finset.mem_univ j)
  obtain ⟨n, hn⟩ := exists_rootVelocityPacketMass_ball_of_localizedDetectors
    p hp hb ψ hψ hK hOne w hw hNorm g hg hDom (div_pos hd hB) hM
  refine ⟨n, fun j u hu hRead => hn j u hu ?_⟩
  have hNormRead : d ≤ ‖⟪v j, u⟫_ℂ‖ := hRead.trans
    ((Complex.abs_re_le_norm _).trans_eq (norm_inner_symm u (v j)))
  rw [show ⟪w j, u⟫_ℂ = star ((B : ℂ)⁻¹) * ⟪v j, u⟫_ℂ from inner_smul_left _ _ _,
    norm_mul, norm_star, norm_inv, Complex.norm_real, Real.norm_of_nonneg hB.le, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hNormRead hB.le

private theorem rootDetectorOneBound (ξ : V) : |(fun _ : V => (1 : ℝ)) ξ| ≤ 1 := by
  simp

private theorem inner_rootDetectorAnalysis_eq_projected_pairing
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1) (v u : Packet) :
    ⟪rootVelocityPacketAnalysis (fun _ => 1) measurable_const rootDetectorOneBound ψ hψ v,
      rootVelocityPacketAnalysis p hp hb ψ hψ u⟫_ℂ = ⟪v, rootFrequencyProjectedForce p hp hb u⟫_ℂ := by
  let C := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let T := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) phaseVolume
  let P := rootFourierBand p hp hb
  let P₁ := rootFourierBand (fun _ => 1) measurable_const rootDetectorOneBound
  let A := shortTimeFourierIsometry ψ hψ
  let uP := rootFrequencyProjectedForce p hp hb u
  have hFourier : (𝓕 uP : Packet) = rootVectorFrequencyMultiplier p hp hb (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  have hCoord (i : Fin 3) : C uP i = P (C u i) := by
    apply (Lp.fourierTransformₗᵢ V ℂ).injective
    apply Lp.ext
    filter_upwards [ae_fourier_vectorL2Coordinates uP i, coeFn_rootVectorFrequencyMultiplier hp hb (𝓕 u),
      ae_fourier_rootFourierBand hp hb (C u i), ae_fourier_vectorL2Coordinates u i] with ξ hv hm hP hi
    change (𝓕 (C uP i) : Signal) ξ = (𝓕 (P (C u i)) : Signal) ξ
    rw [hv, hFourier, hm, hP, hi]
    rfl
  have hAny : v ∈ packetFourierBand (univ : Set V) := by
    exact ae_of_all _ fun ξ hξ => (hξ (mem_univ ξ)).elim
  change ⟪T.symm (WithLp.toLp 2 fun i => A (P₁ (C v i))),
    T.symm (WithLp.toLp 2 fun i => A (P (C u i)))⟫_ℂ = ⟪v, uP⟫_ℂ
  rw [T.symm.inner_map_map, ← C.inner_map_map v uP, PiLp.inner_apply, PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪A (P₁ (C v i)), A (P (C u i))⟫_ℂ = ⟪C v i, C uP i⟫_ℂ
  have hfix : P₁ (C v i) = C v i :=
    rootFourierBand_coordinate_eq_of_supported (fun _ => 1) measurable_const rootDetectorOneBound
      (fun _ _ => rfl) hAny i
  rw [A.inner_map_map, hfix, hCoord]

/-- The physical pairing with the actual projected velocity gives a
    uniform lower mass in that multiplier's phase channel. The detector
    enters through its ordinary STFT, so the symbol can taper on its band. -/
theorem exists_rootVelocityPacketMass_ball_of_projectedLocalizedDetectors {ι : Type*}
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K)
    (v : ι → Packet) (hv : ∀ j, v j ∈ packetFourierBand K) (hNorm : ∀ j, ‖v j‖ ≤ 1)
    (g : V → ℝ) (hg : Integrable g vol) (hDom : ∀ j, ∀ᵐ x ∂vol, ‖v j x‖ ^ 2 ≤ g x)
    {d M : ℝ} (hd : 0 < d) (hM : 0 < M) :
    ∃ n : ℕ, ∀ j u, ‖u‖ ≤ M → d ≤ ‖⟪v j, rootFrequencyProjectedForce p hp hb u⟫_ℂ‖ →
      (d / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  obtain ⟨n, hn⟩ := exists_rootDetectorPhaseTail_ball (fun _ => 1) measurable_const rootDetectorOneBound
    ψ hψ hK v hv hNorm g hg hDom (div_pos hd (by positivity : 0 < 2 * M))
  refine ⟨n, fun j u hu hpair => ?_⟩
  rw [← inner_rootDetectorAnalysis_eq_projected_pairing p hp hb ψ hψ (v j) u] at hpair
  exact phaseMass_of_localized_pairing measurableSet_closedBall _ _ hd hM
    ((norm_rootDetectorAnalysis_le _ measurable_const rootDetectorOneBound ψ hψ (v j)).trans (hNorm j))
    ((norm_rootDetectorAnalysis_le p hp hb ψ hψ u).trans hu) hpair (hn j)

section RealTerminalDetector

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem exists_centeredTerminalLift_envelope {ι : Type*}
    (Q : ι → 𝓢(Space, Space)) {C : ℝ} (hC : 0 ≤ C)
    (hDecay : ∀ j y, ‖Q j y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) :
    let v (j : ι) : Packet := (terminalChartSchwartzVelocity (Q j)).toLp 2 vol
    ∃ g : V → ℝ, Integrable g vol ∧ ∀ j, ∀ᵐ y ∂vol, ‖v j y‖ ^ 2 ≤ g y := by
  intro v
  let chart := EuclideanSpace.equiv (Fin 3) ℝ
  let b := max 1 ‖chart.symm.toContinuousLinearMap‖
  let a := ‖complexAffineVelocityCLM‖ * (C * b ^ (6 : ℕ))
  let g (y : V) := a ^ 2 * (1 + ‖y‖)⁻¹ ^ (12 : ℕ)
  have hb1 : 1 ≤ b := le_max_left _ _
  have hb0 : 0 ≤ b := zero_le_one.trans hb1
  have hg : Integrable g vol := by
    have hDim : (Module.finrank ℝ V : ℝ) < 12 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
      norm_num
    have hEq (y : V) : (1 + ‖y‖) ^ (-(12 : ℝ)) = (1 + ‖y‖)⁻¹ ^ (12 : ℕ) := by
      rw [Real.rpow_neg (by positivity), show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, inv_pow]
    exact (integrable_one_add_norm (μ := (volume : Measure V)) (r := 12) hDim).const_mul (a ^ 2) |>.congr
      (ae_of_all _ fun y => congrArg ((a ^ 2) * ·) (hEq y))
  have hDom (j : ι) : ∀ᵐ y ∂vol, ‖v j y‖ ^ 2 ≤ g y := by
    let φ := terminalChartSchwartzVelocity (Q j)
    filter_upwards [φ.coeFn_toLp 2 vol] with y hy
    have hy' : v j y = complexAffineVelocityCLM (Q j (chart y)) :=
      hy.trans (terminalChartSchwartzVelocity_apply (Q j) y)
    have hNormChart : ‖y‖ ≤ b * ‖chart y‖ := by
      have hOp := chart.symm.toContinuousLinearMap.le_opNorm (chart y)
      change ‖chart.symm (chart y)‖ ≤ ‖chart.symm.toContinuousLinearMap‖ * ‖chart y‖ at hOp
      rw [chart.symm_apply_apply] at hOp
      exact hOp.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    have hden : 1 + ‖y‖ ≤ b * (1 + ‖chart y‖) := by
      linarith only [hb1, hNormChart, mul_add b 1 ‖chart y‖, mul_one b]
    have hQ : ‖Q j (chart y)‖ ≤ (C * b ^ (6 : ℕ)) / (1 + ‖y‖) ^ (6 : ℕ) := by
      refine (hDecay j (chart y)).trans ?_
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      rw [mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hden 6) hC
    have hBound : ‖v j y‖ ≤ a / (1 + ‖y‖) ^ (6 : ℕ) := by
      rw [hy']
      exact ((complexAffineVelocityCLM.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left hQ (norm_nonneg _))).trans_eq (by
          dsimp only [a]
          simp only [div_eq_mul_inv, mul_assoc])
    refine (pow_le_pow_left₀ (norm_nonneg _) hBound 2).trans_eq ?_
    dsimp only [g]
    rw [div_pow, ← pow_mul, div_eq_mul_inv, inv_pow]
  exact ⟨g, hg, hDom⟩

/-- The sixth-order envelope of the sampled centered lifts supplies the
    uniform phase ball for their signed real detector pairings. -/
theorem exists_rootVelocityPacketMass_ball_of_centeredTerminalLifts {ι : Type*}
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K) (hOne : ∀ ξ ∈ K, p ξ = 1)
    (Q : ι → 𝓢(Space, Space)) {C d M : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hM : 0 < M)
    (hDecay : ∀ j y, ‖Q j y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) :
    let v (j : ι) : Packet := (terminalChartSchwartzVelocity (Q j)).toLp 2 vol
    (∀ j, v j ∈ packetFourierBand K) → (∀ j, ‖v j‖ ≤ 1) →
    ∃ n : ℕ, ∀ j u, ‖u‖ ≤ M → d ≤ |⟪u, v j⟫_ℝ| →
      (d / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  intro v hv hNorm
  obtain ⟨g, hg, hDom⟩ := exists_centeredTerminalLift_envelope Q hC hDecay
  obtain ⟨n, hn⟩ := exists_rootVelocityPacketMass_ball_of_localizedDetectors p hp hb ψ hψ hK hOne
    v hv hNorm g hg hDom hd hM
  refine ⟨n, fun j u hu hpair => hn j u hu ?_⟩
  rw [real_inner_comm, real_inner_eq_re_inner ℂ] at hpair
  exact hpair.trans (Complex.abs_re_le_norm _)

/-- The exact centered-lift detector can use the actual tapered projection
    in its physical pairing with the root snapshot. Its analytic plateau
    uses this same multiplier on the velocity. -/
theorem exists_rootVelocityPacketMass_ball_of_projectedCenteredTerminalLifts {ι : Type*}
    (p : V → ℝ) (hp : Measurable p) (hb : ∀ ξ, |p ξ| ≤ 1)
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    {K : Set V} (hK : IsCompact K)
    (Q : ι → 𝓢(Space, Space)) {C d M : ℝ} (hC : 0 ≤ C) (hd : 0 < d) (hM : 0 < M)
    (hDecay : ∀ j y, ‖Q j y‖ ≤ C / (1 + ‖y‖) ^ (6 : ℕ)) :
    let v (j : ι) : Packet := (terminalChartSchwartzVelocity (Q j)).toLp 2 vol
    (∀ j, v j ∈ packetFourierBand K) → (∀ j, ‖v j‖ ≤ 1) →
    ∃ n : ℕ, ∀ j u, ‖u‖ ≤ M → d ≤ |⟪rootFrequencyProjectedForce p hp hb u, v j⟫_ℝ| →
      (d / 2) ^ 2 ≤ ∫ z in Metric.closedBall (0 : V × V) (n + 1 : ℝ),
        ‖rootVelocityPacketAnalysis p hp hb ψ hψ u z‖ ^ 2 ∂phaseVolume := by
  intro v hv hNorm
  obtain ⟨g, hg, hDom⟩ := exists_centeredTerminalLift_envelope Q hC hDecay
  obtain ⟨n, hn⟩ := exists_rootVelocityPacketMass_ball_of_projectedLocalizedDetectors p hp hb ψ hψ hK
    v hv hNorm g hg hDom hd hM
  refine ⟨n, fun j u hu hpair => hn j u hu ?_⟩
  rw [real_inner_comm, real_inner_eq_re_inner ℂ] at hpair
  exact hpair.trans (Complex.abs_re_le_norm _)

end RealTerminalDetector

#print axioms rootVelocityPacketMass_of_localizedDetector
#print axioms exists_rootVelocityPacketMass_ball_of_localizedDetectors
#print axioms exists_rootVelocityPacketMass_ball_of_finiteDetectors
#print axioms exists_rootVelocityPacketMass_ball_of_centeredTerminalLifts
#print axioms exists_rootVelocityPacketMass_ball_of_projectedLocalizedDetectors
#print axioms exists_rootVelocityPacketMass_ball_of_projectedCenteredTerminalLifts

end NavierStokes
