import PeriodicRecordedAffineWeightedAnnularCoreCommutator
import AffineDiffusionEnergyWork
import RootSmoothResidualRegistry

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

set_option maxHeartbeats 1400000 in
/-- Both positive Fourier coordinates recover the same physical transport. -/
theorem physicalBesselSchwartzDrift_eq_orderOne {σ : ℝ} (hσ : 1 ≤ σ) (ρ : Fin 3 → 𝓢(V, ℝ))
    {u zσ z₁ : Packet} (hzσ : RepresentsFourierSobolev σ u zσ) (hz₁ : RepresentsFourierSobolev 1 u z₁) :
    physicalBesselSchwartzDrift σ hσ ρ zσ = physicalBesselSchwartzDrift 1 le_rfl ρ z₁ := by
  let L : Packet →L[ℝ] Packet := lowerFourierSobolev 1 σ hσ
  let Dσ := physicalBesselSchwartzDrift σ hσ ρ
  let D₁ := (physicalBesselSchwartzDrift 1 le_rfl ρ).comp L
  have hSmooth : {v : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev σ (f.toLp 2 volume) v} ⊆
      {v : Packet | Dσ v = D₁ v} := by
    rintro v ⟨f, hf⟩
    exact (physicalBesselSchwartzDrift_apply_schwartz hσ ρ f hf).trans
      (physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f (hf.lower hσ)).symm
  have hEq : Dσ zσ = D₁ zσ := closure_minimal hSmooth (isClosed_eq Dσ.continuous D₁.continuous)
    (dense_fourierSobolevCoordinates_schwartz σ zσ)
  have hLower : L zσ = z₁ := (hzσ.lower hσ).unique hz₁
  exact hEq.trans (congrArg (physicalBesselSchwartzDrift 1 le_rfl ρ) hLower)

set_option maxHeartbeats 450000 in
set_option maxRecDepth 1800 in
theorem transportedAffinePhysicalDriftCommutator_eq_orderOne {σ : ℝ} (hσ : 1 ≤ σ)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1)
    (G : C³ ≃L[ℂ] C³) (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (ρ : Fin 3 → 𝓢(V, ℝ)) {u zσ z₁ : Packet}
    (hzσ : RepresentsFourierSobolev σ u zσ) (hz₁ : RepresentsFourierSobolev 1 u z₁) :
    transportedAffinePhysicalDriftCommutator σ hσ A hdet G n ψ hψ ρ zσ =
      transportedAffinePhysicalDriftCommutator 1 le_rfl A hdet G n ψ hψ ρ z₁ := by
  have hMasked := physicalBesselSchwartzDrift_eq_orderOne hσ ρ
    (hzσ.transportedAffineProjected (zero_le_one.trans hσ) A hdet G n ψ hψ)
    (hz₁.transportedAffineProjected zero_le_one A hdet G n ψ hψ)
  have hBase := physicalBesselSchwartzDrift_eq_orderOne hσ ρ hzσ hz₁
  simp only [transportedAffinePhysicalDriftCommutator, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.comp_apply, hMasked, hBase]

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3000 in
/-- The physical first residual has the drift-minus-diffusion coordinate
    at any order `-σ` with `σ ≥ 1`. The outer annular cutoff acts on both
    sides of this representation. -/
theorem WeightedAnnularCutoffChart.represents_firstResidual {σ : ℝ} (hσ : 1 ≤ σ)
    (d : WeightedAnnularCutoffChart) (hχ : ContDiff ℝ ∞ d.cutoff)
    (hc : HasCompactSupport d.cutoff)
    (hdet : LinearMap.det (affineEuclideanFrame (d.frame d.time)).toLinearEquiv.toLinearMap = 1)
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (p : 𝓢(V, ℂ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |d.coreDrift hχ hc i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence (d.coreDrift hχ hc) x| ≤ B)
    {u zσ z₁ z₂ : Packet} (hzσ : RepresentsFourierSobolev σ u zσ)
    (hz₁ : RepresentsFourierSobolev 1 u z₁) (hz₂ : RepresentsFourierSobolev 2 u z₂) :
    let A := affineEuclideanFrame (d.frame d.time)
    let G := affineFrameInverseTranspose (d.frame d.time)
    let ρ := d.coreDrift hχ hc
    let physical := transportedAffinePhysicalDriftCommutator 1 le_rfl A hdet G n ψ hψ ρ z₁ -
      d.viscosity • transportedAffineProjectedPhysicalDiffusion A hdet G n ψ hψ z₂
    let coordinate := transportedAffineBesselDriftCommutator σ hσ A hdet G n ψ hψ ρ hM hB hρ hdiv u -
      d.viscosity • transportedAffineProjectedBesselDiffusion σ hσ A hdet G n ψ hψ z₁
    RepresentsFourierSobolev (-σ) (affineAnnularVelocity p physical) (schwartzCutoffL2 p coordinate) := by
  intro A G ρ physical coordinate
  let J : Packet →L[ℝ] Packet :=
    @negativeBesselSnapshotCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) σ (zero_le_one.trans hσ)
  let drift := transportedAffinePhysicalDriftCommutator 1 le_rfl A hdet G n ψ hψ ρ z₁
  let diffusion := transportedAffineProjectedPhysicalDiffusion A hdet G n ψ hψ z₂
  have hSnapshot (v : Packet) : RepresentsFourierSobolev (-σ) v (J v) :=
    represents_negativeBesselSnapshot σ (zero_le_one.trans hσ) v
  have hDriftRep := represents_transportedAffinePhysicalDriftCommutator hσ
    A hdet G n ψ hψ ρ hM hB hρ hdiv hzσ
  have hSame : transportedAffinePhysicalDriftCommutator σ hσ A hdet G n ψ hψ ρ zσ = drift :=
    transportedAffinePhysicalDriftCommutator_eq_orderOne hσ A hdet G n ψ hψ ρ hzσ hz₁
  have hDrift := (hSame ▸ hDriftRep).unique (hSnapshot drift)
  have hDiffusion := (represents_transportedAffineProjectedPhysicalDiffusion hσ
    A hdet G n ψ hψ hz₁ hz₂).unique (hSnapshot diffusion)
  have hCoordinate : coordinate = J physical := by
    change transportedAffineBesselDriftCommutator σ hσ A hdet G n ψ hψ ρ hM hB hρ hdiv u -
      d.viscosity • transportedAffineProjectedBesselDiffusion σ hσ A hdet G n ψ hψ z₁ =
      J (drift - d.viscosity • diffusion)
    exact (congrArg₂ (fun x y : Packet => x - d.viscosity • y) hDrift hDiffusion).trans
      ((map_sub J drift (d.viscosity • diffusion)).trans
        (congrArg (fun x : Packet => J drift - x) (J.map_smul d.viscosity diffusion))).symm
  exact hCoordinate.symm ▸ @RepresentsFourierSobolev.affineAnnularVelocity C³ _ _ _
    (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ (hSnapshot physical) p

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 3000 in
/-- Lowering the order-minus-σ coordinate gives exactly the order-minus-three first
    residual in the signed core equation with the annular multiplier. -/
theorem WeightedAnnularCutoffChart.firstResidual_lower_to_three {σ : ℝ} (hσ : 1 ≤ σ) (hσ₃ : σ ≤ 3)
    (d : WeightedAnnularCutoffChart) (hχ : ContDiff ℝ ∞ d.cutoff)
    (hc : HasCompactSupport d.cutoff)
    (hdet : LinearMap.det (affineEuclideanFrame (d.frame d.time)).toLinearEquiv.toLinearMap = 1)
    (n : ℕ) (ψ : 𝓢(V, ℂ)) (hψ : ∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ) = 1)
    (p : 𝓢(V, ℂ)) {M B : ℝ} (hM : 0 ≤ M) (hB : 0 ≤ B)
    (hρ : ∀ i x, |d.coreDrift hχ hc i x| ≤ M)
    (hdiv : ∀ x, |schwartzDriftDivergence (d.coreDrift hχ hc) x| ≤ B)
    {u z₃ z₁ z₂ : Packet} (hz₃ : RepresentsFourierSobolev 3 u z₃)
    (hz₁ : RepresentsFourierSobolev 1 u z₁) (hz₂ : RepresentsFourierSobolev 2 u z₂) :
    let A := affineEuclideanFrame (d.frame d.time)
    let G := affineFrameInverseTranspose (d.frame d.time)
    let ρ := d.coreDrift hχ hc
    let h₃ : (1 : ℝ) ≤ 3 := by norm_num
    let first (s : ℝ) (hs : 1 ≤ s) : Packet := schwartzCutoffL2 p
      (transportedAffineBesselDriftCommutator s hs A hdet G n ψ hψ ρ hM hB hρ hdiv u -
        d.viscosity • transportedAffineProjectedBesselDiffusion s hs A hdet G n ψ hψ z₁)
    let L : Packet →L[ℝ] Packet := lowerFourierSobolev (-3) (-σ) (neg_le_neg hσ₃)
    L (first σ hσ) = first 3 h₃ := by
  intro A G ρ h₃ first L
  let physical : Packet := affineAnnularVelocity p
    (transportedAffinePhysicalDriftCommutator 1 le_rfl A hdet G n ψ hψ ρ z₁ -
      d.viscosity • transportedAffineProjectedPhysicalDiffusion A hdet G n ψ hψ z₂)
  have hRep : RepresentsFourierSobolev (-σ) physical (first σ hσ) := by
    with_reducible exact
      (d.represents_firstResidual hσ hχ hc hdet n ψ hψ p hM hB hρ hdiv (hz₃.lower hσ₃) hz₁ hz₂)
  have hRep₃ : RepresentsFourierSobolev (-3) physical (first 3 h₃) := by
    with_reducible exact
      (d.represents_firstResidual h₃ hχ hc hdet n ψ hψ p hM hB hρ hdiv hz₃ hz₁ hz₂)
  have hLower : RepresentsFourierSobolev (-3) physical (L (first σ hσ)) := hRep.lower (neg_le_neg hσ₃)
  exact hLower.unique hRep₃

noncomputable local instance packetRealInnerProduct : InnerProductSpace ℝ Packet :=
  InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet := packetRealInnerProduct.toInner
local instance : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩

set_option maxHeartbeats 2200000 in
/-- A large residual has a unit Bessel test that is smooth in time. Its
    physical reconstruction gives the same charge on the detecting interval. -/
theorem exists_rootResidual_smooth_physical_timeTest
    {μ : Measure ℝ} [IsLocallyFiniteMeasure μ] {σ δ : ℝ} (hσ : 0 ≤ σ) (hδ : 0 < δ)
    (r d : ℝ → Packet) (hd : MemLp d (4 / 3) μ)
    (hrep : ∀ᵐ t ∂μ, RepresentsFourierSobolev (-σ) (r t) (d t))
    (hlarge : δ ≤ (eLpNorm d (4 / 3) μ).toReal) :
    ∃ (test : Lp Packet 4 μ) (Φ : ℝ → Packet),
      test ∈ rootSmoothResidualTimeTests μ ∧ ContDiff ℝ ∞ Φ ∧ HasCompactSupport Φ ∧
      (∀ᵐ t ∂μ, RepresentsFourierSobolev σ (Φ t) (test t)) ∧
      3 * δ / 4 < ∫ t, ⟪r t, Φ t⟫_ℝ ∂μ := by
  let S := rootSmoothResidualTimeTests (H := Packet) μ
  have hCover (φ : Lp Packet 4 μ) (hφ : ‖φ‖ = 1) :
      φ ∈ closure (range (Subtype.val : S → Lp Packet 4 μ)) := by
    rw [Subtype.range_coe]
    exact mem_closure_rootSmoothResidualTimeTests φ hφ
  have hInt : Integrable (fun t => ‖d t‖ ^ (4 / 3 : ℝ)) μ := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_ofNat] using
      hd.integrable_norm_rpow (by norm_num : (4 / 3 : ℝ≥0∞) ≠ 0)
        (by finiteness : (4 / 3 : ℝ≥0∞) ≠ ⊤)
  obtain ⟨test, hTest⟩ := exists_registryTest_pairing_gt_of_residual_norm_gt d
    hd.aestronglyMeasurable hInt Subtype.val hCover (by positivity : 0 ≤ 3 * δ / 4)
    ((show 3 * δ / 4 < δ by linarith).trans_le hlarge)
  obtain ⟨_, f, hf, hfCompact, hfSmooth⟩ := test.property
  let R : Packet →L[ℝ] Packet :=
    @physicalFourierSobolevCLM C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³) σ hσ
  let Φ := R ∘ f
  have hΦ : ∀ᵐ t ∂μ, RepresentsFourierSobolev σ (Φ t) (test.val t) := hf.mono fun t ht => by
    rw [ht]
    exact represents_physicalFourierSobolev σ hσ (f t)
  have hPair : (∫ t, ⟪d t, test.val t⟫_ℝ ∂μ) = ∫ t, ⟪r t, Φ t⟫_ℝ ∂μ := by
    apply integral_congr_ae
    filter_upwards [hrep, hΦ] with t hdt hΦt
    exact congrArg Complex.re (@inner_eq_of_opposite_fourierSobolevCoordinates C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) σ (Φ t) (r t) (test.val t) (d t) hΦt hdt)
  rw [hPair] at hTest
  exact ⟨test.val, Φ, test.property, R.contDiff.comp hfSmooth,
    hfCompact.comp_left R.map_zero, hΦ, hTest⟩

#print axioms WeightedAnnularCutoffChart.represents_firstResidual
#print axioms WeightedAnnularCutoffChart.firstResidual_lower_to_three
#print axioms exists_rootResidual_smooth_physical_timeTest

end NavierStokes
