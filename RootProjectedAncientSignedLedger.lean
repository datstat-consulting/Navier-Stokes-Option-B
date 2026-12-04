import RootProjectedAncientOrbit
import RootSignedLedgerStripBudget
import RootPiecewiseSignedMomentum

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2
noncomputable local instance : NormedSpace ℝ (C³ →L[ℂ] C³) := NormedSpace.complexToReal

private theorem continuous_rootFrameMetric {X : Type*} [TopologicalSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).symm.toContinuousLinearMap) :
    Continuous fun x => (affineFrameInverseTranspose (F x)).toContinuousLinearMap :=
  complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hF)

private theorem continuous_rootFrameMetric_inv {X : Type*} [TopologicalSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap) :
    Continuous fun x => (affineFrameInverseTranspose (F x)).symm.toContinuousLinearMap :=
  complexAffineOperator.continuous.comp (spatialTranspose.continuous.comp hF)

attribute [local irreducible] affineFrameInverseTranspose affinePhysicalLeray rootPacketRealProjection
  rootOrderThreeSignedAffineLedger rootSignedAffineMomentumCoordinate RootPacketDerivativeOnStrips

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
/-- The signed affine ledger on the actual projected masks gives their
    stripwise weak momentum and a common nonzero compact ancient limit. -/
theorem exists_realProjectedAncientOrbit_of_signedAffineLedger
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {length : ℕ → ℝ} (hLength : Tendsto length atTop atTop)
    (raw : ℕ → ℝ → Packet)
    (hRaw : IsCompact (closure (range fun z : {z : ℕ × ℝ // z.2 ∈ Icc (-(length z.1)) 0} =>
      raw z.1.1 z.1.2)))
    {ν δ : ℝ} (hδ : 0 < δ) (E A R : ℕ → ℝ)
    (hE : ∀ k, 0 ≤ E k) (hA : ∀ k, 0 ≤ A k)
    (F' : ℕ → ℝ → Space →L[ℝ] Space) (du z₂ residual : ℕ → ℝ → Packet) :
    let chart (n : ℕ) (t : ℝ) := F (frame n t)
    let u (n : ℕ) (t : ℝ) := rootPacketRealProjection
      (affinePhysicalLeray (affineFrameInverseTranspose (chart n t)) (raw n t))
    (∀ n, δ ≤ ‖u n 0‖) → RootPacketDerivativeOnStrips length u du →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ Icc (-(k : ℝ)) 0,
      ‖(chart n t).toContinuousLinearMap‖ ≤ E k ∧ ‖(chart n t).symm.toContinuousLinearMap‖ ≤ E k ∧
        ‖F' n t‖ ≤ E k ∧ ‖u n t‖ ≤ A k) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (residual n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (residual n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (R k)) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)),
      rootOrderThreeSignedAffineLedger ν (chart n t) (F' n t) (u n t) (du n t) (z₂ n t) (residual n t)) →
    ∃ (subseq : ℕ → ℕ) (W : C(ℝ, Packet)), StrictMono subseq ∧
      IsCompact (closure (W '' Iic 0)) ∧ δ ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      (∀ t ≤ 0, rootPacketRealProjection (W t) = W t) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (subseq n)) W atTop (Icc (-(k : ℝ)) 0) := by
  intro chart u hTerminal hDerivative hFrame hResidual hLedger
  let metric (x : X) := affineFrameInverseTranspose (F x)
  let g (n : ℕ) (t : ℝ) := rootSignedAffineMomentumCoordinate ν (chart n t) (F' n t) (u n t) (residual n t)
  obtain ⟨cap, hCap, hBounds, hMomentum⟩ := exists_rootSignedLedger_weakMomentum_stripBudget (ν := ν)
    length chart F' u du z₂ residual E A R hE hA hDerivative hFrame hResidual hLedger
  exact exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm
    metric (continuous_rootFrameMetric F hFi) (continuous_rootFrameMetric_inv F hF)
    frame hLength raw hRaw hδ (σ := 3) (by norm_num) (cap := cap)
    hCap g hBounds hTerminal hMomentum

#print axioms exists_realProjectedAncientOrbit_of_signedAffineLedger

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1900000 in
/-- The piecewise signed ledgers of the actual projected masks yield one
    compact ancient orbit. Each projected piece agrees with the common
    packet path on its closed interval, including the shared endpoints. -/
theorem exists_realProjectedAncientOrbit_of_piecewise_signedAffineLedger
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) {length : ℕ → ℝ} (hLength : Tendsto length atTop atTop)
    (raw : ℕ → ℝ → Packet)
    (hRaw : IsCompact (closure (range fun z : {z : ℕ × ℝ // z.2 ∈ Icc (-(length z.1)) 0} =>
      raw z.1.1 z.1.2)))
    {ν δ : ℝ} (hδ : 0 < δ) (E A R : ℕ → ℝ)
    (hE : ∀ k, 0 ≤ E k) (hA : ∀ k, 0 ≤ A k)
    (F' : ℕ → ℝ → Space →L[ℝ] Space) (residual : ℕ → ℝ → Packet)
    (N : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hτ : ∀ k n, Monotone (τ k n))
    (hEnds : ∀ k n : ℕ, (k : ℝ) ≤ length n → τ k n 0 = -(k : ℝ) ∧ τ k n (N k n) = 0)
    (Fpiece' : ℕ → ℕ → ℕ → ℝ → Space →L[ℝ] Space)
    (rawPiece du z₂ residualPiece : ℕ → ℕ → ℕ → ℝ → Packet) :
    let chart (n : ℕ) (t : ℝ) := F (frame n t)
    let project (n : ℕ) (t : ℝ) (z : Packet) :=
      rootPacketRealProjection (affinePhysicalLeray (affineFrameInverseTranspose (chart n t)) z)
    let u (n : ℕ) (t : ℝ) := project n t (raw n t)
    let uPiece (k n j : ℕ) (t : ℝ) := project n t (rawPiece k n j t)
    let J (k n j : ℕ) := Icc (τ k n j) (τ k n (j + 1))
    let μ (k n j : ℕ) := (volume : Measure ℝ).restrict (Ioc (τ k n j) (τ k n (j + 1)))
    (∀ n, δ ≤ ‖u n 0‖) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ t ∈ J k n j, uPiece k n j t = u n t) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ t ∈ J k n j,
      HasDerivWithinAt (uPiece k n j) (du k n j t) (J k n j) t) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ t ∈ J k n j,
      ‖(chart n t).toContinuousLinearMap‖ ≤ E k ∧ ‖(chart n t).symm.toContinuousLinearMap‖ ≤ E k ∧
        ‖Fpiece' k n j t‖ ≤ E k ∧ ‖uPiece k n j t‖ ≤ A k) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, Fpiece' k n j =ᵐ[μ k n j] F' n) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, residualPiece k n j =ᵐ[μ k n j] residual n) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (residual n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ∧
      eLpNorm (residual n) (4 / 3) (volume.restrict (Ioc (-(k : ℝ)) 0)) ≤ ENNReal.ofReal (R k)) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ᵐ t ∂μ k n j,
      rootOrderThreeSignedAffineLedger ν (chart n t) (Fpiece' k n j t) (uPiece k n j t)
        (du k n j t) (z₂ k n j t) (residualPiece k n j t)) →
    ∃ (subseq : ℕ → ℕ) (W : C(ℝ, Packet)), StrictMono subseq ∧
      IsCompact (closure (W '' Iic 0)) ∧ δ ≤ ‖W 0‖ ∧ W 0 ≠ 0 ∧
      (∀ t ≤ 0, rootPacketRealProjection (W t) = W t) ∧
      ∀ k : ℕ, TendstoUniformlyOn (fun n => u (subseq n)) W atTop (Icc (-(k : ℝ)) 0) := by
  intro chart project u uPiece J μ hTerminal hPacketMatch hPieceDerivative hPieceCap hFMatch hRMatch hResidual hPieceLedger
  have hDerivative (k n : ℕ) (hkn : (k : ℝ) ≤ length n) (j : ℕ) (hj : j < N k n) (t : ℝ)
      (ht : t ∈ J k n j) : HasDerivWithinAt (u n) (du k n j t) (J k n j) t :=
    (hPieceDerivative k n hkn j hj t ht).congr
      (fun r hr => (hPacketMatch k n hkn j hj r hr).symm) (hPacketMatch k n hkn j hj t ht).symm
  have hCap (k n : ℕ) (hkn : (k : ℝ) ≤ length n) (j : ℕ) (hj : j < N k n) (t : ℝ)
      (ht : t ∈ J k n j) : ‖(chart n t).toContinuousLinearMap‖ ≤ E k ∧
      ‖(chart n t).symm.toContinuousLinearMap‖ ≤ E k ∧ ‖Fpiece' k n j t‖ ≤ E k ∧ ‖u n t‖ ≤ A k := by
    rw [← hPacketMatch k n hkn j hj t ht]
    exact hPieceCap k n hkn j hj t ht
  have hLedger (k n : ℕ) (hkn : (k : ℝ) ≤ length n) (j : ℕ) (hj : j < N k n) :
      ∀ᵐ t ∂μ k n j, rootOrderThreeSignedAffineLedger ν (chart n t) (Fpiece' k n j t)
        (u n t) (du k n j t) (z₂ k n j t) (residual n t) := by
    have hT : ∀ᵐ t ∂μ k n j, t ∈ J k n j :=
      (ae_restrict_mem (measurableSet_Ioc (a := τ k n j) (b := τ k n (j + 1)))).mono
        (fun _ ht => Ioc_subset_Icc_self ht)
    filter_upwards [hPieceLedger k n hkn j hj, hRMatch k n hkn j hj, hT] with t hEq hr ht
    rw [hPacketMatch k n hkn j hj t ht, hr] at hEq
    exact hEq
  let metric (x : X) := affineFrameInverseTranspose (F x)
  let g (n : ℕ) (t : ℝ) := rootSignedAffineMomentumCoordinate ν (chart n t) (F' n t) (u n t) (residual n t)
  obtain ⟨cap, hCap₀, hBounds, hMomentum⟩ := exists_rootSignedLedger_piecewise_weakMomentum_stripBudget (ν := ν)
    length chart F' u residual E A R hE hA N τ hτ hEnds Fpiece' du z₂ hDerivative hCap hFMatch hResidual hLedger
  exact exists_realProjectedAncientOrbit_of_rootWeakMomentum_of_terminalNorm
    metric (continuous_rootFrameMetric F hFi) (continuous_rootFrameMetric_inv F hF)
    frame hLength raw hRaw hδ (σ := 3) (by norm_num) (cap := cap)
    hCap₀ g hBounds hTerminal hMomentum

#print axioms exists_realProjectedAncientOrbit_of_piecewise_signedAffineLedger

end NavierStokes
