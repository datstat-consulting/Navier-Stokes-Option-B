import RootSignedLedgerWeakMomentum

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2

/-- The exact finite-band momentum equation in the order-minus-three
    coordinate, with the order-two diffusion coordinate of the same field. -/
def rootOrderThreeSignedAffineLedger (ν : ℝ) (F : Space ≃L[ℝ] Space)
    (F' : Space →L[ℝ] Space) (u du z₂ residual : Packet) : Prop :=
  RepresentsFourierSobolev 2 u z₂ ∧
  let D := affineFrameInverseTranspose F
  let M := D.toContinuousLinearMap.adjoint.comp D.toContinuousLinearMap
  let neg := negativeBesselSnapshot (F := C³) 3 (by norm_num)
  neg du - neg (affineFramePacketStretch F F' u + ν • affinePhysicalMetricDiffusion (affineEuclideanFrame F) z₂) +
    affineBesselConvectionL1 D M u u = residual

/-- The signed weak time coordinate used for compactness and for the
    integrated momentum equation. -/
noncomputable def rootSignedAffineMomentumCoordinate (ν : ℝ) (F : Space ≃L[ℝ] Space)
    (F' : Space →L[ℝ] Space) (u residual : Packet) : Packet :=
  rootAffineMomentumPrincipal ν F F' u + residual

/-- The velocity derivative in the physical packet space on every
    approximant's valid backward interval. -/
def RootPacketDerivativeOnStrips (length : ℕ → ℝ) (u du : ℕ → ℝ → Packet) : Prop :=
  ∀ n t, t ∈ Icc (-(length n)) 0 → HasDerivWithinAt (u n) (du n t) (Icc (-(length n)) 0) t

set_option maxHeartbeats 1800000 in
/-- The exact signed root ledger on each valid strip supplies the uniform
    weak momentum budget used to extract the ancient velocity. -/
theorem exists_rootSignedLedger_weakMomentum_stripBudget
    {ν : ℝ} (length : ℕ → ℝ) (F : ℕ → ℝ → Space ≃L[ℝ] Space)
    (F' : ℕ → ℝ → Space →L[ℝ] Space) (u du z₂ residual : ℕ → ℝ → Packet)
    (E A R : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (hA : ∀ k, 0 ≤ A k) :
    let J (k : ℕ) := Icc (-(k : ℝ)) 0
    let μ (k : ℕ) := (volume : Measure ℝ).restrict (Ioc (-(k : ℝ)) 0)
    let g (n : ℕ) (t : ℝ) := rootSignedAffineMomentumCoordinate ν (F n t) (F' n t) (u n t) (residual n t)
    RootPacketDerivativeOnStrips length u du →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ t ∈ J k,
      ‖(F n t).toContinuousLinearMap‖ ≤ E k ∧ ‖(F n t).symm.toContinuousLinearMap‖ ≤ E k ∧
      ‖F' n t‖ ≤ E k ∧ ‖u n t‖ ≤ A k) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (residual n) (4 / 3) (μ k) ∧
      eLpNorm (residual n) (4 / 3) (μ k) ≤ ENNReal.ofReal (R k)) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ᵐ t ∂μ k,
      rootOrderThreeSignedAffineLedger ν (F n t) (F' n t) (u n t) (du n t) (z₂ n t) (residual n t)) →
    ∃ cap : ℕ → ℝ, (∀ k, 0 ≤ cap k) ∧
      (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (g n) (4 / 3) (μ k) ∧
        eLpNorm (g n) (4 / 3) (μ k) ≤ ENNReal.ofReal (cap k)) ∧
      ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ a b, a ∈ J k → b ∈ J k → a ≤ b →
        ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
          (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b, (⟪g n t, z⟫_ℂ).re := by
  intro J μ g hDerivative hFrame hResidual hLedger
  choose C hC hTime using fun k => exists_rootWeakMomentum_of_signedAffineLedger (ν := ν) (hE k) (hA k)
  let bound (k : ℕ) := ENNReal.ofReal (C k) * (μ k) univ ^ (3 / 4 : ℝ) + ENNReal.ofReal (R k)
  let cap (k : ℕ) := (bound k).toReal
  have hBound (k : ℕ) : ENNReal.ofReal (cap k) = bound k := by
    have hVolume : (μ k) univ = ENNReal.ofReal (k : ℝ) := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, zero_sub, neg_neg]
    apply ENNReal.ofReal_toReal
    simp only [bound, hVolume]
    finiteness
  have hStep (k n : ℕ) (hkn : (k : ℝ) ≤ length n) :
      (MemLp (g n) (4 / 3) (μ k) ∧ eLpNorm (g n) (4 / 3) (μ k) ≤ ENNReal.ofReal (cap k)) ∧
        ∀ a b, a ∈ J k → b ∈ J k → a ≤ b →
          ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
            (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ r in a..b, (⟪g n r, z⟫_ℂ).re := by
    have hSub : J k ⊆ Icc (-(length n)) 0 := Icc_subset_Icc_left (neg_le_neg hkn)
    have hEq := hLedger k n hkn
    obtain ⟨hMem, hBudget, hMom⟩ := hTime k (left := -(k : ℝ)) (right := 0)
      (F n) (F' n) (u n) (du n) (z₂ n) (residual n)
      (fun t ht => (hDerivative n t (hSub ht)).mono hSub)
      (hFrame k n hkn) (hEq.mono fun _ ht => ht.1) (hResidual k n hkn).1 (hEq.mono fun _ ht => ht.2)
    refine ⟨⟨hMem, hBudget.trans ?_⟩, hMom⟩
    rw [hBound]
    exact add_le_add le_rfl (hResidual k n hkn).2
  exact ⟨cap, fun _ => ENNReal.toReal_nonneg, fun k n hkn => (hStep k n hkn).1,
    fun k n hkn => (hStep k n hkn).2⟩

#print axioms exists_rootSignedLedger_weakMomentum_stripBudget

end NavierStokes
