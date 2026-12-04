import RootForcePacketDilation
import AffineBesselPullback

open Filter MeasureTheory
open scoped FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³

private noncomputable def rootForcePacketCoefficient (q : ℝ) (D : C³ →L[ℂ] C³) : C³ →L[ℂ] C³ :=
  (((q ^ (3 : ℕ) : ℝ) : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D

/-- The force slice pulled to root coordinates with its parabolic amplitude. -/
noncomputable def rootParabolicForcePacket
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (D : C³ →L[ℂ] C³) (u : Packet) : Packet :=
  (rootForcePacketCoefficient q D).compLpL 2 vol
    (rootVectorSignalTransport (rootParabolicSignalTransport q hq A hdet b) u)

theorem coeFn_rootParabolicForcePacket
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    (rootParabolicForcePacket q hq A hdet b D u : V → C³) =ᵐ[vol]
      fun x => ((q ^ (3 : ℕ) : ℝ) : ℂ) • D (u (A (q • x) + b)) :=
  coeFn_rootParabolicVelocityTransport q hq A hdet b _ D u

private theorem rootParabolicForcePacket_eq_shiftedDilation
    (q : ℝ) (hq : 0 < q) (A : V ≃L[ℝ] V)
    (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    rootParabolicForcePacket q hq A hdet b D u =
      (rootForcePacketCoefficient q D).compLpL 2 vol
        (Lp.compMeasurePreserving A (affine_measurePreserving_of_det_one A hdet)
          (rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u)) := by
  let P := rootForcePacketCoefficient q D
  let W := rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u
  let hA := affine_measurePreserving_of_det_one A hdet
  let WA : Packet := Lp.compMeasurePreserving A hA W
  have hF : Measure.QuasiMeasurePreserving (fun x : V => q • x + b) vol vol :=
    (measurePreserving_add_right vol b).quasiMeasurePreserving.comp
      (quasiMeasurePreserving_rootScalarDilation q hq)
  have hW := (coeFn_rootVectorSignalTransport_of_weighted_pullback (rootShiftedDilationSignal q hq b)
    _ hF _ (coeFn_rootShiftedDilationSignal q hq b) u).comp_tendsto hA.quasiMeasurePreserving.tendsto_ae
  have hsq : (↑(Real.sqrt (q ^ 3)) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (pow_pos hq _)).ne'
  apply Lp.ext
  filter_upwards [coeFn_rootParabolicForcePacket q hq A hdet b D u,
    P.coeFn_compLpL (p := 2) (μ := vol) WA, Lp.coeFn_compMeasurePreserving W hA, hW]
    with x h₁ h₂ h₃ h₄
  change W (A x) = (Real.sqrt (q ^ 3) : ℂ) • u (q • A x + b) at h₄
  change rootParabolicForcePacket q hq A hdet b D u x = P.compLpL 2 vol WA x
  rw [h₁, h₂, h₃, Function.comp_apply, h₄, map_smul A, map_smul P]
  change ((q ^ (3 : ℕ) : ℝ) : ℂ) • D (u (q • A x + b)) =
    (Real.sqrt (q ^ 3) : ℂ) •
      ((((q ^ (3 : ℕ) : ℝ) : ℂ) / (Real.sqrt (q ^ 3) : ℂ)) • D (u (q • A x + b)))
  rw [smul_smul, mul_comm (Real.sqrt (q ^ 3) : ℂ), div_mul_cancel₀ _ hsq]

private theorem norm_rootForcePacketCoefficient
    (q : ℝ) (hq : 0 < q) (D : C³ →L[ℂ] C³) :
    ‖rootForcePacketCoefficient q D‖ = q ^ (3 / 2 : ℝ) * ‖D‖ := by
  have hpos : 0 < Real.sqrt (q ^ 3) := Real.sqrt_pos.2 (pow_pos hq _)
  have hcomp : q ^ 3 / Real.sqrt (q ^ 3) = q ^ (3 / 2 : ℝ) := by
    calc
      _ = Real.sqrt (q ^ 3) := by
        apply (div_eq_iff hpos.ne').2
        rw [← pow_two, Real.sq_sqrt (pow_nonneg hq.le _)]
      _ = _ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq.le]
        norm_num
  rw [rootForcePacketCoefficient, norm_smul, ← Complex.ofReal_div,
    Complex.norm_of_nonneg (div_nonneg (pow_nonneg hq.le _) hpos.le), hcomp]

private theorem compLpL_negativeBesselSnapshot (s : ℝ) (hs : 0 ≤ s)
    (D : C³ →L[ℂ] C³) (u : Packet) :
    D.compLpL 2 vol (negativeBesselSnapshot s hs u) =
      negativeBesselSnapshot s hs (D.compLpL 2 vol u) :=
  (@RepresentsFourierSobolev.affineCoefficient C³ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    _ _ _ (represents_negativeBesselSnapshot s hs u) D).unique
    (represents_negativeBesselSnapshot s hs (D.compLpL 2 vol u))

private theorem norm_negativeBesselSnapshot_rootParabolicForcePacket_of_dilation_bound
    {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³) (u : Packet)
    {K : ℝ} (hW : ‖negativeBesselSnapshot s hs
      (rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u)‖ ≤ K * ‖negativeBesselSnapshot s hs u‖) :
    ‖negativeBesselSnapshot s hs (rootParabolicForcePacket q hq A hdet b D u)‖ ≤
      q ^ (3 / 2 : ℝ) * ‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2) *
        K * ‖negativeBesselSnapshot s hs u‖ := by
  let W := rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u
  let L := rootForcePacketCoefficient q D
  let P := negativeBesselAffinePullback (F := C³) s hs A hdet
  let E := (max 1 M ^ (2 : ℕ)) ^ (s / 2)
  let Z := negativeBesselSnapshot s hs u
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  have hP : ‖P‖ ≤ E := norm_negativeBesselAffinePullback_le_of_inverse_norm_le s hs A hdet hM
  rw [rootParabolicForcePacket_eq_shiftedDilation, ← compLpL_negativeBesselSnapshot,
    ← negativeBesselAffinePullback_snapshot]
  change ‖L.compLpL 2 vol (P (negativeBesselSnapshot s hs W))‖ ≤
    q ^ (3 / 2 : ℝ) * ‖D‖ * E * K * ‖Z‖
  calc
    _ ≤ ‖L‖ * ‖P (negativeBesselSnapshot s hs W)‖ :=
      (L.compLpL 2 vol).le_of_opNorm_le L.norm_compLpL_le _
    _ ≤ ‖L‖ * (E * ‖negativeBesselSnapshot s hs W‖) :=
      mul_le_mul_of_nonneg_left (P.le_of_opNorm_le hP _) (norm_nonneg _)
    _ ≤ ‖L‖ * (E * (K * ‖Z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW hE) (norm_nonneg _)
    _ = q ^ (3 / 2 : ℝ) * ‖D‖ * E * K * ‖Z‖ := by
      rw [norm_rootForcePacketCoefficient q hq D]
      ring

/-- The actual affine root force has the per-slice frequency-floor gain
    in its negative Bessel coordinate. The child slice may be any `L²` field. -/
theorem norm_negativeBesselSnapshot_rootParabolicForcePacket
    {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 0 < q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³) (u : Packet)
    (hband : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 u : Packet) ξ = 0) :
    ‖negativeBesselSnapshot s hs (rootParabolicForcePacket q hq A hdet b D u)‖ ≤
      q ^ (3 / 2 - s : ℝ) * ‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2) *
        (1 + (r ^ 2)⁻¹) ^ (s / 2) * ‖negativeBesselSnapshot s hs u‖ := by
  refine (norm_negativeBesselSnapshot_rootParabolicForcePacket_of_dilation_bound hs hq A hdet b hM D u
    (norm_negativeBesselSnapshot_rootShiftedDilation hs hr hq b u hband)).trans_eq ?_
  rw [sub_eq_add_neg, Real.rpow_add hq]
  ring

/-- At a future-minimum root the actual inhomogeneous force costs only
    the spatial scaling, the covector norm and the frame constant. -/
theorem norm_negativeBesselSnapshot_rootParabolicForcePacket_contraction
    {s q : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q)
    (A : V ≃L[ℝ] V) (hdet : LinearMap.det A.toLinearEquiv.toLinearMap = 1) (b : V)
    {M : ℝ} (hM : ‖A.symm.toContinuousLinearMap‖ ≤ M) (D : C³ →L[ℂ] C³) (u : Packet) :
    ‖negativeBesselSnapshot s hs
        (rootParabolicForcePacket q (zero_lt_one.trans_le hq) A hdet b D u)‖ ≤
      q ^ (3 / 2 : ℝ) * ‖D‖ * (max 1 M ^ (2 : ℕ)) ^ (s / 2) * ‖negativeBesselSnapshot s hs u‖ := by
  have hW := norm_negativeBesselSnapshot_rootShiftedDilation_contraction hs hq b u
  rw [← one_mul ‖negativeBesselSnapshot s hs u‖] at hW
  simpa only [mul_one] using
    (norm_negativeBesselSnapshot_rootParabolicForcePacket_of_dilation_bound hs
      (zero_lt_one.trans_le hq) A hdet b hM D u hW)

end NavierStokes
