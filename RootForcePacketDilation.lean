import RootParabolicMaskTransport
import AffineBesselTime
import Mathlib.Tactic.Ring

open Filter MeasureTheory
open scoped FourierTransform

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

private theorem annularSobolevWeight_rootDilation_le
    {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 0 < q)
    {ξ : V} (hξ : r ≤ ‖q⁻¹ • ξ‖) :
    annularSobolevWeight (-s) ξ ≤
      (q ^ (-s) * (1 + (r ^ 2)⁻¹) ^ (s / 2)) * annularSobolevWeight (-s) (q⁻¹ • ξ) := by
  let η := q⁻¹ • ξ
  let C := 1 + (r ^ 2)⁻¹
  let K := q ^ (-s) * C ^ (s / 2)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hη : ‖η‖ ^ 2 = q⁻¹ ^ 2 * ‖ξ‖ ^ 2 := by
    rw [show η = q⁻¹ • ξ from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq.le), mul_pow]
  have hmul : 1 ≤ (r ^ 2)⁻¹ * ‖η‖ ^ 2 := by
    calc
      1 = (r ^ 2)⁻¹ * r ^ 2 := (inv_mul_cancel₀ (pow_ne_zero _ hr.ne')).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr.le hξ 2) (by positivity)
  have hbase : 1 + ‖η‖ ^ 2 ≤ (C * q⁻¹ ^ 2) * (1 + ‖ξ‖ ^ 2) := by
    calc
      _ ≤ C * ‖η‖ ^ 2 := by
        dsimp only [C]
        rw [add_mul, one_mul]
        linarith
      _ ≤ C * (q⁻¹ ^ 2 * (1 + ‖ξ‖ ^ 2)) := by
        apply mul_le_mul_of_nonneg_left _ hC
        rw [hη, mul_add, mul_one]
        exact le_add_of_nonneg_left (sq_nonneg _)
      _ = _ := (mul_assoc _ _ _).symm
  have hqpow : (q⁻¹ ^ (2 : ℕ)) ^ (s / 2) = q ^ (-s) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hq.le)]
    norm_num
    rw [show 2 * (s / 2) = s by ring, Real.inv_rpow hq.le, Real.rpow_neg hq.le]
  have hpos : annularSobolevWeight s η ≤ K * annularSobolevWeight s ξ := by
    unfold annularSobolevWeight
    refine (Real.rpow_le_rpow (by positivity) hbase (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hC (sq_nonneg _), hqpow, mul_comm (C ^ (s / 2))]
  have hcancel (x : V) : annularSobolevWeight s x * annularSobolevWeight (-s) x = 1 := by
    rw [← annularSobolevWeight_add, add_neg_cancel, annularSobolevWeight_zero]
  change annularSobolevWeight (-s) ξ ≤ K * annularSobolevWeight (-s) η
  calc
    _ = annularSobolevWeight s η *
        (annularSobolevWeight (-s) η * annularSobolevWeight (-s) ξ) := by
      rw [← mul_assoc, hcancel, one_mul]
    _ ≤ (K * annularSobolevWeight s ξ) *
        (annularSobolevWeight (-s) η * annularSobolevWeight (-s) ξ) :=
      mul_le_mul_of_nonneg_right hpos
        (mul_nonneg (annularSobolevWeight_pos _ _).le (annularSobolevWeight_pos _ _).le)
    _ = K * annularSobolevWeight (-s) η := by
      rw [show (K * annularSobolevWeight s ξ) *
          (annularSobolevWeight (-s) η * annularSobolevWeight (-s) ξ) =
          (K * annularSobolevWeight (-s) η) *
            (annularSobolevWeight s ξ * annularSobolevWeight (-s) ξ) by ring, hcancel, mul_one]

/-- Normalized dilation after translation. The physical force amplitude
    is supplied separately from the `L²` normalization. -/
noncomputable def rootShiftedDilationSignal (q : ℝ) (hq : 0 < q) (b : V) : Signal →L[ℂ] Signal :=
  (rootScalarDilationL2 q hq).toContinuousLinearMap.comp (rootSignalTranslation b).toContinuousLinearMap

theorem coeFn_rootShiftedDilationSignal (q : ℝ) (hq : 0 < q) (b : V) (u : Signal) :
    (rootShiftedDilationSignal q hq b u : V → ℂ) =ᵐ[vol]
      fun x => (Real.sqrt (q ^ 3) : ℂ) • u (q • x + b) := by
  have h := (coeFn_rootSignalTranslation b u).comp_tendsto
    (quasiMeasurePreserving_rootScalarDilation q hq).tendsto_ae
  filter_upwards [coeFn_rootScalarDilationL2 q hq (rootSignalTranslation b u), h] with x hx ht
  change rootSignalTranslation b u (q • x) = u (q • x + b) at ht
  change (rootScalarDilationL2 q hq (rootSignalTranslation b u)) x = _
  rw [hx, ht]

private theorem norm_negativeBesselSnapshot_rootShiftedDilationSignal_of_weight_bound
    {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (b : V) (u : Signal) {K : ℝ} (hK : 0 ≤ K)
    (hweight : ∀ᵐ ξ ∂vol, (𝓕 u : Signal) (q⁻¹ • ξ) ≠ 0 →
      annularSobolevWeight (-s) ξ ≤ K * annularSobolevWeight (-s) (q⁻¹ • ξ)) :
    ‖negativeBesselSnapshot s hs (rootShiftedDilationSignal q hq b u)‖ ≤
      K * ‖negativeBesselSnapshot s hs u‖ := by
  let τ := rootSignalTranslation b u
  let W := rootShiftedDilationSignal q hq b u
  let Z := negativeBesselSnapshot s hs u
  let Zd := rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) Z
  let a := Real.sqrt ((q⁻¹) ^ 3)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have haNorm : ‖(Real.sqrt ((q⁻¹) ^ 3) : ℂ)‖ = a :=
    Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hf : (𝓕 W : Signal) = rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 τ) :=
    fourier_rootScalarDilationL2 q hq τ
  have hq' := (quasiMeasurePreserving_rootScalarDilation q⁻¹ (inv_pos.mpr hq)).tendsto_ae
  have hτ := (ae_fourier_rootSignalTranslation b u).comp_tendsto hq'
  have hz := (represents_negativeBesselSnapshot s hs u).comp_tendsto hq'
  have hineq : ‖negativeBesselSnapshot s hs W‖ ≤ ‖K • Zd‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [represents_negativeBesselSnapshot s hs W,
      coeFn_rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) (𝓕 τ : Signal),
      coeFn_rootScalarDilationL2 q⁻¹ (inv_pos.mpr hq) Z, Lp.coeFn_smul K Zd, hτ, hz, hweight]
      with ξ hW hF hZd hsZd hT hZ hB
    change (𝓕 τ : Signal) (q⁻¹ • ξ) =
      rootTranslationFourierPhase b (0, q⁻¹ • ξ) * (𝓕 u : Signal) (q⁻¹ • ξ) at hT
    change Z (q⁻¹ • ξ) = annularSobolevWeight (-s) (q⁻¹ • ξ) •
      (𝓕 u : Signal) (q⁻¹ • ξ) at hZ
    change ‖negativeBesselSnapshot s hs W ξ‖ ≤ ‖(K • Zd) ξ‖
    have hleft : ‖negativeBesselSnapshot s hs W ξ‖ =
        annularSobolevWeight (-s) ξ * a * ‖(𝓕 u : Signal) (q⁻¹ • ξ)‖ := by
      rw [hW, hf, hF, hT]
      simp only [norm_smul, norm_mul, norm_rootTranslationFourierPhase, one_mul,
        haNorm, Real.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
      rw [mul_assoc]
    have hweighted : ‖annularSobolevWeight (-s) (q⁻¹ • ξ) • (𝓕 u : Signal) (q⁻¹ • ξ)‖ =
        annularSobolevWeight (-s) (q⁻¹ • ξ) * ‖(𝓕 u : Signal) (q⁻¹ • ξ)‖ := by
      rw [Complex.real_smul, norm_mul, Complex.norm_of_nonneg (annularSobolevWeight_pos _ _).le]
    have hright : ‖(K • Zd) ξ‖ =
        (K * annularSobolevWeight (-s) (q⁻¹ • ξ)) * a * ‖(𝓕 u : Signal) (q⁻¹ • ξ)‖ := by
      rw [hsZd, Pi.smul_apply, hZd, hZ, norm_smul, Real.norm_of_nonneg hK, norm_smul, haNorm, hweighted]
      ring
    rw [hleft, hright]
    by_cases hzero : (𝓕 u : Signal) (q⁻¹ • ξ) = 0
    · simp [hzero]
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hB hzero) ha) (norm_nonneg _)
  simpa only [Zd, Z, W, norm_smul, Real.norm_of_nonneg hK, LinearIsometry.norm_map] using hineq

private theorem coordinates_negativeBesselSnapshot (s : ℝ) (hs : 0 ≤ s)
    (u : Packet) (i : Fin 3) :
    vectorL2Coordinates vol (negativeBesselSnapshot s hs u) i =
      negativeBesselSnapshot s hs (vectorL2Coordinates vol u i) := by
  let z := negativeBesselSnapshot s hs u
  have hz : RepresentsFourierSobolev (-s) u z := represents_negativeBesselSnapshot s hs u
  have hcoords : RepresentsFourierSobolev (-s) (vectorL2Coordinates vol u i)
      (vectorL2Coordinates vol z i) := by
    filter_upwards [ae_vectorL2Coordinates vol z i, ae_fourier_vectorL2Coordinates u i, hz] with
      ξ hξ hFξ hzξ
    change vectorL2Coordinates vol z i ξ = annularSobolevWeight (-s) ξ •
      (𝓕 (vectorL2Coordinates vol u i)) ξ
    rw [hξ, hFξ]
    exact congrArg (fun v : C³ => v i) hzξ
  exact hcoords.unique (represents_negativeBesselSnapshot s hs (vectorL2Coordinates vol u i))

private theorem norm_sq_packet_eq_sum_coordinates (u : Packet) :
    ‖u‖ ^ 2 = ∑ i : Fin 3, ‖vectorL2Coordinates vol u i‖ ^ 2 := by
  rw [← (vectorL2Coordinates vol).norm_map u, PiLp.norm_sq_eq_of_L2]

private theorem norm_negativeBesselSnapshot_rootShiftedDilation_of_weight_bound
    {s q : ℝ} (hs : 0 ≤ s) (hq : 0 < q) (b : V) (u : Packet) {K : ℝ} (hK : 0 ≤ K)
    (hweight : ∀ᵐ ξ ∂vol, (𝓕 u : Packet) (q⁻¹ • ξ) ≠ 0 →
      annularSobolevWeight (-s) ξ ≤ K * annularSobolevWeight (-s) (q⁻¹ • ξ)) :
    ‖negativeBesselSnapshot s hs (rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u)‖ ≤
      K * ‖negativeBesselSnapshot s hs u‖ := by
  let U := rootShiftedDilationSignal q hq b
  change ‖negativeBesselSnapshot s hs (rootVectorSignalTransport U u)‖ ≤
    K * ‖negativeBesselSnapshot s hs u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hK (norm_nonneg _))).mp
  rw [mul_pow, norm_sq_packet_eq_sum_coordinates, norm_sq_packet_eq_sum_coordinates, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [coordinates_negativeBesselSnapshot, coordinates_negativeBesselSnapshot,
    vectorL2Coordinates_rootVectorSignalTransport, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  apply norm_negativeBesselSnapshot_rootShiftedDilationSignal_of_weight_bound hs hq b _ hK
  have hcoord := (ae_fourier_vectorL2Coordinates u i).comp_tendsto
    (quasiMeasurePreserving_rootScalarDilation q⁻¹ (inv_pos.mpr hq)).tendsto_ae
  filter_upwards [hweight, hcoord] with ξ hξ hi hne
  apply hξ
  intro hzero
  apply hne
  change (𝓕 (vectorL2Coordinates vol u i) : Signal) (q⁻¹ • ξ) = (𝓕 u : Packet) (q⁻¹ • ξ) i at hi
  rw [hi, hzero]
  rfl

/-- An arbitrary vector `L²` Fourier slice with a positive frequency
    floor satisfies the annular gain after normalized dilation and translation. -/
theorem norm_negativeBesselSnapshot_rootShiftedDilation
    {s r q : ℝ} (hs : 0 ≤ s) (hr : 0 < r) (hq : 0 < q) (b : V) (u : Packet)
    (hband : ∀ᵐ ξ ∂vol, ‖ξ‖ < r → (𝓕 u : Packet) ξ = 0) :
    ‖negativeBesselSnapshot s hs (rootVectorSignalTransport (rootShiftedDilationSignal q hq b) u)‖ ≤
      (q ^ (-s) * (1 + (r ^ 2)⁻¹) ^ (s / 2)) * ‖negativeBesselSnapshot s hs u‖ := by
  apply norm_negativeBesselSnapshot_rootShiftedDilation_of_weight_bound hs hq b u (by positivity)
  have hfloor :=
    (quasiMeasurePreserving_rootScalarDilation q⁻¹ (inv_pos.mpr hq)).tendsto_ae.eventually hband
  filter_upwards [hfloor] with ξ hξ hne
  exact annularSobolevWeight_rootDilation_le hs hr hq (le_of_not_gt fun h => hne (hξ h))

/-- At a future-minimum root, normalized dilation and translation are
    contractive in the inhomogeneous negative coordinate on every slice. -/
theorem norm_negativeBesselSnapshot_rootShiftedDilation_contraction
    {s q : ℝ} (hs : 0 ≤ s) (hq : 1 ≤ q) (b : V) (u : Packet) :
    ‖negativeBesselSnapshot s hs
        (rootVectorSignalTransport (rootShiftedDilationSignal q (zero_lt_one.trans_le hq) b) u)‖ ≤
      ‖negativeBesselSnapshot s hs u‖ := by
  have hq' := zero_lt_one.trans_le hq
  rw [← one_mul ‖negativeBesselSnapshot s hs u‖]
  apply norm_negativeBesselSnapshot_rootShiftedDilation_of_weight_bound hs hq' b u zero_le_one
  refine Eventually.of_forall fun ξ _ => ?_
  have hnorm : ‖q⁻¹ • ξ‖ ≤ ‖ξ‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hq'.le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hq)
  rw [one_mul, annularSobolevWeight, annularSobolevWeight]
  exact Real.rpow_le_rpow_of_nonpos (by positivity)
    (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)) (by linarith)

end NavierStokes
