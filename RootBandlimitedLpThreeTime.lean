import RootBandlimitedLpSix
import RootTerminalVelocityInterpolation

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "LpThree" => Lp C³ 3 vol

local instance : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance : Fact (1 ≤ (6 : ℝ≥0∞)) := ⟨by norm_num⟩
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

private theorem lp_coeFn_sub_ae_eq
    {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] {μ : Measure X} {p q : ℝ≥0∞}
    {u v : Lp E p μ} {u' v' : Lp E q μ}
    (hu : (u : X → E) =ᵐ[μ] (u' : X → E)) (hv : (v : X → E) =ᵐ[μ] (v' : X → E)) :
    ((u - v : Lp E p μ) : X → E) =ᵐ[μ] ((u' - v' : Lp E q μ) : X → E) := by
  filter_upwards [hu, hv, Lp.coeFn_sub u v, Lp.coeFn_sub u' v'] with x hux hvx hsub hsub'
  rw [hsub, hsub']
  exact congrArg₂ (· - ·) hux hvx

set_option maxHeartbeats 900000 in
/-- Interpolating the compact-band `L²` and `L⁶` readouts gives a
    continuous `L³` representative of the same snapshot. -/
theorem exists_continuous_packetFourierBand_toLpThree {K : Set V} (hK : IsCompact K) :
    ∃ A₃ : packetFourierBand K → LpThree, Continuous A₃ ∧
      ∀ u : packetFourierBand K, (A₃ u : V → C³) =ᵐ[vol] ((u : Packet) : V → C³) := by
  obtain ⟨M, hM, A₆, h₆norm, h₆rep, _⟩ := exists_packetFourierBand_toLpSix hK
  let h₆ (u : packetFourierBand K) : MemLp ((u : Packet) : V → C³) 6 vol :=
    (Lp.memLp (A₆ u)).ae_eq (h₆rep u)
  let h₃ (u : packetFourierBand K) : MemLp ((u : Packet) : V → C³) 3 vol :=
    (exists_memLp_three_norm_sq_le_of_two_six (Lp.memLp (u : Packet)) (h₆ u)).choose
  let A₃ (u : packetFourierBand K) : LpThree := (h₃ u).toLp ((u : Packet) : V → C³)
  have hrep₃ (u : packetFourierBand K) : (A₃ u : V → C³) =ᵐ[vol] ((u : Packet) : V → C³) :=
    (h₃ u).coeFn_toLp
  have hLip : LipschitzWith (⟨Real.sqrt M, Real.sqrt_nonneg _⟩ : ℝ≥0) A₃ := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    have h₂₃ := lp_coeFn_sub_ae_eq (hrep₃ u).symm (hrep₃ v).symm
    have h₃₆ := lp_coeFn_sub_ae_eq ((hrep₃ u).trans (h₆rep u).symm) ((hrep₃ v).trans (h₆rep v).symm)
    have hdiff := norm_lp_three_sq_le_of_ae_same_slice
      ((u : Packet) - (v : Packet)) (A₃ u - A₃ v) (A₆ u - A₆ v) h₂₃ h₃₆
    have h₆diff : ‖A₆ u - A₆ v‖ ≤ M * ‖u - v‖ := by
      rw [← map_sub]
      exact h₆norm (u - v)
    rw [dist_eq_norm, Subtype.dist_eq, dist_eq_norm]
    change ‖A₃ u - A₃ v‖ ≤ Real.sqrt M * ‖u - v‖
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hM]
    have h := hdiff.trans (mul_le_mul_of_nonneg_left h₆diff (norm_nonneg _))
    change ‖A₃ u - A₃ v‖ ^ 2 ≤ ‖u - v‖ * (M * ‖u - v‖) at h
    exact h.trans_eq (by ring)
  exact ⟨A₃, hLip.continuous, hrep₃⟩

/-- The compact Fourier band turns ambient time measurability into
    measurability of the `L³` slices of the same path. -/
theorem exists_aestronglyMeasurable_lpThree_of_ae_band
    {T : Type*} [MeasurableSpace T] {μ : Measure T} {K : Set V} (hK : IsCompact K)
    (u : T → Packet) (hu : AEStronglyMeasurable u μ)
    (hband : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K) :
    ∃ w : T → LpThree, AEStronglyMeasurable w μ ∧
      ∀ᵐ t ∂μ, (w t : V → C³) =ᵐ[vol] (u t : V → C³) := by
  obtain ⟨A₃, hcontinuous, hrep⟩ := exists_continuous_packetFourierBand_toLpThree hK
  let M := packetFourierBand K
  letI : CompleteSpace M := packetFourierBand_completeSpace hK.isClosed.measurableSet
  let P := M.starProjection
  let v (t : T) : M := ⟨P (u t), M.starProjection_apply_mem (u t)⟩
  have hv : AEStronglyMeasurable v μ :=
    (P.continuous.subtype_mk (fun x => M.starProjection_apply_mem x)).comp_aestronglyMeasurable hu
  refine ⟨fun t => A₃ (v t), hcontinuous.comp_aestronglyMeasurable hv, ?_⟩
  filter_upwards [hband] with t ht
  have hp : (v t : Packet) = u t := (Submodule.starProjection_eq_self_iff).2 ht
  exact hp ▸ hrep (v t)

end NavierStokes
