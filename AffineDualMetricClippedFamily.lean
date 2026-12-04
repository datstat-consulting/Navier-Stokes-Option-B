import AffineDualMetricUniformDecay

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

noncomputable local instance : NormedSpace ℝ MatrixMap := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ MatrixMap := IsScalarTower.restrictScalars ℝ ℂ MatrixMap
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
/-- Backward adjoints with different terminal times extend continuously to
    one common interval, with one test-independent ordinary norm bound. -/
theorem affineDualMetric_clipped_family_uniform_bound
    {ι : Type*} {a b κ E : ℝ} (hκ : 0 ≤ κ) (hE : 0 ≤ E)
    (F : ℝ → Space ≃L[ℝ] Space) (τ : ι → ℝ) (z : ι → ℝ → Packet) (φ : ι → Packet)
    (hτ : ∀ i, τ i ∈ Icc a b) (hφ : ∀ i, ‖φ i‖ ≤ 1)
    (hframe : ∀ t ∈ Icc a b, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E)
    (hz : ∀ i, ContinuousOn (z i) (Icc a (τ i)))
    (hdecay : ∀ i t, t ∈ Icc a (τ i) → ‖affineFramePacketDualMetric (F t) (z i t)‖ ≤
      Real.exp (-κ * (τ i - t)) * ‖affineFramePacketDualMetric (F (τ i)) (φ i)‖) :
    let Z := 1 + ((‖complexAffineOperator‖ * ‖spatialTranspose‖) * E) ^ 2
    0 < Z ∧
      (∀ i, ContinuousOn (fun t => z i (min t (τ i))) (Icc a b)) ∧
      ∀ i t, t ∈ Icc a b → ‖z i (min t (τ i))‖ ≤ Z := by
  intro Z
  have hZ : 0 < Z := by dsimp only [Z]; positivity
  refine ⟨hZ, ?_, ?_⟩
  · intro i
    apply (hz i).comp (continuous_id.min continuous_const).continuousOn
    intro t ht
    exact ⟨le_min ht.1 (hτ i).1, min_le_right _ _⟩
  · intro i t ht
    have hlocal : ∀ q ∈ Icc a (τ i), q ∈ Icc a b :=
      fun q hq => ⟨hq.1, hq.2.trans (hτ i).2⟩
    obtain ⟨_, hn⟩ := affineDualMetric_decay_norm_uniform hE F (z i) (φ i) (hφ i)
      ⟨(hτ i).1, le_rfl⟩ (fun q hq => hframe q (hlocal q hq)) (hdecay i)
    have hq : min t (τ i) ∈ Icc a (τ i) := ⟨le_min ht.1 (hτ i).1, min_le_right _ _⟩
    have harg : -κ * (τ i - min t (τ i)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sub_nonneg.mpr hq.2)
    have hexp : Real.exp (-κ * (τ i - min t (τ i))) ≤ 1 := Real.exp_le_one_iff.mpr harg
    calc
      ‖z i (min t (τ i))‖ ≤ Z * Real.exp (-κ * (τ i - min t (τ i))) := by
        simpa only [Z] using hn _ hq
      _ ≤ Z * 1 := mul_le_mul_of_nonneg_left hexp hZ.le
      _ = Z := mul_one Z

end NavierStokes
