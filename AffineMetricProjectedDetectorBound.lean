import AffineMetricOrderZeroDetectorBound

open MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- A contractive Fourier projection removes its norm from the uniform
    detector constant. -/
theorem affineMetricOrderZeroLeakageDetector_contractive_uniform_bound {ι : Type*} {J : Set ℝ}
    {G₀ S₀ T₀ Z : ℝ} (hG₀ : 0 ≤ G₀) (hS₀ : 0 ≤ S₀) (hT₀ : 0 ≤ T₀) (hZ : 0 ≤ Z)
    (P : Packet →L[ℝ] Packet) (hP : ‖P‖ ≤ 1)
    (G S T : ℝ → Packet →L[ℝ] Packet) (w : ι → ℝ → Packet)
    (hG : ∀ t ∈ J, ‖G t‖ ≤ G₀) (hS : ∀ t ∈ J, ‖S t‖ ≤ S₀)
    (hT : ∀ t ∈ J, ‖T t‖ ≤ T₀) (hw : ∀ i t, t ∈ J → ‖w i t‖ ≤ Z) :
    ∀ i t, t ∈ J → ‖affineMetricOrderZeroLeakageDetector P G S T w i t‖ ≤
      ((S₀ + T₀) * (1 + G₀)) * Z := by
  intro i t ht
  have hbase := affineMetricOrderZeroLeakageDetector_uniform_bound hG₀ hS₀ hT₀ hZ P G S T w hG hS hT hw i t ht
  have hp : G₀ * ‖P‖ ≤ G₀ := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hP hG₀
  have hc : (S₀ + T₀) * (1 + G₀ * ‖P‖) ≤ (S₀ + T₀) * (1 + G₀) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact hbase.trans (mul_le_mul_of_nonneg_right hc hZ)

end NavierStokes
