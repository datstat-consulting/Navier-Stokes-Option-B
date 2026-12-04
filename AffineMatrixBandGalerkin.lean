import AffineMatrixProjection
import HilbertSubspaceBandProjection

open Filter MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NavierStokes

set_option synthInstance.maxHeartbeats 400000

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "MatrixMap" => (C³ →L[ℂ] C³)

local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet
noncomputable local instance : InnerProductSpace ℝ Packet := InnerProductSpace.complexToReal
noncomputable local instance : Inner ℝ Packet :=
  (InnerProductSpace.complexToReal : InnerProductSpace ℝ Packet).toInner

/-- Extend a finite matrix-invariant band section by the identity on the
    orthogonal complement of the full band. -/
noncomputable def affineMatrixBandProjection (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (n : ℕ) : Packet →L[ℝ] Packet :=
  hilbertSubspaceBandProjection W (affineMatrixSection f n)

theorem affineMatrixBandProjection_norm_le (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (n : ℕ) : ‖affineMatrixBandProjection W f n‖ ≤ 3 :=
  hilbertSubspaceBandProjection_norm_le W (affineMatrixSection f n)

theorem affineMatrixBandProjection_adjoint (W : Submodule ℝ Packet) [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (n : ℕ) :
    (affineMatrixBandProjection W f n).adjoint = affineMatrixBandProjection W f n :=
  hilbertSubspaceBandProjection_adjoint W (affineMatrixSection f n)

theorem affineMatrixBandProjection_on_band {W : Submodule ℝ Packet} [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (n : ℕ) {u : Packet} (hu : u ∈ W) :
    affineMatrixBandProjection W f n u = (affineMatrixSection f n).starProjection u :=
  hilbertSubspaceBandProjection_on_band W (affineMatrixSection f n) hu

theorem affineMatrixBandProjection_idempotent {W : Submodule ℝ Packet} [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (hle : ∀ n, affineMatrixSection f n ≤ W) (n : ℕ) (u : Packet) :
    affineMatrixBandProjection W f n (affineMatrixBandProjection W f n u) =
      affineMatrixBandProjection W f n u :=
  hilbertSubspaceBandProjection_idempotent W (affineMatrixSection f n) (hle n) u

/-- Matrix-invariant finite sections still converge strongly as their
    registered packets exhaust a dense sequence in the band. -/
theorem tendsto_affineMatrixBandProjection {W : Submodule ℝ Packet} [W.HasOrthogonalProjection]
    (f : ℕ → Packet) (hle : ∀ n, affineMatrixSection f n ≤ W)
    (hdense : ∀ y ∈ W, ∀ ε > (0 : ℝ), ∃ i, ‖y - f i‖ < ε) (u : Packet) :
    Tendsto (fun n => affineMatrixBandProjection W f n u) atTop (𝓝 u) := by
  let y := W.starProjection u
  have hy : y ∈ W := W.starProjection_apply_mem u
  have hlim : Tendsto (fun n => (affineMatrixSection f n).starProjection y) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨i, hi⟩ := hdense y hy (ε / 3) (by positivity)
    filter_upwards [eventually_ge_atTop (i + 1)] with n hn
    have hin : i < n := by omega
    let P := (affineMatrixSection f n).starProjection
    have hfix : P (f i) = f i := (Submodule.starProjection_eq_self_iff).2 (mem_affineMatrixSection f hin)
    have heq : y - P y = (y - f i) - P (y - f i) := by rw [map_sub, hfix]; abel
    have hbound : ‖y - P y‖ ≤ 2 * ‖y - f i‖ := by
      rw [heq]
      calc
        _ ≤ ‖y - f i‖ + ‖P (y - f i)‖ := norm_sub_le _ _
        _ ≤ ‖y - f i‖ + ‖y - f i‖ :=
          add_le_add le_rfl ((affineMatrixSection f n).norm_starProjection_apply_le _)
        _ = _ := by ring
    rw [dist_eq_norm, norm_sub_rev]
    linarith only [hbound, hi, hε]
  have hPL (n : ℕ) : (affineMatrixSection f n).starProjection y =
      (affineMatrixSection f n).starProjection u := by
    exact congrArg (fun T : Packet →L[ℝ] Packet => T u)
      (Submodule.starProjection_comp_starProjection_of_le (hle n))
  have hyu : y + (u - y) = u := by abel
  simpa only [hPL, hyu, affineMatrixBandProjection, hilbertSubspaceBandProjection_apply, y] using hlim.add_const (u - y)

end NavierStokes
