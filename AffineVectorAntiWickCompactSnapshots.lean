import AffineAntiWickCompactSnapshots
import VectorBesselAntiWick

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Signal" => Lp ℂ 2 (volume : Measure V)
local notation "Packet" => Lp C³ 2 (volume : Measure V)

/-- The fixed-stage compactness result applies componentwise to velocity
    packets, with one input energy bound and one affine frame bound. -/
theorem isCompact_closure_vectorAffineExpandingAntiWick {ι : Type*}
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (A : ι → V ≃L[ℝ] V) (m : ℕ) (u : ι → Packet) {B C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ B)
    (hA : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C)
    (hAi : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ C) :
    IsCompact (closure (range fun i =>
      vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i))) := by
  let coordinate (i : ι) (k : Fin 3) : Signal := (vectorL2Coordinates volume (u i)) k
  let output (i : ι) (k : Fin 3) : Signal :=
    shortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
      (measurable_affineExpandingAntiWickMask (A i) m)
      (abs_affineExpandingAntiWickMask_le (A i) m) (coordinate i k)
  have hcoordinate (k : Fin 3) (i : ι) : ‖coordinate i k‖ ≤ B := by
    calc
      ‖coordinate i k‖ ≤ ‖vectorL2Coordinates volume (u i)‖ := PiLp.norm_apply_le _ _
      _ = ‖u i‖ := (vectorL2Coordinates volume).norm_map _
      _ ≤ B := hu i
  have hcompact (k : Fin 3) : IsCompact (closure (range fun i => output i k)) :=
    isCompact_closure_affineExpandingAntiWick ψ hψ A m (fun i => coordinate i k)
      hC (hcoordinate k) hA hAi
  let assemble (f : Fin 3 → Signal) : Packet :=
    (vectorL2Coordinates volume).symm ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)).symm f)
  have hassemble : Continuous assemble := (vectorL2Coordinates volume).symm.continuous.comp
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin 3 => Signal)).symm.continuous
  apply ((isCompact_pi_infinite hcompact).image hassemble).closure_of_subset
  rintro _ ⟨i, rfl⟩
  refine ⟨fun k => output i k, (fun k => subset_closure (mem_range_self i)), ?_⟩
  apply (vectorL2Coordinates volume).injective
  apply WithLp.ofLp_injective 2
  funext k
  change (vectorL2Coordinates volume (assemble (fun k => output i k))) k =
    (vectorL2Coordinates volume
      (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i))) k
  change (vectorL2Coordinates volume ((vectorL2Coordinates volume).symm
    (WithLp.toLp 2 (fun k => output i k)))) k =
    (vectorL2Coordinates volume ((vectorL2Coordinates volume).symm
      (WithLp.toLp 2 (fun k => output i k)))) k
  rfl

/-- Any fixed bounded output projection preserves this compactness. -/
theorem isCompact_closure_projectedVectorAffineExpandingAntiWick {ι : Type*}
    (ψ : 𝓢(V, ℂ)) (hψ : (∫⁻ y : V, ‖ψ y‖ₑ ^ (2 : ℕ)) = 1)
    (A : ι → V ≃L[ℝ] V) (m : ℕ) (u : ι → Packet) (P : Packet →L[ℝ] Packet) {B C : ℝ}
    (hC : 0 ≤ C) (hu : ∀ i, ‖u i‖ ≤ B)
    (hA : ∀ i, ‖(A i).toContinuousLinearMap‖ ≤ C)
    (hAi : ∀ i, ‖(A i).symm.toContinuousLinearMap‖ ≤ C) :
    IsCompact (closure (range fun i => P
      (vectorShortTimeAntiWick ψ hψ (affineExpandingAntiWickMask (A i) m)
        (measurable_affineExpandingAntiWickMask (A i) m)
        (abs_affineExpandingAntiWickMask_le (A i) m) (u i)))) := by
  apply ((isCompact_closure_vectorAffineExpandingAntiWick ψ hψ A m u hC hu hA hAi).image P.continuous).closure_of_subset
  rintro _ ⟨i, rfl⟩
  exact ⟨_, subset_closure (mem_range_self i), rfl⟩

end NavierStokes
