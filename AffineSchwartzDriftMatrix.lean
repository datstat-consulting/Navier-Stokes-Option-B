import AffineSobolevDriftSkew
import AffineSobolevLocalization

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => Lp C³ 2 (volume : Measure V)
local notation "vol" => (volume : Measure V)
local notation "∂ₛ" => LineDeriv.lineDerivOp
local notation "e" => EuclideanSpace.basisFun (Fin 3) ℝ

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

private noncomputable def packetAsRealMap {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace ℂ E] [NormedSpace ℂ F]
    [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F] (A : E →L[ℂ] F) : E →L[ℝ] F :=
  A.restrictScalars ℝ

private theorem postcomp_toLp (M : C³ →L[ℂ] C³) (f : 𝓢(V, C³)) :
    M.compLpL 2 vol (f.toLp 2 vol) = (SchwartzMap.postcompCLM M f).toLp 2 vol := by
  apply Lp.ext
  filter_upwards [M.coeFn_compLpL (f.toLp 2 vol), f.coeFn_toLp 2 vol,
    (SchwartzMap.postcompCLM M f).coeFn_toLp 2 vol] with x hM hf hMf
  rw [hM, hf, hMf, SchwartzMap.postcompCLM_apply]

private theorem schwartzDriftTransport_postcomp (M : C³ →L[ℂ] C³)
    (ρ : Fin 3 → 𝓢(V, ℝ)) (f : 𝓢(V, C³)) :
    schwartzDriftTransport ρ (SchwartzMap.postcompCLM M f) =
      SchwartzMap.postcompCLM M (schwartzDriftTransport ρ f) := by
  apply SchwartzMap.ext
  intro x
  simp only [schwartzDriftTransport, SchwartzMap.sum_apply, SchwartzMap.postcompCLM_apply,
    schwartzCoefficientMul_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  let N := @packetAsRealMap C³ C³ _ _ _ _ (IsScalarTower.restrictScalars ℝ ℂ C³)
    (IsScalarTower.restrictScalars ℝ ℂ C³) M
  change (ρ i x) • fderiv ℝ (fun y => N (f y)) x (e i) =
    N ((ρ i x) • fderiv ℝ f x (e i))
  have hd : fderiv ℝ (fun y => N (f y)) x (e i) = N (fderiv ℝ f x (e i)) := by
    have h := N.hasFDerivAt.comp x (f.differentiable x).hasFDerivAt
    exact congrArg (fun L : V →L[ℝ] C³ => L (e i)) h.fderiv
  rw [hd]
  exact (N.map_smul (ρ i x) (fderiv ℝ f x (e i))).symm

set_option maxHeartbeats 5000000 in
/-- The Sobolev-coordinate transport commutes with every constant complex
    matrix, including the affine metric factors. -/
theorem physicalBesselSchwartzDrift_compLpL
    (ρ : Fin 3 → 𝓢(V, ℝ)) (M : C³ →L[ℂ] C³) (z : Packet) :
    physicalBesselSchwartzDrift 1 le_rfl ρ (M.compLpL 2 vol z) =
      M.compLpL 2 vol (physicalBesselSchwartzDrift 1 le_rfl ρ z) := by
  let T := physicalBesselSchwartzDrift 1 le_rfl ρ
  let A := (M.compLpL 2 vol).restrictScalars ℝ
  let good : Set Packet := {v | T (A v) = A (T v)}
  have hclosed : IsClosed good := isClosed_eq (T.continuous.comp A.continuous) (A.continuous.comp T.continuous)
  have hsmooth : {v : Packet | ∃ f : 𝓢(V, C³), RepresentsFourierSobolev 1 (f.toLp 2 vol) v} ⊆ good := by
    rintro v ⟨f, hf⟩
    have hfM : RepresentsFourierSobolev 1 ((SchwartzMap.postcompCLM M f).toLp 2 vol) (A v) := by
      have h := @RepresentsFourierSobolev.affineCoefficient C³ _ _ _
        (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ hf M
      rw [postcomp_toLp] at h
      exact h
    change T (A v) = A (T v)
    rw [physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ (SchwartzMap.postcompCLM M f) hfM,
      physicalBesselSchwartzDrift_apply_schwartz le_rfl ρ f hf]
    change (schwartzDriftTransport ρ (SchwartzMap.postcompCLM M f)).toLp 2 vol =
      M.compLpL 2 vol ((schwartzDriftTransport ρ f).toLp 2 vol)
    rw [postcomp_toLp, schwartzDriftTransport_postcomp]
  exact closure_minimal hsmooth hclosed (dense_fourierSobolevCoordinates_schwartz (F := C³) 1 z)

end NavierStokes
