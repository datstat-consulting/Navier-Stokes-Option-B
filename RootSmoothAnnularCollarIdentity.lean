import AffineAnnularPacketDensity
import AffineBandDiffusionCancellation
import AffineBandDriftLeakage
import AnnularProjection

open Filter MeasureTheory
open scoped ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "Field" => 𝓢(V, C³)

local instance : IsScalarTower ℝ ℂ C³ := IsScalarTower.restrictScalars ℝ ℂ C³
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The derivative of the complementary cutoff uses the same fixed
    multiplier as the complementary velocity. -/
theorem hasDerivWithinAt_sub_affineAnnularVelocity
    (p : 𝓢(V, ℂ)) {w : ℝ → Packet} {d : Packet} {J : Set ℝ} {t : ℝ}
    (hw : HasDerivWithinAt w d J t) :
    HasDerivWithinAt (fun r => w r - affineAnnularVelocity p (w r))
      (d - affineAnnularVelocity p d) J t := by
  let P := affineAnnularVelocityRealCLM p
  exact hw.sub (P.hasFDerivAt.comp_hasDerivWithinAt t hw)

/-- A constant stretching matrix commutes with the scalar annular cutoff. -/
theorem compLpL_affineAnnularVelocity
    (p : 𝓢(V, ℂ)) (M : C³ →L[ℂ] C³) (w : Packet) :
    M.compLpL 2 vol (affineAnnularVelocity p w) =
      affineAnnularVelocity p (M.compLpL 2 vol w) := by
  let z : Packet := 𝓕 w
  have hP (u : Packet) : (𝓕 (affineAnnularVelocity p u) : Packet) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (M.compLpL 2 vol (affineAnnularVelocity p w)) : Packet) =
    𝓕 (affineAnnularVelocity p (M.compLpL 2 vol w))
  rw [fourier_compLpL, hP, hP, fourier_compLpL]
  apply Lp.ext
  filter_upwards [M.coeFn_compLpL (schwartzCutoffL2 p z), coeFn_schwartzCutoffL2 p z,
    coeFn_schwartzCutoffL2 p (M.compLpL 2 vol z), M.coeFn_compLpL z] with ξ h₁ h₂ h₃ h₄
  change (M.compLpL 2 vol (schwartzCutoffL2 p z)) ξ = (schwartzCutoffL2 p (M.compLpL 2 vol z)) ξ
  rw [h₁, h₂, h₃, h₄, map_smul]

/-- The fixed scalar cutoff commutes with metric diffusion on the
    physical domain of the order-two coordinate. -/
theorem affinePhysicalMetricDiffusion_annularVelocity
    (p : 𝓢(V, ℂ)) (A : V ≃L[ℝ] V) {w z₂ : Packet}
    (hz₂ : RepresentsFourierSobolev 2 w z₂) :
    affinePhysicalMetricDiffusion A (schwartzCutoffL2 p z₂) =
      affineAnnularVelocity p (affinePhysicalMetricDiffusion A z₂) := by
  let d := affinePhysicalMetricDiffusion A z₂
  let P (u : Packet) := affineAnnularVelocity p u
  have hP (u : Packet) : (𝓕 (P u) : Packet) = schwartzCutoffL2 p (𝓕 u) :=
    (Lp.fourierTransformₗᵢ V C³).apply_symm_apply _
  have hpz : RepresentsFourierSobolev 2 (P w) (schwartzCutoffL2 p z₂) :=
    @RepresentsFourierSobolev.affineAnnularVelocity C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ hz₂ p
  apply (Lp.fourierTransformₗᵢ V C³).injective
  change (𝓕 (affinePhysicalMetricDiffusion A (schwartzCutoffL2 p z₂)) : Packet) = 𝓕 (P d)
  rw [hP]
  apply Lp.ext
  filter_upwards [ae_fourier_physicalMetricDiffusion A (P w) _ hpz,
    ae_fourier_physicalMetricDiffusion A w z₂ hz₂, coeFn_schwartzCutoffL2 p (𝓕 d : Packet),
    coeFn_schwartzCutoffL2 p (𝓕 w : Packet)] with ξ h₁ hd hPd hPw
  change (𝓕 (affinePhysicalMetricDiffusion A (schwartzCutoffL2 p z₂)) : Packet) ξ =
    schwartzCutoffL2 p (𝓕 d : Packet) ξ
  rw [h₁, hP, hPw, hPd, hd]
  exact smul_comm _ _ _

private theorem representsFourierSobolev_sub_annularVelocity
    {s : ℝ} {w z : Packet} (hz : RepresentsFourierSobolev s w z) (p : 𝓢(V, ℂ)) :
    RepresentsFourierSobolev s (w - affineAnnularVelocity p w) (z - schwartzCutoffL2 p z) := by
  let F := Lp.fourierTransformₗᵢ V C³
  let P := affineAnnularVelocity (F := C³) p
  have hpz : RepresentsFourierSobolev s (P w) (schwartzCutoffL2 p z) :=
    @RepresentsFourierSobolev.affineAnnularVelocity C³ _ _ _
      (IsScalarTower.restrictScalars ℝ ℂ C³) _ _ _ hz p
  change ∀ᵐ ξ ∂vol, (z - schwartzCutoffL2 p z) ξ = annularSobolevWeight s ξ • F (w - P w) ξ
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub z (schwartzCutoffL2 p z), Lp.coeFn_sub (F w) (F (P w)),
    hz, hpz] with ξ hSub hFourier hW hP
  change (z - schwartzCutoffL2 p z) ξ = z ξ - schwartzCutoffL2 p z ξ at hSub
  change (F w - F (P w)) ξ = F w ξ - F (P w) ξ at hFourier
  rw [hSub, hFourier, hW, hP]
  exact (smul_sub (annularSobolevWeight s ξ) (F w ξ) (F (P w) ξ)).symm

set_option maxHeartbeats 1400000 in
/-- The exact smooth-symbol E¹⁰ equation on a slice. Time derivative,
    constant stretching and metric diffusion commute with the cutoff.
    The affine complementary commutator differentiates the symbol in
    the direction of the transpose transport matrix with positive sign.
    The nonaffine drift and transition terms retain their signed form. -/
theorem rootSmoothAnnularCollar_identity
    (p : 𝓢(V, ℂ)) (B : V →L[ℝ] V) (M : C³ →L[ℂ] C³) (A : V ≃L[ℝ] V) (ν : ℝ)
    (ρ : Fin 3 → 𝓢(V, ℝ))
    {w : ℝ → Packet} {t : ℝ} {J : Set ℝ} {d z₁ z₂ : Packet}
    (hw : HasDerivWithinAt w d J t)
    (h₁ : RepresentsFourierSobolev 1 (w t) z₁) (h₂ : RepresentsFourierSobolev 2 (w t) z₂)
    (f : Field) (hf : f.toLp 2 vol = w t) :
    let P := affineAnnularVelocityRealCLM p
    let C := w t - P (w t)
    let c₁ := z₁ - schwartzCutoffL2 p z₁
    let c₂ := z₂ - schwartzCutoffL2 p z₂
    let T (g : Field) := (schwartzAffineLinearTransport B g).toLp 2 vol
    let N := physicalBesselSchwartzDrift 1 le_rfl ρ
    let DW := d + T f + M.compLpL 2 vol (w t) + N z₁ - ν • affinePhysicalMetricDiffusion A z₂
    let DC := (d - P d) + T (f - schwartzAnnularCutoff p f) +
      M.compLpL 2 vol C + N c₁ - ν • affinePhysicalMetricDiffusion A c₂
    let comm := affineAnnularVelocity (schwartzAffineAnnularTransportSymbol B p) (w t)
    let nonaffine := N c₁ - (N z₁ - P (N z₁))
    HasDerivWithinAt (fun r => w r - P (w r)) (d - P d) J t ∧
    RepresentsFourierSobolev 1 C c₁ ∧ RepresentsFourierSobolev 2 C c₂ ∧
    P DC = P comm + P nonaffine + (P DW - P (P DW)) := by
  intro P C c₁ c₂ T N DW DC comm nonaffine
  refine ⟨hasDerivWithinAt_sub_affineAnnularVelocity p hw,
    representsFourierSobolev_sub_annularVelocity h₁ p,
    representsFourierSobolev_sub_annularVelocity h₂ p, ?_⟩
  let toPacket : Field →L[ℝ] Packet := SchwartzMap.toLpCLM ℝ C³ 2 vol
  have hT : T (f - schwartzAnnularCutoff p f) - (T f - P (T f)) = comm := by
    have h := schwartzAffineLinearTransport_annularCollar_toLp B p f
    change toPacket (schwartzAffineLinearTransport B (f - schwartzAnnularCutoff p f) -
      (schwartzAffineLinearTransport B f - schwartzAnnularCutoff p (schwartzAffineLinearTransport B f))) =
        affineAnnularVelocity (schwartzAffineAnnularTransportSymbol B p) (f.toLp 2 vol) at h
    rw [map_sub, map_sub, hf] at h
    change T (f - schwartzAnnularCutoff p f) -
        (T f - (schwartzAnnularCutoff p (schwartzAffineLinearTransport B f)).toLp 2 vol) = comm at h
    rw [schwartzAnnularCutoff_toLp] at h
    exact h
  have hM : M.compLpL 2 vol C = M.compLpL 2 vol (w t) - P (M.compLpL 2 vol (w t)) := by
    dsimp only [C, P]
    rw [map_sub, affineAnnularVelocityRealCLM_apply, compLpL_affineAnnularVelocity]
    rfl
  have hD : affinePhysicalMetricDiffusion A c₂ =
      affinePhysicalMetricDiffusion A z₂ - P (affinePhysicalMetricDiffusion A z₂) := by
    dsimp only [c₂]
    rw [map_sub, affinePhysicalMetricDiffusion_annularVelocity p A h₂]
    rfl
  have hDC : DC = comm + nonaffine + (DW - P DW) := by
    have hT' : T (f - schwartzAnnularCutoff p f) = comm + (T f - P (T f)) := eq_add_of_sub_eq hT
    dsimp only [DC, DW, nonaffine]
    simp only [hT', hM, hD, map_sub, map_add, map_smul, smul_sub]
    abel
  simp only [hDC, map_add, map_sub]

end NavierStokes
