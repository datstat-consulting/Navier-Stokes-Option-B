import RootChannelVelocity
import AffineBesselTime
import RootWeakShellMaskBound

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Signal" => Lp ℂ 2 vol
local notation "Packet" => AffinePacketVectorL2

/-- Fourier Sobolev coordinates preserve the component readouts of the
    Euclidean vector packet. -/
theorem RepresentsFourierSobolev.vectorL2Coordinates
    {s : ℝ} {u z : Packet} (h : RepresentsFourierSobolev s u z) (i : Fin 3) :
    RepresentsFourierSobolev s (vectorL2Coordinates vol u i) (vectorL2Coordinates vol z i) := by
  filter_upwards [ae_vectorL2Coordinates vol z i, ae_fourier_vectorL2Coordinates u i, h] with
    ξ hZ hFourier hz
  change NavierStokes.vectorL2Coordinates vol z i ξ = annularSobolevWeight s ξ •
    (𝓕 (NavierStokes.vectorL2Coordinates vol u i) : Signal) ξ
  rw [hZ, hFourier]
  exact congrArg (fun v : C³ => v i) hz

theorem vectorL2Coordinates_negativeBesselSnapshot_apply (s : ℝ) (hs : 0 ≤ s)
    (u : Packet) (i : Fin 3) :
    vectorL2Coordinates vol (negativeBesselSnapshot s hs u) i =
      negativeBesselSnapshot s hs (vectorL2Coordinates vol u i) :=
  ((represents_negativeBesselSnapshot s hs u).vectorL2Coordinates i).unique
    (represents_negativeBesselSnapshot s hs (vectorL2Coordinates vol u i))

/-- The square of the vector negative Sobolev norm is the sum of the
    three squared scalar negative Sobolev norms. -/
theorem norm_sq_negativeBesselSnapshot_eq_sum_coordinates (s : ℝ) (hs : 0 ≤ s)
    (u : Packet) :
    ‖negativeBesselSnapshot s hs u‖ ^ 2 =
      ∑ i : Fin 3, ‖negativeBesselSnapshot s hs (vectorL2Coordinates vol u i)‖ ^ 2 := by
  rw [← (vectorL2Coordinates vol).norm_map (negativeBesselSnapshot s hs u), PiLp.norm_sq_eq_of_L2]
  simp only [vectorL2Coordinates_negativeBesselSnapshot_apply]

/-- A fixed annular collar gives a ratio bound for its inhomogeneous
    negative Sobolev weight at every shell scale. -/
theorem annularSobolevWeight_neg_bounds_of_rootShell
    {s ρ R scale : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hR : ρ ≤ R) (hScale : 0 ≤ scale)
    {ξ : V} (hlo : ρ * scale ≤ ‖ξ‖) (hhi : ‖ξ‖ ≤ R * scale) :
    let d := (1 + (ρ * scale) ^ 2) ^ (-s / 2)
    annularSobolevWeight (-s) ξ ≤ d ∧ d ≤ (R / ρ) ^ s * annularSobolevWeight (-s) ξ := by
  intro d
  let k := R / ρ
  have hk : 1 ≤ k := (le_div_iff₀ hρ).mpr (by simpa only [one_mul] using hR)
  have hk₀ : 0 < k := zero_lt_one.trans_le hk
  have hkScale : k * (ρ * scale) = R * scale := by
    rw [← mul_assoc]
    exact congrArg (fun v : ℝ => v * scale) (div_mul_cancel₀ R hρ.ne')
  have hSmall : 1 + (ρ * scale) ^ 2 ≤ 1 + ‖ξ‖ ^ 2 :=
    add_le_add le_rfl (pow_le_pow_left₀ (mul_nonneg hρ.le hScale) hlo 2)
  have hLarge : 1 + ‖ξ‖ ^ 2 ≤ k ^ 2 * (1 + (ρ * scale) ^ 2) := by
    calc
      _ ≤ k ^ 2 + (k * (ρ * scale)) ^ 2 :=
        add_le_add (one_le_pow₀ hk) (pow_le_pow_left₀ (norm_nonneg ξ) (hkScale.symm ▸ hhi) 2)
      _ = _ := by ring
  have hs₀ : -s / 2 ≤ 0 := by linarith
  refine ⟨Real.rpow_le_rpow_of_nonpos (by positivity) hSmall hs₀, ?_⟩
  have hPow : (k ^ 2 * (1 + (ρ * scale) ^ 2)) ^ (-s / 2) = k ^ (-s) * d := by
    rw [Real.mul_rpow (sq_nonneg k) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hk₀.le,
      show ((2 : ℕ) : ℝ) * (-s / 2) = -s by push_cast; ring]
  have hNeg := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1 + ‖ξ‖ ^ 2) hLarge hs₀
  have h := mul_le_mul_of_nonneg_left hNeg (Real.rpow_nonneg hk₀.le s)
  rw [hPow, ← mul_assoc, ← Real.rpow_add hk₀, add_neg_cancel, Real.rpow_zero, one_mul] at h
  exact h

set_option maxHeartbeats 850000 in
/-- The three scalar estimates give the same weak norm bound for the
    actual vector mask, with one constant across the active shells. -/
theorem norm_negativeBessel_finiteRootVelocity_le_of_shellWeights
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z)
    {s C : ℝ} (hs : 0 ≤ s) (hC : 0 ≤ C) (d : ι → ℝ) (hd : ∀ j ∈ I, 0 ≤ d j)
    (hHigh : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → annularSobolevWeight (-s) ξ ≤ d j)
    (hLow : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → d j ≤ C * annularSobolevWeight (-s) ξ)
    (u : Packet) :
    ‖negativeBesselSnapshot s hs (finiteRootVelocity I p hp hb ψ hψ a ha hab u)‖ ≤
      C * ‖negativeBesselSnapshot s hs u‖ := by
  let coords := vectorL2Coordinates (I := Fin 3) (𝕜 := ℂ) vol
  let W := finiteRootVelocity I p hp hb ψ hψ a ha hab u
  let w (i : Fin 3) := finiteRootChannel I p hp hb ψ hψ a ha hab (coords u i)
  have hW (i : Fin 3) : coords W i = w i := by
    change (coords (coords.symm (WithLp.toLp 2 w))) i = w i
    rw [LinearIsometryEquiv.apply_symm_apply]
  change ‖negativeBesselSnapshot s hs W‖ ≤ C * ‖negativeBesselSnapshot s hs u‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq_negativeBesselSnapshot_eq_sum_coordinates s hs W, mul_pow,
    norm_sq_negativeBesselSnapshot_eq_sum_coordinates s hs u, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  change ‖negativeBesselSnapshot s hs (coords W i)‖ ^ 2 ≤ C ^ 2 * ‖negativeBesselSnapshot s hs (coords u i)‖ ^ 2
  rw [hW i, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _)
    (norm_negativeBessel_finiteRootChannel_le_of_shellWeights I p hp hb hpartition ψ hψ a ha hab
      ha₀ hs hC d hd hHigh hLow (coords u i)) 2

/-- For fixed inner and outer annular collar radii, the vector weak mask
    bound depends on their ratio and the Sobolev order. -/
theorem norm_negativeBessel_finiteRootVelocity_le_of_fixedCollar
    {ι : Type*} (I : Finset ι) (p : ι → V → ℝ)
    (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (hpartition : ∀ ξ, ∑ j ∈ I, p j ξ ^ 2 ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (a : ι → V × V → ℝ) (ha : ∀ j, Measurable (a j)) (hab : ∀ j z, |a j z| ≤ 1)
    (ha₀ : ∀ j z, 0 ≤ a j z)
    {s ρ R : ℝ} (hs : 0 ≤ s) (hρ : 0 < ρ) (hR : ρ ≤ R)
    (scale : ι → ℝ) (hScale : ∀ j ∈ I, 0 ≤ scale j)
    (hCollar : ∀ j ∈ I, ∀ ξ, p j ξ ≠ 0 → ρ * scale j ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ R * scale j)
    (u : Packet) :
    ‖negativeBesselSnapshot s hs (finiteRootVelocity I p hp hb ψ hψ a ha hab u)‖ ≤
      (R / ρ) ^ s * ‖negativeBesselSnapshot s hs u‖ := by
  let d (j : ι) := (1 + (ρ * scale j) ^ 2) ^ (-s / 2)
  have hC : 0 ≤ (R / ρ) ^ s := Real.rpow_nonneg (div_nonneg (hρ.le.trans hR) hρ.le) _
  have hd (j : ι) (_ : j ∈ I) : 0 ≤ d j := by dsimp only [d]; positivity
  have hWeight (j : ι) (hj : j ∈ I) (ξ : V) (hξ : p j ξ ≠ 0) :
      annularSobolevWeight (-s) ξ ≤ d j ∧ d j ≤ (R / ρ) ^ s * annularSobolevWeight (-s) ξ :=
    annularSobolevWeight_neg_bounds_of_rootShell hs hρ hR (hScale j hj)
      (hCollar j hj ξ hξ).1 (hCollar j hj ξ hξ).2
  exact norm_negativeBessel_finiteRootVelocity_le_of_shellWeights I p hp hb hpartition ψ hψ a ha hab
    ha₀ hs hC d hd (fun j hj ξ hξ => (hWeight j hj ξ hξ).1)
    (fun j hj ξ hξ => (hWeight j hj ξ hξ).2) u

end NavierStokes
