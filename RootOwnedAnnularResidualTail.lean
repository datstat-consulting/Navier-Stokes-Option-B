import RootOwnedSignedResidualLimit
import RootResidualShellOccupation
import RootChartDepth

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "Packet" => AffinePacketVectorL2

/-- Terminal depths can be chosen so that every later vertex is beyond
    the required relative shell, even when the source scales fluctuate. -/
theorem exists_root_terminal_depths_above_shells {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop)
    (hpositive : ∀ n, 0 < scale n) (R : ℝ) (root stage shell : ℕ → ℕ) :
    ∃ terminal : ℕ → ℕ, StrictMono terminal ∧ (∀ k, root k ≤ terminal k) ∧
      (∀ k, stage k ≤ terminal k) ∧ Tendsto (fun k => scale (terminal k) / scale (root k)) atTop atTop ∧
      ∀ k j, terminal k ≤ j → R ^ (shell k) * scale (root k) ≤ scale j := by
  choose start hStart using fun k => tendsto_atTop_atTop.mp hscale (R ^ (shell k) * scale (root k))
  obtain ⟨terminal, hMono, hRoot, hStage, hRatio⟩ :=
    exists_root_terminal_depths hscale hpositive root (fun k => max (stage k) (start k))
  exact ⟨terminal, hMono, hRoot, fun k => (le_max_left _ _).trans (hStage k), hRatio,
    fun k j hj => hStart k j ((le_max_right _ _).trans ((hStage k).trans hj))⟩

set_option maxHeartbeats 1550000 in
/-- On the same physical strip as the signed ledger, the sum of the
    omitted high-shell forces vanishes in the mixed weak norm. Each
    summand is the pullback of its own child on its owned window. -/
theorem tendsto_eLpNorm_ownedAnnularForce_highShellTail
    {K : Set V} (hK : IsCompact K) {s r T L F E R a b : ℝ} (hs : 0 < s) (hr : 0 < r)
    (hFloor : ∀ ξ ∈ K, r ≤ ‖ξ‖) (hL : 0 ≤ L) (hE : 0 ≤ E) (hR : 1 < R)
    {scale : ℕ → ℝ} (hscale : Tendsto scale atTop atTop) (hpositive : ∀ j, 0 < scale j)
    (root shell : ℕ → ℕ) (hShell : Tendsto shell atTop atTop)
    (hminimum : ∀ n, FutureMinimum scale (root n)) (M : ℕ)
    (hOcc : ∀ n k, shellOccupation scale R (root n) k ≤ M)
    (J : ℕ → Finset ℕ) (hJ : ∀ n j, j ∈ J n → root n ≤ j)
    (hHigh : ∀ n j, j ∈ J n → R ^ (shell n) * scale (root n) ≤ scale j)
    (window : ℕ → ℕ → Set ℝ) (hWindow : ∀ n j, j ∈ J n → MeasurableSet (window n j))
    (row : ∀ n j, j ∈ J n → RootOwnedForceEnergyRow K hs.le T L (scale j / scale (root n)) E)
    (hInside : ∀ n j (hj : j ∈ J n), window n j ⊆ Icc (row n j hj).left (row n j hj).right)
    (hFrame : ∀ n j (hj : j ∈ J n),
      ∀ᵐ t ∂((volume : Measure ℝ).restrict (Icc (row n j hj).left (row n j hj).right)),
        ‖((row n j hj).frame t).symm.toContinuousLinearMap‖ ≤ F)
    (childForce : ℕ → ℕ → ℝ → Packet) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let neg := negativeBesselSnapshot (F := C³) s hs.le
    let tail (n : ℕ) (t : ℝ) := ∑ j ∈ J n, neg ((window n j).indicator (childForce n j) t)
    (∀ n j (hj : j ∈ J n), ∀ᵐ t ∂(μ.restrict (window n j)), neg (childForce n j t) =
      neg ((row n j hj).pullback (div_pos (hpositive j) (hpositive (root n))) t)) →
    (∀ n, MemLp (tail n) (4 / 3) μ) ∧
      Tendsto (fun n => (eLpNorm (tail n) (4 / 3) μ).toReal) atTop (𝓝 0) := by
  intro μ neg tail hActual
  let C := L * (max 1 F ^ (2 : ℕ)) ^ (s / 2) * (1 + (r ^ 2)⁻¹) ^ (s / 2)
  let q (n j : ℕ) := scale j / scale (root n)
  let f (n j : ℕ) (t : ℝ) := neg ((window n j).indicator (childForce n j) t)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hq (n j : ℕ) : 0 < q n j := div_pos (hpositive j) (hpositive (root n))
  have hRow (n j : ℕ) (hj : j ∈ J n) : MemLp (f n j) (4 / 3) μ ∧
      (eLpNorm (f n j) (4 / 3) μ).toReal ≤ C * (q n j ^ (-s) * E) := by
    have hq₁ := (one_le_div (hpositive (root n))).mpr (hminimum n j (hJ n j hj))
    obtain ⟨hMem, hBound⟩ := memLp_ownedForce_negativeBessel_decay_of_annular_row hK hs.le hr hFloor hq₁ hL
      (row n j hj) (hFrame n j hj) (hWindow n j hj) (hInside n j hj) (childForce n j) (hActual n j hj)
    exact ⟨hMem, hBound.trans_eq (mul_assoc _ _ _)⟩
  have hMem (n : ℕ) : MemLp (tail n) (4 / 3) μ :=
    memLp_finset_sum (J n) (fun j hj => (hRow n j hj).1)
  refine ⟨hMem, ?_⟩
  let ρ := (R ^ s)⁻¹
  have hRpow : 1 < R ^ s := by simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hR hs
  have hρ₀ : 0 ≤ ρ := inv_nonneg.mpr (zero_lt_one.trans hRpow).le
  have hρ₁ : ρ < 1 := inv_lt_one_of_one_lt₀ hRpow
  let c := C * (E * ((M : ℝ) / (1 - ρ)))
  have hBound (n : ℕ) : (eLpNorm (tail n) (4 / 3) μ).toReal ≤ c * ρ ^ shell n := by
    have hNorm := eLpNorm_fourThirds_finset_sum_toReal_le_of_caps (J n) (f n)
      (fun j => C * (q n j ^ (-s) * E)) (fun j hj => (hRow n j hj).1) (fun j hj => (hRow n j hj).2)
    rw [← Finset.mul_sum] at hNorm
    have hGeo := rootResidual_prefix_high_le_of_shellOccupation hscale hR hs hpositive
      (hminimum n) (hOcc n) hE (J n) (hJ n) (hHigh n) (fun _ _ => le_rfl)
    exact hNorm.trans ((mul_le_mul_of_nonneg_left hGeo hC).trans_eq (by dsimp only [c, ρ]; ring))
  have hLim : Tendsto (fun n => c * ρ ^ shell n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (((tendsto_pow_atTop_nhds_zero_of_lt_one hρ₀ hρ₁).comp hShell).const_mul c)
  exact squeeze_zero' (Eventually.of_forall fun _ => ENNReal.toReal_nonneg) (Eventually.of_forall hBound) hLim

#print axioms exists_root_terminal_depths_above_shells
#print axioms tendsto_eLpNorm_ownedAnnularForce_highShellTail

end NavierStokes
