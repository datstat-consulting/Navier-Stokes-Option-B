import RootRetainedCollarDetector
import RootPacketRealProjection

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
private noncomputable abbrev phaseVolume := (vol).prod vol

set_option maxHeartbeats 1700000 in
/-- A plateau detector stays nonzero in the real physical limit of the
    marked snapshots. The input need only be real almost everywhere, and
    the masked snapshots may be read on any common subsequence. -/
theorem norm_rootRealMaskSnapshotLimit_ge_of_plateau
    {α ι κ : Type*} [DecidableEq ι] {f : Filter α} [NeBot f]
    (I : α → Finset ι) (J : α → Finset κ) (shell : κ → ι) (mark : α → κ)
    (hmark : ∀ n, mark n ∈ J n) (hshell : ∀ n, shell (mark n) ∈ I n)
    (p : ι → V → ℝ) (hp : ∀ j, Measurable (p j)) (hb : ∀ j ξ, |p j ξ| ≤ 1)
    (ψ : ι → 𝓢(V, ℂ)) (hψ : ∀ j, (∫⁻ y : V, ‖ψ j y‖ₑ ^ (2 : ℕ)) = 1)
    (profile : α → κ → V × V → ℝ) (hm : ∀ n j, j ∈ J n → Measurable (profile n j))
    (hprofile : ∀ n j, j ∈ J n → ∀ z, profile n j z ∈ Icc (0 : ℝ) 1)
    (B : α → Set (V × V)) (hB : ∀ n, MeasurableSet (B n))
    (hplateau : ∀ n z, z ∈ B n → profile n (mark n) z = 1)
    (u : α → Packet) (realInput : α → V → Space)
    (hreal : ∀ᶠ n in f, ∀ᵐ x ∂vol, u n x = complexAffineVelocity (realInput n x))
    {δ M : ℝ} (hδ : 0 < δ) (hM : 0 < M) (hu : ∀ᶠ n in f, ‖u n‖ ≤ M)
    (hmass : ∀ᶠ n in f, δ ≤ ∫ z in B n, ‖rootVelocityPacketAnalysis
      (p (shell (mark n))) (hp (shell (mark n))) (hb (shell (mark n)))
      (ψ (shell (mark n))) (hψ (shell (mark n))) (u n) z‖ ^ 2 ∂phaseVolume)
    (out : Packet) :
    let a (n : α) := rootShellCollarMask (J n) shell (profile n)
    let ha (n : α) := measurable_rootShellCollarMask (J n) shell (profile n) (hm n)
    let hab (n : α) (j : ι) (z : V × V) : |a n j z| ≤ 1 := by
      have h := rootShellCollarMask_bounds (J n) shell (profile n) (hprofile n) j z
      exact (abs_of_nonneg h.1).trans_le h.2
    let W (n : α) := rootPacketRealProjection (finiteRootVelocity (I n) p hp hb ψ hψ (a n) (ha n) (hab n) (u n))
    Tendsto W f (𝓝 out) → δ / M ≤ ‖out‖ ∧ out ≠ 0 := by
  intro a ha hab W hlim
  have hCharge : ∀ᶠ n in f, δ ≤ (⟪W n, u n⟫_ℂ).re := by
    filter_upwards [hreal, hmass] with n hn hmassn
    let Q := finiteRootVelocity (I n) p hp hb ψ hψ (a n) (ha n) (hab n) (u n)
    have hQ : δ ≤ (⟪Q, u n⟫_ℂ).re := hmassn.trans
      (rootCollarPlateauMass_le_re_inner_finiteRootVelocity (I n) (J n) shell (hmark n) (hshell n)
        p hp hb ψ hψ (profile n) (hm n) (hprofile n) (hB n) (hplateau n) (u n))
    calc
      δ ≤ (⟪Q, u n⟫_ℂ).re := hQ
      _ = (⟪u n, Q⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
      _ = (⟪u n, W n⟫_ℂ).re :=
        (re_inner_rootPacketRealProjection_of_real_input (u n) Q (realInput n) hn).symm
      _ = (⟪W n, u n⟫_ℂ).re := inner_re_symm (𝕜 := ℂ) _ _
  have hNormLimit : Tendsto (fun n => ‖W n‖) f (𝓝 ‖out‖) := hlim.norm
  have hNormLower : ∀ᶠ n in f, ‖W n‖ ∈ Ici (δ / M) := by
    filter_upwards [hu, hCharge] with n hn hd
    change δ / M ≤ ‖W n‖
    apply (div_le_iff₀ hM).mpr
    calc
      δ ≤ (⟪W n, u n⟫_ℂ).re := hd
      _ ≤ ‖⟪W n, u n⟫_ℂ‖ := Complex.re_le_norm (⟪W n, u n⟫_ℂ)
      _ ≤ ‖W n‖ * ‖u n‖ := norm_inner_le_norm (W n) (u n)
      _ ≤ ‖W n‖ * M := mul_le_mul_of_nonneg_left hn (norm_nonneg (W n))
  have hBound : δ / M ≤ ‖out‖ :=
    isClosed_Ici.mem_of_tendsto hNormLimit hNormLower
  refine ⟨hBound, ?_⟩
  intro hzero
  rw [hzero, norm_zero] at hBound
  exact (not_le_of_gt (div_pos hδ hM)) hBound

end NavierStokes
