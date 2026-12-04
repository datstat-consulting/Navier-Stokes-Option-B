import AffineNestedDriftCutoff
import AffineCutoffGradientProduct

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- A continuous real slice supported by the cutoff has a complex spatial
    packet with exactly that almost-everywhere representative. -/
theorem exists_affineCutoffSlice_packet {χ : Space → ℝ} (hc : HasCompactSupport χ)
    {f : Space → Space} (hf : Continuous f) (hzero : ∀ x ∉ tsupport χ, f x = 0) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity (f (chart y)) := by
  let g (y : V) := complexAffineVelocityCLM (f (chart y))
  have hs : HasCompactSupport f := cutoffShell_compactSupport_of_zero_off hc hzero
  have hg : Continuous g := complexAffineVelocityCLM.continuous.comp (hf.comp chart.continuous)
  have hgc : HasCompactSupport g :=
    (hs.comp_left (map_zero complexAffineVelocityCLM)).comp_homeomorph chart.toHomeomorph
  have hm := hg.memLp_of_hasCompactSupport (μ := vol) (p := 2) hgc
  exact ⟨hm.toLp g, hm.coeFn_toLp⟩

/-- The Taylor transport and its commutator correction form one packet on
    the same spatial cutoff as the localized velocity. -/
theorem exists_affineCutoffTaylorTransport_slice_packet {χ : Space → ℝ}
    (hχ : Continuous χ) (hc : HasCompactSupport χ)
    {w low correction : Space → Space} (hw : ContDiff ℝ 1 w)
    (hlow : Continuous low) (hcorrection : Continuous correction) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity
      (-fderiv ℝ w (chart y) (χ (chart y) • low (chart y)) + χ (chart y) • correction (chart y)) := by
  have hd : Continuous (fderiv ℝ w) := hw.continuous_fderiv (by simp)
  apply exists_affineCutoffSlice_packet hc
    (f := fun x => -fderiv ℝ w x (χ x • low x) + χ x • correction x)
  · exact ((hd.clm_apply (hχ.smul hlow)).neg).add (hχ.smul hcorrection)
  · intro x hx
    simp only [image_eq_zero_of_notMem_tsupport hx, zero_smul, map_zero, neg_zero, add_zero]

set_option maxHeartbeats 1700000 in
/-- The cutoff shell uses the same physical slice and pressure as the
    original momentum equation, including its Taylor transport term. -/
theorem exists_affineLowFrequencyCutoffResidual_slice_packet
    (e : Space ≃L[ℝ] Space) (ν σ t : ℝ) {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hc : HasCompactSupport χ) (W : Velocity) (P : Pressure) (low : Space → Space)
    (hW : ContDiff ℝ ∞ (fun x => W (x, t))) (hP : Continuous (fun x => P (x, t)))
    (hlow : Continuous low) :
    ∃ p : Packet, ∀ᵐ y ∂vol, p y = complexAffineVelocity
      (affineLowFrequencyCutoffResidual e ν σ χ W P low (chart y, t)) := by
  let w (x : Space) := W (x, t)
  let v (x : Space) := χ x • w x
  have hχ' : Continuous (fderiv ℝ χ) := hχ.continuous_fderiv (by simp)
  have hw' : Continuous (fderiv ℝ w) := hW.continuous_fderiv (by simp)
  have hv' : Continuous (fderiv ℝ v) := (hχ.smul hW).continuous_fderiv (by simp)
  have hDiff : Continuous (fun x : Space => affineDiffusionCutoffError e χ W (x, t)) := by
    change Continuous (fun x => metricCutoffLaplacian e χ x • w x + (2 : ℝ) •
      ∑ i : Fin 3, fderiv ℝ χ x (e.symm (basis i)) • fderiv ℝ w x (e.symm (basis i)))
    have hsum : Continuous (fun x => ∑ i : Fin 3,
        fderiv ℝ χ x (e.symm (basis i)) • fderiv ℝ w x (e.symm (basis i))) :=
      continuous_finset_sum _ fun i _ =>
        (hχ'.clm_apply continuous_const).smul (hw'.clm_apply continuous_const)
    exact ((cutoffShell_metricLaplacian_contDiff e hχ).continuous.smul hW.continuous).add
      (hsum.const_smul 2)
  have hGrad : Continuous (fun x : Space => (fun i => fderiv ℝ χ x (basis i)) : Space → Space) :=
    continuous_pi fun i => hχ'.clm_apply continuous_const
  apply exists_affineCutoffSlice_packet hc
    (f := fun x => affineLowFrequencyCutoffResidual e ν σ χ W P low (x, t))
  · change Continuous (fun x => fderiv ℝ χ x (low x) • w x -
      ν • affineDiffusionCutoffError e χ W (x, t) +
      (σ * P (x, t)) • (fun i => fderiv ℝ χ x (basis i)) -
      fderiv ℝ v x ((1 - χ x) • low x))
    exact ((((hχ'.clm_apply hlow).smul hW.continuous).sub (hDiff.const_smul ν)).add
      ((hP.const_mul σ).smul hGrad)).sub
      (hv'.clm_apply ((continuous_const.sub hχ.continuous).smul hlow))
  · intro x hx
    exact affineLowFrequencyCutoffResidualWithDriftCutoff_zero_off_support e ν σ χ χ
      W P low (x, t) hx

/-- The high source is the difference between the signed residual packet
    and the low, shell, and moving-symbol packets. The difference has the
    prescribed high source as its spatial representative. -/
theorem exists_affineResidualHigh_packet (r low shell rate : Packet)
    (l h s a : Space → Space)
    (hr : ∀ᵐ y ∂vol, r y =
      complexAffineVelocity (l (chart y) + s (chart y) + h (chart y) + a (chart y)))
    (hl : ∀ᵐ y ∂vol, low y = complexAffineVelocity (l (chart y)))
    (hs : ∀ᵐ y ∂vol, shell y = complexAffineVelocity (s (chart y)))
    (ha : ∀ᵐ y ∂vol, rate y = complexAffineVelocity (a (chart y))) :
    ∃ high : Packet, r = low + high + shell + rate ∧
      ∀ᵐ y ∂vol, high y = complexAffineVelocity (h (chart y)) := by
  refine ⟨r - low - shell - rate, by abel, ?_⟩
  filter_upwards [Lp.coeFn_sub r low, Lp.coeFn_sub (r - low) shell,
    Lp.coeFn_sub (r - low - shell) rate, hr, hl, hs, ha] with y h₁ h₂ h₃ hyr hyl hys hya
  rw [h₃, Pi.sub_apply, h₂, Pi.sub_apply, h₁, Pi.sub_apply, hyr, hyl, hys, hya]
  let x := chart y
  change complexAffineVelocityCLM (l x + s x + h x + a x) - complexAffineVelocityCLM (l x) -
    complexAffineVelocityCLM (s x) - complexAffineVelocityCLM (a x) = complexAffineVelocityCLM (h x)
  rw [← map_sub, ← map_sub, ← map_sub]
  apply congrArg (fun f => complexAffineVelocityCLM f)
  abel

#print axioms exists_affineCutoffTaylorTransport_slice_packet
#print axioms exists_affineLowFrequencyCutoffResidual_slice_packet
#print axioms exists_affineResidualHigh_packet

end NavierStokes
