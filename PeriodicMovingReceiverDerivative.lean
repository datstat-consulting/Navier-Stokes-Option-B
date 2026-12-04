import PeriodicMovingTestDerivative
import PeriodicFloorTaylor

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

local notation "Phase" => PeriodicFramePhase
local notation "PacketPoint" => PacketTorus × WaveVector
local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

set_option maxHeartbeats 2500000 in
/-- A finite Fourier packet with continuously varying coefficients has a
    jointly continuous spatial derivative. -/
theorem continuousOn_fderiv_realFourierPacket {I : Set ℝ}
    (S : Finset WaveVector) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n ∈ S, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ (realFourierPacket S (c z.1)) z.2)
      (I ×ˢ (univ : Set Space)) := by
  classical
  let P := {n // n ∈ S} → ComplexVelocity
  let extend (v : P) (n : WaveVector) : ComplexVelocity := if hn : n ∈ S then v ⟨n, hn⟩ else 0
  let F (z : P × Space) := realFourierPacket S (extend z.1) z.2
  let v (t : ℝ) : P := fun n => c t n.1
  have hv : ContinuousOn v I := by
    apply continuousOn_pi.mpr
    intro n
    exact hc n.1 n.2
  have hF : ContDiff ℝ ∞ F := by
    apply contDiff_pi.mpr
    intro i
    apply Complex.reCLM.contDiff.comp
    refine ContDiff.sum fun n hn => ?_
    have hcoeff : ContDiff ℝ ∞ (fun z : P × Space => z.1 ⟨n, hn⟩ i) :=
      (contDiff_apply ℝ ℂ i).comp ((contDiff_apply ℝ ComplexVelocity (⟨n, hn⟩ : {n // n ∈ S})).comp contDiff_fst)
    simpa only [F, realFourierPacket, extend, dif_pos hn] using
      hcoeff.mul ((smooth_modeCharacter (-n)).comp contDiff_snd)
  have heq (t : ℝ) : (fun x => F (v t, x)) = realFourierPacket S (c t) := by
    funext x i
    change (∑ n ∈ S, extend (v t) n i * modeCharacter (-n) x).re =
      (∑ n ∈ S, c t n i * modeCharacter (-n) x).re
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    simp only [extend, dif_pos hn, v]
  simpa only [heq] using continuousOn_movingSpatialDerivative F hF v hv

set_option maxHeartbeats 2500000 in
/-- Measurable phase selectors still produce a jointly differentiable
    spatial receiver, because its output Fourier section is finite. -/
theorem continuousOn_fderiv_periodicFloorLowLowReceiver {I : Set ℝ}
    (M : ℝ) (S : Finset ℕ) (N : ℕ) (E : Finset WaveVector)
    (hE₀ : (0 : WaveVector) ∉ E) (a : Phase → ℝ) (ha : Measurable a) (ha₁ : ∀ z, |a z| ≤ 1)
    (w : ℕ → ℕ → ℕ → PacketTriple → ℂ) (hw : ∀ k l m, Measurable (w k l m))
    (hw₁ : ∀ k l m z, ‖w k l m z‖ ≤ 1) (c : ℝ → WaveVector → ComplexVelocity)
    (hc : ∀ n, ContinuousOn (fun t => c t n) I) :
    ContinuousOn (fun z : ℝ × Space => fderiv ℝ
      (periodicFloorLowLowReceiver M S N E hE₀ a ha ha₁ w (c z.1)) z.2)
      (I ×ˢ (univ : Set Space)) := by
  let D := retainedRegistryInputModes N E
  let low := D.filter (fun n => frequencyMagnitude n ≤ M)
  let d (t : ℝ) (n : WaveVector) := if n ∈ D then c t n else 0
  let v (t : ℝ) := periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ (d t)
  let F := periodicSolenoidalSectionLinear E hE₀
  let H (t : ℝ) := periodicSectionSourceKernel S F F (v t) w
  have hd (n : WaveVector) : ContinuousOn (fun t => d t n) I := by
    by_cases hn : n ∈ D
    · simpa only [d, if_pos hn] using hc n
    · simp only [d, if_neg hn]
      exact continuousOn_const
  have hv := continuousOn_periodicLerayLocalizedSectionSignal E hE₀ a ha ha₁ d hd
  let coeff (t : ℝ) (n : WaveVector) (i : Fin 3) :=
    ∑ z ∈ low.product (Finset.univ : Finset (Fin 3)), c t z.1 z.2 * H t ((n, i), z)
  have hcoeff (n : WaveVector) : ContinuousOn (fun t => coeff t n) I := by
    apply continuousOn_pi.mpr
    intro i
    refine continuousOn_finset_sum _ fun z _ => ?_
    exact ((continuous_apply z.2).comp_continuousOn (hc z.1)).mul
      (continuousOn_periodicSectionSourceKernel S F F v hv w hw hw₁ ((n, i), z))
  exact continuousOn_fderiv_realFourierPacket low coeff (fun n _ => hcoeff n)

end NavierStokes
