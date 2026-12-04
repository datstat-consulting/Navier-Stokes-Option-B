import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-!
# Fefferman's periodic Navier–Stokes problem

The fields are periodic lifts from the unit three-torus. Derivatives on the closed
time half-space are taken within that half-space, including at the initial time.
-/

open MeasureTheory Set
open scoped ContDiff

namespace NavierStokes

abbrev Space := Fin 3 → ℝ
abbrev Spacetime := Space × ℝ
abbrev Velocity := Spacetime → Space
abbrev Pressure := Spacetime → ℝ

def forward : Set Spacetime := Set.univ ×ˢ Set.Ici 0

theorem mem_forward (z : Spacetime) : z ∈ forward ↔ 0 ≤ z.2 := by
  simp [forward]

theorem uniqueDiffOn_forward : UniqueDiffOn ℝ forward :=
  uniqueDiffOn_univ.prod (uniqueDiffOn_Ici 0)

def basis (i : Fin 3) : Space := Pi.single i 1

def SpatiallyPeriodic {F : Type*} (f : Spacetime → F) (domain : Set Spacetime := forward) : Prop :=
  ∀ z ∈ domain, ∀ i, f (z.1 + basis i, z.2) = f z

noncomputable def spacePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (i : Fin 3) (f : Spacetime → F) (z : Spacetime) (domain : Set Spacetime := forward) : F :=
  fderivWithin ℝ f domain z (basis i, 0)

noncomputable def timePartial (u : Velocity) (z : Spacetime) (domain : Set Spacetime := forward) :
    Space := fderivWithin ℝ u domain z (0, 1)

noncomputable def divergence (u : Velocity) (z : Spacetime) (domain : Set Spacetime := forward) :
    ℝ := ∑ i, spacePartial i u z domain i

noncomputable def laplacian (u : Velocity) (z : Spacetime) (domain : Set Spacetime := forward) :
    Space := ∑ i, spacePartial i (fun y => spacePartial i u y domain) z domain

noncomputable def gradient (p : Pressure) (z : Spacetime) (domain : Set Spacetime := forward) :
    Space := fun i => spacePartial i p z domain

noncomputable def advection (u : Velocity) (z : Spacetime) (domain : Set Spacetime := forward) :
    Space := fderivWithin ℝ u domain z (u z, 0)

theorem advection_eq_sum (u : Velocity) (z : Spacetime) :
    advection u z = ∑ i, u z i • spacePartial i u z := by
  have h : (u z, 0) = ∑ i : Fin 3, u z i • ((basis i, 0) : Spacetime) := by
    apply Prod.ext
    · ext j
      simp [Prod.fst_sum, Finset.sum_apply, basis, Pi.single_apply]
    · simp [Prod.snd_sum]
  unfold advection spacePartial
  rw [h, map_sum]
  simp only [map_smul]

def SmoothPeriodicSolenoidal (u₀ : Space → Space) : Prop :=
  ContDiff ℝ ∞ u₀ ∧
  (∀ x i, u₀ (x + basis i) = u₀ x) ∧
  ∀ x, (∑ i, fderiv ℝ u₀ x (basis i) i) = 0

structure SolvesOn (domain : Set Spacetime) (ν : ℝ) (u₀ : Space → Space)
    (u : Velocity) (p : Pressure) : Prop where
  velocitySmooth : ContDiffOn ℝ ∞ u domain
  pressureSmooth : ContDiffOn ℝ ∞ p domain
  velocityPeriodic : SpatiallyPeriodic u domain
  pressurePeriodic : SpatiallyPeriodic p domain
  initial : ∀ x, u (x, 0) = u₀ x
  solenoidal : ∀ z ∈ domain, divergence u z domain = 0
  momentum : ∀ z ∈ domain,
    timePartial u z domain + advection u z domain =
      ν • laplacian u z domain - gradient p z domain

abbrev IsSolution := SolvesOn forward

def before (T : ℝ) : Set Spacetime := Set.univ ×ˢ Set.Ico 0 T

def HasSolutionBefore (ν : ℝ) (u₀ : Space → Space) (T : ℝ) : Prop :=
  ∃ (u : Velocity) (p : Pressure), SolvesOn (before T) ν u₀ u p

/-- The lifespan of a maximal smooth periodic solution, when its endpoint is finite. -/
def FiniteTerminalTime (ν : ℝ) (u₀ : Space → Space) (T : ℝ) : Prop :=
  0 < T ∧ HasSolutionBefore ν u₀ T ∧ ∀ T' > T, ¬ HasSolutionBefore ν u₀ T'

/-- Assertion B in Fefferman's official problem statement, with the pressure periodicity
    made explicit as in the erratum. -/
def OptionB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    ∃ (u : Velocity) (p : Pressure), IsSolution ν u₀ u p

def unitCell : Set Space := Set.Icc 0 1

noncomputable def spatialMean (u₀ : Space → Space) : Space :=
  ∫ x in unitCell, u₀ x

def MeanZeroOptionB : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    spatialMean u₀ = 0 → ∃ (u : Velocity) (p : Pressure), IsSolution ν u₀ u p

noncomputable def galileanMap (c : Space) : Spacetime →L[ℝ] Spacetime :=
  ((ContinuousLinearMap.fst ℝ Space ℝ) -
    (ContinuousLinearMap.snd ℝ Space ℝ).smulRight c).prod
    (ContinuousLinearMap.snd ℝ Space ℝ)

theorem galileanMap_apply (c : Space) (z : Spacetime) :
    galileanMap c z = (z.1 - z.2 • c, z.2) := rfl

theorem galileanMap_mem (c : Space) {z : Spacetime} (hz : z ∈ forward) :
    galileanMap c z ∈ forward := hz

theorem galileanMap_space (c v : Space) : galileanMap c (v, 0) = (v, 0) := by
  simp [galileanMap_apply]

theorem spatiallyPeriodic_comp_galilean {F : Type*} {f : Spacetime → F}
    (h : SpatiallyPeriodic f) (c : Space) : SpatiallyPeriodic (f ∘ galileanMap c) := by
  intro z hz i
  have heq : galileanMap c (z.1 + basis i, z.2) =
      ((galileanMap c z).1 + basis i, (galileanMap c z).2) := by
    simp only [galileanMap_apply, Prod.mk.injEq, and_true]
    abel
  exact (congrArg f heq).trans (h _ (galileanMap_mem c hz) i)

private theorem moved_fderiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} (h : DifferentiableOn ℝ f forward) (c : Space)
    {z : Spacetime} (hz : z ∈ forward) :
    fderivWithin ℝ (f ∘ galileanMap c) forward z =
      (fderivWithin ℝ f forward (galileanMap c z)).comp (galileanMap c) :=
  ((h _ (galileanMap_mem c hz)).hasFDerivWithinAt.comp
    z (galileanMap c).hasFDerivAt.hasFDerivWithinAt (fun _ => galileanMap_mem c)).fderivWithin
    (uniqueDiffOn_forward z hz)

private theorem moved_velocity_fderiv {v : Velocity} (h : DifferentiableOn ℝ v forward)
    (c : Space) {z : Spacetime} (hz : z ∈ forward) :
    fderivWithin ℝ (fun y => v (galileanMap c y) + c) forward z =
      (fderivWithin ℝ v forward (galileanMap c z)).comp (galileanMap c) := by
  have hd := (h _ (galileanMap_mem c hz)).hasFDerivWithinAt.comp
    z (galileanMap c).hasFDerivAt.hasFDerivWithinAt (fun _ => galileanMap_mem c)
  exact hd.add_const c |>.fderivWithin (uniqueDiffOn_forward z hz)

theorem smooth_spacePartial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Spacetime → F} (hf : ContDiffOn ℝ ∞ f forward) (i : Fin 3) :
    ContDiffOn ℝ ∞ (spacePartial i f) forward :=
  (hf.fderivWithin uniqueDiffOn_forward (by simp)).clm_apply contDiffOn_const

private theorem moved_velocity_spacePartial {v : Velocity} (hv : ContDiffOn ℝ ∞ v forward)
    (c : Space) (i : Fin 3) :
    Set.EqOn (spacePartial i (fun y => v (galileanMap c y) + c))
      (spacePartial i v ∘ galileanMap c) forward := by
  intro z hz
  simp only [spacePartial, Function.comp_apply,
    moved_velocity_fderiv (hv.differentiableOn (by simp)) c hz,
    ContinuousLinearMap.comp_apply, galileanMap_space]

theorem IsSolution.galilean {ν : ℝ} {v₀ : Space → Space} {v : Velocity} {p : Pressure}
    (h : IsSolution ν v₀ v p) (c : Space) :
    IsSolution ν (fun x => v₀ x + c) (fun z => v (galileanMap c z) + c)
      (p ∘ galileanMap c) := by
  have hv := h.velocitySmooth.differentiableOn (by simp)
  have hp := h.pressureSmooth.differentiableOn (by simp)
  refine ⟨?_, ?_, ?_, spatiallyPeriodic_comp_galilean h.pressurePeriodic c, ?_, ?_, ?_⟩
  · exact (h.velocitySmooth.comp (galileanMap c).contDiff.contDiffOn
      (fun _ => galileanMap_mem c)).add contDiffOn_const
  · exact h.pressureSmooth.comp (galileanMap c).contDiff.contDiffOn
      (fun _ => galileanMap_mem c)
  · intro z hz i
    exact congrArg (· + c) (spatiallyPeriodic_comp_galilean h.velocityPeriodic c z hz i)
  · intro x
    rw [galileanMap_space, h.initial]
  · intro z hz
    unfold divergence
    simp only [moved_velocity_spacePartial h.velocitySmooth c _ hz, Function.comp_apply]
    exact h.solenoidal _ (galileanMap_mem c hz)
  · intro z hz
    have hLap : laplacian (fun y => v (galileanMap c y) + c) z =
        laplacian v (galileanMap c z) := by
      unfold laplacian
      apply Finset.sum_congr rfl
      intro i _
      have hs := (smooth_spacePartial h.velocitySmooth i).differentiableOn (by simp)
      change fderivWithin ℝ (spacePartial i (fun y => v (galileanMap c y) + c)) forward z
          (basis i, 0) =
        fderivWithin ℝ (spacePartial i v) forward (galileanMap c z) (basis i, 0)
      rw [fderivWithin_congr' (moved_velocity_spacePartial h.velocitySmooth c i) hz,
        moved_fderiv hs c hz]
      simp only [ContinuousLinearMap.comp_apply, galileanMap_space]
    have hGrad : gradient (p ∘ galileanMap c) z = gradient p (galileanMap c z) := by
      ext i
      simp [gradient, spacePartial, moved_fderiv hp c hz, galileanMap_space]
    have hTransport :
        timePartial (fun y => v (galileanMap c y) + c) z +
            advection (fun y => v (galileanMap c y) + c) z =
          timePartial v (galileanMap c z) + advection v (galileanMap c z) := by
      simp only [timePartial, advection, moved_velocity_fderiv hv c hz,
        ContinuousLinearMap.comp_apply, ← map_add]
      congr 1
      simp [galileanMap_apply]
    rw [hTransport, hLap, hGrad]
    exact h.momentum _ (galileanMap_mem c hz)

theorem mean_sub_mean (u₀ : Space → Space) (hu : Continuous u₀) :
    spatialMean (fun x => u₀ x - spatialMean u₀) = 0 := by
  have hc : volume.real unitCell = 1 := by
    simp [unitCell, Measure.real, Real.volume_Icc_pi]
  have hInt : IntegrableOn u₀ unitCell := hu.continuousOn.integrableOn_compact isCompact_Icc
  have hConst : IntegrableOn (fun _ : Space => spatialMean u₀) unitCell :=
    continuous_const.continuousOn.integrableOn_compact isCompact_Icc
  rw [spatialMean, integral_sub hInt hConst, setIntegral_const, hc, one_smul]
  exact sub_self _

theorem optionB_of_meanZero (h : MeanZeroOptionB) : OptionB := by
  intro ν hν u₀ hu
  let c := spatialMean u₀
  have hv : SmoothPeriodicSolenoidal (fun x => u₀ x - c) := by
    refine ⟨hu.1.sub contDiff_const, ?_, ?_⟩
    · intro x i
      exact congrArg (· - c) (hu.2.1 x i)
    · intro x
      rw [fderiv_sub_const]
      exact hu.2.2 x
  obtain ⟨v, p, hvp⟩ := h ν hν (fun x => u₀ x - c) hv (mean_sub_mean u₀ hu.1.continuous)
  have hg := hvp.galilean c
  simp only [sub_add_cancel] at hg
  exact ⟨_, _, hg⟩

theorem optionB_iff_meanZero : OptionB ↔ MeanZeroOptionB :=
  ⟨fun h ν hν u₀ hu _ => h ν hν u₀ hu, optionB_of_meanZero⟩

/-- The last implication in the paper uses the maximal solution dichotomy and
    the exclusion of a finite terminal time for mean-zero initial data. -/
def MaximalSolutionDichotomy : Prop :=
  ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
    spatialMean u₀ = 0 → (∃ u p, IsSolution ν u₀ u p) ∨ ∃ T, FiniteTerminalTime ν u₀ T

theorem optionB_of_excludes_finite_terminal (maximal : MaximalSolutionDichotomy)
    (noFinite : ∀ ν : ℝ, 0 < ν → ∀ u₀ : Space → Space, SmoothPeriodicSolenoidal u₀ →
      spatialMean u₀ = 0 → ∀ T, ¬ FiniteTerminalTime ν u₀ T) : OptionB := by
  apply optionB_of_meanZero
  intro ν hν u₀ hu hmean
  rcases maximal ν hν u₀ hu hmean with hglobal | ⟨T, hT⟩
  · exact hglobal
  · exact (noFinite ν hν u₀ hu hmean T hT).elim

end NavierStokes
