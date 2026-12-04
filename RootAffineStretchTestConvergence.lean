import RootAffineStretchWeakTest
import UniformTrajectoryLpConvergence
import Mathlib.Topology.UniformSpace.Compact

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NavierStokes

local notation "Packet" => AffinePacketVectorL2
local notation "MatrixMap" => (Space →L[ℝ] Space)

set_option maxHeartbeats 1800000 in
/-- Uniform convergence of the frame maps and compact velocity snapshots
    gives uniform operator-norm convergence of the actual stretch tests. -/
theorem tendstoUniformlyOn_rootAffineStretchWeakTest
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (z : Packet)
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) (limitFrame : ℝ → X)
    (u : ℕ → ℝ → Packet) (w : ℝ → Packet) {J : Set ℝ} {K : Set Packet} (hK : IsCompact K)
    (hK₁ : ∀ n t, t ∈ J → u n t ∈ K) (hK₂ : ∀ t ∈ J, w t ∈ K)
    (hLimFrame : TendstoUniformlyOn
      (fun n t => ((F (frame n t)).toContinuousLinearMap, (F (frame n t)).symm.toContinuousLinearMap))
      (fun t => ((F (limitFrame t)).toContinuousLinearMap, (F (limitFrame t)).symm.toContinuousLinearMap))
      atTop J) (hLimVelocity : TendstoUniformlyOn u w atTop J) :
    TendstoUniformlyOn (fun n t => rootAffineStretchWeakTest (F (frame n t)) (u n t) z)
      (fun t => rootAffineStretchWeakTest (F (limitFrame t)) (w t) z) atTop J := by
  let encode (x : X) := ((F x).toContinuousLinearMap, (F x).symm.toContinuousLinearMap)
  let Frames := (range encode : Set (MatrixMap × MatrixMap))
  have hFrames : IsCompact Frames := isCompact_range (hF.prodMk hFi)
  letI : CompactSpace Frames := isCompact_iff_compactSpace.mp hFrames
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S := Frames × K
  let decode (e : Frames) := F (Classical.choose e.property)
  have hEncode (e : Frames) : ((decode e).toContinuousLinearMap, (decode e).symm.toContinuousLinearMap) = e.val :=
    Classical.choose_spec e.property
  have hSame (x : X) : decode ⟨encode x, mem_range_self _⟩ = F x := by
    apply ContinuousLinearEquiv.ext
    exact congrArg (fun e : MatrixMap × MatrixMap => (e.1 : Space → Space))
      (hEncode ⟨encode x, mem_range_self _⟩)
  let P (y : S) := rootAffineStretchWeakTest (decode y.1) y.2.val z
  have hDecodeInv : Continuous (fun y : S => (decode y.1).symm.toContinuousLinearMap) := by
    rw [show (fun y : S => (decode y.1).symm.toContinuousLinearMap) = fun y => y.1.val.2 from
      funext fun y => congrArg Prod.snd (hEncode y.1)]
    exact (continuous_snd.comp continuous_subtype_val).comp continuous_fst
  have hP : Continuous P := continuous_rootAffineStretchWeakTest
    (fun y : S => decode y.1) (fun y => y.2.val) (fun _ => z) hDecodeInv
    (continuous_subtype_val.comp continuous_snd) continuous_const
  have hUniformP : UniformContinuous P := CompactSpace.uniformContinuous_of_continuous hP
  let limit (t : J) : S := (⟨encode (limitFrame t), mem_range_self _⟩, ⟨w t, hK₂ t t.property⟩)
  let approx (n : ℕ) (t : J) : S := (⟨encode (frame n t), mem_range_self _⟩, ⟨u n t, hK₁ n t t.property⟩)
  have hS : TendstoUniformly approx limit atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro δ hδ
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLimFrame δ hδ,
      Metric.tendstoUniformlyOn_iff.mp hLimVelocity δ hδ] with n hFdist hUdist t
    change dist (limit t) (approx n t) < δ
    rw [Prod.dist_eq, Subtype.dist_eq, Subtype.dist_eq, max_lt_iff]
    exact ⟨hFdist t t.property, hUdist t t.property⟩
  apply tendstoUniformlyOn_iff_restrict.mpr
  simpa only [Function.comp_def, P, approx, limit, hSame] using hUniformP.comp_tendstoUniformly hS

set_option maxHeartbeats 2200000 in
/-- The Riesz representatives that test the frame derivative converge
    strongly in the time (L^2) space of the signed momentum strip. -/
theorem exists_memLp_rootAffineStretchRieszTest_tendsto_on_strip
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (matrix : E →L[ℝ] MatrixMap) (z : Packet)
    (F : X → Space ≃L[ℝ] Space)
    (hF : Continuous fun x => (F x).toContinuousLinearMap)
    (hFi : Continuous fun x => (F x).symm.toContinuousLinearMap)
    (frame : ℕ → ℝ → X) (limitFrame : ℝ → X)
    (u : ℕ → ℝ → Packet) (w : ℝ → Packet) {a b : ℝ} {K : Set Packet} (hK : IsCompact K) :
    let J := Icc a b
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    let test (n : ℕ) (t : ℝ) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (F (frame n t)) (u n t) z).comp matrix)
    let test₀ (t : ℝ) := (InnerProductSpace.toDual ℝ E).symm
      ((rootAffineStretchWeakTest (F (limitFrame t)) (w t) z).comp matrix)
    (∀ n t, t ∈ J → u n t ∈ K) → (∀ t ∈ J, w t ∈ K) →
    TendstoUniformlyOn
      (fun n t => ((F (frame n t)).toContinuousLinearMap, (F (frame n t)).symm.toContinuousLinearMap))
      (fun t => ((F (limitFrame t)).toContinuousLinearMap, (F (limitFrame t)).symm.toContinuousLinearMap))
      atTop J →
    TendstoUniformlyOn u w atTop J →
    (∀ n, ContinuousOn (fun t => (F (frame n t)).symm.toContinuousLinearMap) J) →
    (∀ n, ContinuousOn (u n) J) →
    ∃ (hTest : ∀ n, MemLp (test n) 2 μ) (hTest₀ : MemLp test₀ 2 μ),
      Tendsto (fun n => (hTest n).toLp (test n)) atTop (𝓝 (hTest₀.toLp test₀)) := by
  intro J μ test test₀ hK₁ hK₂ hLimFrame hLimVelocity hFrameCont hu
  let C := (ContinuousLinearMap.compL ℝ E MatrixMap ℝ).flip matrix
  let D := (InnerProductSpace.toDual ℝ E).symm
  have hR : UniformContinuous (fun A : MatrixMap →L[ℝ] ℝ => D (A.comp matrix)) :=
    D.isometry.uniformContinuous.comp C.uniformContinuous
  have hUniform : TendstoUniformlyOn test test₀ atTop J :=
    hR.comp_tendstoUniformlyOn (tendstoUniformlyOn_rootAffineStretchWeakTest z F hF hFi
      frame limitFrame u w hK hK₁ hK₂ hLimFrame hLimVelocity)
  have hTestCont (f : ℝ → X) (v : ℝ → Packet)
      (hInv : ContinuousOn (fun t => (F (f t)).symm.toContinuousLinearMap) J) (hv : ContinuousOn v J) :
      ContinuousOn (fun t => D ((rootAffineStretchWeakTest (F (f t)) (v t) z).comp matrix)) J := by
    apply hR.continuous.comp_continuousOn
    apply continuousOn_iff_continuous_restrict.mpr
    exact continuous_rootAffineStretchWeakTest (fun t : J => F (f t)) (fun t => v t) (fun _ => z)
      (continuousOn_iff_continuous_restrict.mp hInv) (continuousOn_iff_continuous_restrict.mp hv) continuous_const
  have hLimitInv : ContinuousOn (fun t => (F (limitFrame t)).symm.toContinuousLinearMap) J :=
    (uniformContinuous_snd.comp_tendstoUniformlyOn hLimFrame).continuousOn
      ((Eventually.of_forall hFrameCont).frequently)
  have hw : ContinuousOn w J := hLimVelocity.continuousOn ((Eventually.of_forall hu).frequently)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hS : ∀ᵐ t ∂μ, t ∈ J :=
    (ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioc).mono (fun _ ht => Ioc_subset_Icc_self ht)
  have hLp {f : ℝ → E} (hf : ContinuousOn f J) : MemLp f 2 μ := by
    have hMeas : AEStronglyMeasurable f (μ.restrict J) := hf.aestronglyMeasurable measurableSet_Icc
    rw [Measure.restrict_eq_self_of_ae_mem hS] at hMeas
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact MemLp.of_bound hMeas C (hS.mono fun t ht => hC t ht)
  have hTest (n : ℕ) : MemLp (test n) 2 μ := hLp (hTestCont (frame n) (u n) (hFrameCont n) (hu n))
  have hTest₀ : MemLp test₀ 2 μ := hLp (hTestCont limitFrame w hLimitInv hw)
  refine ⟨hTest, hTest₀, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have hLpLimit := tendsto_eLpNorm_sub_of_uniformOn_support (p := 2) hS
    (fun n => (hTest n).aestronglyMeasurable.sub hTest₀.aestronglyMeasurable) hUniform
  refine hLpLimit.congr fun n => ?_
  rw [← MemLp.toLp_sub (hTest n) hTest₀, Lp.norm_toLp]
  rfl

#print axioms tendstoUniformlyOn_rootAffineStretchWeakTest
#print axioms exists_memLp_rootAffineStretchRieszTest_tendsto_on_strip

end NavierStokes
