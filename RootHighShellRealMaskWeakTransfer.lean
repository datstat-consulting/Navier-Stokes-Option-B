import RootHighShellWeakTransfer
import RootChannelMovingMaskMeasurability
import RootChannelMaskBand
import AffineBandContinuumTest
import PeriodicAffineComplexMovingWeak

open Filter MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => Lp C³ 2 vol
local notation "RealSlice" => Lp Space 2 vol

noncomputable local instance : NormedSpace ℝ C³ := NormedSpace.complexToReal
local instance : IsScalarTower ℝ ℂ Packet := IsScalarTower.restrictScalars ℝ ℂ Packet

/-- The real velocity readout of a complex Fourier packet as a spatial
    L² class in the same coordinate domain. -/
noncomputable def rootPacketRealSlice : Packet →L[ℝ] RealSlice :=
  complexPacketRealVelocity.compLpL 2 vol

theorem norm_sq_rootPacketRealSlice_le (u : Packet) :
    ‖rootPacketRealSlice u‖ ^ 2 ≤ ‖complexPacketRealVelocity‖ ^ 2 * ‖u‖ ^ 2 := by
  have h := rootPacketRealSlice.le_of_opNorm_le complexPacketRealVelocity.norm_compLpL_le u
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq (mul_pow _ _ _)

set_option maxHeartbeats 1250000 in
/-- A compact-band packet path on a finite time strip gives the real
    velocity in product L², with the same represented spatial slices. -/
theorem exists_rootRealCylinder_of_compactBand_energy
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {K : Set V} (hK : IsCompact K) (u : X → Packet) (hu : AEStronglyMeasurable u μ)
    (hband : ∀ᵐ t ∂μ, u t ∈ packetFourierBand K) {B : ℝ}
    (henergy : ∀ᵐ t ∂μ, ‖u t‖ ^ 2 ≤ B) :
    let slice := fun t => rootPacketRealSlice (u t)
    MemLp slice 2 μ ∧ ∃ w : Lp Space 2 (μ.prod vol),
      (∀ᵐ t ∂μ, ∀ᵐ x ∂vol, slice t x = w (t, x)) ∧
      ‖w‖ ^ 2 ≤ ‖complexPacketRealVelocity‖ ^ 2 * B * (μ Set.univ).toReal := by
  intro slice
  let u₀ := hu.mk u
  let F := Lp.fourierTransformₗᵢ V C³
  let w₀ (q : X × V) := complexPacketRealVelocity (bandReconstruction K hK q.2 (F (u₀ q.1)))
  have hspec : StronglyMeasurable (fun q : X × V => F (u₀ q.1)) :=
    F.continuous.comp_stronglyMeasurable (hu.stronglyMeasurable_mk.comp_measurable measurable_fst)
  have hpos : StronglyMeasurable (fun q : X × V => q.2) := measurable_snd.stronglyMeasurable
  have hmeas : AEStronglyMeasurable w₀ (μ.prod vol) :=
    (complexPacketRealVelocity.continuous.comp_stronglyMeasurable
      ((continuous_bandReconstruction_joint hK).comp_stronglyMeasurable (hspec.prodMk hpos))).aestronglyMeasurable
  have hsame : ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, slice t x = w₀ (t, x) := by
    filter_upwards [hu.ae_eq_mk, hband] with t htu htBand
    change u t = u₀ t at htu
    have hF := ae_bandReconstruction_fourier_eq hK (u t) htBand
    filter_upwards [complexPacketRealVelocity.coeFn_compLpL (p := 2) (μ := vol) (u t), hF] with x hR hX
    change slice t x = complexPacketRealVelocity (u t x) at hR
    change bandReconstruction K hK x (F (u t)) = u t x at hX
    change slice t x = complexPacketRealVelocity (bandReconstruction K hK x (F (u₀ t)))
    rw [← htu, hR, hX]
  have hcap : ∀ᵐ t ∂μ, ‖slice t‖ ^ 2 ≤ ‖complexPacketRealVelocity‖ ^ 2 * B :=
    henergy.mono fun t ht => (norm_sq_rootPacketRealSlice_le (u t)).trans
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hsliceM : AEStronglyMeasurable slice μ := rootPacketRealSlice.continuous.comp_aestronglyMeasurable hu
  have hi : Integrable (fun t => ‖slice t‖ ^ 2) μ := (integrable_const _).mono' (hsliceM.norm.pow 2)
    (hcap.mono fun t ht => (Real.norm_of_nonneg (sq_nonneg ‖slice t‖)).trans_le ht)
  have hslice : MemLp slice 2 μ := (memLp_two_iff_integrable_sq_norm hsliceM).mpr hi
  have hw := memLp_product_of_represented_slices hmeas hslice hsame
  refine ⟨hslice, hw.toLp w₀, ?_, ?_⟩
  · filter_upwards [hsame, Measure.ae_ae_of_ae_prod hw.coeFn_toLp] with t ht he
    filter_upwards [ht, he] with x hx hx'
    exact hx.trans hx'.symm
  · rw [norm_sq_productLp_eq_of_slices hw hslice hsame, ← integral_sq_norm_lp_eq]
    have hEq : (∫ t, ‖hslice.toLp slice t‖ ^ 2 ∂μ) = ∫ t, ‖slice t‖ ^ 2 ∂μ :=
      integral_congr_ae (hslice.coeFn_toLp.mono fun _ ht => congrArg (fun f : RealSlice => ‖f‖ ^ 2) ht)
    rw [hEq]
    calc
      _ ≤ ∫ _ : X, ‖complexPacketRealVelocity‖ ^ 2 * B ∂μ := integral_mono_ae hi (integrable_const _) hcap
      _ = _ := by rw [integral_const, smul_eq_mul, Measure.real, mul_comm]

set_option maxHeartbeats 1600000 in
/-- The actual finite masks give the old and enlarged real fields in the
    root cylinder. A vanishing slice-energy cap on their difference gives
    convergence of the signed increment against every fixed weak test. -/
theorem exists_finiteRootMaskRealFields_and_tendsto_weakIncrement
    {X ι : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (I : ℕ → Finset ι) (p : ℕ → ι → V → ℝ)
    (hp : ∀ n j, Measurable (p n j)) (hp₁ : ∀ n j ξ, |p n j ξ| ≤ 1)
    (ψ : ℕ → ι → 𝓢(V, ℂ)) (hψ : ∀ n j, (∫⁻ y : V, ‖ψ n j y‖ₑ ^ (2 : ℕ)) = 1)
    (a b : ℕ → X → ι → V × V → ℝ)
    (ha : ∀ n t j, Measurable (a n t j)) (ha₁ : ∀ n t j z, |a n t j z| ≤ 1)
    (hb : ∀ n t j, Measurable (b n t j)) (hb₁ : ∀ n t j z, |b n t j z| ≤ 1)
    (hajoint : ∀ n j, j ∈ I n → Measurable (fun z : X × (V × V) => a n z.1 j z.2))
    (hbjoint : ∀ n j, j ∈ I n → Measurable (fun z : X × (V × V) => b n z.1 j z.2))
    (K : ℕ → Set V) (hK : ∀ n, IsCompact (K n))
    (hband : ∀ n j, j ∈ I n → ∀ ξ ∉ K n, p n j ξ = 0)
    (u : ℕ → X → Packet) (hu : ∀ n, AEStronglyMeasurable (u n) μ)
    {E : ℝ} (cap : ℕ → ℝ) (hcap₀ : ∀ n, 0 ≤ cap n) (hlim : Tendsto cap atTop (𝓝 0))
    (linear : ℕ → Lp Space 2 (μ.prod vol) →L[ℝ] ℝ) {L : ℝ} (hlinear : ∀ n, ‖linear n‖ ≤ L)
    (coeff : ℕ → X × V → Fin 3 → Fin 3 → ℝ)
    (hcoeff : ∀ n i j, AEStronglyMeasurable (fun q => coeff n q i j) (μ.prod vol))
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ n i j, ∀ᵐ q ∂(μ.prod vol), |coeff n q i j| ≤ C) :
    let W := fun n t => finiteRootVelocity (I n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n)
      (a n t) (ha n t) (ha₁ n t) (u n t)
    let U := fun n t => finiteRootVelocity (I n) (p n) (hp n) (hp₁ n) (ψ n) (hψ n)
      (b n t) (hb n t) (hb₁ n t) (u n t)
    let Z := fun n t => U n t - W n t
    (∀ n, ∀ᵐ t ∂μ, ‖W n t‖ ^ 2 ≤ E) →
    (∀ n, ∀ᵐ t ∂μ, ‖Z n t‖ ^ 2 ≤ cap n) →
    ∃ w z : ℕ → Lp Space 2 (μ.prod vol),
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, w n (t, x) = complexPacketRealVelocity (W n t x)) ∧
      (∀ n, ∀ᵐ t ∂μ, ∀ᵐ x ∂vol, (w n + z n) (t, x) = complexPacketRealVelocity (U n t x)) ∧
      Tendsto (fun n => maskedMomentumResidualIncrement (linear n).toAddMonoidHom
        (localConvectionAddHom (coeff n) (hcoeff n) (hbound n)) (w n) (z n)) atTop (𝓝 0) := by
  intro W U Z hWenergy hZenergy
  have hWm (n : ℕ) : AEStronglyMeasurable (W n) μ :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask (I n) (p n) (hp n) (hp₁ n)
      (ψ n) (hψ n) (a n) (hajoint n) (ha n) (ha₁ n) (hu n)
  have hUm (n : ℕ) : AEStronglyMeasurable (U n) μ :=
    aestronglyMeasurable_finiteRootVelocity_of_joint_mask (I n) (p n) (hp n) (hp₁ n)
      (ψ n) (hψ n) (b n) (hbjoint n) (hb n) (hb₁ n) (hu n)
  have hZm (n : ℕ) : AEStronglyMeasurable (Z n) μ := (hUm n).sub (hWm n)
  have hWband (n : ℕ) (t : X) : W n t ∈ packetFourierBand (K n) :=
    finiteRootVelocity_mem_packetFourierBand (I n) (p n) (hp n) (hp₁ n)
      (ψ n) (hψ n) (a n t) (ha n t) (ha₁ n t) (hband n) (u n t)
  have hUband (n : ℕ) (t : X) : U n t ∈ packetFourierBand (K n) :=
    finiteRootVelocity_mem_packetFourierBand (I n) (p n) (hp n) (hp₁ n)
      (ψ n) (hψ n) (b n t) (hb n t) (hb₁ n t) (hband n) (u n t)
  have hZband (n : ℕ) (t : X) : Z n t ∈ packetFourierBand (K n) :=
    (packetFourierBand (K n)).sub_mem (hUband n t) (hWband n t)
  choose w hwRep hwEnergy using fun n =>
    (exists_rootRealCylinder_of_compactBand_energy (hK n) (W n) (hWm n)
      (ae_of_all μ (hWband n)) (hWenergy n)).2
  have hZprod (n : ℕ) := exists_rootRealCylinder_of_compactBand_energy (hK n) (Z n) (hZm n)
    (ae_of_all μ (hZband n)) (hZenergy n)
  choose z hzRep hzEnergy using fun n => (hZprod n).2
  let c := ‖complexPacketRealVelocity‖ ^ 2
  let cap' := fun n => c * cap n
  have hcap'₀ (n : ℕ) : 0 ≤ cap' n := mul_nonneg (sq_nonneg _) (hcap₀ n)
  have hcap'lim : Tendsto cap' atTop (𝓝 0) := by
    simpa only [cap', mul_zero] using hlim.const_mul c
  have hZcap (n : ℕ) : ∀ᵐ t ∂μ, ‖rootPacketRealSlice (Z n t)‖ ^ 2 ≤ cap' n :=
    (hZenergy n).mono fun t ht => (norm_sq_rootPacketRealSlice_le (Z n t)).trans
      (mul_le_mul_of_nonneg_left ht (sq_nonneg _))
  have hwBound (n : ℕ) : ‖w n‖ ≤ Real.sqrt (c * E * (μ Set.univ).toReal) :=
    Real.le_sqrt_of_sq_le (hwEnergy n)
  refine ⟨w, z, ?_, ?_, tendsto_maskedMomentumResidualIncrement_of_vanishing_slice_energy w z hwBound
    (fun n t => rootPacketRealSlice (Z n t)) (fun n => (hZprod n).1) hzRep cap' hcap'₀
    hcap'lim hZcap linear hlinear coeff hcoeff hC hbound⟩
  · intro n
    filter_upwards [hwRep n] with t ht
    have hR := complexPacketRealVelocity.coeFn_compLpL (p := 2) (μ := vol) (W n t)
    filter_upwards [ht, hR] with x hx hxR
    exact hx.symm.trans hxR
  · intro n
    filter_upwards [hwRep n, hzRep n, Measure.ae_ae_of_ae_prod (Lp.coeFn_add (w n) (z n))] with t htW htZ ht
    have hW := complexPacketRealVelocity.coeFn_compLpL (p := 2) (μ := vol) (W n t)
    have hZ := complexPacketRealVelocity.coeFn_compLpL (p := 2) (μ := vol) (Z n t)
    filter_upwards [htW, htZ, ht, hW, hZ, Lp.coeFn_sub (U n t) (W n t)]
      with x hxW hxZ hx hxW' hxZ' hxSub
    change (w n + z n) (t, x) = w n (t, x) + z n (t, x) at hx
    change rootPacketRealSlice (W n t) x = complexPacketRealVelocity (W n t x) at hxW'
    change rootPacketRealSlice (Z n t) x = complexPacketRealVelocity (Z n t x) at hxZ'
    change Z n t x = U n t x - W n t x at hxSub
    rw [hx, ← hxW, ← hxZ, hxW', hxZ', hxSub, map_sub]
    abel

end NavierStokes
