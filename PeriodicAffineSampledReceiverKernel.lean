import PeriodicAffineHighReceiverCell
import PeriodicConvectionSynthesis
import PeriodicDiscreteConvectionKernel

open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace NavierStokes

local notation "GridPhase" => PeriodicDiscretePhase periodicDyadicGridSize

/-- Fourier amplitude of one component of the gated receiver analysis.
    The annular symbol includes both the analysis band and Leray projection. -/
noncomputable def periodicAffineReceiverKernelAmplitude (k : ℤ) (gate : WaveVector → ℂ)
    (q : WaveVector) (i j : Fin 3) (n : WaveVector) : ℂ :=
  gate n * (periodicAnnularLeraySymbol i j k n : ℂ) *
    conj (UnitAddTorus.mFourierCoeff (periodicGaussianWindow (periodicDyadicScale k)) (n - q))

/-- The finite kernel of the gated receiver at a physical displacement.
    The finite section is retained explicitly in the sum. -/
noncomputable def periodicAffineReceiverFourierKernel (k : ℤ) (E : Finset WaveVector)
    (gate : WaveVector → ℂ) (q : WaveVector) (i j : Fin 3) (x : PacketTorus) : ℂ :=
  ∑ n ∈ periodicDyadicBandModes k ∩ E,
    periodicAffineReceiverKernelAmplitude k gate q i j n * UnitAddTorus.mFourier n x

private theorem centeredPeriodicPacketTransform_band_sum (g : C(PacketTorus, ℂ))
    (S : Finset WaveVector) (p : WaveVector → ℝ) (f : PeriodicSignalL2) (z : PacketTorus × WaveVector) :
    centeredPeriodicPacketTransform g (periodicFourierBand S p f) z =
      ∑ n ∈ S, ((p n : ℂ) * UnitAddTorus.mFourierCoeff f n *
        conj (UnitAddTorus.mFourierCoeff g (n - z.2))) * UnitAddTorus.mFourier n z.1 := by
  rw [centeredPeriodicPacketTransform_eq_inner_atom, periodicFourierBand, periodicModeSynthesis, inner_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [inner_smul_right, ← inner_conj_symm, ← mFourierCoeff_eq_inner_basis]
  rw [periodicContinuousSignal, UnitAddTorus.mFourierCoeff_toLp, mFourierCoeff_centeredPeriodicPacketAtom]
  simp only [map_mul, ← UnitAddTorus.mFourier_neg, neg_neg]
  ring

set_option maxHeartbeats 1200000 in
/-- The actual projected, gated receiver coefficient is the physical cell
    integral of the compact test against the sampled Gaussian/Leray kernel. -/
theorem periodicDyadicDiscreteGaussianIsometry_affineHighOutputReceiver_eq_cellIntegral
    {scale : ℝ} (hscale : 0 < scale) (e : Space ≃L[ℝ] Space)
    (hdet : LinearMap.det e.toLinearEquiv.toLinearMap = 1)
    (center corner : Space) {Ψ : Space → Space} (hΨ : Continuous Ψ)
    (hcore : tsupport Ψ ⊆ affinePosition scale center e ⁻¹'
      {x : Space | ∀ i, x i ∈ Ioc (corner i) (corner i + 1)})
    (E : Finset WaveVector) (hE₀ : (0 : WaveVector) ∉ E)
    (gate : WaveVector → ℂ) (z : GridPhase) (i : Fin 3) :
    let v := affineHighOutputReceiver scale e center Ψ
    let x₀ := periodicPacketGridPoint z.2.1
    periodicDyadicDiscreteGaussianIsometry
      (periodicSolenoidalSectionSignal E hE₀ (fun n => gate n • v n) i) z =
      (periodicConvectionGridAmplitude z.1 : ℂ) *
        ∫ x in {x : Space | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)},
          ∑ j : Fin 3, (e (Ψ (scale • e.symm (x - center))) j : ℂ) *
            periodicAffineReceiverFourierKernel z.1 E gate z.2.2 i j (x₀ - torusPoint x) := by
  classical
  intro v x₀
  let k := z.1
  let q := z.2.2
  let W := periodicGaussianWindow (periodicDyadicScale k)
  let S := periodicDyadicBandModes k
  let D := S ∩ E
  let G (x : Space) := e (Ψ (scale • e.symm (x - center)))
  let B := periodicAffineReceiverKernelAmplitude k gate q i
  let cell : Set Space := {x | ∀ j, x j ∈ Ioc (corner j) (corner j + 1)}
  let K (n : WaveVector) (j : Fin 3) (x : Space) : ℂ :=
    (G x j : ℂ) * (B j n * UnitAddTorus.mFourier n (x₀ - torusPoint x))
  have hG : Continuous G := e.continuous.comp (hΨ.comp
    (continuous_const.smul (e.symm.continuous.comp (continuous_id.sub continuous_const))))
  have hT : Continuous torusPoint :=
    continuous_pi fun j => (AddCircle.continuous_mk' 1).comp (continuous_apply j)
  have hcell : cell ⊆ periodicCell corner := fun x hx => ⟨fun j => (hx j).1.le, fun j => (hx j).2⟩
  have hI (n : WaveVector) (j : Fin 3) : IntegrableOn (K n j) cell := by
    have hGj : Continuous (fun x : Space => (G x j : ℂ)) :=
      Complex.continuous_ofReal.comp ((continuous_apply j).comp hG)
    have hChar : Continuous (fun x : Space => UnitAddTorus.mFourier n (x₀ - torusPoint x)) :=
      (UnitAddTorus.mFourier n).continuous.comp ((continuous_const (y := x₀)).sub hT)
    have hK : Continuous (K n j) := hGj.mul ((continuous_const (y := B j n)).mul hChar)
    exact (hK.continuousOn.integrableOn_compact isCompact_Icc).mono_set hcell
  have hCoeff (n : WaveVector) (j : Fin 3) : B j n * v n j * UnitAddTorus.mFourier n x₀ =
      ∫ x in cell, K n j x := by
    rw [show v n j = unitCellFourierCoeff corner (fun x => (G x j : ℂ)) n from
      affineHighOutputReceiver_eq_unitCellFourierCoeff hscale e hdet center corner hΨ hcore n j]
    unfold unitCellFourierCoeff
    calc
      _ = (B j n * UnitAddTorus.mFourier n x₀) * ∫ x in cell, modeCharacter (-n) x * (G x j : ℂ) := by ring
      _ = ∫ x in cell, (B j n * UnitAddTorus.mFourier n x₀) * (modeCharacter (-n) x * (G x j : ℂ)) :=
        (integral_const_mul _ _).symm
      _ = _ := integral_congr_ae (Eventually.of_forall fun x => by
        simp only [K, periodicCharacter_sub]
        have hχ : modeCharacter (-n) x = UnitAddTorus.mFourier (-n) (torusPoint x) :=
          modeCharacter_eq_mFourier (-n) x
        rw [hχ]
        ring)
  let f := periodicSolenoidalSectionSignal E hE₀ (fun n => gate n • v n) i
  have hEval : periodicDyadicDiscreteGaussianIsometry f z =
      periodicDiscreteBandTransform W S (periodicDyadicBand k) (f : PeriodicSignalL2) z.2 := by
    rw [periodicDyadicDiscreteGaussianIsometry_apply, periodicDiscreteBandTransform_eq_inner]
    rfl
  change periodicDyadicDiscreteGaussianIsometry f z = _
  rw [hEval, periodicDiscreteBandTransform, ← Complex.ofReal_inv]
  change (periodicConvectionGridAmplitude k : ℂ) * centeredPeriodicPacketTransform W
      (periodicFourierBand S (periodicDyadicBand k) (f : PeriodicSignalL2)) (x₀, q) = _
  rw [centeredPeriodicPacketTransform_band_sum]
  congr 1
  calc
    _ = ∑ n ∈ D, ∑ j : Fin 3, B j n * v n j * UnitAddTorus.mFourier n x₀ := by
      have hD : D = S.filter (fun n => n ∈ E) := by ext n; simp [D]
      rw [hD, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro n _
      change ((periodicDyadicBand k n : ℂ) * UnitAddTorus.mFourierCoeff
        (periodicModeSynthesis E (fun a => lerayMode a (gate a • v a) i)) n *
        conj (UnitAddTorus.mFourierCoeff W (n - q))) * UnitAddTorus.mFourier n x₀ = _
      rw [mFourierCoeff_periodicModeSynthesis]
      by_cases hn : n ∈ E
      · rw [if_pos hn, if_pos hn, ← periodicAnnularLeraySymbol_apply]
        simp only [Finset.sum_mul, B, periodicAffineReceiverKernelAmplitude, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun j _ => by dsimp only [W]; ring
      · simp [hn]
    _ = ∫ x in cell, ∑ j : Fin 3, ∑ n ∈ D, K n j x := by
      simp_rw [hCoeff]
      rw [Finset.sum_comm, integral_finset_sum _ (fun j _ => integrable_finset_sum _ fun n _ => hI n j)]
      exact Finset.sum_congr rfl fun j _ => (integral_finset_sum _ fun n _ => hI n j).symm
    _ = _ := by
      simp only [K, ← Finset.mul_sum]
      rfl

/-- Padding the finite section by the nonzero gated shell entries gives the
    same kernel as the full shell. This is the support equality needed to
    use a smooth gate in the decay estimate. -/
theorem periodicAffineReceiverFourierKernel_eq_fullBand_of_gate_support
    (k : ℤ) (E : Finset WaveVector) (gate : WaveVector → ℂ)
    (hg : ∀ n ∈ periodicDyadicBandModes k, n ∉ E → gate n = 0)
    (q : WaveVector) (i j : Fin 3) (x : PacketTorus) :
    periodicAffineReceiverFourierKernel k E gate q i j x =
      periodicAffineReceiverFourierKernel k (periodicDyadicBandModes k) gate q i j x := by
  unfold periodicAffineReceiverFourierKernel
  rw [Finset.inter_self]
  apply Finset.sum_subset Finset.inter_subset_left
  intro n hn hne
  have hgate : gate n = 0 := hg n hn (fun he => hne (Finset.mem_inter.mpr ⟨hn, he⟩))
  simp [periodicAffineReceiverKernelAmplitude, hgate]

end NavierStokes
