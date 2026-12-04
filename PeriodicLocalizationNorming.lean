import PositiveLocalizationNorming
import PeriodicLocalizedEnergy

open MeasureTheory
open scoped ENNReal InnerProductSpace

namespace NavierStokes

private noncomputable def finiteModeSynthesisLinear (E : Finset WaveVector) :
    (WaveVector → ℂ) →ₗ[ℂ] PeriodicSignalL2 where
  toFun := periodicModeSynthesis E
  map_add' c d := by
    simp only [periodicModeSynthesis, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' r c := by
    simp only [periodicModeSynthesis, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, smul_smul]

/-- A positive finite-band periodic localization admits a unit norming test
    supported on the active bands and lying in the localization's range. -/
theorem exists_periodicMultiscale_norming_test
    (g : ℤ → C(PacketTorus, ℂ)) (S : ℤ → Finset WaveVector)
    (p : ℤ → WaveVector → ℝ)
    (hg : ∀ k, (∫⁻ y : PacketTorus, ‖g k y‖ₑ ^ (2 : ℕ) ∂periodicTorusMeasure) = 1)
    (hp : ∀ n ≠ 0, (∑' k : ℤ, periodicBandWeight (S k) (p k) n) = 1)
    (a : ℤ × (PacketTorus × WaveVector) → ℝ) (ha : Measurable a)
    (ha₁ : ∀ z, |a z| ≤ 1) (ha₀ : ∀ z, 0 ≤ a z)
    (K : Set ℤ) (hvanish : ∀ k ∉ K, ∀ z, a (k, z) = 0)
    (E : Finset WaveVector) (hE : ∀ k ∈ K, S k ⊆ E)
    (f : PeriodicMeanZeroL2) {δ : ℝ} (hδ : 0 < δ)
    (hcharge : δ ^ 2 ≤
      (⟪periodicMultiscaleAntiWick g S p hg hp a ha ha₁ f, f⟫_ℂ).re) :
    ∃ φ : PeriodicMeanZeroL2,
      (∃ c : WaveVector → ℂ, (φ : PeriodicSignalL2) = periodicModeSynthesis E c) ∧
      (∃ v : PeriodicMeanZeroL2, periodicMultiscaleAntiWick g S p hg hp a ha ha₁ v = φ) ∧
      ‖φ‖ = 1 ∧ δ ≤ (⟪φ, f⟫_ℂ).re := by
  letI : CompleteSpace PeriodicMeanZeroL2 := periodicMeanZeroComplete
  let L := finiteModeSynthesisLinear E
  let F : Submodule ℂ PeriodicMeanZeroL2 :=
    (LinearMap.range L).comap periodicMeanZero.subtypeₗᵢ.toLinearMap
  let Q := periodicMultiscaleAntiWick g S p hg hp a ha ha₁
  have hsupport : Q f ∈ F := by
    change ((Q f : PeriodicMeanZeroL2) : PeriodicSignalL2) ∈ LinearMap.range L
    refine ⟨fun n => UnitAddTorus.mFourierCoeff (Q f : PeriodicSignalL2) n, ?_⟩
    change periodicModeSynthesis E _ = (Q f : PeriodicSignalL2)
    rw [← periodicAmbientAntiWick_apply_meanZero g S p hg hp a ha ha₁ f]
    exact (periodicAmbientAntiWick_eq_finite_synthesis g S p hg hp a ha ha₁ K hvanish E hE f).symm
  have hquad : ‖Q f‖ ^ 2 ≤ (⟪Q f, f⟫_ℂ).re :=
    @norm_sq_antiWick_le_quadratic PeriodicMeanZeroL2 _ _ _ periodicMeanZeroComplete _ _
      (periodicMultiscaleIsometry g S p hg hp) a ha ha₁ ha₀ f
  obtain ⟨φ, hφ, hRange, hnorm, hpair⟩ :=
    @exists_positiveLocalization_norming_test PeriodicMeanZeroL2 _ _ periodicMeanZeroComplete
      Q F f δ hδ hsupport hquad hcharge
  refine ⟨φ, ?_, hRange, hnorm, hpair⟩
  change (φ : PeriodicSignalL2) ∈ LinearMap.range L at hφ
  obtain ⟨c, hc⟩ := hφ
  exact ⟨c, hc.symm⟩

end NavierStokes
