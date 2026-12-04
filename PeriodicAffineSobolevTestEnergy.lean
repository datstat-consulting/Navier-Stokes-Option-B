import AffineSobolevSpatialH1

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev chart := EuclideanSpace.equiv (Fin 3) ℝ

/-- An L⁴ coordinate has an integrable fourth power of its norm. -/
theorem MemLp.integrable_norm_pow_four {X F : Type*} [MeasurableSpace X]
    [NormedAddCommGroup F] {μ : Measure X} {z : X → F} (hz : MemLp z 4 μ) :
    Integrable (fun t => ‖z t‖ ^ 4) μ := by
  have hexp : (4 : ℝ≥0∞) / 2 = 2 := by
    rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]
    exact ENNReal.mul_div_cancel_right (by norm_num) (by simp)
  have htwo : MemLp (fun t => ‖z t‖ ^ (2 : ℕ)) 2 μ := by
    have h := (memLp_norm_rpow_iff (p := 4) (q := 2) hz.aestronglyMeasurable (by norm_num) (by simp)).mpr hz
    simpa only [hexp, ENNReal.toReal_ofNat, Real.rpow_two] using h
  have hi := (memLp_two_iff_integrable_sq_norm htwo.aestronglyMeasurable).mp htwo
  convert hi using 1
  ext t
  rw [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul]

/-- A fourth-power bound on the Fourier–Sobolev coordinates supplies the
    common integrated energy budget for the affine test geometry. -/
theorem MovingAffineTestGeometry.integratedEnergy_of_fourierSobolev_fourth
    {duration E R L B s : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) (hduration : 0 ≤ duration)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hs : 1 ≤ s)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (z : ℝ → AffinePacketVectorL2)
    (hrep : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)), ∃ u : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (chart x))) ∧ RepresentsFourierSobolev s u (z t))
    (hzi : IntervalIntegrable (fun t => ‖z t‖ ^ 4) volume 0 duration)
    (hzfour : (∫ t in (0 : ℝ)..duration, ‖z t‖ ^ 4) ≤ B) :
    MovingAffineIntegratedEnergy duration E R
      (affineResidualSpatialEnergyConstant E R *
        Real.sqrt (duration * (affineH1FourierConstant ^ 2 * B))) Ψ := by
  let C := affineH1FourierConstant
  have hC : 0 ≤ C := by dsimp [C, affineH1FourierConstant]; positivity
  have hpoint : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)),
      affineTestSpatialH1Energy (Ψ t) ≤ C * ‖z t‖ ^ 2 := by
    filter_upwards [hrep, ae_restrict_mem measurableSet_Ioc] with t hrt ht'
    have ht : t ∈ Icc 0 duration := ⟨ht'.1.le, ht'.2⟩
    obtain ⟨K, hK, hsm, hsupp, _, _⟩ := geom.support
    have hc : HasCompactSupport (Ψ t) := hK.of_isClosed_subset (isClosed_tsupport (Ψ t)) (hsupp t ht)
    obtain ⟨u, hu, hzu⟩ := hrt
    exact affineTestSpatialH1Energy_le_fourierSobolev hs (hsm t ht) hc hu hzu
  have hW : ContinuousOn (fun t => affineTestSpatialH1Energy (Ψ t)) (Icc 0 duration) :=
    (geom.continuousOn_energies (E := E)).1
  have hW0 (t : ℝ) : 0 ≤ affineTestSpatialH1Energy (Ψ t) :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hfour : (∫ t in (0 : ℝ)..duration, (affineTestSpatialH1Energy (Ψ t)) ^ 2) ≤ C ^ 2 * B := by
    rw [intervalIntegral.integral_of_le hduration]
    have hWi : IntegrableOn (fun t => (affineTestSpatialH1Energy (Ψ t)) ^ 2)
        (Ioc 0 duration) volume := (intervalIntegrable_iff_integrableOn_Ioc_of_le hduration).mp
      ((hW.pow 2).intervalIntegrable_of_Icc hduration)
    have hZi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hduration).mp hzi
    calc
      _ ≤ ∫ t in Ioc (0 : ℝ) duration, C ^ 2 * ‖z t‖ ^ 4 :=
        integral_mono_ae hWi (hZi.const_mul _) (by
          filter_upwards [hpoint] with t ht
          have h := pow_le_pow_left₀ (hW0 t) ht 2
          simpa only [mul_pow, ← pow_mul] using h)
      _ = C ^ 2 * (∫ t in (0 : ℝ)..duration, ‖z t‖ ^ 4) := by
        rw [integral_const_mul, intervalIntegral.integral_of_le hduration]
      _ ≤ C ^ 2 * B := mul_le_mul_of_nonneg_left hzfour (sq_nonneg _)
  exact geom.integratedEnergy_of_spatialH1_fourth hduration hE hR hframe hfour

/-- The preceding budget applies directly to an L⁴-in-time family of
    Fourier–Sobolev coordinates. -/
theorem MovingAffineTestGeometry.integratedEnergy_of_fourierSobolev_memLp
    {duration E R L B s : ℝ} {e : ℝ → Space ≃L[ℝ] Space} {Ψ : ℝ → Space → Space}
    (geom : MovingAffineTestGeometry duration R L e Ψ) (hduration : 0 ≤ duration)
    (hE : 1 ≤ E) (hR : 0 ≤ R) (hs : 1 ≤ s)
    (hframe : ∀ t ∈ Icc 0 duration, ‖(e t).symm.toContinuousLinearMap‖ ≤ E)
    (z : ℝ → AffinePacketVectorL2)
    (hrep : ∀ᵐ t ∂((volume : Measure ℝ).restrict (Ioc 0 duration)), ∃ u : AffinePacketVectorL2,
      (∀ᵐ x ∂volume, u x = complexAffineVelocity (Ψ t (chart x))) ∧ RepresentsFourierSobolev s u (z t))
    (hz : MemLp z 4 ((volume : Measure ℝ).restrict (Ioc 0 duration)))
    (hzfour : (∫ t in (0 : ℝ)..duration, ‖z t‖ ^ 4) ≤ B) :
    MovingAffineIntegratedEnergy duration E R
      (affineResidualSpatialEnergyConstant E R *
        Real.sqrt (duration * (affineH1FourierConstant ^ 2 * B))) Ψ := by
  have hzi : IntervalIntegrable (fun t => ‖z t‖ ^ 4) volume 0 duration :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hduration).mpr (MemLp.integrable_norm_pow_four hz)
  exact geom.integratedEnergy_of_fourierSobolev_fourth hduration hE hR hs hframe z hrep hzi hzfour

end NavierStokes
