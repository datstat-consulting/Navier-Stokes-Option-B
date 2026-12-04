import PeriodicAffineWeightedConvectionCollar
import PeriodicProjectedConvectionCollarTime

open MeasureTheory Set

namespace NavierStokes

local notation "PacketTriple" => (PacketTorus × WaveVector) × (PacketTorus × WaveVector) × (PacketTorus × WaveVector)

set_option maxHeartbeats 4400000 in
/-- The signed phase-tail error for the smooth output receiver is paid
    by dissipation on the same physical interval and the same shell list. -/
theorem SolvesOn.exists_integral_affineWeightedReceiverConvection_near_le_dissipation
    {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {r s scale : ℝ}, 0 ≤ r → r ≤ s → s < T → 0 < scale →
      ∀ (origin : ℝ) (cell : Space) (corner : ℝ → Space) (e : ℝ → Space ≃L[ℝ] Space) (center : ℝ → Space)
        (Ψ : ℝ → Space → Space) (K : Set Space), IsCompact K → ∀ {B : ℝ}, 0 ≤ B →
      let a := normalizedTime scale origin r
      let b := normalizedTime scale origin s
      let J := Icc a b
      ContinuousOn (fun t => (e t).toContinuousLinearMap) J → ContinuousOn center J →
      ContinuousOn (fun z : ℝ × Space => Ψ z.1 z.2) (J ×ˢ univ) →
      (∀ t ∈ J, ∀ y ∉ K, Ψ t y = 0) →
      (∀ t ∈ J, LinearMap.det (e t).toLinearEquiv.toLinearMap = 1) →
      (∀ t ∈ J, tsupport (Ψ t) ⊆ affinePosition scale (center t) (e t) ⁻¹'
        {x : Space | ∀ i, x i ∈ Ioc (corner t i) (corner t i + 1)}) →
      (∀ t ∈ J, Real.sqrt (∑ i : Fin 3, ∫ y, |e t (Ψ t y) i| ^ 2) ≤ B) →
      ∀ (J₀ : Finset ℕ) (D₀ D₁ E : Finset WaveVector)
        (hD₀ : (0 : WaveVector) ∉ D₀) (hD₁ : (0 : WaveVector) ∉ D₁) (hE₀ : (0 : WaveVector) ∉ E)
        (cut₀ cut₁ : ℕ),
      (∀ n ∈ D₀, 4 * (2 : ℝ) ^ cut₀ ≤ frequencyMagnitude n) →
      (∀ n ∈ D₁, 4 * (2 : ℝ) ^ cut₁ ≤ frequencyMagnitude n) →
      ∀ {P : ℝ}, 0 ≤ P → (∀ n ∈ E, frequencyMagnitude n ≤ P) →
      ∀ (w : WaveVector → ℂ), (∀ n ∈ E, ‖w n‖ ≤ 1) → ∀ {L : ℝ}, 0 ≤ L →
      let c (τ : ℝ) := velocityFourierCoeff (fun x => u (x, physicalTime scale origin τ))
      let f (τ : ℝ) := ![periodicSolenoidalSectionSignal D₀ hD₀ (c τ),
        periodicSolenoidalSectionSignal D₁ hD₁ (c τ),
        periodicSolenoidalSectionSignal E hE₀
          (fun n => w n • affineHighOutputReceiver scale (e τ) (center τ) (Ψ τ) n)]
      let work (τ : ℝ) := (periodicDyadicConvectionAnalysisSum J₀ (f τ) (fun _ _ _ _ => 1)).re -
        (periodicDyadicConvectionAnalysisSum J₀ (f τ)
          (periodicDyadicConvectionNearSelector L (fun _ _ _ _ => 1))).re
      IntervalIntegrable work volume a b ∧
      (∫ τ in a..b, |work τ|) ≤ (C / (1 + L) ^ m) * (P ^ 2 * Real.sqrt P) *
        (((2 : ℝ) ^ cut₀)⁻¹ * ((2 : ℝ) ^ cut₁)⁻¹) * (B * Real.sqrt scale / ν) *
        (dissipationMeasure T ν cell u (Ioc r s)).toReal := by
  obtain ⟨C, hC, hSlice⟩ := abs_sub_periodicAffineWeightedReceiverConvection_near_le m
  refine ⟨C, hC, ?_⟩
  intro r s scale hr hrs hs hscale origin cell corner e center Ψ K hK B hB a b J he hc hΨ hΨSupport hdet hCell hCap
    J₀ D₀ D₁ E hD₀ hD₁ hE₀ cut₀ cut₁ hFloor₀ hFloor₁ P hP hOutput w hw L hL c f work
  let clock := physicalTime scale origin
  have hab : a ≤ b := normalizedTime_monotone scale origin hrs
  have hClock : Continuous clock := (continuous_const.mul continuous_id).add continuous_const
  have hMap : MapsTo clock J (Icc 0 s) := by
    intro τ hτ
    exact ⟨hr.trans ((physicalTime_normalizedTime hscale.ne' origin r).symm.trans_le
      (physicalTime_monotone scale origin hτ.1)),
      (physicalTime_monotone scale origin hτ.2).trans_eq (physicalTime_normalizedTime hscale.ne' origin s)⟩
  have hCmode (n : WaveVector) : ContinuousOn (fun τ => c τ n) J :=
    (hu.continuousOn_velocityFourierCoeff hs n).comp hClock.continuousOn hMap
  have hf (i j : Fin 3) : ContinuousOn (fun τ => f τ i j) J := by
    fin_cases i
    · exact continuousOn_periodicSolenoidalSectionSignal D₀ hD₀ c hCmode j
    · exact continuousOn_periodicSolenoidalSectionSignal D₁ hD₁ c hCmode j
    · exact continuousOn_periodicSolenoidalSectionSignal E hE₀
        (fun τ n => w n • affineHighOutputReceiver scale (e τ) (center τ) (Ψ τ) n)
        (fun n => (continuousOn_affineHighOutputReceiver_of_compact_support
          scale e he center hc Ψ K hK hΨ hΨSupport n).const_smul (w n)) j
  let one : ℕ → ℕ → ℕ → PacketTriple → ℂ := fun _ _ _ _ => 1
  let wNear := periodicDyadicConvectionNearSelector L one
  let nearSet (a b c : ℕ) := {z : PacketTriple | periodicDyadicConvectionPhaseDistance (a : ℤ) (b : ℤ) (c : ℤ)
    z.1 z.2.1 z.2.2 < L}
  have hNearSet (i j k : ℕ) : MeasurableSet (nearSet i j k) := by
    simpa only [Set.compl_setOf, not_le] using
      (measurableSet_periodicDyadicConvectionPhaseTail ![(i : ℤ), (j : ℤ), (k : ℤ)] L).compl
  have hwNear (i j k : ℕ) : Measurable (wNear i j k) := measurable_const.indicator (hNearSet i j k)
  have hwNear₁ (i j k : ℕ) (z : PacketTriple) : ‖wNear i j k z‖ ≤ 1 := by
    change ‖(nearSet i j k).indicator (one i j k) z‖ ≤ 1
    by_cases hz : z ∈ nearSet i j k
    · simp only [indicator_of_mem hz, one, norm_one, le_rfl]
    · simp only [indicator_of_notMem hz, norm_zero, zero_le_one]
  have hFull := continuousOn_periodicDyadicConvectionAnalysisSum J₀ f hf one
    (fun _ _ _ => measurable_const) (fun _ _ _ _ => norm_one.le)
  have hNear := continuousOn_periodicDyadicConvectionAnalysisSum J₀ f hf wNear hwNear hwNear₁
  have hWork : ContinuousOn work J :=
    (Complex.continuous_re.comp_continuousOn hFull).sub (Complex.continuous_re.comp_continuousOn hNear)
  let Q := (C / (1 + L) ^ m) * (P ^ 2 * Real.sqrt P) * (((2 : ℝ) ^ cut₀)⁻¹ * ((2 : ℝ) ^ cut₁)⁻¹)
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  let phys := dissipationDensity T 1 cell u
  let measure := (dissipationMeasure T ν cell u (Ioc r s)).toReal
  have hPoint (τ : ℝ) (hτ : τ ∈ J) : |work τ| ≤ (Q * (Real.sqrt (scale⁻¹ ^ 3) * B)) * phys (clock τ) := by
    have ht : clock τ ∈ Ico 0 T := physicalTime_mem_Ico hscale.ne' hr hs hτ
    let G := cellIntegral cell (gradientSquared (fun x => u (x, clock τ)))
    have hG : 0 ≤ G := integral_nonneg (gradientSquared_nonneg _)
    let X (D : Finset WaveVector) := Real.sqrt (∑ n ∈ D, ∑ i : Fin 3, (frequencyMagnitude n * ‖c τ n i‖) ^ 2)
    let Y := Real.sqrt (scale⁻¹ ^ 3 * ∑ i : Fin 3, ∫ y, |e τ (Ψ τ y) i| ^ 2)
    have hX (D : Finset WaveVector) : X D ≤ Real.sqrt G := Real.sqrt_le_sqrt
      (sum_sq_weighted_velocityFourierCoeff_components_le_cellGradient
        (hu.smoothPeriodicSolenoidal_slice ht).1 (hu.smoothPeriodicSolenoidal_slice ht).2.1 cell D)
    have hXY : X D₀ * X D₁ ≤ G :=
      (mul_le_mul (hX D₀) (hX D₁) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (by rw [← pow_two, Real.sq_sqrt hG])
    have hY : Y ≤ Real.sqrt (scale⁻¹ ^ 3) * B := by
      dsimp only [Y]
      rw [Real.sqrt_mul (show 0 ≤ scale⁻¹ ^ 3 by positivity)]
      exact mul_le_mul_of_nonneg_left (hCap τ hτ) (Real.sqrt_nonneg _)
    have hΨSlice : Continuous (Ψ τ) := by
      apply continuousOn_univ.mp
      exact hΨ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨hτ, mem_univ _⟩)
    have hSlice' : |work τ| ≤ Q * (X D₀ * X D₁ * Y) :=
      hSlice J₀ D₀ D₁ E hD₀ hD₁ hE₀ (c τ) (c τ) cut₀ cut₁ hFloor₀ hFloor₁
        hP hOutput hscale (e τ) (hdet τ hτ) (center τ) (corner τ) hΨSlice (hCell τ hτ) w hw hL
    have hPhys : phys (clock τ) = G := by
      dsimp only [phys, G]
      rw [dissipationDensity_slice (hu.velocitySmooth.differentiableOn (by simp)) ht, one_mul]
    rw [hPhys]
    exact hSlice'.trans ((mul_le_mul_of_nonneg_left
      (mul_le_mul hXY hY (Real.sqrt_nonneg _) hG) hQ).trans_eq (by ring))
  have hPhysInt : IntervalIntegrable phys volume r s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hrs).mpr
      ((dissipationDensity_integrableOn (ν := 1) hu.velocitySmooth hs cell).mono_set
        (show Ioc r s ⊆ Icc 0 s from fun _ ht => ⟨hr.trans ht.1.le, ht.2⟩))
  have hClockInt : IntervalIntegrable (fun τ => phys (clock τ)) volume a b := by
    have h := (hPhysInt.comp_add_right origin).comp_mul_left (c := scale⁻¹ ^ 2)
    simpa only [a, b, clock, physicalTime, normalizedTime, inv_pow, div_inv_eq_mul, mul_comm (scale ^ 2)] using h
  have hPhysEq : (∫ t in r..s, phys t) = measure / ν := by
    have hνF : dissipationDensity T ν cell u = fun t => ν * phys t := by
      funext t
      simp only [phys, dissipationDensity, one_mul]
    dsimp only [measure]
    rw [dissipationMeasure_Ioc hu.velocitySmooth hν.le hr hrs hs cell, hνF,
      intervalIntegral.integral_const_mul, mul_div_cancel_left₀ _ hν.ne']
  have hScale : scale ^ 2 * Real.sqrt (scale⁻¹ ^ 3) = Real.sqrt scale := by
    rw [← Real.sqrt_sq (sq_nonneg scale), ← Real.sqrt_mul (sq_nonneg (scale ^ 2))]
    congr 1
    field_simp [hscale.ne']
  refine ⟨hWork.intervalIntegrable_of_Icc hab, ?_⟩
  calc
    _ ≤ ∫ τ in a..b, (Q * (Real.sqrt (scale⁻¹ ^ 3) * B)) * phys (clock τ) :=
      intervalIntegral.integral_mono_on hab (hWork.abs.intervalIntegrable_of_Icc hab)
        (hClockInt.const_mul _) hPoint
    _ = (Q * (Real.sqrt (scale⁻¹ ^ 3) * B)) * (scale ^ 2 * (measure / ν)) := by
      rw [intervalIntegral.integral_const_mul,
        show (∫ τ in a..b, phys (clock τ)) = _ from intervalIntegral_comp_physicalTime hscale.ne' origin r s phys,
        hPhysEq]
    _ = Q * (B * (scale ^ 2 * Real.sqrt (scale⁻¹ ^ 3)) / ν) * measure := by ring
    _ = _ := by rw [hScale]

#print axioms SolvesOn.exists_integral_affineWeightedReceiverConvection_near_le_dissipation

end NavierStokes
