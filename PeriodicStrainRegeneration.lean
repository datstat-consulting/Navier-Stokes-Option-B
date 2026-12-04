import PeriodicLowFrequencyAffine
import AnnularFourierFrontier
import OwnershipHeatWindow
import PeriodicHeatWindowParent
import PeriodicTransitionContinuity
import AffineFrameFrontier
import Continuation

/-!
# Annular source regeneration from a strain hit

A low-frequency gradient of order the square of the parent scale forces
an intermediate annular energy hit after reset. The first such hit
provides a terminal heat test with a fixed normalization. The clipped
backward heat window produces a finite charged interaction bundle.
-/

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NavierStokes

/-- The physical dissipation coefficient for the annulus `[scale, 4 * scale]`. -/
noncomputable def annularHeatRootCharge (ν δ : ℝ) : ℝ :=
  ν * (δ / 2) / Real.sqrt 1440

/-- The bounded normalized heat window and the calibrated source bundle
    at an annular energy frontier. -/
def SolvesOn.HasAnnularHeatSourceBundle {T ν : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (scale δ r s : ℝ) : Prop :=
  let len := ownershipHeatWindowLength ν 1 δ δ
  let a := ownershipHeatWindowStart ν 1 δ δ scale r s
  let B := 2 * Real.sqrt len * Real.sqrt 1440
  let F := normalizedFourierSourceAt hu zero_lt_one 0
  r ≤ a ∧ a < s ∧ normalizedTime scale s s - normalizedTime scale s a ≤ len ∧
    (∀ base : Space, annularHeatRootCharge ν δ * scale⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a s)).toReal) ∧
    ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure a s),
      ‖G‖ = B ∧ IntegrableOn (fun t => ⟪G t, F t⟫_ℂ) (Ioc a s) ∧
      δ ≤ ‖∫ t in Ioc a s, ⟪G t, F t⟫_ℂ‖ ∧
      ∃ Q : Finset OwnershipInteractionPacketIndex, δ ^ 2 / 2 ≤
        ∑ j ∈ Q, ‖∫ t in Ioc a s,
          ⟪(((B : ℝ) : ℂ) • ownershipInteractionPacketAtom (r := a) (s := s) j) t, F t⟫_ℂ‖ ^ 2

set_option maxHeartbeats 1200000 in
/-- Normalize the terminal Fourier vector at its first annular energy hit.
    The pre-hit energy cap bounds its pairing with every earlier slice. -/
theorem SolvesOn.exists_annular_heat_terminal_test_of_first_band_hit
    {T ν scale δ r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p)
    (hscale : 0 < scale) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (D : Finset WaveVector)
    (hhit : scale * (∑ k ∈ D, velocityModeEnergy (fun x => u (x, s)) k) = δ ^ 2)
    (hbefore : ∀ t ∈ Ico r s, scale * (∑ k ∈ D, velocityModeEnergy (fun x => u (x, t)) k) < δ ^ 2) :
    let c (t : ℝ) := velocityFourierCoeff (fun x => u (x, t))
    ∃ v : WaveVector → ComplexVelocity,
      (∀ k ∈ D, waveDot k (v k) = 0) ∧ scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ (1 : ℝ) ^ 2 ∧
      (∀ t ∈ Icc r s, scale ^ 2 * (Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2) *
        Real.sqrt (∑ k ∈ D, ∑ i : Fin 3, ‖c t k i‖ ^ 2)) ≤ δ) ∧
      δ ≤ scale ^ 2 * ‖periodicBandPairing D v (c s)‖ := by
  intro c
  let e (t : ℝ) := ∑ k ∈ D, ∑ i : Fin 3, ‖c t k i‖ ^ 2
  let weight := (scale * δ)⁻¹
  let v (k : WaveVector) : ComplexVelocity := (weight : ℂ) • c s k
  have hweight : 0 < weight := inv_pos.mpr (mul_pos hscale hδ)
  have hsHit : e s = δ ^ 2 / scale := (eq_div_iff hscale.ne').mpr (by
    rw [mul_comm]
    exact hhit)
  have hsol (k : WaveVector) (_ : k ∈ D) : waveDot k (v k) = 0 := by
    change waveDot k ((weight : ℂ) • c s k) = 0
    rw [waveDot_smul, velocityFourierCoeff_solenoidal (hu.smoothPeriodicSolenoidal_slice
      ⟨hr.trans hrs.le, hs⟩) k, mul_zero]
  let vpower := ∑ k ∈ D, ∑ i : Fin 3, ‖v k i‖ ^ 2
  have hvpower : vpower = weight ^ 2 * e s := by
    simp only [vpower, v, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hweight, mul_pow, ← Finset.mul_sum, e]
  have hvunit : scale ^ 3 * vpower = 1 := by
    rw [hvpower, hsHit]
    dsimp only [weight]
    field_simp
  have hprofile : scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ (1 : ℝ) ^ 2 := by
    calc
      _ ≤ scale ^ 3 * vpower := by
        apply mul_le_mul_of_nonneg_left _ (pow_nonneg hscale.le _)
        refine Finset.sum_le_sum fun k _ => ?_
        let E := ∑ i : Fin 3, ‖v k i‖ ^ 2
        have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hk : ‖v k‖ ≤ Real.sqrt E := by
          apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
          intro i
          exact Real.le_sqrt_of_sq_le (Finset.single_le_sum (fun j _ => sq_nonneg ‖v k j‖)
            (Finset.mem_univ i))
        exact (pow_le_pow_left₀ (norm_nonneg _) hk 2).trans_eq (Real.sq_sqrt hE)
      _ = _ := by rw [hvunit, one_pow]
  have hcap (t : ℝ) (ht : t ∈ Icc r s) : scale ^ 2 * (Real.sqrt vpower * Real.sqrt (e t)) ≤ δ := by
    have htE : scale * e t ≤ δ ^ 2 := by
      rcases ht.2.eq_or_lt with he | hlt
      · exact (congrArg (fun t => scale * e t) he).trans hhit |>.le
      · exact (hbefore t ⟨ht.1, hlt⟩).le
    have hsqrt : Real.sqrt (e t) ≤ δ / Real.sqrt scale := by
      have he : e t ≤ (δ / Real.sqrt scale) ^ 2 := by
        rw [div_pow, Real.sq_sqrt hscale.le]
        exact (le_div_iff₀ hscale).mpr (by simpa only [mul_comm] using htE)
      simpa only [Real.sqrt_sq (div_nonneg hδ.le (Real.sqrt_nonneg _))] using Real.sqrt_le_sqrt he
    have hvroot : Real.sqrt vpower = (scale * Real.sqrt scale)⁻¹ := by
      rw [hvpower, hsHit, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hweight.le,
        Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ.le]
      dsimp only [weight]
      field_simp
    calc
      _ ≤ scale ^ 2 * (Real.sqrt vpower * (δ / Real.sqrt scale)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg _)) (sq_nonneg _)
      _ = δ := by
        rw [hvroot]
        field_simp
        rw [Real.sq_sqrt hscale.le]
  have hterm : δ ≤ scale ^ 2 * ‖periodicBandPairing D v (c s)‖ := by
    have hp : periodicBandPairing D v (c s) = (weight * e s : ℝ) := by
      simp only [periodicBandPairing, v, Pi.smul_apply, smul_eq_mul, map_mul, Complex.conj_ofReal,
        mul_assoc, Complex.conj_mul', ← Finset.mul_sum, ← Complex.ofReal_pow, ← Complex.ofReal_sum,
        ← Complex.ofReal_mul, e]
    rw [hp, Complex.norm_real, Real.norm_of_nonneg (by rw [hsHit]; positivity), hsHit]
    dsimp only [weight]
    exact (by field_simp : scale ^ 2 * ((scale * δ)⁻¹ * (δ ^ 2 / scale)) = δ).ge
  exact ⟨v, hsol, hprofile, hcap, hterm⟩

/-- An annular first hit on a sufficiently high band generates a paid
    source bundle on the backward heat window clipped at the reset. -/
theorem SolvesOn.hasAnnularHeatSourceBundle_of_first_band_hit
    {T ν scale δ r s : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hscale : 0 < scale) (hδ : 0 < δ) (hr : 0 ≤ r) (hrs : r < s) (hs : s < T)
    (D : Finset WaveVector)
    (hlo : ∀ k ∈ D, scale ≤ frequencyMagnitude k) (hhi : ∀ k ∈ D, frequencyMagnitude k ≤ 4 * scale)
    (hreset : 36 * cellIntegral 0 (gradientSquared (fun x => u (x, r))) ≤ δ ^ 2 * scale)
    (hhit : scale * (∑ k ∈ D, velocityModeEnergy (fun x => u (x, s)) k) = δ ^ 2)
    (hbefore : ∀ t ∈ Ico r s, scale * (∑ k ∈ D, velocityModeEnergy (fun x => u (x, t)) k) < δ ^ 2) :
    hu.HasAnnularHeatSourceBundle scale δ r s := by
  obtain ⟨v, hsol, hprofile, hcap, hterm⟩ := hu.exists_annular_heat_terminal_test_of_first_band_hit
    hscale hδ hr hrs hs D hhit hbefore
  let len := ownershipHeatWindowLength ν 1 δ δ
  let B := 2 * Real.sqrt len * Real.sqrt 1440
  let C := B * Real.sqrt ν
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
  have hB : 0 < B := by dsimp only [B]; positivity
  have hC : 0 < C := mul_pos hB (Real.sqrt_pos.mpr hν)
  have hnormC : C / Real.sqrt ν = B := mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hν).ne'
  have hcharge : B * (δ / 2) /
      (Real.sqrt len * Real.sqrt (360 * 4 * (1 : ℝ) ^ 2)) = δ := by
    norm_num only [one_pow, mul_one, show (360 : ℝ) * 4 = 1440 by norm_num]
    dsimp only [B]
    field_simp
  obtain ⟨ha₀, ha₁, hlenbound⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hscale hrs
  have hlo' : ∀ k ∈ D, 1 * scale ≤ frequencyMagnitude k := by simpa only [one_mul] using hlo
  have hsmall := hu.norm_scaled_periodicBandPairing_heat_at_reset_le_half (ρ := 1) (B := 1)
    hν.le zero_lt_one hscale ⟨hr, hrs.trans hs⟩ hrs.le hδ.le D v hlo' hprofile (by simpa using hreset)
  have hphys := hu.annular_heat_window_convection_charge hν zero_lt_one hscale hr hrs hs hδ hδ D v
    hlo' hcap hsmall hterm
  have hD₀ : (0 : WaveVector) ∉ D := by
    intro hk
    have hbad := hlo 0 hk
    simp [frequencyMagnitude] at hbad
    exact hscale.not_ge hbad
  have hpay (base : Space) := hu.root_payment_of_annular_heat_window_convection_charge
    hν hmean hscale (hr.trans ha₀) ha₁.le hs (by norm_num : (0 : ℝ) < 4) zero_lt_one base
    D hD₀ v hhi hsol hprofile hphys
  have hb := hu.annular_heat_window_reset_or_charged_bundle (ρ := 1) (A := δ) (M := δ)
    (R := 4) (B := 1) hν hmean zero_lt_one hscale hr hrs hs hδ hδ (by norm_num) zero_lt_one hC
    D v hlo' hhi hsol hprofile hcap hterm
  refine ⟨ha₀, ha₁, hlenbound, fun base => ?_, ?_⟩
  · simpa only [annularHeatRootCharge, one_pow, mul_one, show (360 : ℝ) * 4 = 1440 by norm_num] using hpay base
  rcases hb with hresetBad | hgood
  · exact (not_lt_of_ge hsmall hresetBad).elim
  · change ∃ G : Lp PhysicalPeriodicSource 2 (ownershipTimeMeasure (ownershipHeatWindowStart ν 1 δ δ scale r s) s),
      ‖G‖ = C / Real.sqrt ν ∧ _ at hgood
    rw [hnormC] at hgood
    exact (by simpa only [len, hcharge] using hgood)

/-- The two inputs of the charged packets form a finite cluster. A
    gradient cap on the heat window gives an earlier time at which its
    power exceeds a fixed multiple of the annular scale. -/
theorem SolvesOn.HasAnnularHeatSourceBundle.exists_earlier_input_cluster
    {T ν scale δ r s E : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    {hu : SolvesOn (before T) ν u₀ u p} (hb : hu.HasAnnularHeatSourceBundle scale δ r s)
    (hν : 0 < ν) (hscale : 0 < scale) (hδ : 0 < δ) (hr : 0 ≤ r) (hs : s < T) (hE : 0 < E) :
    let len := ownershipHeatWindowLength ν 1 δ δ
    let a := ownershipHeatWindowStart ν 1 δ δ scale r s
    let B := 2 * Real.sqrt len * Real.sqrt 1440
    let d := (δ / Real.sqrt 2) / B
    (∀ t ∈ Icc a s, cellIntegral 0 (gradientSquared (fun x => u (x, t))) ≤ E) →
    ∃ S : Finset OwnershipInputPacketIndex, ∃ t ∈ Ioc a (s - d ^ 2 / (4 * E ^ 2)),
      (d / (4 * Real.sqrt len)) * scale ≤ hu.ownershipInputClusterPower S t := by
  classical
  intro len a B d hcap
  obtain ⟨ha, has, hwindow, _, _, _, _, _, Q, hQ⟩ := hb
  let S := (Q.image fun z => z.2.1) ∪ (Q.image fun z => z.2.2)
  have hS (z : OwnershipInteractionPacketIndex) (hz : z ∈ Q) : z.2.1 ∈ S ∧ z.2.2 ∈ S :=
    ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz)⟩
  have hlen : 0 < len := ownershipHeatWindowLength_pos hν zero_lt_one
  have hB : 0 < B := by dsimp only [B]; positivity
  have hd₀ : 0 < δ / Real.sqrt 2 := by positivity
  have hd : 0 < d := div_pos hd₀ hB
  have hcharge : (δ / Real.sqrt 2) ^ 2 ≤ ∑ z ∈ Q, ‖∫ t in Ioc a s,
      ⟪((B : ℂ) • ownershipInteractionPacketAtom (r := a) (s := s) z) t,
        normalizedFourierSourceAt hu zero_lt_one 0 t⟫_ℂ‖ ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    exact hQ
  obtain ⟨t, ht, hpower⟩ := hu.exists_earlier_ownership_input_cluster_of_calibrated_bundle
    (hr.trans ha) has hs hd₀ hB hE Q S hS hcap hcharge
  refine ⟨S, t, ht, le_trans ?_ hpower⟩
  have hlength : scale ^ 2 * (s - a) ≤ len := by
    change scale ^ 2 * (s - s) - scale ^ 2 * (a - s) ≤ len at hwindow
    linarith only [hwindow]
  have hsqrt : scale * Real.sqrt (s - a) ≤ Real.sqrt len := by
    simpa only [Real.sqrt_mul (sq_nonneg scale), Real.sqrt_sq hscale.le] using Real.sqrt_le_sqrt hlength
  apply (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.sqrt_pos.mpr (sub_pos.mpr has)))).mpr
  calc
    _ = (d / Real.sqrt len) * (scale * Real.sqrt (s - a)) := by ring
    _ ≤ (d / Real.sqrt len) * Real.sqrt len :=
      mul_le_mul_of_nonneg_left hsqrt (div_nonneg hd.le (Real.sqrt_nonneg _))
    _ = d := div_mul_cancel₀ _ (Real.sqrt_pos.mpr hlen).ne'

set_option maxHeartbeats 1600000 in
/-- A sufficiently large low-pass gradient forces the first energy hit in
    a finite registry of intermediate dyadic scales. -/
theorem SolvesOn.exists_intermediate_annular_first_hit_of_strain
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 ≤ ν)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        36 * cellIntegral 0 (gradientSquared (fun y => u (y, r))) ≤ δ ^ 2 * periodicDyadicScale j ∧
        ∃ t ∈ Ioc r s,
          periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k) =
            δ ^ 2 ∧
          ∀ i : ℤ, parent ^ θ ≤ periodicDyadicScale i → periodicDyadicScale i ≤ parent / K → ∀ q ∈ Ico r t,
            periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, q)) k) <
              δ ^ 2 := by
  classical
  obtain ⟨Cmass, hCmass, hmass⟩ := exists_uniform_dyadicBand_energy_of_mass
  obtain ⟨C, hC, hAffine⟩ := hu.exists_periodicLowFrequencyVelocity_affine_bounds hν
  let K₀ := 2 + 6 * Cmass * δ / c₀
  have hK₀ : 2 ≤ K₀ := le_add_of_nonneg_right (by positivity)
  refine ⟨K₀, hK₀, fun K hKlarge r hr => ?_⟩
  have hK : 2 ≤ K := hK₀.trans hKlarge
  have hKpos : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le hK
  have hKstrong : 6 * Cmass * δ < c₀ * K ^ 2 := by
    have hlt : 6 * Cmass * δ / c₀ < K :=
      (show 6 * Cmass * δ / c₀ < K₀ by dsimp only [K₀]; linarith).trans_le hKlarge
    have hsq : K ≤ K ^ 2 := by
      rw [pow_two]
      exact le_mul_of_one_le_right hKpos.le (by linarith)
    exact ((div_lt_iff₀ hc₀).mp hlt).trans_le (by simpa only [mul_comm] using mul_le_mul_of_nonneg_left hsq hc₀.le)
  let g := 2 - θ * (5 / 2)
  have hg : 0 < g := by dsimp only [g]; linarith
  let C' := C * (4 : ℝ) ^ (5 / 2 : ℝ)
  have hdecay : Tendsto (fun parent : ℝ => C' * parent ^ (-g)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop hg).const_mul C'
  have hsmall : ∀ᶠ parent : ℝ in atTop, C' * parent ^ (-g) < c₀ / 2 :=
    (tendsto_order.mp hdecay).2 _ (half_pos hc₀)
  let G := cellIntegral 0 (gradientSquared (fun x => u (x, r)))
  have hgrow : ∀ᶠ parent : ℝ in atTop, max 1 (36 * G / δ ^ 2 + 1) ≤ parent ^ θ :=
    (tendsto_atTop.mp (tendsto_rpow_atTop hθ₀)) _
  have hseparate : ∀ᶠ parent : ℝ in atTop, 4 * K ≤ parent ^ (1 - θ) :=
    (tendsto_atTop.mp (tendsto_rpow_atTop (show 0 < 1 - θ by linarith))) _
  obtain ⟨Λ₀, hΛ₀⟩ := eventually_atTop.mp (hsmall.and (hgrow.and hseparate))
  refine ⟨max 1 Λ₀, le_max_left _ _, ?_⟩
  intro parent hparent s hs x hstrain
  obtain ⟨hparentsmall, hparentgrow, hparentseparate⟩ := hΛ₀ parent ((le_max_right _ _).trans hparent)
  have hparentone : 1 ≤ parent := (le_max_left _ _).trans hparent
  have hparentpos : 0 < parent := zero_lt_one.trans_le hparentone
  let M := parent ^ θ
  let U := parent / K
  have hM : 1 ≤ M := (le_max_left _ _).trans hparentgrow
  have hU : 0 < U := div_pos hparentpos hKpos
  have hMU : 4 * M ≤ U := by
    apply (le_div_iff₀ hKpos).mpr
    calc
      4 * M * K = (4 * K) * M := by ring
      _ ≤ parent ^ (1 - θ) * M := mul_le_mul_of_nonneg_right hparentseparate (zero_le_one.trans hM)
      _ = parent := by
        dsimp only [M]
        rw [← Real.rpow_add hparentpos, sub_add_cancel, Real.rpow_one]
  let w (y : Space) := u (y, s)
  let A := fderiv ℝ (periodicLowFrequencyVelocity U w) x
  let B := fderiv ℝ (periodicLowFrequencyVelocity (4 * M) w) x
  have hlow : ‖B‖ < c₀ / 2 * parent ^ 2 := by
    calc
      _ ≤ C * (4 * M) ^ (5 / 2 : ℝ) :=
        (hAffine s ⟨hr.1.trans hs.1.le, hs.2⟩ (4 * M) (by linarith) x).1
      _ = (C' * parent ^ (-g)) * parent ^ 2 := by
        rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 4) (zero_le_one.trans hM)]
        dsimp only [M, C']
        rw [← Real.rpow_mul hparentpos.le, ← Real.rpow_natCast parent 2, mul_assoc, mul_assoc,
          ← Real.rpow_add hparentpos]
        have hexp : -g + ((2 : ℕ) : ℝ) = θ * (5 / 2) := by
          dsimp only [g]
          norm_num only [Nat.cast_ofNat]
          ring
        rw [hexp]
      _ < _ := mul_lt_mul_of_pos_right hparentsmall (sq_pos_of_pos hparentpos)
  have hlower : c₀ / 2 * parent ^ 2 < ‖A - B‖ := by
    have hadd := norm_add_le (A - B) B
    rw [sub_add_cancel] at hadd
    change c₀ * parent ^ 2 ≤ ‖A‖ at hstrain
    linarith only [hadd, hstrain, hlow]
  let Q := annularCutoffModes U \ annularCutoffModes (4 * M)
  have hQ (k : WaveVector) (hk : k ∈ Q) : 4 * M ≤ frequencyMagnitude k ∧ frequencyMagnitude k ≤ U := by
    obtain ⟨hupper, hlower⟩ := Finset.mem_sdiff.mp hk
    obtain ⟨hne, hfreq⟩ := mem_annularCutoffModes.mp hupper
    exact ⟨(lt_of_not_ge fun h => hlower (mem_annularCutoffModes.mpr ⟨hne, h⟩)).le, hfreq⟩
  have hQmass : Cmass * δ * U < ∑ k ∈ Q, ‖velocityFourierCoeff w k‖ := by
    by_contra! hle
    have hfactor : 3 * Cmass * δ < c₀ / 2 * K ^ 2 := by linarith only [hKstrong]
    have hKU : K * U = parent := by dsimp only [U]; field_simp
    have hbound : ‖A - B‖ < c₀ / 2 * parent ^ 2 := calc
      _ ≤ 3 * U * ∑ k ∈ Q, ‖velocityFourierCoeff w k‖ :=
        norm_fderiv_periodicLowFrequencyVelocity_cutoff_sub_le hMU hU.le w x
      _ ≤ 3 * U * (Cmass * δ * U) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (3 * Cmass * δ) * U ^ 2 := by ring
      _ < (c₀ / 2 * K ^ 2) * U ^ 2 := mul_lt_mul_of_pos_right hfactor (sq_pos_of_pos hU)
      _ = _ := by rw [mul_assoc, ← mul_pow, hKU]
    exact (not_lt_of_ge hlower.le) hbound
  obtain ⟨j, hjM, hjU, hjhit⟩ := hmass hM hMU hδ.le Q hQ hQmass
  obtain ⟨jmax, hjmax⟩ := exists_mem_Ico_zpow hU (by norm_num : (1 : ℝ) < 2)
  change periodicDyadicScale jmax ≤ U ∧ U < periodicDyadicScale (jmax + 1) at hjmax
  let J := (Finset.Icc (0 : ℤ) jmax).filter (fun i => M ≤ periodicDyadicScale i)
  have hJ (i : ℤ) : i ∈ J ↔ M ≤ periodicDyadicScale i ∧ periodicDyadicScale i ≤ U := by
    constructor
    · intro hi
      obtain ⟨hi, hlow⟩ := Finset.mem_filter.mp hi
      exact ⟨hlow, (periodicDyadicScale_mono (Finset.mem_Icc.mp hi).2).trans hjmax.1⟩
    · rintro ⟨hlo, hhi⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_Icc.mpr ⟨?_, ?_⟩, hlo⟩
      · by_contra! hi
        have hlt : periodicDyadicScale i < 1 := by
          simpa only [periodicDyadicScale, zpow_zero] using
            zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hi
        exact (not_lt_of_ge (hM.trans hlo)) hlt
      · by_contra! hi
        exact (not_lt_of_ge hhi) (hjmax.2.trans_le (periodicDyadicScale_mono (by omega)))
  let e (i : ℤ) (t : ℝ) :=
    periodicDyadicScale i * ∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, t)) k
  have heNonneg (i : ℤ) (t : ℝ) : 0 ≤ e i t :=
    mul_nonneg (periodicDyadicScale_pos i).le (Finset.sum_nonneg fun k _ => velocityModeEnergy_nonneg _ k)
  have heCont (i : ℤ) : ContinuousOn (e i) (Icc r s) := by
    apply continuousOn_const.mul
    apply continuousOn_finset_sum
    intro k _
    unfold velocityModeEnergy
    apply continuousOn_finset_sum
    intro d _
    exact ((continuous_apply d).comp_continuousOn
      ((hu.continuousOn_velocityFourierCoeff hs.2 k).mono (Icc_subset_Icc_left hr.1))).norm.pow 2
  have hreset (i : ℤ) (hi : i ∈ J) : 36 * G < δ ^ 2 * periodicDyadicScale i := by
    have hthreshold : 36 * G / δ ^ 2 + 1 ≤ periodicDyadicScale i :=
      ((le_max_right _ _).trans hparentgrow).trans (hJ i |>.mp hi).1
    have hlt := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp (show 36 * G / δ ^ 2 < periodicDyadicScale i by linarith)
    simpa only [mul_comm] using hlt
  have heReset (i : ℤ) (hi : i ∈ J) : |e i r| < δ ^ 2 := by
    rw [abs_of_nonneg (heNonneg i r)]
    let wr (y : Space) := u (y, r)
    let a (k : WaveVector) := frequencyMagnitude k ^ 2 * velocityModeEnergy wr k
    have ha (k : WaveVector) : 0 ≤ a k := mul_nonneg (sq_nonneg _) (velocityModeEnergy_nonneg _ k)
    have hw := hu.smoothPeriodicSolenoidal_slice hr
    have hsum : HasSum a G := frequency_sq_mul_velocityModeEnergy_hasSum hw.1 hw.2.1 0
    have hG : 0 ≤ G := hsum.tsum_eq ▸ tsum_nonneg ha
    have hre : periodicDyadicScale i * e i r ≤ G := calc
      _ = ∑ k ∈ periodicDyadicBandModes i, periodicDyadicScale i ^ 2 * velocityModeEnergy wr k := by
        dsimp only [e, wr]
        rw [← Finset.mul_sum, pow_two, mul_assoc]
      _ ≤ ∑ k ∈ periodicDyadicBandModes i, a k := by
        refine Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right ?_ (velocityModeEnergy_nonneg _ k)
        exact pow_le_pow_left₀ (periodicDyadicScale_pos i).le (mem_periodicDyadicBandModes.mp hk).1.le 2
      _ ≤ G := (hsum.summable.sum_le_tsum _ (fun k _ => ha k)).trans_eq hsum.tsum_eq
    have hlt : periodicDyadicScale i * e i r < periodicDyadicScale i * δ ^ 2 :=
      hre.trans_lt (by linarith only [hG, hreset i hi])
    exact lt_of_mul_lt_mul_left hlt (periodicDyadicScale_pos i).le
  obtain ⟨i, hi, t, ht, hhit, hbefore⟩ :=
    exists_first_registry_crossing_of_below_reset J e (fun _ => δ ^ 2) (fun i _ => heCont i) heReset
      ⟨j, (hJ j).mpr ⟨hjM, hjU⟩, s, ⟨hs.1.le, le_rfl⟩, by
        rw [abs_of_nonneg (heNonneg j s)]
        exact hjhit⟩
  obtain ⟨hiM, hiU⟩ := (hJ i).mp hi
  refine ⟨i, hiM, hiU, (hreset i hi).le, t, ht, ?_, ?_⟩
  · simpa only [abs_of_nonneg (heNonneg i t)] using hhit
  · intro j hjM hjU q hq
    simpa only [abs_of_nonneg (heNonneg j q)] using hbefore j ((hJ j).mpr ⟨hjM, hjU⟩) q hq

/-- A strain hit at the parent scale produces a charged annular test after
    reset. Its normalized heat length and test norm are fixed by the
    viscosity and the annular threshold. -/
theorem SolvesOn.exists_annular_source_bundle_of_strain_hit
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        ∃ t ∈ Ioc r s,
          periodicDyadicScale j * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k) =
            δ ^ 2 ∧
          (∀ i : ℤ, parent ^ θ ≤ periodicDyadicScale i → periodicDyadicScale i ≤ parent / K → ∀ q ∈ Ico r t,
            periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, q)) k) <
              δ ^ 2) ∧
          hu.HasAnnularHeatSourceBundle (periodicDyadicScale j) δ r t := by
  obtain ⟨K₀, hK₀, hlarge⟩ :=
    hu.exists_intermediate_annular_first_hit_of_strain hν.le hθ₀ hθ₁ hc₀ hδ
  refine ⟨K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hhit⟩ := hlarge K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent s hs x hstrain => ?_⟩
  obtain ⟨j, hjM, hjU, hreset, t, ht, he, hbefore⟩ := hhit parent hparent s hs x hstrain
  refine ⟨j, hjM, hjU, t, ht, he, hbefore, ?_⟩
  exact hu.hasAnnularHeatSourceBundle_of_first_band_hit hν hmean (periodicDyadicScale_pos j) hδ
    hr.1 ht.1 (ht.2.trans_lt hs.2) (periodicDyadicBandModes j)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).1.le)
    (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    hreset he (hbefore j hjM hjU)

private theorem SolvesOn.exists_strain_hit_annular_heat_test
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    let frontier := annularHeatInputFrontier (δ / 2) duration
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        ∃ t ∈ Ioc r s,
          let scale := periodicDyadicScale j
          let D := periodicDyadicBandModes j
          let a := ownershipHeatWindowStart ν 1 δ δ scale r t
          scale * (∑ k ∈ D, velocityModeEnergy (fun y => u (y, t)) k) = δ ^ 2 ∧
          (∀ i : ℤ, parent ^ θ ≤ periodicDyadicScale i → periodicDyadicScale i ≤ parent / K → ∀ z ∈ Ico r t,
            periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, z)) k) < δ ^ 2) ∧
          1 ≤ scale ∧ r ≤ a ∧ a < t ∧ scale ^ 2 * (t - a) ≤ duration ∧
          cellIntegral 0 (gradientSquared (fun x => u (x, r))) < scale * frontier ∧
          ∃ v : WaveVector → ComplexVelocity, (∀ k ∈ D, waveDot k (v k) = 0) ∧
            scale ^ 3 * (∑ k ∈ D, ‖v k‖ ^ 2) ≤ 1 ∧
            let c (z : ℝ) := velocityFourierCoeff (fun x => u (x, z))
            let G (z : ℝ) (k : WaveVector) := heatFactor ν (t - z) k • v k
            δ / 2 ≤ scale ^ 2 * ‖∫ z in Ioc a t, periodicBandPairing D (G z) (fullProjectedConvection (c z) (c z))‖ := by
  intro duration frontier
  have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
  have hfrontier : 0 < frontier := by dsimp only [frontier, annularHeatInputFrontier]; positivity
  obtain ⟨K₀, hK₀, hhit⟩ := hu.exists_intermediate_annular_first_hit_of_strain hν.le hθ₀ hθ₁ hc₀ hδ
  refine ⟨K₀, hK₀, fun K hK r hr => ?_⟩
  let E := cellIntegral 0 (gradientSquared (fun y => u (y, r)))
  obtain ⟨Λ, hΛ, hfirst⟩ := hhit K hK r hr
  obtain ⟨L, hL⟩ := eventually_atTop.mp
    ((tendsto_atTop.mp (tendsto_rpow_atTop hθ₀)) (max 1 (E / frontier + 1)))
  refine ⟨max Λ L, hΛ.trans (le_max_left _ _), fun parent hp s hs x hx => ?_⟩
  obtain ⟨j, hjlo, hjhi, hreset, t, ht, he, hbefore⟩ := hfirst parent ((le_max_left _ _).trans hp) s hs x hx
  let scale := periodicDyadicScale j
  let D := periodicDyadicBandModes j
  have hparent := (hL parent ((le_max_right _ _).trans hp)).trans hjlo
  have hscale : 1 ≤ scale := (le_max_left _ _).trans hparent
  have hresetInput : E < scale * frontier :=
    (div_lt_iff₀ hfrontier).mp
      ((lt_add_of_pos_right (E / frontier) zero_lt_one).trans_le ((le_max_right _ _).trans hparent))
  have hscalePos := zero_lt_one.trans_le hscale
  have htT := ht.2.trans_lt hs.2
  obtain ⟨v, hsol, hprofile, hcap, hterm⟩ :=
    hu.exists_annular_heat_terminal_test_of_first_band_hit hscalePos hδ hr.1 ht.1 htT D he (hbefore j hjlo hjhi)
  have hlo (k : WaveVector) (hk : k ∈ D) : 1 * scale ≤ frequencyMagnitude k := by
    rw [one_mul]
    exact (mem_periodicDyadicBandModes.mp hk).1.le
  have hsmall := hu.norm_scaled_periodicBandPairing_heat_at_reset_le_half (ρ := 1) (B := 1)
    hν.le zero_lt_one hscalePos hr ht.1.le hδ.le D v hlo hprofile (by simpa using hreset)
  have hphys := hu.annular_heat_window_convection_charge hν zero_lt_one hscalePos hr.1 ht.1 htT hδ hδ D v
    hlo hcap hsmall hterm
  let a := ownershipHeatWindowStart ν 1 δ δ scale r t
  obtain ⟨ha, hat, hwidth⟩ := ownershipHeatWindowStart_bounds (A := δ) (M := δ) hν zero_lt_one hscalePos ht.1
  have hlen : scale ^ 2 * (t - a) ≤ duration := by
    change scale ^ 2 * (t - t) - scale ^ 2 * (a - t) ≤ duration at hwidth
    linarith only [hwidth]
  exact ⟨j, hjlo, hjhi, t, ht, he, hbefore, hscale, ha, hat, hlen, hresetInput, v, hsol,
    by simpa only [one_pow] using hprofile, hphys⟩

/-- At the first annular hit generated by a strain crossing, the clipped
    heat test gives a payment or a signed earlier velocity crossing. -/
theorem SolvesOn.exists_strain_hit_amplified_payment_or_signed_velocity_parent
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) (base : Space) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    let frontier := annularHeatInputFrontier (δ / 2) duration
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        ∃ t ∈ Ioc r s,
          let scale := periodicDyadicScale j
          let a := ownershipHeatWindowStart ν 1 δ δ scale r t
          scale * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k) = δ ^ 2 ∧
            1 ≤ scale ∧ ∃ v : WaveVector → ComplexVelocity,
              ∀ ratio ≥ (8 : ℝ), (ν * (δ / 2) * ratio ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ ≤
                  (dissipationMeasure T ν base u (Ioc a t)).toReal ∨
                AnnularHeatSignedCutoffWork ν u (periodicDyadicBandModes j) v scale a t ratio (δ / 2) ∧
                  AnnularVelocityParent u r t scale ratio (Real.sqrt frontier / (4 * ratio)) frontier := by
  intro duration frontier
  have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
  obtain ⟨K₀, hK₀, hhit⟩ := hu.exists_strain_hit_annular_heat_test hν hθ₀ hθ₁ hc₀ hδ
  refine ⟨K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hfirst⟩ := hhit K hK r hr
  refine ⟨Λ, hΛ, fun parent hp s hs x hx => ?_⟩
  obtain ⟨j, hjlo, hjhi, t, ht, he, _, hscale, ha, hat, hlen, hreset, v, hsol, hprofile, hphys⟩ :=
    hfirst parent hp s hs x hx
  refine ⟨j, hjlo, hjhi, t, ht, he, hscale, v, fun ratio hratio => ?_⟩
  exact hu.annular_heat_charge_amplified_payment_or_signed_velocity_parent hν hmean hscale hr.1 ha hat
    (ht.2.trans_lt hs.2) hratio (half_pos hδ) hduration hlen base _ (periodicDyadicBandModes_zero_notMem j)
    v (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le) hsol hprofile hphys hreset

theorem SolvesOn.exists_strain_hit_amplified_payment_or_velocity_parent
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) (base : Space) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    let frontier := annularHeatInputFrontier (δ / 2) duration
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ), ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        ∃ t ∈ Ioc r s,
          let scale := periodicDyadicScale j
          let a := ownershipHeatWindowStart ν 1 δ δ scale r t
          scale * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k) = δ ^ 2 ∧
            ∀ ratio ≥ (8 : ℝ), (ν * (δ / 2) * ratio ^ 2 / (1152 * Real.sqrt 8000)) * scale⁻¹ ≤
                (dissipationMeasure T ν base u (Ioc a t)).toReal ∨
              AnnularVelocityParent u r t scale ratio (Real.sqrt frontier / (4 * ratio)) frontier := by
  intro duration frontier
  obtain ⟨K₀, hK₀, hhit⟩ :=
    hu.exists_strain_hit_amplified_payment_or_signed_velocity_parent hν hmean hθ₀ hθ₁ hc₀ hδ base
  refine ⟨K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hfirst⟩ := hhit K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent s hs x hstrain => ?_⟩
  obtain ⟨j, hjlo, hjhi, t, ht, he, _, v, hroute⟩ := hfirst parent hparent s hs x hstrain
  refine ⟨j, hjlo, hjhi, t, ht, he, fun ratio hratio => ?_⟩
  rcases hroute ratio hratio with hpay | ⟨_, hparent⟩
  · exact Or.inl hpay
  · exact Or.inr hparent

/-- The signed heat test and the earlier velocity test at the same power
    cutoff of the annulus regenerated from strain. -/
def SignedStrainPowerParent (ν : ℝ) (u : Velocity) (r s δ C : ℝ) (j : ℤ) : Prop :=
  let scale := periodicDyadicScale j
  let a := ownershipHeatWindowStart ν 1 δ δ scale r s
  let ratio := C * Real.sqrt scale
  let frontier := annularHeatInputFrontier (δ / 2) (ownershipHeatWindowLength ν 1 δ δ)
  ∃ v : WaveVector → ComplexVelocity,
    AnnularHeatSignedCutoffWork ν u (periodicDyadicBandModes j) v scale a s ratio (δ / 2) ∧
      AnnularVelocityParent u r s scale ratio (Real.sqrt frontier / (4 * ratio)) frontier

/-- A single constant chosen before the strain hit makes the amplified payment
    reach a prescribed physical floor. The other branch carries the signed
    heat work and an earlier velocity test with support at the power cutoff. -/
theorem SolvesOn.exists_strain_hit_fixed_payment_or_signed_power_parent
    {T ν θ c₀ δ ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hε : 0 < ε) (base : Space) :
    ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ),
      ∀ parent ≥ Λ, ∀ s ∈ Ioo r T, ∀ x : Space,
      c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
      ∃ j : ℤ, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
        ∃ t ∈ Ioc r s,
          let scale := periodicDyadicScale j
          let a := ownershipHeatWindowStart ν 1 δ δ scale r t
          scale * (∑ k ∈ periodicDyadicBandModes j, velocityModeEnergy (fun y => u (y, t)) k) = δ ^ 2 ∧
            (ε ≤ (dissipationMeasure T ν base u (Ioc a t)).toReal ∨
              SignedStrainPowerParent ν u r t δ C j) := by
  obtain ⟨C, hC, hcutoff⟩ := exists_annularHeat_power_cutoff hν (half_pos hδ) hε
  obtain ⟨K₀, hK₀, hhit⟩ :=
    hu.exists_strain_hit_amplified_payment_or_signed_velocity_parent hν hmean hθ₀ hθ₁ hc₀ hδ base
  refine ⟨C, hC, K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hfirst⟩ := hhit K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent s hs x hstrain => ?_⟩
  obtain ⟨j, hjlo, hjhi, t, ht, he, hscale, v, hroute⟩ := hfirst parent hparent s hs x hstrain
  obtain ⟨hsep, hpayFloor⟩ := hcutoff (periodicDyadicScale j) hscale
  refine ⟨j, hjlo, hjhi, t, ht, he, ?_⟩
  rcases hroute (C * Real.sqrt (periodicDyadicScale j)) hsep with hpay | hparent
  · exact Or.inl (hpayFloor.trans hpay)
  · exact Or.inr ⟨v, hparent⟩

set_option maxHeartbeats 1900000 in
/-- Choose a finite family of packet registries on the whole regular prefix
    before the strain crossing. The unpaid alternative keeps the exact
    packet bundle, its first-hit record, and the velocity test at that record. -/
theorem SolvesOn.exists_strain_hit_fixed_payment_or_registered_power_parent
    {T ν θ c₀ δ ε : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) (hε : 0 < ε) (base : Space) :
    let duration := ownershipHeatWindowLength ν 1 δ δ
    ∃ C ≥ (8 : ℝ), ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∀ r ∈ Ico 0 T, ∃ Λ ≥ (1 : ℝ),
      ∀ parent ≥ Λ, ∀ endTime ∈ Ioo r T,
        ∃ J : Finset ℤ, ∃ stages : ∀ j ∈ J, AnnularHeatInputRegistry hu r endTime (periodicDyadicScale j)
          (C * Real.sqrt (periodicDyadicScale j)) (δ / 2) duration,
          ∀ s ∈ Ioc r endTime, ∀ x : Space,
            c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖ →
            ∃ j : ℤ, ∃ hj : j ∈ J, parent ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ parent / K ∧
              ∃ q ∈ Ioc r s,
                let D := periodicDyadicBandModes j
                let a := ownershipHeatWindowStart ν 1 δ δ (periodicDyadicScale j) r q
                periodicDyadicScale j * (∑ k ∈ D, velocityModeEnergy (fun y => u (y, q)) k) = δ ^ 2 ∧
                (∀ i : ℤ, parent ^ θ ≤ periodicDyadicScale i → periodicDyadicScale i ≤ parent / K → ∀ z ∈ Ico r q,
                  periodicDyadicScale i * (∑ k ∈ periodicDyadicBandModes i, velocityModeEnergy (fun y => u (y, z)) k) < δ ^ 2) ∧
                (ε ≤ (dissipationMeasure T ν base u (Ioc a q)).toReal ∨
                  ∃ v : WaveVector → ComplexVelocity, AnnularRecordedHeatInput (stages j hj) a q D v) := by
  classical
  intro duration
  have hduration : 0 < duration := ownershipHeatWindowLength_pos hν zero_lt_one
  obtain ⟨C, hC, hcutoff⟩ := exists_annularHeat_power_cutoff hν (half_pos hδ) hε
  obtain ⟨K₀, hK₀, hhit⟩ := hu.exists_strain_hit_annular_heat_test hν hθ₀ hθ₁ hc₀ hδ
  refine ⟨C, hC, K₀, hK₀, fun K hK r hr => ?_⟩
  obtain ⟨Λ, hΛ, hfirst⟩ := hhit K hK r hr
  refine ⟨Λ, hΛ, fun parent hparent endTime hprefix => ?_⟩
  have hK₀' : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le (hK₀.trans hK)
  have hU : 0 < parent / K := div_pos (zero_lt_one.trans_le (hΛ.trans hparent)) hK₀'
  obtain ⟨jmax, hjmax⟩ := exists_mem_Ico_zpow hU (by norm_num : (1 : ℝ) < 2)
  change periodicDyadicScale jmax ≤ parent / K ∧ parent / K < periodicDyadicScale (jmax + 1) at hjmax
  let J := Finset.Icc (0 : ℤ) jmax
  let stages (j : ℤ) (_ : j ∈ J) := Classical.choice (hu.exists_annularHeatInputRegistry
    (scale := periodicDyadicScale j) (ratio := C * Real.sqrt (periodicDyadicScale j))
    hr.1 hprefix.2 (half_pos hδ) hduration)
  refine ⟨J, stages, fun s hs x hx => ?_⟩
  have hsT := hs.2.trans_lt hprefix.2
  obtain ⟨j, hjlo, hjhi, q, hq, he, hbefore, hscale, ha, haq, hlen, hreset, v, hsol, hprofile, hphys⟩ :=
    hfirst parent hparent s ⟨hs.1, hsT⟩ x hx
  have hj₀ : 0 ≤ j := by
    by_contra! hneg
    have hlt : periodicDyadicScale j < 1 := by
      simpa only [periodicDyadicScale, zpow_zero] using
        zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) hneg
    exact hlt.not_ge hscale
  have hjmax' : j ≤ jmax := by
    by_contra! hlarge
    exact (hjmax.2.trans_le (periodicDyadicScale_mono (by omega : jmax + 1 ≤ j))).not_ge hjhi
  have hj : j ∈ J := Finset.mem_Icc.mpr ⟨hj₀, hjmax'⟩
  obtain ⟨hsep, hpayFloor⟩ := hcutoff (periodicDyadicScale j) hscale
  rcases hu.annular_heat_charge_amplified_payment_or_recorded_input hν hmean hscale hr.1 ha haq
    (hq.2.trans_lt hsT) (hq.2.trans hs.2) hsep (half_pos hδ) hduration hlen base _
    (periodicDyadicBandModes_zero_notMem j) v (fun k hk => (mem_periodicDyadicBandModes.mp hk).2.le)
    hsol hprofile hphys hreset (stages j hj) with hpay | hrecord
  · exact ⟨j, hj, hjlo, hjhi, q, hq, he, hbefore, Or.inl (hpayFloor.trans hpay)⟩
  · exact ⟨j, hj, hjlo, hjhi, q, hq, he, hbefore, Or.inr ⟨v, hrecord⟩⟩

/-- On a bounded segment of the parent clock, an affine ellipticity hit
    forces enough strain to regenerate an annular source after reset. -/
theorem SolvesOn.exists_annular_source_bundle_of_short_affine_crossing
    {T ν r θ δ E W : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hr : r ∈ Ico 0 T) (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hδ : 0 < δ)
    (hE : 1 < E) (hW : 0 < W) :
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀, ∃ Λ ≥ (1 : ℝ), ∀ (scale : ℝˣ), Λ ≤ (scale : ℝ) →
      ∀ {origin a b : ℝ}, a ≤ b → b - a ≤ W → r < physicalTime scale origin a →
      MapsTo (physicalTime scale origin) (Icc a b) (Ico 0 T) →
      ∀ (center : ℝ → Space) (frame : ℝ → Space ≃L[ℝ] Space),
        ContinuousOn center (Icc a b) → frame a = ContinuousLinearEquiv.refl ℝ Space →
        (∀ t ∈ Icc a b, HasDerivWithinAt (fun q => (frame q).toContinuousLinearMap)
          (((scale : ℝ)⁻¹ ^ 2 • fderiv ℝ (periodicLowFrequencyVelocity ((scale : ℝ) / K)
            (fun x => u (x, physicalTime scale origin t))) (center t)).comp
              (frame t).toContinuousLinearMap) (Icc a b) t) →
        E ≤ affineFrameEllipticity (frame b) →
        ∃ q ∈ Ioc a b, affineFrameEllipticity (frame q) = E ∧
          (∀ t ∈ Ico a q, affineFrameEllipticity (frame t) < E) ∧
          ∃ j : ℤ, (scale : ℝ) ^ θ ≤ periodicDyadicScale j ∧ periodicDyadicScale j ≤ (scale : ℝ) / K ∧
            ∃ τ ∈ Ioc r (physicalTime scale origin q), hu.HasAnnularHeatSourceBundle (periodicDyadicScale j) δ r τ := by
  let c₀ := (1 - E⁻¹) / (2 * E * W)
  have hEpos := zero_lt_one.trans hE
  have hgap : 0 < 1 - E⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ hE)
  have hc₀ : 0 < c₀ := div_pos hgap (by positivity)
  obtain ⟨K₀, hK₀, hlarge⟩ :=
    hu.exists_annular_source_bundle_of_strain_hit hν hmean hθ₀ hθ₁ hc₀ hδ
  refine ⟨K₀, hK₀, fun K hK => ?_⟩
  have hKpos : 0 < K := (by norm_num : (0 : ℝ) < 2).trans_le (hK₀.trans hK)
  obtain ⟨Λ, hΛ, hregenerate⟩ := hlarge K hK r hr
  refine ⟨max Λ K, hΛ.trans (le_max_left _ _), ?_⟩
  intro scale hscale origin a b hab hwidth hafter hclock center frame hc hframe hder hEnd
  have hΛscale : Λ ≤ (scale : ℝ) := (le_max_left _ _).trans hscale
  have hM : 1 ≤ (scale : ℝ) / K := (le_div_iff₀ hKpos).mpr (by simpa using (le_max_right Λ K).trans hscale)
  let clock := physicalTime scale origin
  let A (t : ℝ) := fderiv ℝ (periodicLowFrequencyVelocity ((scale : ℝ) / K)
    (fun x => u (x, clock t))) (center t)
  obtain ⟨q, hq, hFrontier, hbefore, hbudget⟩ :=
    hu.exists_first_periodicLowFrequency_affineFrame_crossing hν.le hM hab hE scale center frame
      hclock hc hframe hder hEnd
  change 1 - E⁻¹ ≤ E * ((scale : ℝ)⁻¹ ^ 2 * ∫ t in a..q, ‖A t‖) at hbudget
  refine ⟨q, hq, hFrontier, hbefore, ?_⟩
  have hsub : Icc a q ⊆ Icc a b := Icc_subset_Icc_right hq.2
  have hA := hu.continuousOn_periodicLowFrequencyStrain hν.le hM hab scale center hclock hc
  have hpoint : ∃ t ∈ Icc a q, c₀ * (scale : ℝ) ^ 2 ≤ ‖A t‖ := by
    by_contra! h
    have hint : IntervalIntegrable (fun t => ‖A t‖) volume a q := by
      apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hq.1.le]
      exact (hA.mono hsub).norm
    have hI : (∫ t in a..q, ‖A t‖) ≤ c₀ * (scale : ℝ) ^ 2 * W := calc
      _ ≤ ∫ _ in a..q, c₀ * (scale : ℝ) ^ 2 :=
        intervalIntegral.integral_mono_on hq.1.le hint intervalIntegrable_const (fun t ht => (h t ht).le)
      _ = (q - a) * (c₀ * (scale : ℝ) ^ 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm _ W]
        exact mul_le_mul_of_nonneg_right (sub_le_sub_right hq.2 a |>.trans hwidth) (by positivity)
    have hupper := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hI (sq_nonneg (scale : ℝ)⁻¹)) hEpos.le
    have hcancel : E * ((scale : ℝ)⁻¹ ^ 2 * (c₀ * (scale : ℝ) ^ 2 * W)) = (1 - E⁻¹) / 2 := by
      dsimp only [c₀]
      field_simp [Units.ne_zero scale, hEpos.ne', hW.ne']
    rw [hcancel] at hupper
    linarith only [hupper, hbudget, hgap]
  obtain ⟨t, ht, hstrain⟩ := hpoint
  have hmono := physicalTime_monotone (scale : ℝ) origin
  have htreg : clock t ∈ Ioo r T := ⟨hafter.trans_le (hmono ht.1), (hclock (hsub ht)).2⟩
  obtain ⟨j, hjlo, hjhi, τ, hτ, _, _, hbundle⟩ :=
    hregenerate scale hΛscale (clock t) htreg (center t) hstrain
  exact ⟨j, hjlo, hjhi, τ, ⟨hτ.1, hτ.2.trans (hmono ht.2)⟩, hbundle⟩

/-- Arbitrarily late strain hits at arbitrarily large scales generate
    strictly ordered paid heat windows. The same buffer works after every
    reset, and each selected window retains its finite source bundle. -/
theorem SolvesOn.exists_chronological_paid_heat_windows_of_strain
    {T ν θ c₀ δ : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hT : 0 < T) (hν : 0 < ν) (hmean : velocityFourierCoeff u₀ 0 = 0)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 4 / 5) (hc₀ : 0 < c₀) (hδ : 0 < δ) (base : Space) :
    ∃ K₀ ≥ (2 : ℝ), ∀ K ≥ K₀,
      (∀ r ∈ Ico 0 T, ∀ L : ℝ, ∃ parent ≥ L, ∃ s ∈ Ioo r T, ∃ x : Space,
        c₀ * parent ^ 2 ≤ ‖fderiv ℝ (periodicLowFrequencyVelocity (parent / K) (fun y => u (y, s))) x‖) →
      ∃ w : ℕ → PaidStoppingInterval (dissipationMeasure T ν base u) T (annularHeatRootCharge ν δ),
        (∀ n, ∃ r ∈ Ico 0 T, r ≤ (w n).left ∧
          (w n).left = ownershipHeatWindowStart ν 1 δ δ (w n).scale r (w n).right ∧
          hu.HasAnnularHeatSourceBundle (w n).scale δ r (w n).right) ∧
        (∀ n, (w n).right < (w (n + 1)).left) ∧
        Tendsto (fun n => (w n).scale) atTop atTop ∧ Tendsto (fun n => (w n).left) atTop (𝓝 T) ∧
        Summable (fun n => (w n).scale⁻¹) ∧
        (∑' n, (w n).scale⁻¹) ≤ (cellEnergy base u₀ / 2) / annularHeatRootCharge ν δ := by
  obtain ⟨K₀, hK₀, hregenerate⟩ := hu.exists_annular_source_bundle_of_strain_hit hν hmean hθ₀ hθ₁ hc₀ hδ
  refine ⟨K₀, hK₀, fun K hK hstrain => ?_⟩
  let P (w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularHeatRootCharge ν δ)) : Prop :=
    ∃ r ∈ Ico 0 T, r ≤ w.left ∧ w.left = ownershipHeatWindowStart ν 1 δ δ w.scale r w.right ∧
      hu.HasAnnularHeatSourceBundle w.scale δ r w.right
  suffices hrestart : ∀ r ∈ Ico 0 T, ∀ L : ℝ,
      ∃ w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularHeatRootCharge ν δ),
        P w ∧ r < w.left ∧ L ≤ w.scale by
    obtain ⟨w, hw, hchrono, hscale, hleft⟩ := exists_chronological_paid_intervals_with hT P hrestart
    have hcharge : 0 < annularHeatRootCharge ν δ := by unfold annularHeatRootCharge; positivity
    let c := chargedScaleChain_of_chronological_intervals hu hν.le base (by norm_num : (1 : ℝ) < 2)
      hcharge w hchrono hscale
    have hsum := reciprocal_budget c.scalePositive c.rootChargePositive c.rootPayment c.prefixBudget
    refine ⟨w, hw, hchrono, hscale, hleft, hsum.1, ?_⟩
    simpa only [c, chargedScaleChain_of_chronological_intervals, chargedScaleChain_of_dissipation_payments,
      Nat.cast_one, one_mul] using hsum.2
  intro r hr L
  let reset := (r + T) / 2
  have hrreset : r < reset := by dsimp only [reset]; linarith only [hr.2]
  have hreset : reset ∈ Ico 0 T :=
    ⟨hr.1.trans hrreset.le, by dsimp only [reset]; linarith only [hr.2]⟩
  obtain ⟨Λ, _, hhit⟩ := hregenerate K hK reset hreset
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_atTop.mp (tendsto_rpow_atTop hθ₀)) L)
  obtain ⟨parent, hparent, s, hs, x, hx⟩ := hstrain reset hreset (max Λ M)
  obtain ⟨j, hjlo, _, t, ht, _, _, hb⟩ := hhit parent ((le_max_left _ _).trans hparent) s hs x hx
  let μ := periodicDyadicScale j
  let a := ownershipHeatWindowStart ν 1 δ δ μ reset t
  have hbounds : reset ≤ a ∧ a < t ∧
      annularHeatRootCharge ν δ * μ⁻¹ ≤ (dissipationMeasure T ν base u (Ioc a t)).toReal :=
    ⟨hb.1, hb.2.1, hb.2.2.2.1 base⟩
  obtain ⟨ha, hat, hpay⟩ := hbounds
  let w : PaidStoppingInterval (dissipationMeasure T ν base u) T (annularHeatRootCharge ν δ) :=
    ⟨a, t, μ, hreset.1.trans ha, hat, ht.2.trans_lt hs.2, periodicDyadicScale_pos j, hpay⟩
  exact ⟨w, ⟨reset, hreset, ha, rfl, hb⟩, hrreset.trans_le ha,
    (hM parent ((le_max_right _ _).trans hparent)).trans hjlo⟩

end NavierStokes
