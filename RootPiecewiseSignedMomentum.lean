import RootSignedLedgerStripBudget

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace SchwartzMap

namespace NavierStokes

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "C³" => EuclideanSpace ℂ (Fin 3)
local notation "vol" => (volume : Measure V)
local notation "Packet" => AffinePacketVectorL2
local notation "timeVol" => (volume : Measure ℝ)
local notation "μI" => fun a b : ℝ => Measure.restrict (volume : Measure ℝ) (Ioc a b)

private theorem restrict_Ioc_adjacent {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    μI a c = μI a b + μI b c := by
  change Measure.restrict timeVol (Ioc a c) =
    Measure.restrict timeVol (Ioc a b) + Measure.restrict timeVol (Ioc b c)
  rw [← Ioc_union_Ioc_eq_Ioc hab hbc, Measure.restrict_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc]

/-- Increments on closed adjacent pieces give the increment on any
    subinterval of the full partition, with the same shared endpoint. -/
private theorem interval_increment_of_finite_partition (τ : ℕ → ℝ) (hτ : Monotone τ) (N : ℕ)
    (q f : ℝ → ℝ) (hf : IntervalIntegrable f timeVol (τ 0) (τ N))
    (hPiece : ∀ j < N, ∀ a b, a ∈ Icc (τ j) (τ (j + 1)) → b ∈ Icc (τ j) (τ (j + 1)) →
      a ≤ b → q b - q a = ∫ t in a..b, f t) :
    ∀ a b, a ∈ Icc (τ 0) (τ N) → b ∈ Icc (τ 0) (τ N) → a ≤ b →
      q b - q a = ∫ t in a..b, f t := by
  have hSub (a b : ℝ) (ha : τ 0 ≤ a) (hb : b ≤ τ N) (hab : a ≤ b) : IntervalIntegrable f timeVol a b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2
      (((intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ (Nat.zero_le N))).1 hf).mono_set (Ioc_subset_Ioc ha hb))
  have hPrefix (k : ℕ) (hk : k ≤ N) :
      ∀ a b, a ∈ Icc (τ 0) (τ k) → b ∈ Icc (τ 0) (τ k) → a ≤ b →
        q b - q a = ∫ t in a..b, f t := by
    induction k with
    | zero =>
        intro a b ha hb _
        have ha₀ : a = τ 0 := le_antisymm ha.2 ha.1
        have hb₀ : b = τ 0 := le_antisymm hb.2 hb.1
        simp [ha₀, hb₀]
    | succ k ih =>
        intro a b ha hb hab
        have hk' := (Nat.le_succ k).trans hk
        have hj : k < N := lt_of_lt_of_le (Nat.lt_succ_self k) hk
        by_cases hBefore : b ≤ τ k
        · exact ih hk' a b ⟨ha.1, hab.trans hBefore⟩ ⟨hb.1, hBefore⟩ hab
        by_cases hAfter : τ k ≤ a
        · exact hPiece k hj a b ⟨hAfter, ha.2⟩ ⟨hAfter.trans hab, hb.2⟩ hab
        have hA : a ≤ τ k := le_of_not_ge hAfter
        have hB : τ k ≤ b := le_of_not_ge hBefore
        have hLeft := ih hk' a (τ k) ⟨ha.1, hA⟩ ⟨hτ (Nat.zero_le k), le_rfl⟩ hA
        have hRight := hPiece k hj (τ k) b ⟨le_rfl, hτ (Nat.le_succ k)⟩ ⟨hB, hb.2⟩ hB
        rw [← intervalIntegral.integral_add_adjacent_intervals
          (hSub a (τ k) ha.1 (hτ hk') hA)
          (hSub (τ k) b (hτ (Nat.zero_le k)) (hb.2.trans (hτ hk)) hB)]
        linarith only [hLeft, hRight]
  exact hPrefix N le_rfl

attribute [local irreducible] rootAffineMomentumPrincipal affineFrameInverseTranspose
  affineFramePacketStretch affinePhysicalMetricDiffusion affineBesselConvectionL1

set_option maxHeartbeats 1500000 in
/-- The piecewise affine ledger carries the same signed residual and
    principal bound across a finite partition. Each piece differentiates
    the same packet path with its own within-derivative at the endpoints. -/
theorem exists_rootWeakMomentum_of_piecewise_signedAffineLedger
    {ν E U : ℝ} (hE : 0 ≤ E) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ), ∀ (τ : ℕ → ℝ), Monotone τ → ∀ (N : ℕ)
      (F : ℝ → Space ≃L[ℝ] Space) (F' : ℝ → Space →L[ℝ] Space)
      (Fpiece' : ℕ → ℝ → Space →L[ℝ] Space) (w residual : ℝ → Packet) (dw z₂ : ℕ → ℝ → Packet),
    let J (j : ℕ) := Icc (τ j) (τ (j + 1))
    let μ := μI (τ 0) (τ N)
    let principal (t : ℝ) := rootAffineMomentumPrincipal ν (F t) (F' t) (w t)
    let g (t : ℝ) := principal t + residual t
    (∀ j < N, ∀ t ∈ J j, HasDerivWithinAt w (dw j t) (J j) t) →
    (∀ j < N, ∀ t ∈ J j, ‖(F t).toContinuousLinearMap‖ ≤ E ∧
      ‖(F t).symm.toContinuousLinearMap‖ ≤ E ∧ ‖Fpiece' j t‖ ≤ E ∧ ‖w t‖ ≤ U) →
    (∀ j < N, Fpiece' j =ᵐ[μI (τ j) (τ (j + 1))] F') →
    MemLp residual (4 / 3) μ →
    (∀ j < N, ∀ᵐ t ∂μI (τ j) (τ (j + 1)),
      rootOrderThreeSignedAffineLedger ν (F t) (Fpiece' j t) (w t) (dw j t) (z₂ j t) (residual t)) →
    MemLp g (4 / 3) μ ∧
    eLpNorm g (4 / 3) μ ≤ ENNReal.ofReal C * (μ univ) ^ (3 / 4 : ℝ) + eLpNorm residual (4 / 3) μ ∧
      ∀ a b, a ∈ Icc (τ 0) (τ N) → b ∈ Icc (τ 0) (τ N) → a ≤ b →
        ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
          (⟪w b - w a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b, (⟪g t, z⟫_ℂ).re := by
  obtain ⟨C, hC, hCbound⟩ := exists_norm_rootAffineMomentumPrincipal_le (ν := ν) hE hU
  obtain ⟨_, _, hLocal⟩ := exists_rootWeakMomentum_of_signedAffineLedger (ν := ν) hE hU
  refine ⟨C, hC, ?_⟩
  intro τ hτ N F F' Fpiece' w residual dw z₂ J μ principal g hDerivative hCap hMatch hResidual hLedger
  let gPiece (j : ℕ) (t : ℝ) := rootAffineMomentumPrincipal ν (F t) (Fpiece' j t) (w t) + residual t
  have hSub (j : ℕ) (hj : j < N) : μI (τ j) (τ (j + 1)) ≤ μ :=
    Measure.restrict_mono (Ioc_subset_Ioc (hτ (Nat.zero_le j)) (hτ hj)) le_rfl
  have hPieces (j : ℕ) (hj : j < N) : MemLp (gPiece j) (4 / 3) (μI (τ j) (τ (j + 1))) ∧
      ∀ a b, a ∈ J j → b ∈ J j → a ≤ b →
        ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
          (⟪w b - w a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b, (⟪gPiece j t, z⟫_ℂ).re := by
    have hEq := hLedger j hj
    obtain ⟨hMem, _, hMom⟩ := hLocal (left := τ j) (right := τ (j + 1))
      F (Fpiece' j) w (dw j) (z₂ j) residual (hDerivative j hj) (hCap j hj)
      (hEq.mono fun _ ht => ht.1) (hResidual.mono_measure (hSub j hj)) (hEq.mono fun _ ht => ht.2)
    exact ⟨hMem, hMom⟩
  have hGMatch (j : ℕ) (hj : j < N) : gPiece j =ᵐ[μI (τ j) (τ (j + 1))] g :=
    (hMatch j hj).mono fun t ht => congrArg
      (fun A => rootAffineMomentumPrincipal ν (F t) A (w t) + residual t) ht
  have hPieceData (j : ℕ) (hj : j < N) :
      AEStronglyMeasurable g (μI (τ j) (τ (j + 1))) ∧ ∀ᵐ t ∂μI (τ j) (τ (j + 1)), ‖principal t‖ ≤ C := by
    refine ⟨(hPieces j hj).1.aestronglyMeasurable.congr (hGMatch j hj), ?_⟩
    filter_upwards [ae_restrict_mem (measurableSet_Ioc (a := τ j) (b := τ (j + 1))), hMatch j hj] with t ht hFt
    obtain ⟨hf, hfi, hf', hw⟩ := hCap j hj t (Ioc_subset_Icc_self ht)
    exact hCbound (F t) (F' t) (w t) hf hfi (hFt ▸ hf') hw
  have hPrefix (k : ℕ) (hk : k ≤ N) :
      AEStronglyMeasurable g (μI (τ 0) (τ k)) ∧ ∀ᵐ t ∂μI (τ 0) (τ k), ‖principal t‖ ≤ C := by
    induction k with
    | zero => simp
    | succ k ih =>
        rw [restrict_Ioc_adjacent (hτ (Nat.zero_le k)) (hτ (Nat.le_succ k))]
        obtain ⟨hm₀, hb₀⟩ := ih ((Nat.le_succ k).trans hk)
        obtain ⟨hm₁, hb₁⟩ := hPieceData k (lt_of_lt_of_le (Nat.lt_succ_self k) hk)
        exact ⟨hm₀.add_measure hm₁, ae_add_measure_iff.2 ⟨hb₀, hb₁⟩⟩
  obtain ⟨hGMeas, hPoint⟩ := hPrefix N le_rfl
  have hPMeas : AEStronglyMeasurable principal μ :=
    (hGMeas.sub hResidual.aestronglyMeasurable).congr
      (Eventually.of_forall fun t => add_sub_cancel_right (principal t) (residual t))
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)
  have hp : (1 : ℝ≥0∞) ≤ 4 / 3 := by
    apply (ENNReal.toReal_le_toReal (by simp) (ENNReal.div_ne_top (by simp) (by norm_num))).mp
    norm_num [ENNReal.toReal_div]
  have hGLp : MemLp g (4 / 3) μ := (MemLp.of_bound hPMeas C hPoint).add hResidual
  have hExponent : ((4 / 3 : ℝ≥0∞).toReal)⁻¹ = (3 / 4 : ℝ) := by norm_num [ENNReal.toReal_div]
  have hPBound : eLpNorm principal (4 / 3) μ ≤ ENNReal.ofReal C * (μ univ) ^ (3 / 4 : ℝ) := by
    rw [← hExponent, mul_comm]
    exact eLpNorm_le_of_ae_bound hPoint
  refine ⟨hGLp, (eLpNorm_add_le hPMeas hResidual.aestronglyMeasurable hp).trans (add_le_add hPBound le_rfl), ?_⟩
  intro a b ha hb hab φ z hz
  let q (t : ℝ) := (⟪w t, φ.toLp 2 vol⟫_ℂ).re
  let f (t : ℝ) := (⟪g t, z⟫_ℂ).re
  let probe : Packet →L[ℝ] ℝ := (realSobolevResidualPairing (F := C³)).flip z
  have hProbe : Integrable f μ := probe.integrable_comp (hGLp.integrable hp)
  have hf : IntervalIntegrable f timeVol (τ 0) (τ N) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hτ (Nat.zero_le N))).2 hProbe
  have hStep (j : ℕ) (hj : j < N) : ∀ r s, r ∈ J j → s ∈ J j → r ≤ s →
      q s - q r = ∫ t in r..s, f t := by
    intro r s hr hs hrs
    have hMom := (hPieces j hj).2 r s hr hs hrs φ z hz
    have hWindow : μI r s ≤ μI (τ j) (τ (j + 1)) :=
      Measure.restrict_mono (Ioc_subset_Ioc hr.1 hs.2) le_rfl
    have hInt : (∫ t in r..s, (⟪gPiece j t, z⟫_ℂ).re) = ∫ t in r..s, f t := by
      simp only [intervalIntegral.integral_of_le hrs]
      apply integral_congr_ae
      exact ((hGMatch j hj).filter_mono (ae_mono hWindow)).mono fun t ht =>
        congrArg (fun p : Packet => (⟪p, z⟫_ℂ).re) ht
    simpa only [q, inner_sub_left, Complex.sub_re] using hMom.trans hInt
  simpa only [q, inner_sub_left, Complex.sub_re] using
    interval_increment_of_finite_partition τ hτ N q f hf hStep a b ha hb hab

#print axioms exists_rootWeakMomentum_of_piecewise_signedAffineLedger

set_option maxHeartbeats 750000 in
/-- The finite-hull partition on each valid backward strip supplies the
    same weak-momentum budget used by the compact ancient extraction. -/
theorem exists_rootSignedLedger_piecewise_weakMomentum_stripBudget
    {ν : ℝ} (length : ℕ → ℝ) (F : ℕ → ℝ → Space ≃L[ℝ] Space)
    (F' : ℕ → ℝ → Space →L[ℝ] Space) (u residual : ℕ → ℝ → Packet)
    (E A R : ℕ → ℝ) (hE : ∀ k, 0 ≤ E k) (hA : ∀ k, 0 ≤ A k)
    (N : ℕ → ℕ → ℕ) (τ : ℕ → ℕ → ℕ → ℝ)
    (hτ : ∀ k n, Monotone (τ k n))
    (hEnds : ∀ k n : ℕ, (k : ℝ) ≤ length n → τ k n 0 = -(k : ℝ) ∧ τ k n (N k n) = 0)
    (Fpiece' : ℕ → ℕ → ℕ → ℝ → Space →L[ℝ] Space) (du z₂ : ℕ → ℕ → ℕ → ℝ → Packet) :
    let J (k : ℕ) := Icc (-(k : ℝ)) 0
    let Q (k n j : ℕ) := Icc (τ k n j) (τ k n (j + 1))
    let μ (k : ℕ) := μI (-(k : ℝ)) 0
    let μQ (k n j : ℕ) := μI (τ k n j) (τ k n (j + 1))
    let g (n : ℕ) (t : ℝ) := rootSignedAffineMomentumCoordinate ν (F n t) (F' n t) (u n t) (residual n t)
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ t ∈ Q k n j,
      HasDerivWithinAt (u n) (du k n j t) (Q k n j) t) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ t ∈ Q k n j,
      ‖(F n t).toContinuousLinearMap‖ ≤ E k ∧ ‖(F n t).symm.toContinuousLinearMap‖ ≤ E k ∧
        ‖Fpiece' k n j t‖ ≤ E k ∧ ‖u n t‖ ≤ A k) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, Fpiece' k n j =ᵐ[μQ k n j] F' n) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (residual n) (4 / 3) (μ k) ∧
      eLpNorm (residual n) (4 / 3) (μ k) ≤ ENNReal.ofReal (R k)) →
    (∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ j < N k n, ∀ᵐ t ∂μQ k n j,
      rootOrderThreeSignedAffineLedger ν (F n t) (Fpiece' k n j t)
        (u n t) (du k n j t) (z₂ k n j t) (residual n t)) →
    ∃ cap : ℕ → ℝ, (∀ k, 0 ≤ cap k) ∧
      (∀ k n : ℕ, (k : ℝ) ≤ length n → MemLp (g n) (4 / 3) (μ k) ∧
        eLpNorm (g n) (4 / 3) (μ k) ≤ ENNReal.ofReal (cap k)) ∧
      ∀ k n : ℕ, (k : ℝ) ≤ length n → ∀ a b, a ∈ J k → b ∈ J k → a ≤ b →
        ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
          (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b, (⟪g n t, z⟫_ℂ).re := by
  intro J Q μ μQ g hDerivative hCap hMatch hResidual hLedger
  choose C hC hPiece using fun k => exists_rootWeakMomentum_of_piecewise_signedAffineLedger (ν := ν) (hE k) (hA k)
  let bound (k : ℕ) := ENNReal.ofReal (C k) * (μ k) univ ^ (3 / 4 : ℝ) + ENNReal.ofReal (R k)
  let cap (k : ℕ) := (bound k).toReal
  have hBound (k : ℕ) : ENNReal.ofReal (cap k) = bound k := by
    have hVolume : (μ k) univ = ENNReal.ofReal (k : ℝ) := by
      simp only [μ, Measure.restrict_apply_univ, Real.volume_Ioc, zero_sub, neg_neg]
    apply ENNReal.ofReal_toReal
    simp only [bound, hVolume]
    finiteness
  have hWindow (k n : ℕ) (hkn : (k : ℝ) ≤ length n) :
      (MemLp (g n) (4 / 3) (μ k) ∧ eLpNorm (g n) (4 / 3) (μ k) ≤ ENNReal.ofReal (cap k)) ∧
      ∀ a b, a ∈ J k → b ∈ J k → a ≤ b →
        ∀ (φ : 𝓢(V, C³)) (z : Packet), RepresentsFourierSobolev 3 (φ.toLp 2 vol) z →
          (⟪u n b - u n a, φ.toLp 2 vol⟫_ℂ).re = ∫ t in a..b, (⟪g n t, z⟫_ℂ).re := by
    obtain ⟨ha, hb⟩ := hEnds k n hkn
    have hR : MemLp (residual n) (4 / 3) (μI (τ k n 0) (τ k n (N k n))) := by
      simpa only [ha, hb] using (hResidual k n hkn).1
    obtain ⟨hM, hB, hMom⟩ := hPiece k (τ k n) (hτ k n) (N k n) (F n) (F' n)
      (Fpiece' k n) (u n) (residual n) (du k n) (z₂ k n) (hDerivative k n hkn)
      (hCap k n hkn) (hMatch k n hkn) hR (hLedger k n hkn)
    simp only [ha, hb] at hM hB hMom
    refine ⟨⟨hM, hB.trans ?_⟩, hMom⟩
    rw [hBound]
    exact add_le_add le_rfl (hResidual k n hkn).2
  exact ⟨cap, fun _ => ENNReal.toReal_nonneg, fun k n hkn => (hWindow k n hkn).1,
    fun k n hkn => (hWindow k n hkn).2⟩

#print axioms exists_rootSignedLedger_piecewise_weakMomentum_stripBudget

end NavierStokes
