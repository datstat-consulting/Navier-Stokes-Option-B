import PeriodicRecordedAffineAnnularCutoffState
import PeriodicTorus

open Filter Set

namespace NavierStokes

private theorem exists_periodicCell_sameValue {E : Type*} {f : Space → E}
    (hf : ∀ x i, f (x + basis i) = f x) (corner x : Space) :
    ∃ y ∈ periodicCell corner, f y = f x := by
  let n (i : Fin 3) : ℤ := ⌊x i - corner i⌋
  let y (i : Fin 3) : ℝ := x i - n i
  have hy : y ∈ periodicCell corner := by
    change corner ≤ y ∧ y ≤ corner + 1
    refine ⟨fun i => ?_, fun i => ?_⟩
    · change corner i ≤ x i - (n i : ℝ)
      linarith only [Int.floor_le (x i - corner i)]
    · change x i - (n i : ℝ) ≤ corner i + 1
      linarith only [Int.lt_floor_add_one (x i - corner i)]
  have hshift : y + (fun i => (n i : ℝ)) = x := by
    funext i
    exact sub_add_cancel (x i) (n i : ℝ)
  exact ⟨y, hy, (periodic_integer_translate hf n y).symm.trans (congrArg f hshift)⟩

private theorem norm_periodicTerminalAnnularVelocity_le_regularFourierMass
    {w : Space → Space} (hw : SmoothPeriodicSolenoidal w) (O : Finset WaveVector) (x : Space) :
    ‖periodicTerminalAnnularVelocity O w x‖ ≤ ∑' k, ‖velocityFourierCoeff w k‖ := by
  have hs : Summable (fun k : WaveVector => ‖velocityFourierCoeff w k‖) := by
    simpa only [waveWeight, pow_zero, one_mul] using summable_weighted_velocityFourierCoeff hw 0
  apply (pi_norm_le_iff_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)).mpr
  intro i
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold scalarPolynomial
  exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => by
    rw [norm_mul, norm_modeCharacter, mul_one]
    exact norm_le_pi_norm (velocityFourierCoeff w k) i).trans
    (hs.sum_le_tsum O (fun _ _ => norm_nonneg _)))

/-- At a regular reset, every finite physical section lies below a positive
    critical amplitude once the comparison scale is large enough. -/
theorem SolvesOn.exists_periodicTerminalAnnularSup_small_reset
    {T ν r a : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (ha : 0 < a) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ (O : Finset WaveVector) (x : Space),
      ‖periodicTerminalAnnularVelocity O (fun y => u (y, r)) x‖ < a * scale := by
  let w (y : Space) := u (y, r)
  let B := ∑' k : WaveVector, ‖velocityFourierCoeff w k‖
  have hB : 0 ≤ B := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨1 + B / a, le_add_of_nonneg_right (div_nonneg hB ha.le), ?_⟩
  intro scale hscale O x
  have hMul : a * (1 + B / a) = a + B := by
    rw [mul_add, mul_one, mul_comm a (B / a), div_mul_cancel₀ _ ha.ne']
  have hScale : a + B ≤ a * scale := hMul ▸ mul_le_mul_of_nonneg_left hscale ha.le
  exact (norm_periodicTerminalAnnularVelocity_le_regularFourierMass (hu.smoothPeriodicSolenoidal_slice hr) O x).trans_lt
    ((lt_add_of_pos_left B ha).trans_le hScale)

private theorem exists_periodic_firstLevel_at_max {r s A : ℝ} (hrs : r ≤ s)
    (corner : Space) (f : ℝ × Space → ℝ) (hc : ContinuousOn f (Icc r s ×ˢ periodicCell corner))
    (hperiodic : ∀ t x i, f (t, x + basis i) = f (t, x))
    (hreset : ∀ x, f (r, x) < A) (hterminal : ∃ x, A ≤ f (s, x)) :
    ∃ t ∈ Ioc r s, ∃ x ∈ periodicCell corner, f (t, x) = A ∧
      (∀ y, f (t, y) ≤ A) ∧ ∀ q ∈ Ico r t, ∀ y, f (q, y) < A := by
  let J : Set (ℝ × Space) := Icc r s ×ˢ periodicCell corner
  have hJ : IsCompact J := isCompact_Icc.prod isCompact_Icc
  have hCell (t : ℝ) (y : Space) : ∃ x ∈ periodicCell corner, f (t, x) = f (t, y) :=
    exists_periodicCell_sameValue (hperiodic t) corner y
  let Hit := J ∩ f ⁻¹' ({A} : Set ℝ)
  have hCompact : IsCompact Hit := hJ.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed hJ.isClosed isClosed_singleton) inter_subset_left
  have hCross (q : ℝ) (hq : q ∈ Icc r s) (x : Space) (hx : x ∈ periodicCell corner)
      (hEnd : A ≤ f (q, x)) : ∃ t ∈ Icc r q, f (t, x) = A := by
    let g (t : ℝ) : ℝ × Space := (t, x)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    have hMaps : MapsTo g (Icc r q) J := fun _ ht => ⟨⟨ht.1, ht.2.trans hq.2⟩, hx⟩
    have hct : ContinuousOn (f ∘ g) (Icc r q) := hc.comp hg.continuousOn hMaps
    exact intermediate_value_Icc hq.1 hct ⟨(hreset x).le, hEnd⟩
  have hHit : Hit.Nonempty := by
    obtain ⟨y, hy⟩ := hterminal
    obtain ⟨x, hx, he⟩ := hCell s y
    obtain ⟨q, hq, hEq⟩ := hCross s ⟨hrs, le_rfl⟩ x hx (by rwa [he])
    exact ⟨(q, x), ⟨hq, hx⟩, hEq⟩
  obtain ⟨⟨t, x⟩, htx, hmin⟩ := hCompact.exists_isMinOn hHit continuous_fst.continuousOn
  have ht : t ∈ Icc r s := htx.1.1
  have hx : x ∈ periodicCell corner := htx.1.2
  have hEq : f (t, x) = A := htx.2
  have hrt : r < t := lt_of_le_of_ne ht.1 (fun he => (hreset x).ne (he ▸ hEq))
  have hEarliest (q : ℝ) (hq : q ∈ Icc r s) (y : Space) (hy : A ≤ f (q, y)) :
      ∃ q' ∈ Icc t q, ∃ z ∈ periodicCell corner, f (q', z) = A ∧ f (q, z) = f (q, y) := by
    obtain ⟨z, hz, he⟩ := hCell q y
    obtain ⟨q', hq', heq⟩ := hCross q hq z hz (by rwa [he])
    have hmem : (q', z) ∈ Hit := ⟨⟨⟨hq'.1, hq'.2.trans hq.2⟩, hz⟩, heq⟩
    exact ⟨q', ⟨hmin hmem, hq'.2⟩, z, hz, heq, he⟩
  refine ⟨t, ⟨hrt, ht.2⟩, x, hx, hEq, ?_, ?_⟩
  · intro y
    by_contra! hhigh
    obtain ⟨q', hq', z, _, heq, he⟩ := hEarliest t ht y hhigh.le
    rw [le_antisymm hq'.2 hq'.1, he] at heq
    exact hhigh.ne heq.symm
  · intro q hq y
    by_contra! hhigh
    obtain ⟨q', hq', _⟩ := hEarliest q ⟨hq.1, hq.2.le.trans ht.2⟩ y hhigh
    exact (hq'.1.trans hq'.2).not_gt hq.2

/-- The first critical point of a physical annular section realizes the
    whole-cell supremum, with a strict spatial envelope at every earlier
    time of the same regular prefix. -/
theorem SolvesOn.exists_periodicTerminalAnnularSup_firstHit
    {T ν r s A : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s < T)
    (O : Finset WaveVector) (corner : Space) :
    let v (t : ℝ) := periodicTerminalAnnularVelocity O (fun x => u (x, t))
    (∀ x, ‖v r x‖ < A) → (∃ x, A ≤ ‖v s x‖) →
    ∃ t ∈ Ioc r s, ∃ x ∈ periodicCell corner, ‖v t x‖ = A ∧
      (∀ y, ‖v t y‖ ≤ A) ∧ ∀ q ∈ Ico r t, ∀ y, ‖v q y‖ < A := by
  intro v hreset hterminal
  let J : Set (ℝ × Space) := Icc r s ×ˢ periodicCell corner
  let U (z : ℝ × Space) := periodicTerminalSectionRead O (velocityFourierCoeff (fun x => u (x, z.1))) z.2
  have hc : ContinuousOn U J := continuousOn_periodicTerminalSectionRead_comp O
    (fun z : ℝ × Space => velocityFourierCoeff (fun x => u (x, z.1))) Prod.snd
    (fun k _ => (hu.continuousOn_velocityFourierCoeff hs k).comp continuous_fst.continuousOn
      (fun _ hz => ⟨hr.trans hz.1.1, hz.1.2⟩)) continuous_snd.continuousOn
  have hp (t : ℝ) (x : Space) (i : Fin 3) : ‖U (t, x + basis i)‖ = ‖U (t, x)‖ :=
    congrArg norm (periodic_periodicTerminalAnnularVelocity O (fun y => u (y, t)) x i)
  exact exists_periodic_firstLevel_at_max hrs corner (fun z => ‖U z‖) hc.norm hp hreset hterminal

/-- A critical point at a sufficiently large scale chooses its exact
    physical first hit from any fixed regular reset. -/
theorem SolvesOn.exists_periodicTerminalAnnularSup_firstHit_of_critical
    {T ν r a : ℝ} {u₀ : Space → Space} {u : Velocity} {p : Pressure}
    (hu : SolvesOn (before T) ν u₀ u p) (hr : r ∈ Ico 0 T) (ha : 0 < a) :
    ∃ Λ ≥ (1 : ℝ), ∀ scale ≥ Λ, ∀ (O : Finset WaveVector) (corner : Space) {s : ℝ},
      r ≤ s → s < T →
      let v (t : ℝ) := periodicTerminalAnnularVelocity O (fun x => u (x, t))
      (∃ x, a * scale ≤ ‖v s x‖) →
      ∃ t ∈ Ioc r s, ∃ x ∈ periodicCell corner, ‖v t x‖ = a * scale ∧
        (∀ y, ‖v t y‖ ≤ a * scale) ∧ ∀ q ∈ Ico r t, ∀ y, ‖v q y‖ < a * scale := by
  obtain ⟨Λ, hΛ, hReset⟩ := hu.exists_periodicTerminalAnnularSup_small_reset hr ha
  exact ⟨Λ, hΛ, fun scale hscale O corner _ hrs hs =>
    hu.exists_periodicTerminalAnnularSup_firstHit hr.1 hrs hs O corner (hReset scale hscale O)⟩

#print axioms SolvesOn.exists_periodicTerminalAnnularSup_small_reset
#print axioms SolvesOn.exists_periodicTerminalAnnularSup_firstHit
#print axioms SolvesOn.exists_periodicTerminalAnnularSup_firstHit_of_critical

end NavierStokes
