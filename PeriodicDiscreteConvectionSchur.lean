import PeriodicDiscreteConvectionKernel

namespace NavierStokes

/-- Two row bounds for a nonnegative finite kernel give its bilinear
    bound on square-summable coefficient sections. -/
theorem sum_mul_le_finite_schur {ι κ : Type*} (S : Finset ι) (T : Finset κ)
    (K : ι → κ → ℝ) (f : ι → ℝ) (g : κ → ℝ) {A B : ℝ}
    (hB : 0 ≤ B) (hK : ∀ i ∈ S, ∀ j ∈ T, 0 ≤ K i j)
    (hf : ∀ i ∈ S, 0 ≤ f i)
    (hrow : ∀ i ∈ S, ∑ j ∈ T, K i j ≤ A)
    (hcol : ∀ j ∈ T, ∑ i ∈ S, K i j ≤ B) :
    (∑ i ∈ S, ∑ j ∈ T, K i j * (f i * g j)) ≤
      Real.sqrt A * Real.sqrt B * (Real.sqrt (∑ i ∈ S, f i ^ 2) *
        Real.sqrt (∑ j ∈ T, g j ^ 2)) := by
  let H (i : ι) := ∑ j ∈ T, K i j * g j ^ 2
  have hH (i : ι) (hi : i ∈ S) : 0 ≤ H i :=
    Finset.sum_nonneg fun j hj => mul_nonneg (hK i hi j hj) (sq_nonneg _)
  have hrowwork (i : ι) (hi : i ∈ S) :
      (∑ j ∈ T, K i j * g j) ≤ Real.sqrt A * Real.sqrt (H i) := by
    let r (j : κ) := Real.sqrt (K i j)
    have h₁ : (∑ j ∈ T, r j ^ 2) = ∑ j ∈ T, K i j :=
      Finset.sum_congr rfl fun j hj => Real.sq_sqrt (hK i hi j hj)
    have h₂ : (∑ j ∈ T, (r j * g j) ^ 2) = H i := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [mul_pow, show r j ^ 2 = K i j from Real.sq_sqrt (hK i hi j hj)]
    have h₃ : (∑ j ∈ T, r j * (r j * g j)) = ∑ j ∈ T, K i j * g j := by
      exact Finset.sum_congr rfl fun j hj => by
        rw [← mul_assoc, ← pow_two, show r j ^ 2 = K i j from Real.sq_sqrt (hK i hi j hj)]
    have h := Real.sum_mul_le_sqrt_mul_sqrt T r (fun j => r j * g j)
    rw [h₁, h₂, h₃] at h
    exact h.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hrow i hi)) (Real.sqrt_nonneg _))
  have hcols : (∑ i ∈ S, H i) ≤ B * ∑ j ∈ T, g j ^ 2 := by
    calc
      _ = ∑ j ∈ T, (∑ i ∈ S, K i j) * g j ^ 2 := by
        unfold H
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hcol j hj) (sq_nonneg _)
  have hcs : (∑ i ∈ S, f i * Real.sqrt (H i)) ≤
      Real.sqrt (∑ i ∈ S, f i ^ 2) * Real.sqrt (B * ∑ j ∈ T, g j ^ 2) := by
    have he : (∑ i ∈ S, (Real.sqrt (H i)) ^ 2) = ∑ i ∈ S, H i :=
      Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hH i hi)
    have h := Real.sum_mul_le_sqrt_mul_sqrt S f (fun i => Real.sqrt (H i))
    rw [he] at h
    exact h.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hcols) (Real.sqrt_nonneg _))
  calc
    _ = ∑ i ∈ S, f i * ∑ j ∈ T, K i j * g j := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ i ∈ S, f i * (Real.sqrt A * Real.sqrt (H i)) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hrowwork i hi) (hf i hi)
    _ = Real.sqrt A * ∑ i ∈ S, f i * Real.sqrt (H i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ _ := by
      refine (mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg A)).trans_eq ?_
      rw [Real.sqrt_mul hB]
      ring

/-- The finite three-leg bound pairs two inputs against an output and
    preserves the independent square sums of all three coefficient lists. -/
theorem sum_mul_le_finite_trilinear_schur {ι κ η : Type*}
    (S : Finset ι) (T : Finset κ) (U : Finset η)
    (K : ι → κ → η → ℝ) (f : ι → ℝ) (g : κ → ℝ) (h : η → ℝ)
    {A B : ℝ} (hB : 0 ≤ B)
    (hK : ∀ i ∈ S, ∀ j ∈ T, ∀ l ∈ U, 0 ≤ K i j l)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ T, 0 ≤ g j)
    (hrow : ∀ i ∈ S, ∀ j ∈ T, ∑ l ∈ U, K i j l ≤ A)
    (hcol : ∀ l ∈ U, ∑ i ∈ S, ∑ j ∈ T, K i j l ≤ B) :
    (∑ i ∈ S, ∑ j ∈ T, ∑ l ∈ U, K i j l * (f i * g j * h l)) ≤
      Real.sqrt A * Real.sqrt B * (Real.sqrt (∑ i ∈ S, f i ^ 2) *
        Real.sqrt (∑ j ∈ T, g j ^ 2) * Real.sqrt (∑ l ∈ U, h l ^ 2)) := by
  let V (ij : ι × κ) := f ij.1 * g ij.2
  have hK' (ij : ι × κ) (hij : ij ∈ S.product T) (l : η) (hl : l ∈ U) :
      0 ≤ K ij.1 ij.2 l :=
    hK ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2 l hl
  have hV (ij : ι × κ) (hij : ij ∈ S.product T) : 0 ≤ V ij :=
    mul_nonneg (hf ij.1 (Finset.mem_product.mp hij).1) (hg ij.2 (Finset.mem_product.mp hij).2)
  have hrow' (ij : ι × κ) (hij : ij ∈ S.product T) : (∑ l ∈ U, K ij.1 ij.2 l) ≤ A :=
    hrow ij.1 (Finset.mem_product.mp hij).1 ij.2 (Finset.mem_product.mp hij).2
  have hcol' (l : η) (hl : l ∈ U) : (∑ ij ∈ S.product T, K ij.1 ij.2 l) ≤ B := by
    exact (Finset.sum_product S T (fun ij => K ij.1 ij.2 l)).trans_le (hcol l hl)
  have hs := sum_mul_le_finite_schur (S.product T) U (fun ij l => K ij.1 ij.2 l) V h
    hB hK' hV hrow' hcol'
  have hprod : (∑ ij ∈ S.product T, V ij ^ 2) = (∑ i ∈ S, f i ^ 2) * ∑ j ∈ T, g j ^ 2 := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ T, (f i * g j) ^ 2 := Finset.sum_product S T (fun ij => V ij ^ 2)
      _ = _ := by simp only [mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
  have hL : (∑ ij ∈ S.product T, ∑ l ∈ U, K ij.1 ij.2 l * (V ij * h l)) =
      ∑ i ∈ S, ∑ j ∈ T, ∑ l ∈ U, K i j l * (f i * g j * h l) :=
    Finset.sum_product S T (fun ij => ∑ l ∈ U, K ij.1 ij.2 l * (V ij * h l))
  rw [hL, hprod, Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hs
  exact hs

/-- If the signed selector vanishes away from the two input collars, its
    absolute work uses only the corresponding localized input powers. -/
theorem norm_sum_mul_le_finite_trilinear_schur_on_inputs {ι κ η : Type*}
    (S S' : Finset ι) (T T' : Finset κ) (U : Finset η)
    (hS : S' ⊆ S) (hT : T' ⊆ T)
    (K : ι → κ → η → ℂ) (f : ι → ℂ) (g : κ → ℂ) (h : η → ℂ)
    {A B : ℝ} (hB : 0 ≤ B)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, ∀ l ∈ U, (i ∉ S' ∨ j ∉ T') → K i j l = 0)
    (hrow : ∀ i ∈ S', ∀ j ∈ T', ∑ l ∈ U, ‖K i j l‖ ≤ A)
    (hcol : ∀ l ∈ U, ∑ i ∈ S', ∑ j ∈ T', ‖K i j l‖ ≤ B) :
    ‖∑ i ∈ S, ∑ j ∈ T, ∑ l ∈ U, K i j l * (f i * g j * h l)‖ ≤
      Real.sqrt A * Real.sqrt B * (Real.sqrt (∑ i ∈ S', ‖f i‖ ^ 2) *
        Real.sqrt (∑ j ∈ T', ‖g j‖ ^ 2) * Real.sqrt (∑ l ∈ U, ‖h l‖ ^ 2)) := by
  have hreplace :
      (∑ i ∈ S', ∑ j ∈ T', ∑ l ∈ U, K i j l * (f i * g j * h l)) =
        ∑ i ∈ S, ∑ j ∈ T, ∑ l ∈ U, K i j l * (f i * g j * h l) := by
    calc
      _ = ∑ i ∈ S', ∑ j ∈ T, ∑ l ∈ U, K i j l * (f i * g j * h l) := by
        refine Finset.sum_congr rfl fun i hi => Finset.sum_subset hT fun j hj hj' => ?_
        exact Finset.sum_eq_zero fun l hl => by rw [hzero i (hS hi) j hj l hl (Or.inr hj'), zero_mul]
      _ = _ := Finset.sum_subset hS fun i hi hi' =>
        Finset.sum_eq_zero fun j hj => Finset.sum_eq_zero fun l hl => by
          rw [hzero i hi j hj l hl (Or.inl hi'), zero_mul]
  rw [← hreplace]
  calc
    _ ≤ ∑ i ∈ S', ∑ j ∈ T', ∑ l ∈ U, ‖K i j l‖ * (‖f i‖ * ‖g j‖ * ‖h l‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
      rw [norm_mul, norm_mul, norm_mul]
    _ ≤ _ := sum_mul_le_finite_trilinear_schur S' T' U (fun i j l => ‖K i j l‖)
      (fun i => ‖f i‖) (fun j => ‖g j‖) (fun l => ‖h l‖) hB
      (fun _ _ _ _ _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) (fun _ _ => norm_nonneg _) hrow hcol

/-- Grid factors enter the two Schur rows reciprocally and cancel from
    the bound on the signed sampled work. -/
theorem sum_mul_le_finite_trilinear_schur_grid_normalized {ι κ η : Type*}
    (S : Finset ι) (T : Finset κ) (U : Finset η)
    (K : ι → κ → η → ℝ) (f : ι → ℝ) (g : κ → ℝ) (h : η → ℝ)
    {d₁ d₂ d₃ A B : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂) (hd₃ : 0 < d₃)
    (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hK : ∀ i ∈ S, ∀ j ∈ T, ∀ l ∈ U, 0 ≤ K i j l)
    (hf : ∀ i ∈ S, 0 ≤ f i) (hg : ∀ j ∈ T, 0 ≤ g j)
    (hrow : ∀ i ∈ S, ∀ j ∈ T, d₃ ^ 2 * (∑ l ∈ U, K i j l) ≤ A)
    (hcol : ∀ l ∈ U, d₁ ^ 2 * d₂ ^ 2 * (∑ i ∈ S, ∑ j ∈ T, K i j l) ≤ B) :
    (∑ i ∈ S, ∑ j ∈ T, ∑ l ∈ U, (d₁ * d₂ * d₃ * K i j l) * (f i * g j * h l)) ≤
      Real.sqrt A * Real.sqrt B * (Real.sqrt (∑ i ∈ S, f i ^ 2) *
        Real.sqrt (∑ j ∈ T, g j ^ 2) * Real.sqrt (∑ l ∈ U, h l ^ 2)) := by
  let D := d₁ * d₂ / d₃
  have hD : 0 < D := div_pos (mul_pos hd₁ hd₂) hd₃
  let L (i : ι) (j : κ) (l : η) := d₁ * d₂ * d₃ * K i j l
  have hL (i : ι) (hi : i ∈ S) (j : κ) (hj : j ∈ T) (l : η) (hl : l ∈ U) : 0 ≤ L i j l :=
    mul_nonneg (by positivity) (hK i hi j hj l hl)
  have hr (i : ι) (hi : i ∈ S) (j : κ) (hj : j ∈ T) : (∑ l ∈ U, L i j l) ≤ D * A := by
    dsimp only [L]
    rw [← Finset.mul_sum]
    have he : d₁ * d₂ * d₃ = D * d₃ ^ 2 := by
      dsimp only [D]
      field_simp [hd₃.ne']
    rw [he, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow i hi j hj) hD.le
  have hc (l : η) (hl : l ∈ U) : (∑ i ∈ S, ∑ j ∈ T, L i j l) ≤ B / D := by
    dsimp only [L]
    simp only [← Finset.mul_sum]
    apply (le_div_iff₀ hD).mpr
    have he : d₁ * d₂ * d₃ * D = d₁ ^ 2 * d₂ ^ 2 := by
      dsimp only [D]
      field_simp [hd₃.ne']
    rw [mul_right_comm, he]
    exact hcol l hl
  have hs := sum_mul_le_finite_trilinear_schur S T U L f g h (div_nonneg hB hD.le) hL hf hg hr hc
  have hsqrt : Real.sqrt (D * A) * Real.sqrt (B / D) = Real.sqrt A * Real.sqrt B := by
    rw [← Real.sqrt_mul (mul_nonneg hD.le hA), ← Real.sqrt_mul hA]
    congr 1
    field_simp [hD.ne']
  rw [hsqrt] at hs
  exact hs

end NavierStokes
