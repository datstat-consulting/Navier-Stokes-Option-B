import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# The transverse covariance of an affine packet

The covariance is a complex matrix on the two transverse coordinates. Its
determinant gives the packet invariant even in a rotating transverse frame.
-/

open Filter MeasureTheory Set
open scoped ComplexOrder Matrix Topology

namespace NavierStokes

abbrev TransverseCovariance := Matrix (Fin 2) (Fin 2) ℂ

noncomputable def transverseEnergy (C : TransverseCovariance) : ℝ := C.trace.re

noncomputable def transverseDet (C : TransverseCovariance) : ℝ := C.det.re

noncomputable def normalizedTransverseCovariance (C : TransverseCovariance) : TransverseCovariance :=
  ((transverseEnergy C : ℂ)⁻¹) • C

private noncomputable def complexDetVariation (C R : TransverseCovariance) : ℂ :=
  R 0 0 * C 1 1 + C 0 0 * R 1 1 - (R 0 1 * C 1 0 + C 0 1 * R 1 0)

/-- The directional derivative of the real determinant of a transverse
    covariance. -/
noncomputable def transverseDetVariation (C R : TransverseCovariance) : ℝ :=
  (complexDetVariation C R).re

noncomputable def affinePacketInvariant (freq : ℝ) (C : TransverseCovariance) : ℝ :=
  freq * Real.sqrt (transverseDet C)

theorem transverseDet_normalized (C : TransverseCovariance) :
    transverseDet (normalizedTransverseCovariance C) = transverseDet C / transverseEnergy C ^ 2 := by
  rw [transverseDet, normalizedTransverseCovariance, Matrix.det_smul, Fintype.card_fin]
  rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, inv_pow, ← div_eq_inv_mul]
  rfl

theorem affinePacketInvariant_eq_normalized (freq : ℝ) (C : TransverseCovariance)
    (hE : 0 < transverseEnergy C) (hC : 0 ≤ transverseDet C) :
    affinePacketInvariant freq C =
      freq * transverseEnergy C * Real.sqrt (transverseDet (normalizedTransverseCovariance C)) := by
  rw [affinePacketInvariant, transverseDet_normalized, Real.sqrt_div hC, Real.sqrt_sq hE.le]
  field_simp [hE.ne']

theorem hasDerivWithinAt_transverseDet {C : ℝ → TransverseCovariance}
    {C' : TransverseCovariance} {J : Set ℝ} {t : ℝ}
    (hC : ∀ i j, HasDerivWithinAt (fun s => C s i j) (C' i j) J t) :
    HasDerivWithinAt (fun s => transverseDet (C s)) (transverseDetVariation (C t) C') J t := by
  have h := ((hC 0 0).mul (hC 1 1)).sub ((hC 0 1).mul (hC 1 0))
  simpa only [transverseDet, transverseDetVariation, complexDetVariation, Matrix.det_fin_two] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h

theorem hasDerivWithinAt_transverseEnergy {C : ℝ → TransverseCovariance}
    {C' : TransverseCovariance} {J : Set ℝ} {t : ℝ}
    (hC : ∀ i j, HasDerivWithinAt (fun s => C s i j) (C' i j) J t) :
    HasDerivWithinAt (fun s => transverseEnergy (C s)) (transverseEnergy C') J t := by
  have h := (hC 0 0).add (hC 1 1)
  simpa only [transverseEnergy, Matrix.trace_fin_two] using
    Complex.reCLM.hasFDerivAt.comp_hasDerivWithinAt t h

/-- The exact affine covariance equation contributes only its trace to the
    determinant rate. An added covariance residual contributes its first
    variation. -/
theorem transverseDetVariation_affine (C A R : TransverseCovariance) (η : ℝ) :
    transverseDetVariation C (-(A * C) - C * Aᴴ - (η : ℂ) • C + R) =
      (-2 * A.trace.re - 2 * η) * transverseDet C + transverseDetVariation C R := by
  have halg : complexDetVariation C (-(A * C) - C * Aᴴ - (η : ℂ) • C + R) =
      (-(A.trace + star A.trace) - 2 * (η : ℂ)) * C.det + complexDetVariation C R := by
    simp only [complexDetVariation, Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.add_apply,
      Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, star_add]
    ring
  have hreal : (-(A.trace + star A.trace) - 2 * (η : ℂ)) =
      ((-2 * A.trace.re - 2 * η : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [transverseDetVariation, halg, hreal]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, transverseDet, transverseDetVariation]

/-- The affine part of the packet invariant cancels exactly. The two
    remaining errors come from the frequency and covariance rates. -/
theorem hasDerivWithinAt_affinePacketInvariant {freq : ℝ → ℝ} {C : ℝ → TransverseCovariance}
    {t : ℝ} {J : Set ℝ} {freqErr ν : ℝ} {A R : TransverseCovariance}
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hC : ∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * ν * freq t ^ 2 : ℝ) : ℂ) • C t + R) i j) J t)
    (hdet : 0 < transverseDet (C t)) :
    HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s))
      (-2 * ν * freq t ^ 2 * affinePacketInvariant (freq t) (C t) +
        freqErr * Real.sqrt (transverseDet (C t)) +
        freq t / (2 * Real.sqrt (transverseDet (C t))) * transverseDetVariation (C t) R) J t := by
  have hd := hasDerivWithinAt_transverseDet hC
  rw [transverseDetVariation_affine] at hd
  have hs := (Real.hasDerivAt_sqrt hdet.ne').comp_hasDerivWithinAt t hd
  have h := hfreq.mul hs
  let d := transverseDet (C t)
  let s := Real.sqrt d
  have hs₀ : 0 < s := Real.sqrt_pos.2 hdet
  have hs₂ : s ^ 2 = d := Real.sq_sqrt hdet.le
  change HasDerivWithinAt (fun u => affinePacketInvariant (freq u) (C u))
    ((freq t * A.trace.re + freqErr) * s + freq t * ((1 / (2 * s)) *
      ((-2 * A.trace.re - 2 * (2 * ν * freq t ^ 2)) * d + transverseDetVariation (C t) R))) J t at h
  convert h using 1
  change -2 * ν * freq t ^ 2 * (freq t * s) + freqErr * s +
      freq t / (2 * s) * transverseDetVariation (C t) R = _
  rw [← hs₂]
  field_simp [hs₀.ne']
  ring

/-- The unforced affine packet loses its invariant by the exact accumulated
    viscous factor. The matrix coefficient may include frame rotation. -/
theorem affinePacketInvariant_eq_initial_mul_decay {freq : ℝ → ℝ} {C A : ℝ → TransverseCovariance}
    {a b ν : ℝ} (hab : a ≤ b) (hfreq : Continuous freq)
    (hfreq' : ∀ t ∈ Icc a b, HasDerivWithinAt freq (freq t * (A t).trace.re) (Icc a b) t)
    (hC : ∀ t ∈ Icc a b, ∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A t * C t) - C t * (A t)ᴴ - ((2 * ν * freq t ^ 2 : ℝ) : ℂ) • C t) i j) (Icc a b) t)
    (hdet : ∀ t ∈ Icc a b, 0 < transverseDet (C t)) :
    affinePacketInvariant (freq b) (C b) = affinePacketInvariant (freq a) (C a) *
      Real.exp (-(∫ t in a..b, 2 * ν * freq t ^ 2)) := by
  let I (t : ℝ) := affinePacketInvariant (freq t) (C t)
  let q (t : ℝ) := 2 * ν * freq t ^ 2
  let Q (t : ℝ) := ∫ r in a..t, q r
  let F (t : ℝ) := Real.exp (Q t) * I t
  have hq : Continuous q := continuous_const.mul (hfreq.pow 2)
  have hder (t : ℝ) (ht : t ∈ Icc a b) : HasDerivWithinAt F 0 (Icc a b) t := by
    have hI : HasDerivWithinAt I (-q t * I t) (Icc a b) t := by
      have hi := hasDerivWithinAt_affinePacketInvariant (freqErr := 0) (R := 0) (ν := ν)
        (A := A t) (by simpa using hfreq' t ht) (by simpa using hC t ht) (hdet t ht)
      simpa [I, q, transverseDetVariation, complexDetVariation, neg_mul] using hi
    have hQ : HasDerivAt Q (q t) t :=
      intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a t)
        (hq.stronglyMeasurableAtFilter volume (𝓝 t)) hq.continuousAt
    convert (hQ.exp.hasDerivWithinAt.mul hI) using 1
    ring
  have heq : F b = F a := eq_of_has_deriv_right_eq (f' := fun _ => 0)
    (fun t ht => (hder t (mem_Icc_of_Ico ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht))
    (fun t _ => hasDerivWithinAt_const t (Ici t) (F a))
    (fun t ht => (hder t ht).continuousWithinAt) continuousOn_const rfl b (right_mem_Icc.mpr hab)
  have ha : F a = I a := by simp [F, Q]
  calc
    I b = F b * Real.exp (-Q b) := by
      dsimp only [F]
      rw [Real.exp_neg, mul_comm (Real.exp (Q b)), mul_assoc, mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]
    _ = I a * Real.exp (-Q b) := by rw [heq, ha]

theorem transverseEnergy_normalized (C : TransverseCovariance) (hE : 0 < transverseEnergy C) :
    transverseEnergy (normalizedTransverseCovariance C) = 1 := by
  rw [transverseEnergy, normalizedTransverseCovariance, Matrix.trace_smul, smul_eq_mul, ← Complex.ofReal_inv]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact inv_mul_cancel₀ hE.ne'

theorem normalizedTransverseCovariance_posSemidef {C : TransverseCovariance} (hC : C.PosSemidef)
    (hE : 0 < transverseEnergy C) : (normalizedTransverseCovariance C).PosSemidef := by
  refine hC.smul (a := (transverseEnergy C : ℂ)⁻¹) ?_
  rw [← Complex.ofReal_inv, Complex.nonneg_iff]
  exact ⟨inv_nonneg.mpr hE.le, by simp⟩

/-- The determinant threshold for a trace-one polarization covariance
    bounds both transverse eigenvalues from below. -/
theorem transverseEigenvalues_ge_of_det {P : TransverseCovariance} (hP : P.PosSemidef)
    (htrace : transverseEnergy P = 1) {δ : ℝ} (hδ : δ ≤ transverseDet P) (i : Fin 2) :
    δ ≤ hP.isHermitian.eigenvalues i := by
  let p := hP.isHermitian.eigenvalues
  have ht : p 0 + p 1 = 1 := by
    rw [transverseEnergy, hP.isHermitian.trace_eq_sum_eigenvalues, Fin.sum_univ_two] at htrace
    simpa [p] using htrace
  have hd : δ ≤ p 0 * p 1 := by
    rw [transverseDet, hP.isHermitian.det_eq_prod_eigenvalues, Fin.prod_univ_two] at hδ
    simpa [p, Complex.mul_re] using hδ
  have hp₀ : 0 ≤ p 0 := hP.eigenvalues_nonneg 0
  have hp₁ : 0 ≤ p 1 := hP.eigenvalues_nonneg 1
  change δ ≤ p i
  fin_cases i
  · exact hd.trans (mul_le_of_le_one_right hp₀ (by linarith))
  · exact hd.trans (mul_le_of_le_one_left hp₁ (by linarith))

/-- The active polarization threshold gives a coercive matrix bound in the
    transverse plane. -/
theorem normalizedTransverseCovariance_coercive {C : TransverseCovariance} (hC : C.PosSemidef)
    (hE : 0 < transverseEnergy C) {δ : ℝ} (hδ : δ ≤ transverseDet (normalizedTransverseCovariance C)) :
    (normalizedTransverseCovariance C - (δ : ℂ) • 1).PosSemidef := by
  let P := normalizedTransverseCovariance C
  have hP : P.PosSemidef := normalizedTransverseCovariance_posSemidef hC hE
  let p := hP.isHermitian.eigenvalues
  let U := hP.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal (fun i => ((p i - δ : ℝ) : ℂ))
  have hD : D.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.2 fun i => Complex.nonneg_iff.2 ⟨?_, by simp⟩
    rw [Complex.ofReal_re]
    exact sub_nonneg.mpr (transverseEigenvalues_ge_of_det hP (transverseEnergy_normalized C hE) hδ i)
  have hd : Matrix.diagonal (fun i => (p i : ℂ)) - (δ : ℂ) • 1 = D := by
    rw [← Matrix.diagonal_one, ← Matrix.diagonal_smul, Matrix.diagonal_sub]
    simp [D, Complex.ofReal_sub]
  let ψ := Unitary.conjStarAlgAut ℂ TransverseCovariance U
  have hspec : P = ψ (Matrix.diagonal fun i => (p i : ℂ)) := hP.isHermitian.spectral_theorem
  have hψ : P - (δ : ℂ) • 1 = ψ D := by
    rw [← hd, map_sub, map_smul, map_one, ← hspec]
  have hUD : (ψ D).PosSemidef := by
    change (Unitary.conjStarAlgAut ℂ TransverseCovariance U D).PosSemidef
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose]
    exact hD.mul_mul_conjTranspose_same (U : TransverseCovariance)
  change (P - (δ : ℂ) • 1).PosSemidef
  rw [hψ]
  exact hUD

/-- The threshold makes the affine packet invariant equivalent from below
    to frequency times transverse energy. -/
theorem affinePacketInvariant_ge_of_normalizedDet {freq : ℝ} {C : TransverseCovariance}
    (hfreq : 0 ≤ freq) (hC : C.PosSemidef) (hE : 0 < transverseEnergy C)
    {δ : ℝ} (hδ : δ ≤ transverseDet (normalizedTransverseCovariance C)) :
    freq * transverseEnergy C * Real.sqrt δ ≤ affinePacketInvariant freq C := by
  have hd : 0 ≤ transverseDet C := (Complex.nonneg_iff.mp hC.det_nonneg).1
  rw [affinePacketInvariant_eq_normalized freq C hE hd]
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ) (mul_nonneg hfreq hE.le)

private theorem norm_transverseCovariance_entry_le_energy {C : TransverseCovariance}
    (hC : C.PosSemidef) (i j : Fin 2) : ‖C i j‖ ≤ transverseEnergy C := by
  have hdiag (k : Fin 2) := Complex.nonneg_iff.mp (hC.diag_nonneg (i := k))
  have hdiagNorm (k : Fin 2) : ‖C k k‖ = (C k k).re := by
    have hreal : C k k = ((C k k).re : ℂ) := by
      apply Complex.ext
      · simp
      · rw [Complex.ofReal_im, ← (hdiag k).2]
    conv_lhs => rw [hreal]
    simp [Real.norm_eq_abs, abs_of_nonneg (hdiag k).1]
  have hconj : C 1 0 = star (C 0 1) := by
    have h := congrArg (fun M : TransverseCovariance => M 1 0) hC.isHermitian.eq.symm
    simpa only [Matrix.conjTranspose_apply] using h
  have henergy : transverseEnergy C = (C 0 0).re + (C 1 1).re := by
    simp [transverseEnergy, Matrix.trace_fin_two]
  have hminor : ‖C 0 1‖ ^ 2 ≤ (C 0 0).re * (C 1 1).re := by
    have hd := (Complex.nonneg_iff.mp hC.det_nonneg).1
    rw [Matrix.det_fin_two, hconj, Complex.star_def, Complex.mul_conj] at hd
    simp only [Complex.sub_re, Complex.mul_re, ← (hdiag 0).2, zero_mul, sub_zero, Complex.ofReal_re] at hd
    rw [Complex.sq_norm]
    linarith
  have hOff : ‖C 0 1‖ ≤ transverseEnergy C := by
    rw [henergy]
    apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (hdiag 0).1 (hdiag 1).1)).mp
    nlinarith [mul_nonneg (hdiag 0).1 (hdiag 1).1, sq_nonneg (C 0 0).re, sq_nonneg (C 1 1).re]
  fin_cases i <;> fin_cases j
  · rw [hdiagNorm, henergy]
    exact le_add_of_nonneg_right (hdiag 1).1
  · exact hOff
  · change ‖C 1 0‖ ≤ transverseEnergy C
    rw [hconj, norm_star]
    exact hOff
  · rw [hdiagNorm, henergy]
    exact le_add_of_nonneg_left (hdiag 0).1

theorem abs_transverseDetVariation_le {C R : TransverseCovariance} {d : ℝ}
    (hC : C.PosSemidef) (hR : ∀ i j, ‖R i j‖ ≤ d) :
    |transverseDetVariation C R| ≤ 4 * transverseEnergy C * d := by
  have hprod (i j k l : Fin 2) : ‖C i j * R k l‖ ≤ transverseEnergy C * d := by
    rw [norm_mul]
    exact mul_le_mul (norm_transverseCovariance_entry_le_energy hC i j) (hR k l) (norm_nonneg _)
      ((norm_nonneg _).trans (norm_transverseCovariance_entry_le_energy hC i j))
  have h₀ : ‖R 0 0 * C 1 1‖ ≤ transverseEnergy C * d := by simpa only [mul_comm] using hprod 1 1 0 0
  have h₁ := hprod 0 0 1 1
  have h₂ : ‖R 0 1 * C 1 0‖ ≤ transverseEnergy C * d := by simpa only [mul_comm] using hprod 1 0 0 1
  have h₃ := hprod 0 1 1 0
  calc
    |transverseDetVariation C R| ≤ ‖complexDetVariation C R‖ := Complex.abs_re_le_norm _
    _ ≤ (‖R 0 0 * C 1 1‖ + ‖C 0 0 * R 1 1‖) + (‖R 0 1 * C 1 0‖ + ‖C 0 1 * R 1 0‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ 4 * transverseEnergy C * d := by linarith

theorem transverseDetVariation_add (C R S : TransverseCovariance) :
    transverseDetVariation C (R + S) = transverseDetVariation C R + transverseDetVariation C S := by
  have h : complexDetVariation C (R + S) = complexDetVariation C R + complexDetVariation C S := by
    simp only [complexDetVariation, Matrix.add_apply]
    ring
  simp only [transverseDetVariation, h, Complex.add_re]

theorem transverseDetVariation_sub (C R S : TransverseCovariance) :
    transverseDetVariation C (R - S) = transverseDetVariation C R - transverseDetVariation C S := by
  have h : complexDetVariation C (R - S) = complexDetVariation C R - complexDetVariation C S := by
    simp only [complexDetVariation, Matrix.sub_apply]
    ring
  simp only [transverseDetVariation, h, Complex.sub_re]

private theorem transverseCovariance_trace_mul_nonneg {M N : TransverseCovariance}
    (hM : M.PosSemidef) (hN : N.PosSemidef) : 0 ≤ (M * N).trace.re := by
  let U : TransverseCovariance := hN.isHermitian.eigenvectorUnitary
  let p := hN.isHermitian.eigenvalues
  have hN' : N = U * Matrix.diagonal (fun i => (p i : ℂ)) * Uᴴ := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hN.isHermitian.spectral_theorem
  have hB : (Uᴴ * M * U).PosSemidef := hM.conjTranspose_mul_mul_same U
  let B := Uᴴ * M * U
  have htrace : (M * N).trace = (B * Matrix.diagonal (fun i => (p i : ℂ))).trace := by
    rw [hN', ← mul_assoc, Matrix.trace_mul_comm _ Uᴴ]
    simp only [B, mul_assoc]
  rw [htrace, Matrix.trace_fin_two, Complex.add_re]
  have hdiag (i : Fin 2) : 0 ≤ ((B * Matrix.diagonal (fun j => (p j : ℂ))) i i).re := by
    rw [Matrix.mul_diagonal, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonneg (Complex.nonneg_iff.mp (hB.diag_nonneg (i := i))).1 (hN.eigenvalues_nonneg i)
  exact add_nonneg (hdiag 0) (hdiag 1)

/-- Increasing a positive covariance in a positive semidefinite direction
    cannot decrease its determinant to first order. -/
theorem transverseDetVariation_nonneg {C D : TransverseCovariance}
    (hC : C.PosSemidef) (hD : D.PosSemidef) : 0 ≤ transverseDetVariation C D := by
  let J : TransverseCovariance := !![0, 1; -1, 0]
  have hAdj : J * Cᵀ * Jᴴ = C.adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [J, Matrix.adjugate_fin_two, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  have hC' : C.adjugate.PosSemidef := hAdj ▸ hC.transpose.mul_mul_conjTranspose_same J
  have hdet : complexDetVariation C D = (C.adjugate * D).trace := by
    simp [complexDetVariation, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.vecMul,
      dotProduct, Fin.sum_univ_two]
    ring
  rw [transverseDetVariation, hdet]
  exact transverseCovariance_trace_mul_nonneg hC' hD

private theorem sqrt_transverseDet_ge {C : TransverseCovariance} (hC : C.PosSemidef)
    (hE : 0 < transverseEnergy C) {δ : ℝ} (hδ : δ ≤ transverseDet (normalizedTransverseCovariance C)) :
    Real.sqrt δ * transverseEnergy C ≤ Real.sqrt (transverseDet C) := by
  simpa [affinePacketInvariant, mul_comm] using
    affinePacketInvariant_ge_of_normalizedDet (freq := 1) zero_le_one hC hE hδ

/-- The covariance residual is paired with the packet at the half-derivative
    scale. The prefactor in the invariant then gives `freq * ρ * sqrt I`. -/
theorem affinePacketInvariant_residual_le {freq κ K ρ : ℝ} {C R : TransverseCovariance}
    (hfreq : 0 ≤ freq) (hκ : 0 < κ) (hE : 0 < transverseEnergy C) (hC : C.PosSemidef)
    (hpol : κ * transverseEnergy C ≤ Real.sqrt (transverseDet C)) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hR : ∀ i j, ‖R i j‖ ≤ K * Real.sqrt freq * ρ * Real.sqrt (transverseEnergy C)) :
    freq / (2 * Real.sqrt (transverseDet C)) * transverseDetVariation C R ≤
      (2 * K / (κ * Real.sqrt κ)) * freq * ρ * Real.sqrt (affinePacketInvariant freq C) := by
  let E := transverseEnergy C
  let s := Real.sqrt (transverseDet C)
  let D := K * Real.sqrt freq * ρ * Real.sqrt E
  let I := affinePacketInvariant freq C
  have hs : 0 < s := (mul_pos hκ hE).trans_le hpol
  have hratio : E / s ≤ 1 / κ := by
    apply (div_le_div_iff₀ hs hκ).2
    simpa [mul_comm] using hpol
  have hI : 0 ≤ I := mul_nonneg hfreq hs.le
  have hroot : Real.sqrt freq * Real.sqrt E ≤ Real.sqrt I / Real.sqrt κ := by
    apply (le_div_iff₀ (Real.sqrt_pos.2 hκ)).2
    apply (sq_le_sq₀ (by positivity) (Real.sqrt_nonneg I)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt hfreq, Real.sq_sqrt hE.le, Real.sq_sqrt hκ.le, Real.sq_sqrt hI]
    change freq * E * κ ≤ freq * s
    rw [mul_assoc, mul_comm E]
    exact mul_le_mul_of_nonneg_left hpol hfreq
  have hvar : transverseDetVariation C R ≤ 4 * E * D :=
    (le_abs_self _).trans (abs_transverseDetVariation_le hC hR)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  calc
    freq / (2 * s) * transverseDetVariation C R ≤ freq / (2 * s) * (4 * E * D) :=
      mul_le_mul_of_nonneg_left hvar (div_nonneg hfreq (by positivity))
    _ = (2 * freq * D) * (E / s) := by ring
    _ ≤ (2 * freq * D) * (1 / κ) := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ = (2 * freq * K * ρ / κ) * (Real.sqrt freq * Real.sqrt E) := by dsimp [D]; ring
    _ ≤ (2 * freq * K * ρ / κ) * (Real.sqrt I / Real.sqrt κ) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = (2 * K / (κ * Real.sqrt κ)) * freq * ρ * Real.sqrt I := by ring

/-- Control the cone error in the invariant by the frequency-rate error and
    the entrywise error in the transverse covariance equation. -/
theorem affinePacketInvariant_cone_le {freq freqErr δ α ε : ℝ} {C Q : TransverseCovariance}
    (hfreq : 0 ≤ freq) (hC : C.PosSemidef) (hE : 0 < transverseEnergy C)
    (hδ : 0 < δ) (hpol : δ ≤ transverseDet (normalizedTransverseCovariance C))
    (hfreqErr : freqErr ≤ α * freq) (hε : 0 ≤ ε)
    (hQ : ∀ i j, ‖Q i j‖ ≤ ε * transverseEnergy C) :
    freqErr * Real.sqrt (transverseDet C) +
      freq / (2 * Real.sqrt (transverseDet C)) * transverseDetVariation C Q ≤
        (α + 2 * ε / δ) * affinePacketInvariant freq C := by
  let E := transverseEnergy C
  let s := Real.sqrt (transverseDet C)
  let I := affinePacketInvariant freq C
  have hE₂ : 0 < E ^ 2 := pow_pos hE 2
  have hdet : δ * E ^ 2 ≤ transverseDet C :=
    (le_div_iff₀ hE₂).mp (transverseDet_normalized C ▸ hpol)
  have hd : 0 < transverseDet C := (mul_pos hδ hE₂).trans_le hdet
  have hs : 0 < s := Real.sqrt_pos.mpr hd
  have hratio : E ^ 2 / s ≤ s / δ := by
    apply (div_le_div_iff₀ hs hδ).2
    rw [← pow_two s, Real.sq_sqrt hd.le, mul_comm]
    exact hdet
  have hvar : transverseDetVariation C Q ≤ 4 * E * (ε * E) :=
    (le_abs_self _).trans (abs_transverseDetVariation_le hC hQ)
  have herr : freq / (2 * s) * transverseDetVariation C Q ≤ (2 * ε / δ) * I := by
    calc
      _ ≤ freq / (2 * s) * (4 * E * (ε * E)) :=
        mul_le_mul_of_nonneg_left hvar (div_nonneg hfreq (by positivity))
      _ = (2 * freq * ε) * (E ^ 2 / s) := by ring
      _ ≤ (2 * freq * ε) * (s / δ) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = (2 * ε / δ) * I := by dsimp [I, affinePacketInvariant]; ring
  have hr : freqErr * s ≤ α * I := by
    simpa only [I, affinePacketInvariant, s, mul_assoc] using mul_le_mul_of_nonneg_right hfreqErr hs.le
  rw [add_mul]
  exact add_le_add hr herr

private theorem weighted_young (u v : ℝ) {ν : ℝ} (hν : 0 < ν) :
    u * v ≤ (ν / 2) * u ^ 2 + v ^ 2 / (2 * ν) := by
  have hden : 0 < 2 * ν := by positivity
  calc
    u * v ≤ (ν ^ 2 * u ^ 2 + v ^ 2) / (2 * ν) := by
      apply (le_div_iff₀ hden).2
      nlinarith only [sq_nonneg (ν * u - v)]
    _ = (ν / 2) * u ^ 2 + v ^ 2 / (2 * ν) := by field_simp [hν.ne']

/-- Positive semidefinite excess diffusion lowers the invariant. Viscosity
    absorbs the cone errors and bounds the remaining covariance work by a
    quadratic source payment. -/
theorem hasDerivWithinAt_affinePacketInvariant_payment_of_coercive_diffusion
    {freq : ℝ → ℝ} {C : ℝ → TransverseCovariance}
    {t : ℝ} {J : Set ℝ} {freqErr ν δ K ρ : ℝ} {A R Q D : TransverseCovariance}
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hC : ∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * ν * freq t ^ 2 : ℝ) : ℂ) • C t + (R + Q - D)) i j) J t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hpsd : (C t).PosSemidef) (hE : 0 < transverseEnergy (C t))
    (hδ : 0 < δ) (hpol : δ ≤ transverseDet (normalizedTransverseCovariance (C t))) (hD : D.PosSemidef)
    (hcone : freqErr * Real.sqrt (transverseDet (C t)) +
      freq t / (2 * Real.sqrt (transverseDet (C t))) * transverseDetVariation (C t) Q ≤
        (ν / 2) * freq t ^ 2 * affinePacketInvariant (freq t) (C t)) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hR : ∀ i j, ‖R i j‖ ≤ K * Real.sqrt (freq t) * ρ * Real.sqrt (transverseEnergy (C t))) :
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + ν * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (2 * K / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * ν) * ρ ^ 2 := by
  let κ := Real.sqrt δ
  let K' := 2 * K / (κ * Real.sqrt κ)
  let I := affinePacketInvariant (freq t) (C t)
  let s := Real.sqrt (transverseDet (C t))
  have hκ : 0 < κ := Real.sqrt_pos.2 hδ
  have hpol' : κ * transverseEnergy (C t) ≤ s := sqrt_transverseDet_ge hpsd hE hpol
  have hs : 0 < s := (mul_pos hκ hE).trans_le hpol'
  have hdet : 0 < transverseDet (C t) := Real.sqrt_pos.mp hs
  have hI : 0 ≤ I := mul_nonneg hpos hs.le
  have hres := affinePacketInvariant_residual_le hpos hκ hE hpsd hpol' hK hρ hR
  change freq t / (2 * s) * transverseDetVariation (C t) R ≤ K' * freq t * ρ * Real.sqrt I at hres
  have hy : K' * freq t * ρ * Real.sqrt I ≤ (ν / 2) * freq t ^ 2 * I + K' ^ 2 / (2 * ν) * ρ ^ 2 := by
    convert weighted_young (freq t * Real.sqrt I) (K' * ρ) hν using 1
    · ring
    · rw [mul_pow, Real.sq_sqrt hI, mul_pow]
      ring
  have hD₀ : 0 ≤ freq t / (2 * s) * transverseDetVariation (C t) D :=
    mul_nonneg (div_nonneg hpos (by positivity)) (transverseDetVariation_nonneg hpsd hD)
  change freqErr * s + freq t / (2 * s) * transverseDetVariation (C t) Q ≤ (ν / 2) * freq t ^ 2 * I at hcone
  refine ⟨_, hasDerivWithinAt_affinePacketInvariant hfreq hC hdet, ?_⟩
  change -2 * ν * freq t ^ 2 * I + freqErr * s +
      freq t / (2 * s) * transverseDetVariation (C t) (R + Q - D) + ν * freq t ^ 2 * I ≤
        K' ^ 2 / (2 * ν) * ρ ^ 2
  rw [transverseDetVariation_sub, transverseDetVariation_add, mul_sub, mul_add]
  linarith only [hcone, hres, hy, hD₀]

/-- The single-frequency packet equation has no excess diffusion, so the
    cone allowance only needs to absorb the frequency-rate error. -/
theorem hasDerivWithinAt_affinePacketInvariant_payment {freq : ℝ → ℝ} {C : ℝ → TransverseCovariance}
    {t : ℝ} {J : Set ℝ} {freqErr ν δ K ρ : ℝ} {A R : TransverseCovariance}
    (hfreq : HasDerivWithinAt freq (freq t * A.trace.re + freqErr) J t)
    (hC : ∀ i j, HasDerivWithinAt (fun s => C s i j)
      ((-(A * C t) - C t * Aᴴ - ((2 * ν * freq t ^ 2 : ℝ) : ℂ) • C t + R) i j) J t)
    (hpos : 0 ≤ freq t) (hν : 0 < ν) (hpsd : (C t).PosSemidef) (hE : 0 < transverseEnergy (C t))
    (hδ : 0 < δ) (hpol : δ ≤ transverseDet (normalizedTransverseCovariance (C t)))
    (hcone : freqErr ≤ (ν / 2) * freq t ^ 2 * freq t) (hK : 0 ≤ K) (hρ : 0 ≤ ρ)
    (hR : ∀ i j, ‖R i j‖ ≤ K * Real.sqrt (freq t) * ρ * Real.sqrt (transverseEnergy (C t))) :
    ∃ I', HasDerivWithinAt (fun s => affinePacketInvariant (freq s) (C s)) I' J t ∧
      I' + ν * freq t ^ 2 * affinePacketInvariant (freq t) (C t) ≤
        (2 * K / (Real.sqrt δ * Real.sqrt (Real.sqrt δ))) ^ 2 / (2 * ν) * ρ ^ 2 := by
  apply hasDerivWithinAt_affinePacketInvariant_payment_of_coercive_diffusion (Q := 0) (D := 0)
    hfreq (by simpa using hC) hpos hν hpsd hE hδ hpol ?_ ?_ hK hρ hR
  · exact Matrix.PosSemidef.zero
  · simpa [affinePacketInvariant, transverseDetVariation, complexDetVariation, mul_assoc] using
      mul_le_mul_of_nonneg_right hcone (Real.sqrt_nonneg (transverseDet (C t)))

/-- An inherited value that decays below half the first-hit threshold leaves
    a fixed residual payment, with the backward viscous weight. -/
theorem affinePacketInvariant_firstHit_payment {I freq ρ : ℝ → ℝ} {a b ν K threshold L : ℝ} (hab : a ≤ b)
    (hfreq : Continuous freq) (hρ : Continuous ρ) (hK : 0 < K)
    (hI : ∀ t ∈ Icc a b, ∃ I', HasDerivWithinAt I I' (Icc a b) t ∧ I' + ν * freq t ^ 2 * I t ≤ K * ρ t ^ 2)
    (hinit : 0 ≤ I a) (hhit : threshold ≤ I b) (hL : L ≤ ∫ t in a..b, ν * freq t ^ 2)
    (hinherit : Real.exp (-L) * I a ≤ threshold / 2) :
    threshold / (2 * K) ≤ ∫ t in a..b, Real.exp (-(∫ r in t..b, ν * freq r ^ 2)) * ρ t ^ 2 := by
  let q (t : ℝ) := ν * freq t ^ 2
  let Q (t : ℝ) := ∫ r in a..t, q r
  let W (t : ℝ) := Real.exp (Q t - Q b)
  let G (t : ℝ) := W t * (K * ρ t ^ 2)
  let F (t : ℝ) := W t * I t - ∫ r in a..t, G r
  have hq : Continuous q := continuous_const.mul (hfreq.pow 2)
  have hQ (t : ℝ) : HasDerivAt Q (q t) t :=
    intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable a t)
      (hq.stronglyMeasurableAtFilter volume (𝓝 t)) hq.continuousAt
  have hW (t : ℝ) : HasDerivAt W (W t * q t) t := by
    simpa only [W, sub_zero] using ((hQ t).sub (hasDerivAt_const t (Q b))).exp
  have hG : Continuous G := (continuous_iff_continuousAt.2 fun t => (hW t).continuousAt).mul
    (continuous_const.mul (hρ.pow 2))
  have hder (t : ℝ) (ht : t ∈ Icc a b) : ∃ d ≤ 0, HasDerivWithinAt F d (Icc a b) t := by
    obtain ⟨I', hI', hle⟩ := hI t ht
    have hInt := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable a t)
      (hG.stronglyMeasurableAtFilter volume (𝓝 t)) hG.continuousAt
    refine ⟨W t * (I' + q t * I t - K * ρ t ^ 2), mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (sub_nonpos.mpr hle), ?_⟩
    convert ((hW t).hasDerivWithinAt.mul hI').sub hInt.hasDerivWithinAt using 1
    dsimp only [G]
    ring
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · intro t ht
      obtain ⟨_, _, hd⟩ := hder t ht
      exact hd.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨_, _, hFd⟩ := hder t ⟨ht.1.le, ht.2.le⟩
      exact (hFd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      obtain ⟨d, hd, hFd⟩ := hder t ⟨ht.1.le, ht.2.le⟩
      rw [(hFd.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
      exact hd
  have hend := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  have hWb : W b = 1 := by simp [W]
  have hWa : W a = Real.exp (-Q b) := by simp [W, Q]
  change W b * I b - (∫ r in a..b, G r) ≤ W a * I a - (∫ r in a..a, G r) at hend
  rw [hWb, hWa, one_mul, intervalIntegral.integral_same, sub_zero] at hend
  have hstart : Real.exp (-Q b) * I a ≤ threshold / 2 :=
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg hL)) hinit).trans hinherit
  have hGint : (∫ t in a..b, G t) = K * ∫ t in a..b, Real.exp (-(∫ r in t..b, q r)) * ρ t ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t _
    have hsplit := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (hq.intervalIntegrable a t)
      (hq.intervalIntegrable t b)
    have harg : Q t - Q b = -(∫ r in t..b, q r) := by
      dsimp only [Q]
      linarith only [hsplit]
    dsimp only [G, W]
    rw [harg]
    ring
  rw [hGint] at hend
  apply (div_le_iff₀ (by positivity : 0 < 2 * K)).2
  linarith only [hend, hhit, hstart]

end NavierStokes
