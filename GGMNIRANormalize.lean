import Mathlib.Data.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Finite-matrix normalization connecting the inverse diagonal to
the precision diagonal and the actual standardized partial correlations. -/
open scoped Matrix
namespace GGMNIRA

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def scale (R : Matrix ι ι ℝ) (i : ι) : ℝ := Real.sqrt (R i i)

noncomputable def precisionNorm (A R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (scale R) * A * Matrix.diagonal (scale R)

noncomputable def covNorm (R : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i => (scale R i)⁻¹) * R * Matrix.diagonal (fun i => (scale R i)⁻¹)

omit [Fintype ι] [DecidableEq ι] in
lemma scale_pos (R : Matrix ι ι ℝ) (hR : ∀ i, 0 < R i i) (i : ι) :
    0 < scale R i := Real.sqrt_pos.2 (hR i)

lemma precision_apply (A R : Matrix ι ι ℝ) (i j : ι) :
    precisionNorm A R i j = scale R i * A i j * scale R j := by
  simp [precisionNorm, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma cov_apply (R : Matrix ι ι ℝ) (i j : ι) :
    covNorm R i j = (scale R i)⁻¹ * R i j * (scale R j)⁻¹ := by
  simp [covNorm, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem normalization (A R : Matrix ι ι ℝ)
    (hAR : A * R = 1) (hRA : R * A = 1)
    (hA : ∀ i, A i i = 1) (hR : ∀ i, 0 < R i i) :
    precisionNorm A R * covNorm R = 1 ∧
    covNorm R * precisionNorm A R = 1 ∧
    (∀ i, covNorm R i i = 1) ∧
    (∀ i, precisionNorm A R i i = R i i) ∧
    (∀ i j, -precisionNorm A R i j /
      Real.sqrt (precisionNorm A R i i * precisionNorm A R j j) = - A i j) := by
  let D := Matrix.diagonal (scale R)
  let E := Matrix.diagonal (fun i => (scale R i)⁻¹)
  have hDE : D * E = 1 := by
    dsimp only [D,E]
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact mul_inv_cancel₀ (scale_pos R hR i).ne'
  have hED : E * D = 1 := by
    dsimp only [D,E]
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (scale_pos R hR i).ne'
  have hRii (i : ι) : scale R i * scale R i = R i i := by
    unfold scale
    rw [← pow_two, Real.sq_sqrt (hR i).le]
  have hprec (i : ι) : precisionNorm A R i i = R i i := by
    rw [precision_apply, hA i, mul_one, hRii]
  refine ⟨?_, ?_, ?_, hprec, ?_⟩
  · change (D*A*D)*(E*R*E) = 1
    calc
      _ = D*(A*((D*E)*R))*E := by simp only [mul_assoc]
      _ = 1 := by rw [hDE, one_mul, hAR, mul_one, hDE]
  · change (E*R*E)*(D*A*D) = 1
    calc
      _ = E*(R*((E*D)*A))*D := by simp only [mul_assoc]
      _ = 1 := by rw [hED, one_mul, hRA, mul_one, hED]
  · intro i
    rw [cov_apply, ← hRii i]
    have hi := (scale_pos R hR i).ne'
    field_simp
  · intro i j
    rw [hprec i, hprec j, Real.sqrt_mul (hR i).le, precision_apply]
    change -(scale R i * A i j * scale R j) / (scale R i * scale R j) = -A i j
    field_simp [(scale_pos R hR i).ne', (scale_pos R hR j).ne']



lemma diagonal_pos_of_posDef (R : Matrix ι ι ℝ) (h : R.PosDef) (i : ι) :
    0 < R i i := by
  have hh := h.2 (Pi.single i 1)
  simp_rw [Matrix.mulVec_single_one, ← Pi.single_star, star_one, single_dotProduct,
    one_mul, Matrix.col_apply, Function.ne_iff] at hh
  exact hh ⟨i, by simp⟩

/-- Standardization of an actual positive-definite inverse, not just an
entry-wise formula. The off-diagonal conclusion is the partial correlation. -/
theorem standardizedModel (A : Matrix ι ι ℝ) (hA : A.PosDef)
    (hAdiag : ∀ i, A i i = 1) :
    let R := A⁻¹
    (covNorm R).PosDef ∧
    precisionNorm A R * covNorm R = 1 ∧
    (∀ i, covNorm R i i = 1) ∧
    (∀ i, precisionNorm A R i i = R i i) ∧
    (∀ i j, -precisionNorm A R i j /
      Real.sqrt (precisionNorm A R i i * precisionNorm A R j j) = - A i j) := by
  dsimp only
  let R := A⁻¹
  have hR := hA.inv
  have hdiag := diagonal_pos_of_posDef R hR
  have hunit := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
  obtain ⟨hl, _, hd, hp, hc⟩ := normalization A R (Matrix.mul_nonsing_inv A hunit)
    (Matrix.nonsing_inv_mul A hunit) hAdiag hdiag
  refine ⟨?_, hl, hd, hp, hc⟩
  let E := Matrix.diagonal (fun i => (scale R i)⁻¹)
  have hE : E.conjTranspose = E := by
    ext i j
    by_cases h : i = j <;> simp [E, Matrix.conjTranspose_apply, h, eq_comm]
  have he : Function.Injective E.mulVec := by
    intro x y hxy
    funext i
    have h := congrFun hxy i
    change (Matrix.diagonal (fun i => (scale R i)⁻¹) *ᵥ x) i =
      (Matrix.diagonal (fun i => (scale R i)⁻¹) *ᵥ y) i at h
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal] at h
    exact mul_left_cancel₀ (inv_ne_zero (scale_pos R hdiag i).ne') h
  have h := hR.conjTranspose_mul_mul_same he
  rw [hE] at h
  exact h

#print axioms standardizedModel
#print axioms normalization
end GGMNIRA
