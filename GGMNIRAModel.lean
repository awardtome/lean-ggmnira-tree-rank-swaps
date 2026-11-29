import GGMNIRATree
import GGMNIRAPositive
import GGMNIRANormalize

open scoped Matrix BigOperators
namespace GGMNIRA

noncomputable def precisionRaw {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) : Matrix (Vertex k) (Vertex k) ℝ :=
  1 - t • treeW s l b w a

theorem precisionRaw_diag {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) :
    ∀ i, precisionRaw s l b w a t i i = 1 := by
  intro i
  simp [precisionRaw, treeW_zero]

theorem precisionRaw_positive {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (hl : 0 ≤ l)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    (precisionRaw s l b w a t).PosDef := by
  unfold precisionRaw
  refine complement_posDef _ ?_ ?_ (3/4) (by norm_num) ?_
  · intro i j
    simp [treeW_symm s l b w a i j]
  · intro i j
    exact mul_nonneg ht (treeW_nonneg s l b w a hl (fun j => (hw j).1) (fun j => (ha j).1) i j)
  · intro i
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have hrow := tree_row_bound s l b w a hl hw ha hsum i
    have hn : 0 ≤ ∑ j, treeW s l b w a i j := Finset.sum_nonneg
      (fun j _ => treeW_nonneg s l b w a hl (fun j => (hw j).1) (fun j => (ha j).1) i j)
    exact (mul_le_of_le_one_left hn ht1).trans hrow

/-- The normalized construction has exactly the intended partial correlations. -/
theorem tree_partial_corr {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (hl : 0 ≤ l)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1) :
    let A := precisionRaw s l b w a t
    let R := A⁻¹
    (covNorm R).PosDef ∧ (∀ i, covNorm R i i = 1) ∧
      precisionNorm A R * covNorm R = 1 ∧
      (∀ i, precisionNorm A R i i = R i i) ∧
      (∀ i j, i ≠ j →
        -precisionNorm A R i j / Real.sqrt (precisionNorm A R i i * precisionNorm A R j j)
          = t * treeW s l b w a i j) := by
  dsimp only
  obtain ⟨hp, hi, hd, hd', hc⟩ := standardizedModel _
    (precisionRaw_positive s l b w a hl hw ha hsum t ht ht1) (precisionRaw_diag s l b w a t)
  refine ⟨hp, hd, hi, hd', ?_⟩
  intro i j hij
  rw [hc]
  simp [precisionRaw, hij]


/-- The equations solved by the columns of the inverse of the raw precision. -/
theorem raw_columns {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (h : (precisionRaw s l b w a t).PosDef) :
    let R := (precisionRaw s l b w a t)⁻¹
    (∀ i j, R i j = R j i) ∧
    (∀ i j, R i j - t * (treeW s l b w a *ᵥ fun v => R v j) i =
      if i = j then 1 else 0) := by
  dsimp only
  let A := precisionRaw s l b w a t
  let R := A⁻¹
  have hherm := h.inv.isHermitian
  have hU := (Matrix.isUnit_iff_isUnit_det A).mp h.isUnit
  have hAR := Matrix.mul_nonsing_inv A hU
  constructor
  · intro i j
    have hh := congrArg (fun M : Matrix (Vertex k) (Vertex k) ℝ => M j i) hherm.eq
    simpa [Matrix.conjTranspose_apply] using hh
  · intro i j
    have hcol := congrArg (fun M : Matrix (Vertex k) (Vertex k) ℝ => M i j) hAR
    change (A * R) i j = _ at hcol
    change (A *ᵥ fun v => R v j) i = _ at hcol
    unfold A precisionRaw at hcol
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hcol
    simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply] using hcol

#print axioms raw_columns
#print axioms precisionRaw_positive
#print axioms tree_partial_corr
end GGMNIRA
