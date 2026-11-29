import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Matrix BigOperators
namespace GGMNIRA
/-- Two centers, one single leaf, and k two-edge arms (near=false, far=true). -/
abbrev Vertex (k : ℕ) := Bool ⊕ Option (Fin k × Bool)

noncomputable def treeW {k : ℕ} (whereLeaf : Bool) (leaf : ℝ) (side : Fin k → Bool)
    (inner outer : Fin k → ℝ) : Matrix (Vertex k) (Vertex k) ℝ
  | .inl i, .inl j => if i = j then 0 else 1/2
  | .inl i, .inr none | .inr none, .inl i => if i = whereLeaf then leaf else 0
  | .inl i, .inr (some (j,b)) | .inr (some (j,b)), .inl i =>
    if b = false ∧ i = side j then inner j else 0
  | .inr (some (i,b)), .inr (some (j,c)) => if i = j ∧ b ≠ c then outer i else 0
  | .inr _, .inr _ => 0

theorem treeW_zero {k : ℕ} (whereLeaf : Bool) (leaf : ℝ) (side : Fin k → Bool)
    (inner outer : Fin k → ℝ) : ∀ i, treeW whereLeaf leaf side inner outer i i = 0 := by
  rintro (b | (_ | ⟨j,b⟩)) <;> simp [treeW]

theorem treeW_symm {k : ℕ} (whereLeaf : Bool) (leaf : ℝ) (side : Fin k → Bool)
    (inner outer : Fin k → ℝ) :
    ∀ i j, treeW whereLeaf leaf side inner outer i j = treeW whereLeaf leaf side inner outer j i := by
  rintro (a | (_ | ⟨i,a⟩)) (b | (_ | ⟨j,b⟩))
  all_goals try rfl
  · simp [treeW, eq_comm]
  · by_cases hij : i = j
    · subst j
      simp [treeW, eq_comm]
    · simp [treeW, hij, Ne.symm hij]

theorem treeW_nonneg {k : ℕ} (whereLeaf : Bool) (leaf : ℝ) (side : Fin k → Bool)
    (inner outer : Fin k → ℝ) (hl : 0 ≤ leaf)
    (hi : ∀ i, 0 ≤ inner i) (ho : ∀ i, 0 ≤ outer i) :
    ∀ i j, 0 ≤ treeW whereLeaf leaf side inner outer i j := by
  rintro (a | (_ | ⟨i,a⟩)) (b | (_ | ⟨j,b⟩)) <;>
    simp only [treeW]
  all_goals try split_ifs
  all_goals first | exact le_rfl | exact hl | exact hi _ | exact ho _ | norm_num

theorem card_vertex (k : ℕ) : Fintype.card (Vertex k) = 2*k+3 := by
  simp [Vertex]
  omega


section Rows
variable {k : ℕ} (whereLeaf : Bool) (leaf : ℝ) (side : Fin k → Bool)
    (inner outer : Fin k → ℝ) (x : Vertex k → ℝ)

theorem center_row (b : Bool) :
    (treeW whereLeaf leaf side inner outer *ᵥ x) (.inl b) =
      (1/2)*x (.inl (!b)) + (if b = whereLeaf then leaf*x (.inr none) else 0) +
        ∑ i, if b = side i then inner i * x (.inr (some (i,false))) else 0 := by
  cases b <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option,
      Fintype.sum_prod_type, treeW, ite_mul, add_assoc]

theorem leaf_row :
    (treeW whereLeaf leaf side inner outer *ᵥ x) (.inr none) = leaf*x (.inl whereLeaf) := by
  cases whereLeaf <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, treeW]

theorem near_row (i : Fin k) :
    (treeW whereLeaf leaf side inner outer *ᵥ x) (.inr (some (i,false))) =
      inner i * x (.inl (side i)) + outer i * x (.inr (some (i,true))) := by
  cases h : side i <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option,
      Fintype.sum_prod_type, treeW, h, ite_mul]

theorem far_row (i : Fin k) :
    (treeW whereLeaf leaf side inner outer *ᵥ x) (.inr (some (i,true))) =
      outer i * x (.inr (some (i,false))) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_option,
    Fintype.sum_prod_type, treeW, ite_mul]

end Rows


theorem tree_row_bound {k : ℕ} (s : Bool) (l : ℝ) (b : Fin k → Bool)
    (w a : Fin k → ℝ) (hl : 0 ≤ l)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) :
    ∀ i, ∑ j, treeW s l b w a i j ≤ 3/4 := by
  have hnon : 0 ≤ ∑ j, w j := Finset.sum_nonneg (fun j _ => (hw j).1)
  intro i
  have he : (∑ j, treeW s l b w a i j) = (treeW s l b w a *ᵥ fun _ => 1) i := by
    simp [Matrix.mulVec, dotProduct]
  rw [he]
  rcases i with c | (_ | ⟨j,c⟩)
  · rw [center_row]
    simp only [mul_one]
    have hls : (if c = s then l else 0) ≤ l := by split <;> linarith
    have hws : (∑ j, if c = b j then w j else 0) ≤ ∑ j, w j :=
      Finset.sum_le_sum (fun j _ => by split <;> linarith [(hw j).1])
    linarith
  · rw [leaf_row, mul_one]
    linarith
  · cases c
    · rw [near_row]
      simp only [mul_one]
      linarith [(hw j).2, (ha j).2]
    · rw [far_row, mul_one]
      linarith [(ha j).2]

#print axioms tree_row_bound
#print axioms center_row
#print axioms leaf_row
#print axioms near_row
#print axioms far_row
#print axioms treeW_symm
#print axioms card_vertex
end GGMNIRA
