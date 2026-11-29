import GGMNIRAPoles
import GGMNIRASchur
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field

open scoped BigOperators Polynomial
open Polynomial

namespace GGMNIRA

theorem realize_weights (k : ℕ) (c0 : ℝ) (c : Fin k → ℝ) (hc0 : c0 ≠ 0)
    (hc : ∀ i, c i ≠ 0) :
    ∃ (l : ℝ) (w : Fin k → ℝ) (M : ℝ),
      0 < M ∧ 0 < l ∧ l ≤ 1/16 ∧ (∀ i, 0 < w i ∧ w i ≤ 1/16) ∧
      l + ∑ i,w i ≤ 1/4 ∧ l^2 = |c0|/M ∧ (∀ i, (w i)^2 = |c i|/M) := by
  let U := Real.sqrt |c0| + ∑ i, Real.sqrt |c i|
  let d := 16*(1+U)
  have hU : 0 ≤ U := add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _))
  have hd : 0 < d := by dsimp [d]; linarith
  have h_each (x : ℝ) (hx : x ≤ U) : x/d ≤ 1/16 := by
    apply (div_le_iff₀ hd).2
    dsimp [d]
    linarith
  have h0 : Real.sqrt |c0| ≤ U := by
    have : 0 ≤ ∑ i, Real.sqrt |c i| := Finset.sum_nonneg (fun _ _ => Real.sqrt_nonneg _)
    dsimp [U]
    linarith
  have hi (i : Fin k) : Real.sqrt |c i| ≤ U := by
    have : Real.sqrt |c i| ≤ ∑ j, Real.sqrt |c j| :=
      Finset.single_le_sum (f := fun j => Real.sqrt |c j|) (fun j _ => Real.sqrt_nonneg |c j|) (Finset.mem_univ i)
    dsimp [U]
    linarith [Real.sqrt_nonneg |c0|]
  have htotal : Real.sqrt |c0|/d + ∑ i, Real.sqrt |c i|/d ≤ 1/4 := by
    rw [← Finset.sum_div, ← add_div]
    exact (h_each U (le_refl _)).trans (by norm_num)
  refine ⟨Real.sqrt |c0|/d, fun i => Real.sqrt |c i|/d, d^2,
    sq_pos_of_ne_zero hd.ne', div_pos (Real.sqrt_pos.2 (abs_pos.2 hc0)) hd, h_each _ h0,
    fun i => ⟨div_pos (Real.sqrt_pos.2 (abs_pos.2 (hc i))) hd, h_each _ (hi i)⟩,
    htotal, ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt (abs_nonneg _)]
  · intro i
    rw [div_pow, Real.sq_sqrt (abs_nonneg _)]

/-- The signed contributions routed to the two centers reproduce the desired
rational function exactly, with one common normalization. -/
theorem drag_difference (k : ℕ) (c0 M l t : ℝ) (c w a : Fin k → ℝ)
    (hl : l^2 = |c0|/M) (hw : ∀ i, (w i)^2 = |c i|/M) :
    let s := decide (c0 < 0)
    let side := fun i => decide (c i < 0)
    armDrag s l side w a t false - armDrag s l side w a t true =
      (c0 + ∑ i, c i/(1-(t*a i)^2))/M := by
  dsimp only
  unfold armDrag
  rw [add_div, Finset.sum_div]
  have move (p q m n : ℝ) : p+q-(m+n) = (p-m)+(q-n) := by ring
  rw [move, ← Finset.sum_sub_distrib]
  congr 1
  · by_cases hc : c0 < 0
    · simp [hc, hl, abs_of_neg hc, neg_div]
    · simp [hc, hl, abs_of_nonneg (le_of_not_gt hc)]
  · apply Finset.sum_congr rfl
    intro i _
    by_cases h : c i < 0
    · simp only [h, decide_true, Bool.false_eq_true, if_false, if_true, zero_sub,
        hw i, abs_of_neg h, neg_div]
      simp only [neg_neg, div_eq_mul_inv]
      ring
    · simp only [h, decide_false, if_true, Bool.true_eq_false, if_false, sub_zero,
        hw i, abs_of_nonneg (le_of_not_gt h)]
      simp only [div_eq_mul_inv]
      ring

#print axioms realize_weights
#print axioms drag_difference
end GGMNIRA
