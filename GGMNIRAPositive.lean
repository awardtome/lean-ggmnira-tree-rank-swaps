import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Matrix
namespace GGMNIRA
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A positive symmetric matrix with row sums bounded strictly below one
has a positive-definite unit-diagonal complement when its diagonal is zero. -/
theorem complement_posDef (V : Matrix ι ι ℝ)
    (hs : ∀ i j, V i j = V j i) (hv : ∀ i j, 0 ≤ V i j)
    (C : ℝ) (hc : C < 1) (hrow : ∀ i, (∑ j, V i j) ≤ C) :
    (1 - V).PosDef := by
  constructor
  · change (1 - V).conjTranspose = 1 - V
    ext i j
    simp [Matrix.conjTranspose_apply, hs j i, Matrix.one_apply, eq_comm]
  · intro x hx
    classical
    have hx' : ∃ i, x i ≠ 0 := by
      by_contra! H
      exact hx (funext H)
    obtain ⟨a, ha⟩ := hx'
    have hx2 : 0 < ∑ i, (x i)^2 :=
      Finset.sum_pos' (fun i _ => sq_nonneg (x i)) ⟨a, Finset.mem_univ a, sq_pos_of_ne_zero ha⟩
    have hpair (i j : ι) :
        V i j * (x i * x j) ≤ (V i j * (x i)^2 + V j i * (x j)^2)/2 := by
      rw [← hs i j]
      have h : x i * x j ≤ ((x i)^2 + (x j)^2)/2 := by nlinarith [sq_nonneg (x i-x j)]
      calc
        _ ≤ V i j * (((x i)^2 + (x j)^2)/2) := mul_le_mul_of_nonneg_left h (hv i j)
        _ = _ := by ring
    have hsum : (∑ i, ∑ j, V i j * (x i * x j)) ≤ C*(∑ i, (x i)^2) := by
      have hfirst : (∑ i, ∑ j, V i j * (x i * x j)) ≤
          ∑ i, ∑ j, (V i j * (x i)^2 + V j i * (x j)^2)/2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hpair i j))
      have heq : (∑ i, ∑ j, (V i j * (x i)^2 + V j i * (x j)^2)/2) =
          ∑ i, (∑ j, V i j) * (x i)^2 := by
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun i j => V j i * (x j)^2)]
        have hh : (∑ i, (∑ j, V i j) * (x i)^2) =
            ∑ i, ∑ j, V i j*(x i)^2 := by simp only [Finset.sum_mul]
        rw [← hh]
        ring
      rw [heq] at hfirst
      apply hfirst.trans
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (hrow i) (sq_nonneg _))
    have hquad : star x ⬝ᵥ ((1 - V) *ᵥ x) =
        (∑ i, (x i)^2) - (∑ i, ∑ j, V i j * (x i * x j)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      simp only [dotProduct, Pi.star_apply,
        star_trivial, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, pow_two,
        Matrix.mulVec, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hquad]
    nlinarith [mul_pos (sub_pos.mpr hc) hx2]

#print axioms complement_posDef
end GGMNIRA
