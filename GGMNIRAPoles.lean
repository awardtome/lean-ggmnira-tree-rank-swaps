import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

open scoped BigOperators Polynomial
open Polynomial

namespace GGMNIRA
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def linear (b : ℝ) : ℝ[X] := 1 - C b * X

lemma linearEval (b x : ℝ) : (linear b).eval x = 1-b*x := by simp [linear]

lemma linearDegree (b : ℝ) : (linear b).natDegree ≤ 1 := by
  unfold linear
  have h : (1 : ℝ[X]).natDegree ≤ 1 := by simp
  simpa only [max_self] using natDegree_sub_le_of_le h
    (show (C b * X).natDegree ≤ 1 from (natDegree_C_mul_le _ _).trans (by simp))

noncomputable def excludeProd (a : ι → ℝ) (i : ι) : ℝ[X] :=
  ∏ j ∈ Finset.univ.erase i, linear (a j)

lemma excludeEval (a : ι → ℝ) (i : ι) (x : ℝ) :
    (excludeProd a i).eval x = ∏ j ∈ Finset.univ.erase i, (1-a j*x) := by
  simp [excludeProd, eval_prod, linearEval]

lemma poleZero (a : ι → ℝ) (h0 : ∀ i, a i ≠ 0) (i j : ι) (hij : i ≠ j) :
    (excludeProd a j).eval (1/a i) = 0 := by
  rw [excludeEval]
  apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ _⟩)
  simp [h0 i]

lemma poleNonzero (a : ι → ℝ) (h0 : ∀ i, a i ≠ 0) (ha : Function.Injective a) (i : ι) :
    (excludeProd a i).eval (1/a i) ≠ 0 := by
  rw [excludeEval]
  apply Finset.prod_ne_zero_iff.mpr
  intro j hj h
  have he : a j = a i := by
    have ht : 1 = a j / a i := by simpa only [mul_one_div] using sub_eq_zero.mp h
    have ht' := (eq_div_iff (h0 i)).mp ht
    simpa using ht'.symm
  exact (Finset.mem_erase.mp hj).1 (ha he)

/-- Interpolate a lower-degree polynomial in the basis of products with
one factor deleted. This is the cleared-denominator residue identity. -/
theorem deletedFactorInterpolation (a : ι → ℝ) (h0 : ∀ i, a i ≠ 0)
    (ha : Function.Injective a) (P : ℝ[X]) (hp : P.natDegree < Fintype.card ι) :
    ∃ c : ι → ℝ, (P = ∑ i, C (c i) * excludeProd a i) ∧
      (∀ i, c i = P.eval (1/a i) / (excludeProd a i).eval (1/a i)) := by
  let c (i : ι) := P.eval (1/a i) / (excludeProd a i).eval (1/a i)
  let S := ∑ i, C (c i) * excludeProd a i
  have hdeg (i : ι) : (excludeProd a i).natDegree ≤ Fintype.card ι - 1 := by
    unfold excludeProd
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, (linear (a j)).natDegree := natDegree_prod_le _ _
      _ ≤ ∑ _j ∈ Finset.univ.erase i, (1 : ℕ) :=
        Finset.sum_le_sum (fun j _ => linearDegree (a j))
      _ = _ := by simp [Finset.card_erase_of_mem]
  have hS : S.natDegree ≤ Fintype.card ι - 1 :=
    natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans (hdeg i))
  have hinj : Function.Injective (fun i => 1/a i) :=
    fun _ _ h => ha (inv_injective (by simpa only [one_div] using h))
  refine ⟨c, sub_eq_zero.mp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero
    (P-S) hinj ?_ ?_), fun _ => rfl⟩
  · intro i
    rw [eval_sub]
    apply sub_eq_zero.mpr
    dsimp only [S]
    simp only [eval_finset_sum, eval_mul, eval_C]
    rw [Finset.sum_eq_single i]
    · dsimp [c]
      rw [div_mul_cancel₀ _ (poleNonzero a h0 ha i)]
    · intro j _ hj
      rw [poleZero a h0 i j (Ne.symm hj), mul_zero]
    · simp
  · exact (natDegree_sub_le _ _).trans_lt (by omega)


/-- The deleted-factor identity as a rational function, on any point
away from the poles. -/
theorem rationalInterpolation (a : ι → ℝ) (h0 : ∀ i, a i ≠ 0)
    (ha : Function.Injective a) (P : ℝ[X]) (hp : P.natDegree < Fintype.card ι) :
    ∃ c : ι → ℝ, (∀ x, (∀ i, 1-a i*x ≠ 0) →
      P.eval x / (∏ i, (1-a i*x)) = ∑ i, c i / (1-a i*x)) ∧
      (∀ i, c i ≠ 0 ↔ P.eval (1/a i) ≠ 0) := by
  obtain ⟨c, hc, he⟩ := deletedFactorInterpolation a h0 ha P hp
  refine ⟨c, ?_, fun i => ?_⟩
  swap
  · rw [he i, div_ne_zero_iff]
    exact and_iff_left (poleNonzero a h0 ha i)
  intro x hx
  have hfull : (∏ i, (1-a i*x)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
  apply (div_eq_iff hfull).2
  rw [hc, Finset.sum_mul]
  simp only [eval_finset_sum, eval_mul, eval_C, excludeEval]
  apply Finset.sum_congr rfl
  intro i hi
  conv_rhs => rw [← Finset.mul_prod_erase _ _ hi]
  rw [← mul_assoc, div_mul_cancel₀ _ (hx i)]


/-- The equal-degree case adds a constant, corresponding to the single
leaf in the sharp construction. H is the full denominator polynomial. -/
theorem interpolationWithConstant (a : ι → ℝ) (h0 : ∀ i, a i ≠ 0)
    (ha : Function.Injective a) (P : ℝ[X])
    (hcard : 0 < Fintype.card ι) (hp : P.natDegree ≤ Fintype.card ι) :
    ∃ (c0 : ℝ) (c : ι → ℝ), (∀ x, (∀ i, 1-a i*x ≠ 0) →
      P.eval x / (∏ i, (1-a i*x)) = c0 + ∑ i, c i / (1-a i*x)) ∧
      (P.natDegree = Fintype.card ι → c0 ≠ 0) ∧
      (∀ i, c i ≠ 0 ↔ P.eval (1/a i) ≠ 0) := by
  let H := ∏ i, linear (a i)
  have hlin (i : ι) : (linear (a i)).natDegree = 1 := by
    unfold linear
    rw [natDegree_sub_eq_right_of_natDegree_lt]
    · exact natDegree_C_mul_X _ (h0 i)
    · rw [natDegree_C_mul_X _ (h0 i)]
      simp
  have hne (i : ι) : linear (a i) ≠ 0 := by
    intro hz
    simpa [hz] using hlin i
  have hd : H.natDegree = Fintype.card ι := by
    dsimp [H]
    rw [natDegree_prod _ _ (fun i _ => hne i)]
    simp [hlin]
  have hH0 : H ≠ 0 := by
    intro he
    rw [he, natDegree_zero] at hd
    omega
  have hlc : H.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hH0
  let c0 := P.coeff (Fintype.card ι) / H.leadingCoeff
  let Q := P - C c0 * H
  have hc0 : Q.coeff (Fintype.card ι) = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, ← hd, coeff_natDegree]
    dsimp [c0]
    rw [hd, div_mul_cancel₀ _ hlc, sub_self]
  have hQ : Q.natDegree < Fintype.card ι := by
    have hle : Q.natDegree ≤ Fintype.card ι :=
      by simpa only [max_self] using
        natDegree_sub_le_of_le hp ((natDegree_C_mul_le c0 H).trans_eq hd)
    rcases lt_or_eq_of_le hle with hlt | he
    · exact hlt
    · have hz : Q = 0 :=
        leadingCoeff_eq_zero.mp (by rw [← coeff_natDegree, he, hc0])
      simpa [hz] using hcard
  obtain ⟨c, hc, hn⟩ := rationalInterpolation a h0 ha Q hQ
  have heval (x : ℝ) : H.eval x = ∏ i, (1-a i*x) := by simp [H, eval_prod, linearEval]
  refine ⟨c0, c, ?_, ?_, ?_⟩
  · intro x hx
    have hfull : (∏ i, (1-a i*x)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    rw [← hc x hx]
    simp only [Q, eval_sub, eval_mul, eval_C, heval]
    rw [sub_div, mul_div_cancel_right₀ _ hfull, add_sub_cancel]
  · intro h
    dsimp [c0]
    rw [← h, coeff_natDegree]
    apply div_ne_zero _ hlc
    apply leadingCoeff_ne_zero.mpr
    intro hz
    rw [hz, natDegree_zero] at h
    omega
  · intro i
    rw [hn i]
    have hz : H.eval (1/a i) = 0 := by
      rw [heval]
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [h0 i]
    simp only [Q, eval_sub, eval_mul, eval_C, hz, mul_zero, sub_zero]

/-- Root-count part of the bipartite lower bound. The graph-theoretic
cofactor parity/degree hypotheses are not established here. -/
theorem size_from_squared_roots (n k : ℕ) (hk : 0 < k) (P : ℝ[X]) (hP : P ≠ 0)
    (hd : P.natDegree + 1 ≤ (n - 1) / 2) (r : Fin k → ℝ)
    (hr : ∀ i, 0 < r i) (hi : Function.Injective r)
    (hz : ∀ i, P.eval (r i ^ 2) = 0) : 2*k+3 ≤ n := by
  have hs : Function.Injective (fun i => r i ^ 2) := by
    intro i j hij
    apply hi
    have hm : (r i-r j)*(r i+r j) = 0 := by nlinarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right (ne_of_gt (add_pos (hr i) (hr j))))
  have hkd : k ≤ P.natDegree := by
    by_contra! h
    exact hP (eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hs hz (by simpa using h))
  have _ := hk
  omega

#print axioms size_from_squared_roots
#print axioms interpolationWithConstant
#print axioms rationalInterpolation
#print axioms deletedFactorInterpolation
end GGMNIRA
