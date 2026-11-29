import GGMNIRAWeights
import GGMNIRATopPair

open scoped BigOperators Polynomial Matrix
open Polynomial
namespace GGMNIRA

noncomputable def switchPolynomial {k : ℕ} (r : Fin k → ℝ) : ℝ[X] :=
  ∏ i, (X-C ((r i)^2))

lemma switch_eval {k : ℕ} (r : Fin k → ℝ) (x : ℝ) :
    (switchPolynomial r).eval x = ∏ i, (x-(r i)^2) := by
  simp [switchPolynomial, eval_prod]

lemma switch_deg {k : ℕ} (r : Fin k → ℝ) : (switchPolynomial r).natDegree = k := by
  unfold switchPolynomial
  rw [natDegree_prod_of_monic]
  · simp_rw [natDegree_X_sub_C]
    simp
  · intro i _
    exact monic_X_sub_C _

private noncomputable def pole {k : ℕ} (i : Fin k) : ℝ :=
  ((i.val : ℝ)+1)/(64*((k : ℝ)+1))

private theorem pole_pos {k : ℕ} (i : Fin k) : 0 < pole i := by unfold pole; positivity
private theorem pole_le {k : ℕ} (i : Fin k) : pole i ≤ 1/64 := by
  have hs : (i.val : ℝ) ≤ k := by exact_mod_cast i.isLt.le
  unfold pole
  apply (div_le_iff₀ (by positivity)).2
  linarith
private theorem pole_inj {k : ℕ} : Function.Injective (@pole k) := by
  intro i j h
  apply Fin.ext
  unfold pole at h
  have hden : (64*((k : ℝ)+1)) ≠ 0 := ne_of_gt (by positivity)
  have h' := (div_left_inj' hden).mp h
  have h'' : (i.val : ℝ) = j.val := by linarith
  exact_mod_cast h''

/-- Exact switch-factor model. Scores and partial correlations are computed
from actual finite positive-definite precision and covariance matrices.
The shape has exactly 2k+3 vertices and strictly positive edge weights. -/
theorem prescribedTreeGGMNIRA (k : ℕ) (hk : 0 < k) (r : Fin k → ℝ)
    (hr : ∀ j, 0 < r j ∧ r j < 1) :
    ∃ (s : Bool) (l : ℝ) (side : Fin k → Bool) (w a : Fin k → ℝ),
      0 < l ∧ (∀ j, 0 < w j ∧ 0 < a j) ∧ Fintype.card (Vertex k) = 2*k+3 ∧
      ∀ t, 0 < t → t ≤ 1 →
      let A := precisionRaw s l side w a t
      let R := A⁻¹
      let Q := precisionNorm A R
      let u : Vertex k := .inl false
      let v : Vertex k := .inl true
      let p := ∏ j, (t^2-(r j)^2)
      (covNorm R).PosDef ∧ Q * covNorm R = 1 ∧ (∀ i, covNorm R i i = 1) ∧
      (∀ i j, i ≠ j → -Q i j / Real.sqrt (Q i i * Q j j) = t * treeW s l side w a i j) ∧
      ∀ δ : ℝ, δ ≠ 0 →
      (∀ i : Option (Fin k × Bool), ∀ b : Bool,
         klScore Q δ (.inr i) < klScore Q δ (.inl b) ∧
         predScore Q (.inr i) < predScore Q (.inl b)) ∧
      (klScore Q δ u < klScore Q δ v ↔ p < 0) ∧
      (klScore Q δ v < klScore Q δ u ↔ 0 < p) ∧
      (predScore Q u < predScore Q v ↔ p < 0) ∧
      (predScore Q v < predScore Q u ↔ 0 < p) ∧
      (klScore Q δ u = klScore Q δ v ↔ ∃ j, t = r j) := by
  let P := switchPolynomial r
  have hcard : 0 < Fintype.card (Fin k) := by simpa using hk
  have hdeg : P.natDegree = Fintype.card (Fin k) := by simpa using switch_deg r
  have hpole (i : Fin k) : P.eval (1/pole i) ≠ 0 := by
    rw [switch_eval]
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    have hp1 : 1 < 1/pole i :=
      (lt_div_iff₀ (pole_pos i)).2 (by linarith [pole_le i])
    have hr1 : (r j)^2 < 1 := by
      nlinarith [mul_pos (sub_pos.mpr (hr j).2) (show 0 < 1+r j by linarith [(hr j).1])]
    linarith
  obtain ⟨c0, c, hc, hn0, hn⟩ := interpolationWithConstant (@pole k)
    (fun i => (pole_pos i).ne') pole_inj P hcard hdeg.le
  obtain ⟨l,w,M,hM,hl,hl1,hw,hsum,hle,hwE⟩ := realize_weights k c0 c (hn0 hdeg)
    (fun i => (hn i).2 (hpole i))
  let s := decide (c0 < 0)
  let side := fun j => decide (c j < 0)
  let a := fun j : Fin k => Real.sqrt (pole j)
  have hA j : 0 < a j := Real.sqrt_pos.2 (pole_pos j)
  have ha j : 0 ≤ a j ∧ a j ≤ 1/8 := by
    refine ⟨(hA j).le, ?_⟩
    apply (Real.sqrt_le_left (by norm_num)).2
    exact (pole_le j).trans_eq (by norm_num)
  have haSq j : (a j)^2 = pole j := Real.sq_sqrt (pole_pos j).le
  have hw' j : 0 ≤ w j ∧ w j ≤ 1/16 := ⟨(hw j).1.le,(hw j).2⟩
  refine ⟨s,l,side,w,a,hl,fun i => ⟨(hw i).1,hA i⟩,card_vertex k,?_⟩
  intro t ht ht1
  dsimp only
  obtain ⟨hpd, hdiag, hI, _, hpc⟩ := tree_partial_corr s l side w a hl.le hw' ha hsum t ht.le ht1
  refine ⟨hpd,hI,hdiag,hpc,?_⟩
  intro δ hδ
  obtain ⟨hout,hkl1,hkl2,hpr1,hpr2⟩ := tree_top_pair s l side w a hl.le hl1 hw' ha hsum t ht ht1 δ hδ
  let U := armDrag s l side w a t false
  let V := armDrag s l side w a t true
  have htSq : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+t by linarith)]
  have hd0 (i : Fin k) : 0 < 1-pole i*t^2 := by
    linarith [mul_le_of_le_one_right (pole_pos i).le htSq, pole_le i]
  let H := ∏ i : Fin k, (1-pole i*t^2)
  have hH : 0 < H := Finset.prod_pos (fun i _ => hd0 i)
  have hdrag : U-V = (∏ i, (t^2-(r i)^2))/(H*M) := by
    have he := drag_difference k c0 M l t c w a hle hwE
    change U-V = _ at he
    have hden (i : Fin k) : 1-(t*a i)^2 = 1-pole i*t^2 := by
      rw [mul_pow, haSq, mul_comm (t^2)]
    simp only [hden] at he
    have hh := hc (t^2) (fun i => (hd0 i).ne')
    rw [← hh, switch_eval, div_div] at he
    exact he
  have hlt : U < V ↔ (∏ i, (t^2-(r i)^2)) < 0 := by
    rw [← sub_neg, hdrag]
    rw [div_lt_iff₀ (mul_pos hH hM), zero_mul]
  have hgt : V < U ↔ 0 < (∏ i, (t^2-(r i)^2)) := by
    rw [← sub_pos, hdrag]
    exact div_pos_iff_of_pos_right (mul_pos hH hM)
  refine ⟨hout, hkl1.trans hlt, hkl2.trans hgt, hpr1.trans hlt, hpr2.trans hgt, ?_⟩
  have eqIff (x y : ℝ) : x = y ↔ ¬ x < y ∧ ¬ y < x := by
    constructor
    · rintro rfl
      exact ⟨lt_irrefl _, lt_irrefl _⟩
    · intro h
      exact le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)
  rw [eqIff, hkl1.trans hlt, hkl2.trans hgt]
  constructor
  · intro h
    have hz : (∏ i, (t^2-(r i)^2)) = 0 := le_antisymm (le_of_not_gt h.2) (le_of_not_gt h.1)
    obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp hz
    have hh : (t-r i)*(t+r i) = 0 := by nlinarith
    exact ⟨i, sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right
      (ne_of_gt (add_pos ht (hr i).1)))⟩
  · rintro ⟨i, hi⟩
    have hz : (∏ j, (t^2-(r j)^2)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi, sub_self])
    simp [hz]


/-- At every isolated designated root, the factored order statistic has
opposite signs on either side. Applied to the theorem, this proves an
actual exchange of global first place, not merely an equality. -/
theorem strict_switch_sign {k : ℕ} (r : Fin k → ℝ) (hr : ∀ i, 0 < r i)
    (j : Fin k) (x y : ℝ) (hx0 : 0 < x) (hx : x < r j) (hy : r j < y)
    (hiso : ∀ i, i ≠ j → r i < x ∨ y < r i) :
    (∏ i, (x^2-(r i)^2)) * (∏ i, (y^2-(r i)^2)) < 0 := by
  have hy0 := lt_trans hx0 (lt_trans hx hy)
  have hneg (z u : ℝ) (hz : 0 < z) (h : z < u) : z^2-u^2 < 0 := by
    nlinarith [mul_neg_of_neg_of_pos (sub_neg.mpr h) (show 0 < z+u by linarith)]
  have hpos (z u : ℝ) (hu : 0 < u) (h : u < z) : 0 < z^2-u^2 := by
    nlinarith [mul_pos (sub_pos.mpr h) (show 0 < z+u by linarith)]
  let f := fun i : Fin k => (x^2-(r i)^2)*(y^2-(r i)^2)
  have hj : f j < 0 := mul_neg_of_neg_of_pos (hneg x _ hx0 hx) (hpos y _ (hr j) hy)
  have hp : 0 < ∏ i ∈ Finset.univ.erase j, f i := by
    apply Finset.prod_pos
    intro i hi
    rcases hiso i (Finset.mem_erase.mp hi).1 with h | h
    · exact mul_pos (hpos x _ (hr i) h) (hpos y _ (hr i) (lt_trans h (lt_trans hx hy)))
    · exact mul_pos_of_neg_of_neg (hneg x _ hx0 (lt_trans (lt_trans hx hy) h)) (hneg y _ hy0 h)
  rw [← Finset.prod_mul_distrib]
  change (∏ i, f i) < 0
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  exact mul_neg_of_neg_of_pos hj hp

#print axioms strict_switch_sign
#print axioms prescribedTreeGGMNIRA
end GGMNIRA
