import GGMNIRADominance
import GGMNIRAModel

open scoped BigOperators
namespace GGMNIRA
noncomputable def klScore {ι : Type*} (Q : Matrix ι ι ℝ) (δ : ℝ) (i : ι) : ℝ :=
  δ^2*(Q i i)^2/2

noncomputable def predScore {ι : Type*} (Q : Matrix ι ι ℝ) (i : ι) : ℝ :=
  1-1/(Q i i)

/-- The two centers are the global top pair simultaneously for both scores,
and their exact rank order is the order of the two arm-drag functions. -/
theorem tree_top_pair {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1/16)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (δ : ℝ) (hδ : δ ≠ 0) :
    let A := precisionRaw s l side w a t
    let Q := precisionNorm A A⁻¹
    let U := armDrag s l side w a t false
    let V := armDrag s l side w a t true
    (∀ i : Option (Fin k × Bool), ∀ b : Bool,
      klScore Q δ (.inr i) < klScore Q δ (.inl b) ∧
      predScore Q (.inr i) < predScore Q (.inl b)) ∧
    (klScore Q δ (.inl false) < klScore Q δ (.inl true) ↔ U < V) ∧
    (klScore Q δ (.inl true) < klScore Q δ (.inl false) ↔ V < U) ∧
    (predScore Q (.inl false) < predScore Q (.inl true) ↔ U < V) ∧
    (predScore Q (.inl true) < predScore Q (.inl false) ↔ V < U) := by
  dsimp only
  let A := precisionRaw s l side w a t
  let R := A⁻¹
  let Q := precisionNorm A R
  let U := armDrag s l side w a t false
  let V := armDrag s l side w a t true
  let u : Vertex k := .inl false
  let v : Vertex k := .inl true
  have hpd := precisionRaw_positive s l side w a hl hw ha hsum t ht.le ht1
  have hp (i) : 0 < R i i := diagonal_pos_of_posDef R hpd.inv i
  obtain ⟨_, _, _, hQ, _⟩ := tree_partial_corr s l side w a hl hw ha hsum t ht.le ht1
  change ∀ i, Q i i = R i i at hQ
  obtain ⟨hSym,hEq⟩ := raw_columns s l side w a t hpd
  obtain ⟨hD,hgap,hC⟩ := center_result s l side w a t ht ht1 hl hw ha hsum R hEq
  have hOut := exterior_bound s l side w a t ht ht1 hl hl1 hw ha R hSym hEq hC
  have hkl (i j : Vertex k) : klScore Q δ i < klScore Q δ j ↔ R i i < R j j := by
    unfold klScore
    rw [hQ i, hQ j]
    exact KL_order δ _ _ hδ (hp i) (hp j)
  have hpr (i j : Vertex k) : predScore Q i < predScore Q j ↔ R i i < R j j := by
    unfold predScore
    rw [hQ i, hQ j]
    exact predictability_order _ _ (hp i) (hp j)
  let D := (1-t^2*U)*(1-t^2*V)-t^2/4
  change 0 < D at hD
  change D*(R u u-R v v)=t^2*(U-V) at hgap
  have hneg : R u u < R v v ↔ U < V := by
    have h1 := mul_lt_mul_iff_right₀ (b := R u u-R v v) (c := 0) hD
    have h2 := mul_lt_mul_iff_right₀ (b := U-V) (c := 0) (sq_pos_of_ne_zero ht.ne')
    rw [hgap, mul_zero] at h1
    rw [mul_zero] at h2
    simpa only [sub_neg] using h1.symm.trans h2
  have hpos : R v v < R u u ↔ V < U := by
    have h1 := mul_lt_mul_iff_right₀ (b := 0) (c := R u u-R v v) hD
    have h2 := mul_lt_mul_iff_right₀ (b := 0) (c := U-V) (sq_pos_of_ne_zero ht.ne')
    rw [hgap, mul_zero] at h1
    rw [mul_zero] at h2
    simpa only [sub_pos] using h1.symm.trans h2
  refine ⟨?_, (hkl u v).trans hneg, (hkl v u).trans hpos,
    (hpr u v).trans hneg, (hpr v u).trans hpos⟩
  intro i b
  have h := hOut i
  have hc := (hC b).1
  have hs : R (.inr i) (.inr i) < R (.inl b) (.inl b) := by
    linarith [sq_pos_of_ne_zero ht.ne']
  exact ⟨(hkl _ _).2 hs,(hpr _ _).2 hs⟩

#print axioms tree_top_pair
end GGMNIRA
