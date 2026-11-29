import GGMNIRATree
import GGMNIRAAlgebra

open scoped Matrix BigOperators
namespace GGMNIRA

noncomputable def armDrag {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (b : Bool) : ℝ :=
  (if b = s then l^2 else 0) + ∑ i, if b = side i then w i^2/(1-(t*a i)^2) else 0

theorem armDrag_bounds {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (ht : 0 ≤ t) (ht1 : t ≤ 1)
    (hl : 0 ≤ l) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) (b : Bool) :
    0 ≤ armDrag s l side w a t b ∧ armDrag s l side w a t b ≤ 1/4 := by
  have hsum0 : 0 ≤ ∑ j, w j := Finset.sum_nonneg (fun j _ => (hw j).1)
  have hl1 : l ≤ 1 := by linarith
  have hlt : l^2 ≤ l := by nlinarith [mul_nonneg hl (sub_nonneg.mpr hl1)]
  have hd (i : Fin k) : (63/64 : ℝ) ≤ 1-(t*a i)^2 := by
    have h0 := mul_nonneg ht (ha i).1
    have h1 := (mul_le_of_le_one_left (ha i).1 ht1).trans (ha i).2
    nlinarith [mul_nonneg (sub_nonneg.mpr h1) (show 0 ≤ (1/8 : ℝ)+t*a i by linarith)]
  have hp (i : Fin k) : 0 < 1-(t*a i)^2 := by linarith [hd i]
  have hwt (i : Fin k) : w i^2/(1-(t*a i)^2) ≤ w i :=
    (div_le_iff₀ (hp i)).2 (by
      have hle : w i ≤ 1-(t*a i)^2 := by linarith [(hw i).2, hd i]
      nlinarith [mul_le_mul_of_nonneg_left hle (hw i).1])
  unfold armDrag
  constructor
  · apply add_nonneg
    · split <;> positivity
    · apply Finset.sum_nonneg
      intro j _
      split
      · exact div_nonneg (sq_nonneg _) (hp j).le
      · exact le_rfl
  · have h1 : (if b = s then l^2 else 0) ≤ l := by split <;> assumption
    have h2 : (∑ i, if b = side i then w i^2/(1-(t*a i)^2) else 0) ≤ ∑ i,w i :=
      Finset.sum_le_sum (fun i _ => by
        split
        · exact hwt i
        · exact (hw i).1)
    exact (add_le_add h1 h2).trans hsum

/-- Schur equations for both center columns, derived from the actual
full inverse equations by eliminating the near, far, and leaf rows. -/
theorem center_system {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (hd : ∀ i, 1-(t*a i)^2 ≠ 0)
    (R : Matrix (Vertex k) (Vertex k) ℝ)
    (hR : ∀ i j, R i j - t * (treeW s l side w a *ᵥ fun v => R v j) i =
      if i = j then 1 else 0) (b j : Bool) :
    (1-t^2*armDrag s l side w a t b)*R (.inl b) (.inl j) -
      (t/2)*R (.inl (!b)) (.inl j) = if b=j then 1 else 0 := by
  let X : Vertex k → ℝ := fun v => R v (.inl j)
  change (1-t^2*armDrag s l side w a t b)*X (.inl b) -
      (t/2)*X (.inl (!b)) = if b=j then 1 else 0
  have hleaf : X (.inr none) = t*l*X (.inl s) := by
    have h := hR (.inr none) (.inl j)
    change X (.inr none) - t*(treeW s l side w a *ᵥ X) (.inr none) = _ at h
    rw [leaf_row] at h
    simp at h
    nlinarith
  have hnear (i : Fin k) : X (.inr (some (i,false))) =
      (t*w i*X (.inl (side i)))/(1-(t*a i)^2) := by
    have h1 := hR (.inr (some (i,false))) (.inl j)
    have h2 := hR (.inr (some (i,true))) (.inl j)
    change X (.inr (some (i,false))) - t*(treeW s l side w a *ᵥ X) (.inr (some (i,false))) = _ at h1
    change X (.inr (some (i,true))) - t*(treeW s l side w a *ᵥ X) (.inr (some (i,true))) = _ at h2
    rw [near_row] at h1
    rw [far_row] at h2
    simp at h1 h2
    have h := eliminateArm (X (.inr (some (i,true)))) (X (.inr (some (i,false))))
      (t*a i) (t*w i*X (.inl (side i))) 0 0 (hd i) (by linarith) (by linarith)
    simpa using h.1
  have hL : (if b = s then l*X (.inr none) else 0) =
      (t*X (.inl b))*(if b = s then l^2 else 0) := by
    split_ifs with h
    · subst s
      rw [hleaf]
      ring
    · ring
  have hS : (∑ i, if b = side i then w i * X (.inr (some (i,false))) else 0) =
      (t*X (.inl b)) * ∑ i, if b = side i then w i^2/(1-(t*a i)^2) else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with h
    · rw [hnear, ← h]
      ring
    · ring
  have h := hR (.inl b) (.inl j)
  change X (.inl b) - t*(treeW s l side w a *ᵥ X) (.inl b) = _ at h
  rw [center_row, hL, hS] at h
  simp only [Sum.inl.injEq] at h
  unfold armDrag
  linarith


/-- Center diagonals of the two-column solution, their exact gap, and
uniform dominance lower candidates. -/
theorem center_result {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hl : 0 ≤ l) (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (hsum : l + ∑ j, w j ≤ 1/4) (R : Matrix (Vertex k) (Vertex k) ℝ)
    (hR : ∀ i j, R i j - t * (treeW s l side w a *ᵥ fun v => R v j) i =
      if i = j then 1 else 0) :
    let U := armDrag s l side w a t false
    let V := armDrag s l side w a t true
    let D := (1-t^2*U)*(1-t^2*V)-t^2/4
    0 < D ∧ D*(R (.inl false) (.inl false)-R (.inl true) (.inl true)) = t^2*(U-V) ∧
      (∀ b : Bool, 1+t^2/4 ≤ R (.inl b) (.inl b) ∧ R (.inl b) (.inl b) < 4) := by
  dsimp only
  let U := armDrag s l side w a t false
  let V := armDrag s l side w a t true
  let p := 1-t^2*U
  let q := 1-t^2*V
  let D := p*q-t^2/4
  have xt : 0 < t^2 := sq_pos_of_ne_zero ht.ne'
  have xt1 : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+t by linarith)]
  have hu := armDrag_bounds s l side w a t ht.le ht1 hl hw ha hsum false
  have hv := armDrag_bounds s l side w a t ht.le ht1 hl hw ha hsum true
  have H (z : ℝ) (hz : 0 ≤ z ∧ z ≤ 1/4) : 3/4 ≤ 1-t^2*z ∧ 1-t^2*z ≤ 1 := by
    constructor
    · have := mul_le_of_le_one_left hz.1 xt1
      linarith [hz.2]
    · linarith [mul_nonneg xt.le hz.1]
  have hp := H U hu
  have hq := H V hv
  have hEq := center_system s l side w a t (fun i => by
    have h1 := (mul_le_of_le_one_left (ha i).1 ht1).trans (ha i).2
    have h2 := mul_nonneg ht.le (ha i).1
    have hp' : 0 ≤ (1/8 : ℝ)+t*a i := by linarith
    have h3 : 0 < 1-(t*a i)^2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr h1) hp']
    exact h3.ne') R hR
  let uu := R (.inl false) (.inl false)
  let uv := R (.inl false) (.inl true)
  let vu := R (.inl true) (.inl false)
  let vv := R (.inl true) (.inl true)
  have h00 : p*uu - (t/2)*vu = 1 := by simpa using hEq false false
  have h10 : q*vu - (t/2)*uu = 0 := by simpa using hEq true false
  have h01 : p*uv - (t/2)*vv = 0 := by simpa using hEq false true
  have h11 : q*vv - (t/2)*uv = 1 := by simpa using hEq true true
  have htdiv : (t/2)^2 = t^2/4 := by ring
  have hg := diagonalGap p q (t/2) uu vu (t^2) U V rfl rfl h00 h10 uv vv h01 h11
  rw [htdiv] at hg
  have hB := center_bounds (t^2) p q xt xt1 hp.1 hp.2 hq.1 hq.2
  have hC := center_bounds (t^2) q p xt xt1 hq.1 hq.2 hp.1 hp.2
  rw [mul_comm q p] at hC
  have hdu : D*uu = q := by
    calc
      _ = q*(p*uu-(t/2)*vu) + (t/2)*(q*vu-(t/2)*uu) := by unfold D; ring
      _ = _ := by rw [h00,h10]; ring
  have hdv : D*vv = p := by
    calc
      _ = p*(q*vv-(t/2)*uv) + (t/2)*(p*uv-(t/2)*vv) := by unfold D; ring
      _ = _ := by rw [h11,h01]; ring
  have hu' : uu = q/D := (eq_div_iff hB.1.ne').2 (by simpa only [mul_comm] using hdu)
  have hv' : vv = p/D := (eq_div_iff hB.1.ne').2 (by simpa only [mul_comm] using hdv)
  refine ⟨hB.1, hg, ?_⟩
  intro b
  cases b
  · change 1+t^2/4 ≤ uu ∧ uu < 4
    rw [hu']
    exact hB.2
  · change 1+t^2/4 ≤ vv ∧ vv < 4
    rw [hv']
    exact hC.2

#print axioms center_result
#print axioms armDrag_bounds
#print axioms center_system
end GGMNIRA
