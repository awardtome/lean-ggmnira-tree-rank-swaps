import GGMNIRASchur

open scoped Matrix BigOperators
namespace GGMNIRA

theorem exterior_bound {k : ℕ} (s : Bool) (l : ℝ) (side : Fin k → Bool)
    (w a : Fin k → ℝ) (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1)
    (hl : 0 ≤ l) (hl1 : l ≤ 1/16)
    (hw : ∀ j, 0 ≤ w j ∧ w j ≤ 1/16) (ha : ∀ j, 0 ≤ a j ∧ a j ≤ 1/8)
    (R : Matrix (Vertex k) (Vertex k) ℝ)
    (hSym : ∀ i j, R i j = R j i)
    (hR : ∀ i j, R i j - t * (treeW s l side w a *ᵥ fun v => R v j) i =
      if i = j then 1 else 0)
    (hCenter : ∀ b : Bool, 1+t^2/4 ≤ R (.inl b) (.inl b) ∧ R (.inl b) (.inl b) < 4) :
    ∀ i : Option (Fin k × Bool), R (.inr i) (.inr i) < 1+t^2/16 := by
  have ht2 : 0 < t^2 := sq_pos_of_ne_zero ht.ne'
  have ht2' : t^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (show 0 ≤ 1+t by linarith)]
  intro i
  rcases i with _ | ⟨j,b⟩
  · let L : Vertex k := .inr none
    let S : Vertex k := .inl s
    have h1 := hR L S
    have h2 := hR L L
    dsimp only [L] at h1 h2
    rw [leaf_row] at h1 h2
    simp [S] at h1 h2
    change R L S - t*(l*R S S) = 0 at h1
    change R L L - t*(l*R S L) = 1 at h2
    rw [hSym S L] at h2
    have he : R L L = 1+t^2*l^2*R S S := by
      have hh : R L S = t*(l*R S S) := sub_eq_zero.mp h1
      rw [hh] at h2
      linarith
    have h := outsider_bound (t^2) 0 l 1 (R S S) ht2 ht2' (by norm_num) (by norm_num)
      hl hl1 (by norm_num) (by norm_num) (by linarith [(hCenter s).1]) (hCenter s).2.le
    change R L L < _
    rw [he]
    simpa using h
  · let S : Vertex k := .inl (side j)
    let Y : Vertex k := .inr (some (j,false))
    let Z : Vertex k := .inr (some (j,true))
    let h := t*a j
    let g := t*w j
    let d := 1-h^2
    have ha0 : 0 ≤ h := mul_nonneg ht.le (ha j).1
    have ha1 : h ≤ 1/8 := (mul_le_of_le_one_left (ha j).1 ht1).trans (ha j).2
    have hd : 63/64 ≤ d := by
      dsimp [d]
      nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (show 0 ≤ 1/8+h by linarith)]
    have hd0 : 0 < d := by linarith
    have hD0 : 0 ≤ R S S := by linarith [(hCenter (side j)).1]
    have hD1 : R S S ≤ 4 := (hCenter (side j)).2.le
    have hsolve (u : Vertex k) :
        R Y u = (g*R S u+(if Y=u then 1 else 0)+h*(if Z=u then 1 else 0))/d ∧
        R Z u = ((if Z=u then 1 else 0)+h*(g*R S u+(if Y=u then 1 else 0)))/d := by
      have hy := hR Y u
      have hz := hR Z u
      dsimp only [Y] at hy
      dsimp only [Z] at hz
      rw [near_row] at hy
      rw [far_row] at hz
      change R Y u - t*(w j*R S u + a j*R Z u) = (if Y=u then 1 else 0) at hy
      change R Z u - t*(a j*R Y u) = (if Z=u then 1 else 0) at hz
      apply eliminateArm _ _ h (g*R S u) _ _ hd0.ne'
      · dsimp [h,g]
        linarith
      · dsimp [h]
        linarith
    have hYs : R Y S = (g*R S S)/d := by
      simpa [Y,Z,S] using (hsolve S).1
    have hZs : R Z S = (h*(g*R S S))/d := by
      simpa [Y,Z,S] using (hsolve S).2
    have hy : R Y Y = 1/d+t^2*(w j)^2*(1/d)^2*(R S S) := by
      have hh : R Y Y = (g*R S Y+1)/d := by simpa [Y,Z] using (hsolve Y).1
      rw [hh, hSym S Y, hYs]
      dsimp [g]
      field_simp [hd0.ne']
      ring
    have hz : R Z Z = 1/d+t^2*(w j)^2*(h/d)^2*(R S S) := by
      have hh : R Z Z = (1+h*(g*R S Z))/d := by simpa [Y,Z] using (hsolve Z).2
      rw [hh, hSym S Z, hZs]
      dsimp [g]
      field_simp [hd0.ne']
      
    have has : 0 ≤ (1/8 : ℝ)+a j := by linarith [(ha j).1]
    have ha2 : (a j)^2 ≤ 1/64 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr (ha j).2) has]
    have hq0 : 0 ≤ 1/d := by positivity
    have hq1 : 1/d ≤ 64/63 := (div_le_iff₀ hd0).2 (by linarith)
    have hr1 : h/d ≤ 64/63 :=
      (div_le_div_of_nonneg_right (show h ≤ 1 by linarith) hd0.le).trans hq1
    have hdd : 1-t^2*(a j)^2 = d := by unfold d h; ring
    cases b
    · change R Y Y < _
      rw [hy]
      have h' := outsider_bound (t^2) ((a j)^2) (w j) (1/d) (R S S)
        ht2 ht2' (sq_nonneg _) ha2 (hw j).1 (hw j).2 hq0 hq1 hD0 hD1
      rwa [hdd] at h'
    · change R Z Z < _
      rw [hz]
      have h' := outsider_bound (t^2) ((a j)^2) (w j) (h/d) (R S S)
        ht2 ht2' (sq_nonneg _) ha2 (hw j).1 (hw j).2 (div_nonneg ha0 hd0.le) hr1 hD0 hD1
      rwa [hdd] at h'

#print axioms exterior_bound
end GGMNIRA
