import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Verified scalar algebra for the next proof. This file does not claim
that the Gaussian tree exists or that the full top-rank theorem is proved. -/
namespace GGMNIRA

theorem diagonalGap
    (p q s u v x U V : ℝ)
    (hp : p = 1 - x * U) (hq : q = 1 - x * V)
    (hu : p * u - s * v = 1) (hv : q * v - s * u = 0)
    (z w : ℝ) (hz : p * z - s * w = 0) (hw : q * w - s * z = 1) :
    (p * q - s ^ 2) * (u - w) = x * (U - V) := by
  have h1 : (p*q-s^2)*u = q := by
    calc
      _ = q * (p*u-s*v) + s * (q*v-s*u) := by ring
      _ = _ := by rw [hu, hv]; ring
  have h2 : (p*q-s^2)*w = p := by
    calc
      _ = p * (q*w-s*z) + s * (p*z-s*w) := by ring
      _ = _ := by rw [hz, hw]; ring
  calc
    _ = (p*q-s^2)*u - (p*q-s^2)*w := by ring
    _ = _ := by rw [h1, h2, hp, hq]; ring

theorem KL_order (δ a b : ℝ) (hδ : δ ≠ 0) (ha : 0 < a) (hb : 0 < b) :
    δ^2*a^2/2 < δ^2*b^2/2 ↔ a < b := by
  have hd : 0 < δ^2 := sq_pos_of_ne_zero hδ
  have h (r s : ℝ) (hr : 0 < r) (hs : r < s) :
      δ^2*r^2/2 < δ^2*s^2/2 := by
    have hh := mul_pos (sub_pos.mpr hs) (show 0 < s+r by linarith)
    have hpow : r^2 < s^2 := by nlinarith
    linarith [mul_lt_mul_of_pos_left hpow hd]
  constructor
  · intro hab
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact hlt
    · subst b
      exact (lt_irrefl _ hab).elim
    · exact (not_lt_of_ge (le_of_lt (h b a hb hgt)) hab).elim
  · exact h a b ha

theorem predictability_order (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    1 - 1/a < 1 - 1/b ↔ a < b := by
  rw [sub_lt_sub_iff_left, one_div_lt_one_div hb ha]


/-- Common scalar bound for either center, with the other center's Schur
diagonal in the second argument. -/
theorem center_bounds (x p q : ℝ) (hx : 0 < x) (hx1 : x ≤ 1)
    (hp0 : 3/4 ≤ p) (hp1 : p ≤ 1) (hq0 : 3/4 ≤ q) (hq1 : q ≤ 1) :
    0 < p*q-x/4 ∧ 1+x/4 ≤ q/(p*q-x/4) ∧ q/(p*q-x/4) < 4 := by
  have hb : (3/4 : ℝ)*(3/4) ≤ p*q := mul_le_mul hp0 hq0 (by norm_num) (by linarith)
  have hd : 0 < p*q-x/4 := by linarith
  have hq : 0 < q := by linarith
  refine ⟨hd, (le_div_iff₀ hd).2 ?_, (div_lt_iff₀ hd).2 ?_⟩
  · have h : p*q-x/4 ≤ q*(1-x/4) := by
      nlinarith [mul_le_mul_of_nonneg_right hp1 hq.le,
        mul_le_mul_of_nonneg_left hq1 hx.le]
    calc
      _ ≤ (1+x/4)*(q*(1-x/4)) := mul_le_mul_of_nonneg_left h (by linarith)
      _ = q - q*(x*x/16) := by ring
      _ ≤ q := sub_le_self _ (mul_nonneg hq.le (div_nonneg (mul_nonneg hx.le hx.le) (by norm_num)))
  · linarith

/-- Uniform upper bound, covering a one-edge leaf and both vertices of a
two-edge arm. Here q is the corresponding off-diagonal transfer factor. -/
theorem outsider_bound (x a w q D : ℝ)
    (hx : 0 < x) (hx1 : x ≤ 1)
    (ha : 0 ≤ a) (ha1 : a ≤ 1/64) (hw : 0 ≤ w) (hw1 : w ≤ 1/16)
    (hq : 0 ≤ q) (hq1 : q ≤ 64/63) (hD : 0 ≤ D) (hD1 : D ≤ 4) :
    1/(1-x*a) + x*w^2*q^2*D < 1+x/16 := by
  have hxa : x*a ≤ 1/64 := (mul_le_of_le_one_left ha hx1).trans ha1
  have hd : 0 < 1-x*a := by linarith
  have hr : 1/(1-x*a) ≤ 64/63 := (div_le_iff₀ hd).2 (by linarith)
  have hbase : 1/(1-x*a) ≤ 1+x/63 := by
    calc
      _ = 1+(x*a)*(1/(1-x*a)) := by field_simp; ring
      _ ≤ 1+(x*(1/64))*(64/63) := add_le_add_left
        (mul_le_mul (mul_le_mul_of_nonneg_left ha1 hx.le) hr (by positivity)
          (mul_nonneg hx.le (by norm_num))) _
      _ = _ := by ring
  have hw2 : w^2 ≤ (1/16 : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hw1) (show 0 ≤ 1/16+w by linarith)]
  have hq2 : q^2 ≤ (64/63 : ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hq1) (show 0 ≤ 64/63+q by linarith)]
  have he : w^2*q^2*D ≤ (1/16 : ℝ)^2*(64/63)^2*4 :=
     mul_le_mul (mul_le_mul hw2 hq2 (sq_nonneg q) (sq_nonneg _)) hD1 hD
       (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have he' := mul_le_mul_of_nonneg_left he hx.le
  calc
    _ = 1/(1-x*a) + x*(w^2*q^2*D) := by ring
    _ ≤ (1+x/63)+x*((1/16 : ℝ)^2*(64/63)^2*4) := add_le_add hbase he'
    _ < _ := by linarith


/-- Eliminating the two coordinates of a two-edge arm. The right-hand
sides r and s specify the column of the inverse being solved. -/
theorem eliminateArm (z y h K r s : ℝ) (hn : 1-h^2 ≠ 0)
    (hy : y-h*z-K = r) (hz : z-h*y = s) :
    y = (K+r+h*s)/(1-h^2) ∧ z = (s+h*(K+r))/(1-h^2) := by
  constructor <;> apply (eq_div_iff hn).2
  · calc
      _ = (y-h*z-K) + h*(z-h*y) + K := by ring
      _ = _ := by rw [hy, hz]; ring
  · calc
      _ = (z-h*y) + h*(y-h*z-K+K) := by ring
      _ = _ := by rw [hy, hz]; ring

#print axioms eliminateArm
#print axioms center_bounds
#print axioms outsider_bound
#print axioms diagonalGap
#print axioms KL_order
#print axioms predictability_order
end GGMNIRA
