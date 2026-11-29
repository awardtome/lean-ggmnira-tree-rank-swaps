import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace GGMNIRA

/-- The signed-eigenvalue term after the zero diagonal cancels the linear
part of the resolvent. No nonnegative-edge assumption is needed here. -/
theorem spectralTerm_strictMono (l s t : ℝ) (hs : 0 ≤ s) (hst : s < t)
    (htd : 0 < 1-t*l) (hsd : 0 < 1-s*l) :
    s^2/(1-s*l) < t^2/(1-t*l) := by
  apply (div_lt_div_iff₀ hsd htd).2
  have ht := lt_of_le_of_lt hs hst
  have hpos : 0 < t+s*(1-t*l) := add_pos_of_pos_of_nonneg ht (mul_nonneg hs htd.le)
  linarith [show t^2*(1-s*l)-s^2*(1-t*l)=(t-s)*(t+s*(1-t*l)) by ring,
    mul_pos (sub_pos.mpr hst) hpos]

/-- Each spectral term's multiplier relative to the fit at t=1 lies
between the multipliers associated with the extreme eigenvalue bounds. -/
theorem attenuation_factor (t L l : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hL0 : 0 ≤ L) (hL : L < 1) (hl0 : -L ≤ l) (hl1 : l ≤ L) :
    (1-L)/(1-t*L) ≤ (1-l)/(1-t*l) ∧ (1-l)/(1-t*l) ≤ (1+L)/(1+t*L) := by
  have h1 : 0 < 1-t*L := by linarith [mul_le_of_le_one_left hL0 ht1]
  have h2 : 0 < 1-t*l := by linarith [mul_le_mul_of_nonneg_left hl1 ht0]
  have h3 : 0 < 1+t*L := by linarith [mul_nonneg ht0 hL0]
  constructor
  · apply (div_le_div_iff₀ h1 h2).2
    linarith [show (1-l)*(1-t*L)-(1-L)*(1-t*l)=(L-l)*(1-t) by ring,
      mul_nonneg (sub_nonneg.mpr hl1) (sub_nonneg.mpr ht1)]
  · apply (div_le_div_iff₀ h2 h3).2
    linarith [show (1+L)*(1-t*l)-(1-l)*(1+t*L)=(L+l)*(1-t) by ring,
      mul_nonneg (show 0 ≤ L+l by linarith) (sub_nonneg.mpr ht1)]

#print axioms spectralTerm_strictMono
#print axioms attenuation_factor
end GGMNIRA
