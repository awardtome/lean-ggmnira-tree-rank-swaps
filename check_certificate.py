"""Gap certificate computed from Wu et al. (arXiv:2607.00915v2), §3.3.
Uses rounded published summaries, not a fit, rerun, or bootstrap.
"""
from decimal import Decimal as D, getcontext
getcontext().prec = 40
L = D("0.948468")
rounding = D("0.0000005")
h_lead = (2*(D("7.885032")-rounding)).sqrt()-1
h_next = (2*(D("7.639937")+rounding)).sqrt()-1
A, B = (1-L)*h_lead, (1+L)*h_next
boundary = (B-A)/(L*(B+A))
print(f"Sufficient t > {boundary:.12f} for this fixed fitted model.")
for t in map(D, ["0.998", "0.999", "1"]):
    gap = t*t*(A/(1-t*L)-B/(1+t*L))
    print(f"t={t}: certified lower precision-diagonal gap {gap:.12f}")
