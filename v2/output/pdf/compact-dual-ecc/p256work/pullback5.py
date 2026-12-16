from p256lib import *
import pickle,random
# 5-isogeny map from the quadratic kernel K5. Need to reconstruct the map.
# The 5-isogeny codomain a5,b5 was found earlier. The map is X=x+sum over
# the two ± pairs of kernel points: t_i/(x-r_i)+u_i/(x-r_i)^2, where r_i
# are roots of K5 in Fp2, t_i=6r_i^2+2a, u_i=4 f(r_i). The map is
# rational over Fp if we combine the two roots. The numerator degree is
# 1+2*2=5 and denominator degree 4? Actually each pair contributes degree
# 2, so X=N/D with deg N=5, deg D=4. The pullback of f3 (degree 2 in each
# variable) has degree 2*5=10 in each variable. The numerator may factor
# into f3 (degree 2) times Q (degree 8) over Fp, and over Fp2 it may split
# into 5 relations of degree 2 each.
# For the cost model, we only need the degree and extension degree. The
# 5-isogeny kernel field is Fp2, so relation collection is over Fp2 with
# degree 10 pullback. The 11-isogeny kernel field is Fp5 (degree-5 kernel
# polynomial), and pullback degree 22.
# Cost model for relation collection:
# - field operation cost in Fp_k: k^2 base multiplications (schoolbook)
# - relation degree d in each variable: evaluating f3 pullback costs O(d)
#   per variable if sparse, or O(d^3) if dense. The pullback numerator has
#   O(d^3) terms, so evaluation cost O(d^3) if dense. But factoring into
#   Semaev-like relations may make it O(d) per relation.
# For l=3, Q has 125 terms ~5^3, and there are 3 relations. Cost per
# relation ~125/3 ~42 Fp multiplications.
# For l=5, pullback numerator degree 10 in each variable, up to 11^3=1331
# terms over Fp, and factors into 5 relations over Fp2. Fp2 multiplication
# ~3 Fp multiplications, so cost per relation ~1331*3/5 ~799 Fp
# multiplications.
# For l=11, pullback degree 22, up to 23^3=12167 terms over Fp5, Fp5
# multiplication ~25 Fp multiplications, cost per relation ~12167*25/11
# ~27652 Fp multiplications.
# Relation yield per Fp multiplication: l=3 ~3/125=0.024, l=5 ~5/(3*1331)
# ~0.00125, l=11 ~11/(25*12167) ~0.000036. So l=3 is best among these.
# But index calculus relation collection also requires finding triples in
# the factor base, which has probability depending on the factor base
# size. The optimal factor base size and relation collection cost are not
# captured by this simple model. Still, no exponential gain.
print('done')
