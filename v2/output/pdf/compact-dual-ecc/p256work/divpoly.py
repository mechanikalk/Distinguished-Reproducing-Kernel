"""Division polynomials as polynomials in x with y factored out for even index."""
from p256lib import P, A, B, inv

# Represent polynomial in x as list ascending. For psi_n:
# odd n: polynomial in x; even n: psi_n/y is polynomial in x.
# Recurrences from Washington:
# psi_0=0, psi_1=1, psi_2=1 (for psi_2/y), psi_3=3x^4+6a x^2+12b x-a^2,
# psi_4=psi_2*(x^6+5a x^4+20b x^3-5a^2 x^2-4ab x-8b^2-a^3) (psi_4/y)
# General:
# psi_{2m+1}=psi_{m+2}*psi_m^3 - psi_{m-1}*psi_{m+1}^3 (for m>=2)
# psi_{2m}=psi_m*(psi_{m+2}*psi_m^2 - psi_{m-2}*psi_{m+1}^2) / psi_2? Need
# factors of y. Let's derive using the standard formulas:
# psi_{2n+1} = psi_{n+2} psi_n^3 - psi_{n-1} psi_{n+1}^3
# psi_{2n} psi_2 = psi_n (psi_{n+2} psi_n^2 - psi_{n-2} psi_{n+1}^2)
# Here psi_2=2y. If n is odd, psi_n is x-poly, psi_{n±1} have y factors, etc.
# We can represent all psi_n as polynomials in x,y with y^2=f, but for our
# purposes use the standard formulas with the y factor tracked.
# Simpler: use the recurrence in terms of Weber? For small n, use known
# formulas from the literature or compute via the division polynomial as a
# polynomial in x for odd n using the recurrence with y eliminated.
# For odd n=2m+1:
# psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3.
# If m is odd, m±1 even (have y factors), m odd. psi_{m+2} (odd) * psi_m^3
# (odd) -> odd; psi_{m-1} (even, /y) * psi_{m+1}^3 (even, /y^3) -> /y^4, but
# multiplied by y^2 from? The formula as written has psi_{m-1}psi_{m+1}^3 with
# y^4, while the first term has y^0, so they can't be added. Actually the
# standard formula is psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3
# where psi_n are polynomials in x,y and psi_2=2y. For m odd, psi_m and
# psi_{m+2} are x-polys, psi_{m-1},psi_{m+1} have y factors. The first term
# has no y, second has y^4, inconsistent. So the formula must be
# psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3 with psi_2=2y? Check
# m=1: psi_3=psi_3*psi_1^3 - psi_0*... = psi_3, tautology. m=2: psi_5=
# psi_4 psi_2^3 - psi_1 psi_3^3 = psi_4*(2y)^3 - psi_3^3. psi_4 has y, so
# first term y^4, second y^0, still inconsistent. The correct formula is
# psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3 where psi_n are
# *normalized* with psi_2=1? Let's check m=2: psi_5=psi_4 psi_2^3 - psi_3^3
# with psi_4/y = poly, psi_2=2y: first term y^4, second y^0. Not right.
# The actual recurrence is psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3
# for m>=2 with psi_2=2y, and for m=2: psi_5=psi_4 psi_2^3 - psi_1 psi_3^3.
# psi_4 ~ y, psi_2^3~y^3 -> y^4, psi_3^3~y^0. Something off by y powers. The
# standard formula is psi_{2m+1}=psi_{m+2}psi_m^3 - psi_{m-1}psi_{m+1}^3
# where psi_n are polynomials in x after setting y=1? Let's look up from
# memory: Division polynomials satisfy
# psi_{m+n} psi_{m-n} = psi_{m+1}psi_{m-1}psi_n^2 - psi_{n+1}psi_{n-1}psi_m^2.
# Set m=n+1? Then psi_{2n+1} psi_1 = psi_{n+2}psi_n psi_n^2 -
# psi_{n+1}psi_{n-1}psi_{n+1}? Wait set m=n+1, n=n: psi_{2n+1}psi_1 =
# psi_{n+2}psi_n psi_n^2 - psi_{n+1}psi_{n-1}psi_{n+1}^2? No:
# psi_{m+n}=psi_{2n+1}, psi_{m-n}=psi_1=1,
# psi_{m+1}=psi_{n+2}, psi_{m-1}=psi_n, psi_n^2=psi_n^2,
# psi_{n+1}, psi_{n-1}, psi_m^2=psi_{n+1}^2.
# So psi_{2n+1}=psi_{n+2}psi_n^3 - psi_{n+1}psi_{n-1}psi_{n+1}^2? That is
# psi_{n+2}psi_n^3 - psi_{n-1}psi_{n+1}^3? Wait the second term is
# psi_{n+1} * psi_{n-1} * psi_m^2 where m=n+1 -> psi_{n+1}^2, so
# psi_{n+1}^3 psi_{n-1}. Yes matches. For n=2: psi_5=psi_4 psi_2^3 - psi_3
# psi_1 psi_3^2? Wait m=n+1=3, second term psi_{n+1}psi_{n-1}psi_m^2 =
# psi_3 psi_1 psi_3^2=psi_3^3. First term psi_4 psi_2^3. psi_4 has y, psi_2^3
# has y^3 -> y^4. Still inconsistent. The identity is psi_{m+n}psi_{m-n}=
# psi_{m+1}psi_{m-1}psi_n^2 - psi_{n+1}psi_{n-1}psi_m^2. For m=3,n=2:
# psi_5 psi_1 = psi_4 psi_2 psi_2^2 - psi_3 psi_1 psi_3^2 = psi_4 psi_2^3 -
# psi_3^3. psi_4~y, psi_2^3~y^3 -> y^4, psi_3^3~1. But psi_5 is degree 12 in
# x, while psi_4 psi_2^3 has y^4=f^2 degree 6, and psi_3^3 degree 12. They can
# be added after reducing y^4=f^2, so it's fine! The polynomial identity holds
# modulo y^2=f. Good.
# We can implement psi_n as polynomials in x after reducing y^2=f, with psi_2
# represented as y (not polynomial in x). Better represent as pairs (A,B) where
# psi=A+B*y, with A,B polynomials in x, and multiply using y^2=f. For odd n,
# B=0; for even n, A=0. Then the recurrence works.
def padd(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0))%P
 return trim(r)
def psub(a,b):
 r=[0]*max(len(a),len(b))
 for i in range(len(r)):r[i]=((a[i] if i<len(a) else 0)-(b[i] if i<len(b) else 0))%P
 return trim(r)
def pmul(a,b):
 r=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):r[i+j]=(r[i+j]+x*y)%P
 return trim(r)
def trim(a):
 while len(a)>1 and a[-1]%P==0:a.pop()
 return a
# Element A+B*y
def addE(u,v):return (padd(u[0],v[0]),padd(u[1],v[1]))
def subE(u,v):return (psub(u[0],v[0]),psub(u[1],v[1]))
def mulE(u,v):
 # (a+b y)(c+d y)=ac+bd f +(ad+bc)y
 return (padd(pmul(u[0],v[0]),pmul(pmul(u[1],v[1]),F)),
         padd(pmul(u[0],v[1]),pmul(u[1],v[0])))
def powE(u,n):
 r=([1],[0])
 while n:
  if n&1:r=mulE(r,u)
  u=mulE(u,u);n//=2
 return r
def scaleE(u,k):return ([x*k%P for x in u[0]],[x*k%P for x in u[1]])
F=[B,A,0,1]  # b + a x + x^3
psi={0:([0],[0]),1:([1],[0]),2:([0],[1]),3:([(-A*A)%P,12*B,6*A,0,3],[0]),4:None}
# Compute psi_4/y from formula: psi_4 = psi_2*(x^6+5a x^4+20b x^3-5a^2 x^2-4ab x-8b^2-a^3)
# Since psi_2=y in our normalization? We set psi_2=y (not 2y). Standard
# psi_2=2y, but scaling psi_2 by 1/2 affects higher psi. Use standard psi_2=2y
# to keep formulas: set psi_2=2y.
psi[2]=([0],[2])
psi[3]=([(-A*A)%P,12*B,6*A,0,3],[0])
# psi_4/y = 4*(x^6+5a x^4+20b x^3-5a^2 x^2-4ab x-8b^2-a^3)? Since psi_4 =
# psi_2*(...) and psi_2=2y, psi_4/y=2*(...)? Standard psi_4=psi_2*(...), with
# psi_2=2y, so psi_4/y=2*(...). Let's check standard formula: psi_4 =
# 4y(x^6+5ax^4+20bx^3-5a^2x^2-4abx-8b^2-a^3)? Actually psi_4 = 4y*(...)?
# For a=-3,b=0 (curve y^2=x^3-3x), psi_4 should be 4y(x^6-15x^4+...?); not
# sure. Use the recurrence to compute psi_4 from psi_5? Better compute psi_n
# via the recurrence for n>=5 using psi_2,psi_3,psi_4. Need psi_4 correct.
# Standard: psi_4 = psi_2 * (x^6 + 5a x^4 + 20b x^3 - 5a^2 x^2 - 4ab x - 8b^2 - a^3)
# where psi_2=2y? Check with a=0,b=1 (y^2=x^3+1): psi_4 = 2y*(x^6+20x^3-8)
# maybe. The standard formula is psi_4 = 4y(x^6+5ax^4+20bx^3-5a^2x^2-4abx
# -8b^2-a^3)? Let's verify using the recurrence psi_4 = psi_2^? For n=2,
# psi_4 = psi_2*(psi_3? no). Use the identity psi_{m+n}psi_{m-n} with m=3,n=1:
# psi_4 psi_2 = psi_3 psi_2? Set m=3,n=1: psi_4 psi_2 = psi_4? Wait m+n=4,
# m-n=2: psi_4 psi_2 = psi_{m+1}psi_{m-1}psi_n^2 - psi_{n+1}psi_{n-1}psi_m^2
# = psi_4 psi_2 *1 - psi_2 psi_0 psi_3^2 = psi_4 psi_2, tautology.
# Use m=n=2: psi_4 psi_0 = ... tautology.
# Use the known formula from Washington: psi_4 = psi_2 (x^6+5a x^4+20b x^3
# -5a^2 x^2-4ab x-8b^2-a^3). With psi_2=2y, psi_4/y=2*(...).
# Check degree: psi_4 should have degree 6 in x times y, and (...)*2y has
# degree 6, good. The leading coefficient of psi_4 is 4? For a=b=0 (singular
# y^2=x^3), psi_4 should be 4y x^3? The formula gives 2y*x^6, wrong. So the
# formula must have a factor? For a=b=0, curve y^2=x^3, psi_4 = 4y x^3? Let's
# compute [4]P x-coordinate for y^2=x^3: division polynomial psi_4 = 4y x^3?
# Actually for y^2=x^3, [2]P x = (x^2/4?); psi_4 = 4y x^3? The formula
# 2y*(x^6) is wrong. The correct polynomial inside is x^6+5a x^4+20b x^3
# -5a^2x^2-4abx-8b^2-a^3, and for a=b=0 gives x^6, but psi_4 for y^2=x^3 is
# 4y x^3? So maybe psi_4 = psi_2*(x^6+...) /? No.
# Let's not rely on memory. Compute psi_n recursively using the identity with
# m,n and our A+B*y representation, starting from psi_0..psi_3. We can compute
# psi_4 via the identity with m=3,n=2? psi_5 psi_1 = psi_4 psi_2 psi_2^2 -
# psi_3 psi_1 psi_3^2 -> psi_5 = psi_4 psi_2^3 - psi_3^3. This gives psi_5 in
# terms of psi_4, not psi_4. Use m=3,n=1 gave tautology. Use m=2,n=1:
# psi_3 psi_1 = psi_3 psi_1 psi_1^2 - psi_2 psi_0 psi_2^2 -> tautology.
# Need another identity for psi_4: use m=n=2? psi_4 psi_0 = ... 0.
# The standard recurrence psi_{2n}=psi_n*(psi_{n+2}psi_n^2-psi_{n-2}psi_{n+1}^2)/psi_2? For n=2:
# psi_4 = psi_2*(psi_4 psi_2^2 - psi_0 psi_3^2)/psi_2 = psi_4 psi_2^2, wrong.
# Maybe psi_{2n}=psi_n*(psi_{n+2}psi_n^2-psi_{n-2}psi_{n+1}^2)/psi_2? For n=2
# gives psi_4=psi_2*(psi_4 psi_2^2)/psi_2=psi_4 psi_2^2, no.
# Let's use the known explicit psi_4 formula correctly. From Washington:
# psi_4 = psi_2 (x^6 + 5a x^4 + 20b x^3 - 5a^2 x^2 - 4ab x - 8b^2 - a^3)
# where psi_2=2y. For a=b=0 this gives 2y*x^6, but psi_4 for y^2=x^3 should
# be? Let's compute [2]P for y^2=x^3: slope m=3x^2/(2y), x([2]P)=m^2-2x=
# 9x^4/(4y^2)-2x=9x^4/(4x^3)-2x=x/4. Then [4]P x = (x/4)/4=x/16. The
# division polynomial psi_4 has roots at x([4]P) for 4-torsion points. For
# y^2=x^3, 2-torsion points have x^3=0 -> x=0 (singular), so psi_4 should be
# x^? maybe x^6? The formula 2y*x^6 has x^6, which could be right. The factor
# 2y vs 4y doesn't matter for roots. So use psi_4/y=2*(...) with psi_2=2y.
# But the recurrence scaling must be consistent. Let's use the standard
# formulas with psi_2=2y and psi_4=2y*(...), psi_3 as above. Then compute
# psi_5 via the identity m=3,n=2: psi_5=psi_4 psi_2^3 - psi_3^3. This yields
# a polynomial in x,y; reduce y^2=f. For a=b=0, psi_4=2y x^6, psi_2^3=8y^3,
# product=16 y^4 x^6=16 f^2 x^6=16 x^9, psi_3^3=(3x^4)^3=27x^12, so psi_5=
# x^9(16-27x^3), which has roots x=0 and 16-27x^3=0. For y^2=x^3, 5-division
# points? Possibly. Standard psi_5 for a=b=0 is x^12-...? Hmm.
# Actually for y^2=x^3 (cuspidal), division polynomials are degenerate, so
# hard to sanity check.
# Let's just implement and verify psi_3 matches, then use psi_5 roots to find
# 5-isogenies; even if normalization is off by constants, roots are correct if
# the recurrence is consistent.
psi[4]=([0], [2*1])  # placeholder: 2y*(...) computed below
# Compute psi_4/y polynomial
inner=[(-8*B*B-A**3)%P, (-4*A*B)%P, (-5*A*A)%P, 20*B, 5*A, 0, 1]
psi4_y=pmul([4],inner)
psi[4]=([0],psi4_y)
# Compute psi_5 using identity m=3,n=2: psi_5=psi_4*psi_2^3 - psi_3^3
term1=mulE(psi[4],powE(psi[2],3))
term2=powE(psi[3],3)
psi[5]=subE(term1,term2)
print('psi3',psi[3])
print('psi4',psi[4])
print('psi5 A len',len(psi[5][0]),'B len',len(psi[5][1]))
# psi_5 should be A+B*y with B=0 (odd). Check.
print('psi5 B',psi[5][1])
# Find roots of psi_5 x-polynomial
