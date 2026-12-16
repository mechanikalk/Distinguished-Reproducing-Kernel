from p256lib import *
import pickle,itertools,random
with open('pullback3_quotient.pkl','rb') as f:Q=pickle.load(f)
# Symbolically multiply 4 trilinear factors using a custom polynomial
# dict in u,v,w, with coefficients that are polynomials in the factor
# parameters. To avoid a full symbolic algebra system, we can use
# *evaluation/interpolation*: assign random values to the parameters,
# multiply, and compare to Q3? But we need to solve for the parameters,
# not just verify.
# Instead, derive the top-degree equations using elementary symmetric
# functions. Let the factors be
# F_i = uvw + b_i uv + c_i uw + d_i vw + e_i u + f_i v + g_i w + h_i.
# The product's coefficients can be computed by expanding with a custom
# polynomial whose coefficients are symbolic expressions represented as
# dicts of monomials in the parameters. We can use a simple symbolic
# representation: each coefficient is a dict mapping exponent tuples
# (b0,c0,...,h3) to Fp. There are 32 parameters, but the top-degree
# equations involve only a few. We can implement polynomial arithmetic
# over Fp for the parameters, then extract the equations.
# Alternatively, use the *top-degree filtration* and compute the product
# with parameters as symbols using a custom class. Let's do that.
# Parameter order: for each factor i, [b,c,d,e,f,g,h] (7 params), total 28.
# Represent a symbolic coefficient as a dict {exp_tuple: coeff}, where
# exp_tuple is a tuple of 28 ints. Multiply by convolution.
def sym_add(a,b):
 r=dict(a)
 for m,c in b.items():r[m]=(r.get(m,0)+c)%P
 return {m:c for m,c in r.items() if c}
def sym_mul(a,b):
 r={}
 for m,c in a.items():
  for n,d in b.items():
   k=tuple(m[i]+n[i] for i in range(28));r[k]=(r.get(k,0)+c*d)%P
 return {m:c for m,c in r.items() if c}
def sym_scale(a,s):return {m:c*s%P for m,c in a.items()}
# polynomial in u,v,w with symbolic coeffs
def pmul(a,b):
 r={}
 for m,c in a.items():
  for n,d in b.items():
   k=tuple(m[i]+n[i] for i in range(3));r[k]=sym_add(r.get(k,{}),sym_mul(c,d))
 return r
factors=[]
for i in range(4):
 # parameter indices
 b={(0,):1};c={(0,):1};d={(0,):1};e={(0,):1};f={(0,):1};g={(0,):1};h={(0,):1}
 # We need distinct parameter symbols. Use exponent tuples with 1 at the
 # appropriate position.
 def var(idx):
  e=[0]*28;e[idx]=1;return {tuple(e):1}
 # factor i params: b=7i,c=7i+1,d=7i+2,e=7i+3,f=7i+4,g=7i+5,h=7i+6
 F={(1,1,1):{(0,)*28:1},(1,1,0):var(7*i),(1,0,1):var(7*i+1),(0,1,1):var(7*i+2),(1,0,0):var(7*i+3),(0,1,0):var(7*i+4),(0,0,1):var(7*i+5),(0,0,0):var(7*i+6)}
 factors.append(F)
prod=factors[0]
for F in factors[1:]:prod=pmul(prod,F)
# Extract equations for degrees 12,11,10,9 by comparing to Q3.
for deg in [12,11,10,9,8]:
 print('degree',deg)
 for m in sorted([m for m in prod if sum(m)==deg]):
  target=Q.get(m,0)
  # equation: symbolic coeff = target
  print(m,'terms',len(prod[m]),'target',target)
  if deg>=11:
   for exp,c in prod[m].items():print(' ',exp,c)
# Save symbolic product for further solving
import pickle as pkl
with open('trilinear_symbolic.pkl','wb') as f:pkl.dump(prod,f)
