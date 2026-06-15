# Prime Nodes in CH2

Working manuscript for a single CH2-first prime paper.  The Riemann projection
is treated as a consequence of the CH2 prime-node zeta package, not as a
separate starting point.

## Abstract

Primehood is usually stated inside ordinary integer arithmetic, where rational
primes appear as primitive atoms.  This paper starts instead with CH2.  In the
complex hyperbolic plane, a Gaussian-rational arithmetic node is a gapful
kernel node

```text
x = [p:q; Delta],
```

with Gaussian denominator `q`, positive CH2 diagonal gap

```text
Delta = N(q) - ||p||^2,
```

and kernel value

```text
K(x,x) = c_K (N(q)/Delta)^3.
```

Primehood is not a property of the numerator-gap fiber.  It is the property of
the denominator class after projection:

```text
pi_K([p:q;Delta]) = [q].
```

The CH2 prime equation says that `[q]` is nonunit and has exactly the two
unit-trivial factorizations:

```text
[q] = [1][q],
[q] = [q][1].
```

Thus the prime predicate falls back to two elementary ingredients:

```text
1 = the unit class,
2 = the two-sided factorization test.
```

When the denominator monoid is the complete Gaussian denominator monoid, the
solutions are exactly Gaussian irreducible classes.  Their zeta package is the
Dedekind zeta function of `Q(i)`:

```text
Z_K(s) = zeta_{Q(i)}(s).
```

Projection to rational primes gives

```text
Z_K(s) = zeta(s)L(s,chi_4).
```

Therefore the ordinary Riemann zeta function is the trivial-character
projection of the CH2/Gaussian denominator zeta.  Consequently, if the CH2
denominator zeta `Z_K` satisfies the critical-line zero theorem, then the
ordinary Riemann hypothesis follows immediately.

## 1. Start only with CH2

The paper should not start from ordinary integer primes, an external
Riemann-hypothesis program, or a prior physical theory.  It starts from the
CH2 ball model and the Gaussian-rational nodes inside it.

The correct order is:

```text
CH2 kernel node
-> denominator projection
-> Gaussian atom equation
-> Gaussian denominator zeta
-> rational-prime Euler factors
-> zeta(s)L(s,chi_4)
-> ordinary zeta as trivial-character projection
-> RH as a consequence of the CH2 zero theorem.
```

The prime equation supplies the atoms.  The zeta function packages those atoms.
The Riemann projection is the ordinary rational projection of that package.
The entire paper can therefore remain CH2-first.

## 2. The reduction to 1 and 2

The central simplification is that the prime predicate does not require a list
of primitive primes.  It requires only the unit class and the two trivial
factorizations.

Let `M_K` be the denominator monoid obtained from the CH2 kernel nodes.  Let
`[1]` be its unit class.  For a denominator class `[q] in M_K`, define

```text
tau_G([q]) =
  #{([a],[b]) in M_K x M_K : [q] = [a][b]}.
```

Then the projected prime equation is

```text
Prime_G([q])
<=> [q] != [1] and tau_G([q]) = 2.
```

The two counted factorizations are exactly

```text
[q] = [1][q],
[q] = [q][1].
```

So primehood is not an independent arithmetic substance.  It is the condition
that a nonunit class admits no decomposition except the two decompositions
forced by the unit identity.

In this sense:

```text
1   supplies the unit identity,
2   supplies the two-sided factorization symmetry,
1/2 appears later as the analytic fixed line of the projected duality.
```

Higher ordinary primes are not primitive inputs.  They are projected addresses
of denominator classes that satisfy this `1` and `2` test.

## 3. CH2 kernel nodes

Start with the complex hyperbolic plane in the ball model,

```text
B^2 = {z in C^2 : ||z||^2 < 1},
```

with normalized Bergman kernel

```text
K(z,w) = c_K(1 - <z,w>)^(-3).
```

The Gaussian-rational locus is

```text
Sigma_K(Q(i)) = B^2 cap Q(i)^2.
```

A reduced Gaussian-rational point has the form

```text
z = p/q,
p = (p_1,p_2) in Z[i]^2,
q in Z[i] \ {0},
gcd(p_1,p_2,q) = 1 up to Gaussian units.
```

The CH2 diagonal gap is

```text
Delta(z) = N(q) - ||p||^2.
```

Since `z in B^2`, one has

```text
||p||^2 / N(q) < 1,
```

and hence

```text
Delta(z) > 0.
```

The diagonal kernel value is

```text
K(z,z) = c_K (N(q)/Delta(z))^3.
```

A CH2 kernel node is the unit-equivalence class

```text
x = [p:q;Delta],
```

where

```text
(p,q) ~ (up,uq),   u in Z[i]^x.
```

The gap is real at the CH2 kernel level.  It records how the rational point
sits in the hyperbolic ball.  But it is not the coordinate on which primehood
depends.

## 4. Denominator projection

Define the denominator projection

```text
pi_K : A_K -> (Z[i] \ {0}) / Z[i]^x
pi_K([p:q;Delta]) = [q].
```

The kernel denominator monoid is

```text
M_K = im(pi_K).
```

Primehood is constant on the fibers of `pi_K`.  If two CH2 nodes have the same
denominator class, then they have the same prime status:

```text
pi_K(x) = pi_K(y)
=> Prime_CH2(x) <=> Prime_CH2(y).
```

Thus the CH2 prime equation is

```text
Prime_CH2(x)
<=> pi_K(x) != [1]
    and #{([a],[b]) in M_K^2 : pi_K(x) = [a][b]} = 2.
```

Equivalently,

```text
Prime_CH2(x) <=> Prime_G(pi_K(x)).
```

This is the core projection theorem for primehood.

## 5. Gaussian atoms

When

```text
M_K = (Z[i] \ {0}) / Z[i]^x,
```

the projected equation recovers Gaussian irreducibles.

**Theorem.** For `[q] in M_K`,

```text
Prime_G([q]) <=> [q] is Gaussian irreducible.
```

Proof.  Since `Z[i]` is a Euclidean domain, it is a unique factorization
domain.  If `[q]` is Gaussian irreducible, then any factorization

```text
[q] = [a][b]
```

has one factor equal to `[1]`; hence only `[1][q]` and `[q][1]` occur, so
`tau_G([q]) = 2`.

Conversely, if `[q]` were reducible, then there would be nonunit classes
`[a]` and `[b]` with `[q]=[a][b]`.  Together with the two unit
factorizations, this gives more than two factorizations.  Therefore
`tau_G([q]) != 2`, contradicting `Prime_G([q])`.

So the CH2 equation does not import irreducibility as a primitive definition.
It derives the Gaussian atom locus from the `1` and `2` factorization test.

## 6. The CH2 zeta package

Define the denominator zeta function

```text
Z_K(s) = sum_[q in M_K] N(q)^(-s).
```

Unique factorization in `Z[i]` gives the Euler product

```text
Z_K(s)
= product_[pi : Prime_G([pi])] (1 - N(pi)^(-s))^(-1).
```

Since `Z[i]` is a PID, nonzero ideals of `Z[i]` are in bijection with nonzero
Gaussian classes modulo units.  Therefore

```text
Z_K(s) = zeta_{Q(i)}(s).
```

The zeta object is not the source of primehood.  It is the spectral packaging
of the denominator atoms already selected by the CH2 prime equation.

## 7. Rational-prime projection

Project a Gaussian prime class `[pi]` to the rational prime below it:

```text
rho([pi]) = p, where (pi) cap Z = (p).
```

The rational shadow has three cases:

```text
p = 2:
  ramified
  p = -i(1+i)^2
  Euler factor: (1 - 2^(-s))^(-1)

p = 1 mod 4:
  split
  p = pi conjugate(pi)
  Euler factor: (1 - p^(-s))^(-2)

p = 3 mod 4:
  inert
  p remains Gaussian prime
  N(p) = p^2
  Euler factor: (1 - p^(-2s))^(-1)
```

Hence

```text
Z_K(s)
= (1 - 2^(-s))^(-1)
  product_{p = 1 mod 4} (1 - p^(-s))^(-2)
  product_{p = 3 mod 4} (1 - p^(-2s))^(-1).
```

Rational primes appear here only as shadows of Gaussian denominator atoms.
They are not primitive in the CH2 equation.

## 8. Ordinary zeta as trivial-character projection

Let `chi_4` be the nontrivial Dirichlet character modulo `4`:

```text
chi_4(p) =  0, p = 2,
chi_4(p) =  1, p = 1 mod 4,
chi_4(p) = -1, p = 3 mod 4.
```

Then

```text
L(s,chi_4)
= product_{p odd} (1 - chi_4(p)p^(-s))^(-1).
```

Multiplying by the ordinary Riemann zeta function gives

```text
zeta(s)L(s,chi_4)
= (1 - 2^(-s))^(-1)
   product_{p = 1 mod 4} (1 - p^(-s))^(-2)
   product_{p = 3 mod 4} (1 - p^(-2s))^(-1).
```

Therefore

```text
Z_K(s) = zeta_{Q(i)}(s) = zeta(s)L(s,chi_4).
```

Equivalently,

```text
zeta(s) = Z_K(s) / L(s,chi_4).
```

The ordinary Riemann zeta function is the trivial-character projection of the
CH2/Gaussian denominator zeta.  The factor `L(s,chi_4)` carries the residual
Gaussian phase/orientation character.

## 9. Riemann projection theorem

The projection from the CH2 zeta package to the ordinary Riemann hypothesis is
short.

**Theorem.** If every nontrivial zero of `Z_K(s)` lies on `Re(s)=1/2`, then
the Riemann hypothesis for `zeta(s)` follows.

Proof.  Suppose `s0` is a nontrivial zero of `zeta(s)`.  Since `L(s,chi_4)` is
entire, it has no pole at `s0`.  Therefore

```text
Z_K(s0) = zeta(s0)L(s0,chi_4) = 0.
```

By the CH2 spectral zero statement for `Z_K`, this zero must satisfy

```text
Re(s0) = 1/2.
```

Thus every nontrivial zero of `zeta(s)` lies on the critical line, so the
ordinary Riemann hypothesis follows as a projection consequence of
the CH2 zero theorem for `Z_K`.

## 10. The remaining CH2 theorem

After the projection is written this way, the unresolved theorem is no longer
about ordinary rational primes.  It is the CH2 spectral statement:

```text
All nontrivial zeros of Z_K(s) lie on Re(s)=1/2.
```

The expected internal reading is:

```text
1     = unit identity,
2     = two-sided factorization duality,
1/2   = analytic fixed line of the denominator-duality projection.
```

The spectral proof should therefore not start from ordinary primes.  It should
start from the self-duality of the CH2 denominator zeta package.

The theorem target is:

```text
CH2 denominator zero theorem:
The completed denominator zeta associated to the Gaussian-rational CH2
denominator monoid has a self-dual spectral realization whose nontrivial zero
locus is fixed by the midpoint line Re(s)=1/2.
```

Then the Riemann hypothesis follows by Section 9.

## 11. Final manuscript spine

The paper should have this order:

1. CH2 kernel nodes and denominator projection.
2. The `1` and `2` definition of primehood.
3. Gaussian atom theorem.
4. Denominator zeta and Euler product.
5. Identification with `zeta_{Q(i)}`.
6. Rational-prime shadow and Euler-factor projection.
7. Factorization `Z_K = zeta L(s,chi_4)`.
8. Riemann projection theorem.
9. CH2 denominator zero theorem.
10. Discussion: ordinary primes and RH as projected consequences.

The paper should be direct about the hierarchy:

```text
Primehood is first defined at the CH2 denominator level.
Rational primes are projected shadows.
The ordinary Riemann zeta function is a trivial-character projection.
RH is the ordinary projection consequence of the CH2 denominator zero theorem.
```

## 12. Conservative status

The following parts are already standard or directly proved by the projection:

```text
Prime_CH2(x) <=> Prime_G(pi_K(x)).
Prime_G([q]) <=> [q] is Gaussian irreducible.
Z_K(s) = zeta_{Q(i)}(s).
Z_K(s) = zeta(s)L(s,chi_4).
RH for Z_K implies RH for zeta.
```

The part that remains to be proved inside the CH2 analytic package is:

```text
All nontrivial zeros of Z_K(s) lie on Re(s)=1/2.
```

This is where the paper should spend its proof energy.  Everything before it
is the projection machinery that turns a CH2 spectral theorem into the
ordinary Riemann hypothesis.

## 13. Discussion: motivation from DRK and FPL

The paper itself should begin only with CH2.  The definitions, prime equation,
Gaussian atom theorem, denominator zeta package, and Riemann projection do not
need DRK or FPL as premises.

DRK and FPL enter afterward as motivation and interpretation.  In that
background, CH2 is not chosen because it is convenient.  FPL is the proposed
upstream reason that CH2 is the realized geometric branch: exact
non-projective closure selects the complex hyperbolic two-branch, fixes the
unit channel, and removes independent normalization freedom.

Read in that light, this paper gives the arithmetic consequence of the FPL
selection:

```text
FPL motivates CH2.
CH2 defines Gaussian-rational kernel nodes.
Denominator projection defines prime nodes.
The prime predicate reduces to [1] and two-sided factorization.
The denominator zeta projects to zeta(s)L(s,chi_4).
The ordinary Riemann hypothesis is a projection consequence of the CH2 zero
theorem.
```

This keeps the mathematical paper clean.  CH2 is the starting object.  DRK and
FPL explain why CH2 is expected to be the correct object.
