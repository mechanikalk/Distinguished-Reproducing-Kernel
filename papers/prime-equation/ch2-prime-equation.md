# CH2 Prime Equation

Working note for the next version of `The Prime Equation`.

## Core move

The prime equation should be written before projection to ordinary arithmetic.
The native objects are not rational primes and not points in an R3 shadow.
They are CH2-admissible Gaussian-rational kernel nodes.

The gap should appear at the CH2 level because it is part of the kernel
geometry.  But primehood should be invariant under the projection that forgets
the gap.  In that sense the projection does not repair a defect; it removes a
fiber coordinate that is geometrically real but arithmetically redundant for
prime factorization.

The intended order is:

```text
CH2 kernel node with denominator and gap
-> denominator projection
-> unit-quotiented Gaussian denominator monoid
-> non-recursive atom equation
-> Gaussian prime nodes
-> rational-prime shadows
```

## 1. CH2 kernel nodes

Let the realized branch be identified with the unit ball model of CH2, with
its forced complex structure and canonically normalized Bergman kernel

```text
K(z,w) = c_K (1 - <z,w>)^(-3).
```

The CH2 Gaussian-rational locus is

```text
Sigma_K(Q(i)) = B^2 cap Q(i)^2.
```

A CH2 kernel node is represented by a reduced Gaussian-rational presentation

```text
z = p/q,
```

where

```text
p = (p1,p2) in Z[i]^2,
q in Z[i] \ {0},
gcd(p1,p2,q) = 1 up to Gaussian units,
||p||^2 < N(q).
```

The diagonal gap is

```text
Delta(z) = N(q) - ||p||^2 > 0.
```

The diagonal kernel value is therefore

```text
K(z,z) = c_K ( N(q) / Delta(z) )^3.
```

The node is the unit-equivalence class

```text
x = [p:q; Delta]
```

under

```text
(p,q) ~ (u p, u q),       u in Z[i]^x.
```

Let `A_K` denote the set of closure-owned CH2 kernel nodes.

Important: at this level the gap is not optional.  It is the CH2 distance from
the rational point to the boundary in denominator-normalized form, and it is
what makes the kernel value a CH2 object rather than merely an integer datum.

## 2. Denominator projection

Define the denominator projection

```text
pi_K : A_K -> M_K
pi_K([p:q; Delta]) = [q],
```

where `[q]` is the Gaussian denominator class modulo Gaussian units.

The projected denominator monoid is

```text
M_K := im(pi_K) subset (Z[i] \ {0}) / Z[i]^x.
```

Multiplication is inherited from Gaussian multiplication:

```text
[a] * [b] = [ab].
```

The identity is the unit class `[1]`.

The gap lives in the fiber of `pi_K`.  Many CH2 nodes can have the same
denominator class and different numerators or gaps:

```text
pi_K^{-1}([q]) = { [p:q; Delta] in A_K }.
```

Primehood must not count those fiber multiplicities.  They are geometric
realizations of the same denominator class, not distinct arithmetic
factorizations.

## 3. The CH2 divisor count

For a CH2 node `x in A_K`, define the CH2 divisor-pair set by counting
factorizations after denominator projection:

```text
Fact_K(x) :=
{ ([a],[b]) in M_K x M_K : pi_K(x) = [a][b] }.
```

Define the CH2 divisor count

```text
tau_K(x) := # Fact_K(x).
```

This is still a CH2-defined quantity because:

1. `x` must be a CH2-admissible kernel node;
2. `pi_K` is the projection from CH2 kernel nodes;
3. `M_K` is the denominator monoid admitted by the CH2 kernel locus.

But it deliberately counts factorizations in the projected denominator monoid,
not in the full numerator/gap fiber.  That is the point at which the gap is
removed.

## 4. The CH2 prime equation

The CH2 prime equation is

```text
Prime_CH2(x)
<=> x in A_K, pi_K(x) != [1], and tau_K(x) = 2.
```

Equivalently:

```text
Prime_CH2([p:q; Delta])
<=> [q] != [1]
    and
    # { ([a],[b]) in M_K x M_K : [q] = [a][b] } = 2.
```

This is non-recursive in the intended sense.  It does not generate primes by
successor iteration, trial division over ordinary integers, or a sieve on the
R3/Z shadow.  It defines the prime locus as the solution set of an intrinsic
factorization equation on the CH2-admitted denominator geometry.

## 5. Fiber invariance

The equation is constant on denominator fibers.

If

```text
pi_K(x) = pi_K(y),
```

then

```text
tau_K(x) = tau_K(y),
```

and therefore

```text
Prime_CH2(x) <=> Prime_CH2(y).
```

Thus all CH2 nodes with the same denominator class have the same prime status,
even if their gaps are different.

This is the clean meaning of "projection gets rid of the gaps":

```text
gapful CH2 node        x = [p:q; Delta]
denominator projection pi_K(x) = [q]
prime equation         depends on [q]
CH2 admissibility      still depends on x and Delta
```

The gap is real at the kernel level.  It is not part of the prime-factor
classification after projection.

## 6. Projected Gaussian prime equation

Define the projected Gaussian divisor count

```text
tau_G([q]) :=
# { ([a],[b]) in M_K x M_K : [q] = [a][b] }.
```

Then the projected Gaussian prime equation is

```text
Prime_G([q])
<=> [q] != [1] and tau_G([q]) = 2.
```

The projection theorem is

```text
pi_K({ x in A_K : Prime_CH2(x) })
= { [q] in M_K : Prime_G([q]) }.
```

Equivalently:

```text
Prime_CH2(x) <=> Prime_G(pi_K(x)).
```

So the CH2 equation and the projected Gaussian equation define the same prime
structure, but at different levels.  CH2 supplies admissibility and kernel
geometry; projection removes numerator/gap fiber data.

## 7. Identification with Gaussian irreducibles

Under the completeness condition already used in the PDF,

```text
M_K = (Z[i] \ {0}) / Z[i]^x,
```

the monoid `M_K` is the unit-quotient of the nonzero Gaussian integers.
Since `Z[i]` is a unique factorization domain, the solutions of

```text
[q] != [1] and tau_G([q]) = 2
```

are exactly the Gaussian irreducible classes.

Thus:

```text
Prime_G([q]) <=> [q] is Gaussian irreducible.
```

And therefore:

```text
Prime_CH2([p:q; Delta])
<=> [q] is Gaussian irreducible.
```

This recovers the existing manuscript's Gaussian irreducible nodes, but in
the right order.  Irreducibility is no longer imported as the definition.
It is proved equivalent to the CH2 divisor equation after the denominator
projection is established.

## 8. Rational-prime projection

The ordinary rational-prime shadow is a second projection.  Let

```text
rho : Prime_G -> ordinary rational-prime shadows
```

send a Gaussian prime class to the rational prime below its ideal:

```text
rho([pi]) = the rational prime p with (pi) cap Z = (p).
```

Then the rational-prime shadows are:

```text
ramified: [pi] = [1+i],        rho([pi]) = 2,
split:    N(pi) = p,           p == 1 mod 4,
inert:    [pi] = [p], N(pi)=p^2, p == 3 mod 4.
```

The Euler factors become:

```text
p = 2:          (1 - 2^(-s))^(-1)
p == 1 mod 4:  (1 - p^(-s))^(-2)
p == 3 mod 4:  (1 - p^(-2s))^(-1)
```

These are not primitive rational-prime facts.  They are the ordinary
projection of the CH2/Gaussian prime-node equation.

## 9. Zeta interface

The projected prime equation gives the Euler product

```text
Z_K(s) =
prod_{[pi] : Prime_G([pi])} (1 - N(pi)^(-s))^(-1).
```

Under `M_K = (Z[i] \ {0}) / Z[i]^x`, this equals

```text
Z_K(s) = zeta_{Q(i)}(s).
```

The zeta function is therefore not the source of primehood.  It is the
spectral packaging of the prime-node solutions after projection.

## 10. The revised theorem stack

The strengthened paper should prove the following stack.

### Theorem A. CH2 kernel node data

Every reduced Gaussian-rational CH2 kernel node has well-defined denominator
class, gap, and kernel value:

```text
x = [p:q; Delta],
Delta = N(q) - ||p||^2 > 0,
K(x,x) = c_K (N(q)/Delta)^3.
```

### Theorem B. Denominator projection

The map

```text
pi_K([p:q; Delta]) = [q]
```

is well-defined on CH2 kernel nodes and its image is a multiplicative
denominator monoid `M_K`.

### Theorem C. CH2 prime equation

The prime locus is the solution set

```text
Prime_CH2(x)
<=> pi_K(x) != [1] and
    # { ([a],[b]) in M_K x M_K : pi_K(x) = [a][b] } = 2.
```

### Theorem D. Gap elimination by projection

Prime status is constant on the fibers of `pi_K`, and projection identifies
the CH2 prime locus with the Gaussian atom locus:

```text
Prime_CH2(x) <=> Prime_G(pi_K(x)).
```

### Theorem E. Gaussian irreducible identification

If the CH2 denominator monoid is the complete Gaussian denominator monoid,
then

```text
Prime_G([q]) <=> [q] is Gaussian irreducible.
```

### Corollary F. Rational-prime shadows

Projection to ordinary rational primes gives exactly the ramified/split/inert
trichotomy:

```text
2, p == 1 mod 4, p == 3 mod 4.
```

## Main message

The CH2 equation should not try to remove the gap too early.  The gap belongs
to the kernel node.  What should be removed is gap-dependence of primehood.

The clean statement is:

> Primehood is a denominator-factorization invariant of CH2-admissible kernel
> nodes.  The CH2 gap certifies kernel admissibility, while the denominator
> projection removes the gap and exposes the Gaussian prime-node equation.

That is the exact bridge from CH2 to ordinary primes.
