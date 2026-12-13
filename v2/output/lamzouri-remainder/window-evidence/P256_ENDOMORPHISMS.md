# P-256 endomorphisms and reciprocal traces

The main file is [PrimeEndomorphismP256.lean](PrimeEndomorphismP256.lean). The [standalone project](P256Endomorphisms.zip) includes all local imports. Lean and Mathlib are pinned to v4.29.1. With elan installed, run these commands in the unpacked project.

```sh
lake exe cache get
lake build
```

## What Lean checks

The curve is Mathlib's group of nonsingular points of \(y^2=x^3-3x+b\) over the P-256 prime field. The x-coordinate at infinity is represented by `none`. The predicate `IsEndomorphismX f` requires a group endomorphism whose action on x is given by the total function \(f\) at every affine point. Maps with poles at affine points would need a different predicate.

* `no_cubic` uses a point with \(x=8\). The third reciprocal trace \(D_3(x)=x^3-3x\) takes it to 488. The Jacobi symbol of \(488^3-3\cdot488+b\) is −1. No choice of ordinate works.
* `no_third_index_chain` applies to every finite composition of traces whose index product is divisible by \((p-1)/3\). The image of the generator abscissa must be 2. The Jacobi symbol of \(2^3-3\cdot 2+b=b+2\) is −1.
* `discriminant_product` checks the factorization identity for \(4p-t^2\) using the published numbers \(p,n\) and \(t=p+1-n\). It checks the product only. The primality of these factors and the curve point count are external inputs to the interpretation below.
* `norm_minimum`, `norm_one_iff` and `no_norm_three` prove the sharp minimum for \(v\ne0\), the full set of solutions at norm 1 and the absence of solutions at norm 3 for \(u^2+tuv+pv^2\) over the integers.

## Geometric interpretation using standard theorems

The following argument uses external elliptic-curve theory. The Lean results above do not formalize the classification theorem.

Write \(\pi(x,y)=(x^p,y^p)\) for Frobenius. The [P-256 parameters](https://std.neuromancer.sk/nist/P-256/) give \(t=89188191154553853111372247798585809583\). Since \(p\nmid t\), the curve is ordinary. The [ordinary endomorphism ring theorem](https://math.mit.edu/classes/18.783/2021/LectureNotes13.pdf#page=3) places its geometric endomorphism ring between \(\mathbb Z[\pi]\) and the ring of integers of \(\mathbb Q(\pi)\). The [CM field discriminant](https://safecurves.cr.yp.to/disc.html) equals \(D=t^2-4p\), the discriminant of \(\mathbb Z[\pi]\). The index is therefore one.

Every geometric endomorphism is \(\alpha=[u]+[v]\pi\). Its [degree is its norm](https://math.mit.edu/classes/18.783/2022/LectureNotes12.pdf#page=3). Completing the square gives

\[
4\deg\alpha=(2u+tv)^2+|D|v^2.
\]

The smallest degree outside the integer subring is \((1+|D|)/4\), attained by \(\pi-[(t-1)/2]\). The only degree-one maps fixing the origin are identity and negation. On rational points \(\pi\) acts as identity, so \(\alpha\) acts by \([u+v]\). The distinction between geometric maps and their restrictions matters. A scalar can have order three modulo the group order while the corresponding algebraic multiplication map has degree greater than one.

## Why higher polynomial harmonics face a general obstruction

For a geometric identity \(x\circ\alpha=f(x)\) with a nonconstant polynomial \(f\), the only pole of the right side is infinity. Every geometric point of the kernel would be a pole of the left side. Thus the kernel has one geometric point. By the [separable and inseparable decomposition of isogenies](https://math.mit.edu/classes/18.783/2022/LectureNotes5.pdf#page=1), the map factors as a power of Frobenius followed by a degree-one map. P-256 is defined over the prime field, so these maps are exactly \(\pm\pi^e\) for \(e\ge0\). They have x-coordinate \(x^{p^e}\). This pole argument requires equality as rational functions. Equality on a finite list of points alone would be insufficient.

Degree alone does not bound evaluation time. These results make no claim of a faster discrete logarithm algorithm.
