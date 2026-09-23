# Finite coefficient data and every quadratic shift do not imply closure

Date: September 17, 2026. This is an obstruction to a proposed inference, not a counterexample to the Gaussian critical-line conjecture.

## An explicit family invisible to any prescribed finite Hankel check

Fix an integer D >= 1. Choose an integer m > 2D and set

\[
 H_m(w)=\cosh\sqrt w+
 \frac{w^m}{(2m+1)(2m)!}.
\]

The square-root expression denotes its entire series. Then:

1. H_m is real entire of order 1/2, and every Taylor coefficient is positive.
2. Every shifted degree-two Jensen polynomial of H_m has distinct negative real roots.
3. Both logarithmic Hankel families through dimension D are positive definite, and coincide exactly with those of cosh(sqrt(w)).
4. H_m has infinitely many nonreal zeros.

Thus neither arbitrarily large finite positive Hankel blocks, nor those blocks combined with the entire collection of quadratic-shift inequalities, establish all-dimension positivity.

### Proof

For the base function let gamma_n = n!/(2n)!. Its successive quotients are

\[
 \frac{\gamma_n}{\gamma_{n-1}}=\frac1{2(2n-1)},\qquad
 \frac{\gamma_n^2}{\gamma_{n-1}\gamma_{n+1}}
 =\frac{2n+1}{2n-1}>1 \quad(n\ge1).
\]

The perturbation changes only gamma_m, multiplying it by 1+eta with eta=1/(2m+1). The inequality centered at m becomes stronger. At m-1 and m+1 it remains strict because, respectively,

\[
 \eta<\frac2{2m-3},\qquad \eta<\frac2{2m+1}.
\]

Every other inequality is unchanged. This proves every quadratic discriminant is positive, and the positive coefficients make both roots negative.

The coefficient c_n of (-w)^n in H_m'/H_m depends only on the Taylor coefficients through degree n+1. Since the perturbation begins at degree m, the logarithmic coefficients c_0,...,c_(m-2) are unchanged. Both D by D Hankel matrices use only c_0,...,c_(2D-1), so they are unchanged when m>2D.

The zeros of cosh(sqrt(w)) are the distinct negative numbers

\[
 -\pi^2(j+1/2)^2,\qquad j=0,1,\ldots.
\]

Its genus-zero product therefore gives c_n=sum_j alpha_j^(n+1), where alpha_j=[pi^2(j+1/2)^2]^(-1). Each finite Hankel matrix is the monomial Gram matrix of a positive measure with infinitely many distinct support points. It is positive definite.

On the negative axis,

\[
 H_m(-x)=\cos\sqrt x+
 \frac{(-1)^m x^m}{(2m+1)(2m)!}.
\]

For x^m>(2m+1)(2m)! the second term has magnitude greater than one, so the expression is nonzero. It has only finitely many negative-real zeros: its zeros in the remaining compact interval are isolated, and H_m(0)=1. There are no nonnegative-real zeros, by coefficient positivity. But a nonpolynomial entire function of order less than one has infinitely many zeros, by Hadamard factorization. Hence infinitely many zeros are nonreal.

The order is exactly 1/2: an upper bound follows from the cosine-hyperbolic series and polynomial addition; along the positive axis the positive polynomial term cannot cancel the exp(sqrt(w)) growth. This proves all four assertions.

## A perturbation of the actual arithmetic function

The same finite-data obstruction applies directly to the actual Gaussian G, without asserting that its perturbation retains an arithmetic or positive-kernel representation. Let its already-proved strict Turan margins be

\[
 q_n=\frac{\gamma_n^2}{\gamma_{n-1}\gamma_{n+1}}>1.
\]

For any m>=2 choose

\[
 0<\eta<\min\{q_{m-1}-1,q_{m+1}-1\},\qquad
 \widetilde G(w)=G(w)+\eta a_m w^m.
\]

The preceding local argument preserves every quadratic-shift inequality. The first m Taylor coefficients and logarithmic coefficients through m-2 are unchanged. Also, for x>=0, the actual cosine representation gives

\[
 |G(-x)|=|F(\sqrt x)|\le\int_0^\infty\Phi(u)\,du=a_0.
\]

Thus the added polynomial dominates on the negative axis for sufficiently large x. The perturbation has only finitely many negative-real zeros and no nonnegative-real zeros, but infinitely many zeros in total because it is nonpolynomial of order at most 1/2. It therefore has nonreal zeros. All statements follow without knowing any zero of the original G.

This construction proves that the established finite arithmetic data and uniform quadratic inequalities leave logical room for nonreal zeros. An argument for the actual G must use additional information about its full arithmetic coefficients. It does not prove that G itself has such zeros, and it does not preserve its positive theta density; the separate kernel counterexample investigates the stronger density hypotheses.
