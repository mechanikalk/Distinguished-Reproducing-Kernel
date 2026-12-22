# Which sections can coincide with their partners?

At orders **zero and two** each allowed reversal admits a nonblank section equal to its own partner. At orders **one and three** every nonblank section has a partner outside its scalar line. This distinction survives all choices of the common phase of the reversal.

The [public result](ParticlePartnerReturn.lean) begins with the same positive entry and two local equalities as [polar_select](../../polarization/RHPolarSelection.lean). Its [closed example](ParticlePartnerModel.lean) realizes the whole statement. All comparisons of point and scalar names in this account use equality of rows.

## Where partners come from

The [primitive calculation](../primitive/README.md) asks which two scalar outputs together reproduce the pairing. A first output qualifies precisely when its label has unit self-pairing. The measured spread is then critical, the two pairs of column weights agree under reflection, and the earlier graph has a null witness at the measured shift. The public theorem retains both directions of those comparisons.

Write $J$ for a reversal of the two tables. For either face the comparison of $x,y$ agrees with that of $Jy,Jx$. Test whether **both** entries at $x,Jx$ return the unit, for every $x$. The earlier [square calculation](../primitive/ParticlePrimitiveSquare.lean) proves this test equivalent to $J^2 x=-x$. The public theorem supplies a reversal satisfying it and treats every such reversal. Merely reversing the comparisons would be insufficient. For example, coordinate conjugation in the two-coordinate model reverses comparisons but squares to the identity and misses a unit entry.

For a section $F$, the [partner comparison](ParticlePartnerSpan.lean) asks for $G$ satisfying

$$
G(Jx)=F(x)^*.
$$

It tests every pair of readings. The adjoint is the one recovered from the datum. This equation contains no order, parity, frame, or particle list.

* [On primitive sections](ParticlePartnerLabels.lean), with labels $u$ and $v$, the comparison holds exactly when $v$ agrees with $Ju$. Two arbitrary outputs recover the whole pairing exactly when the first has a unit label and the second is a section satisfying this comparison for some reversal with both unit entries. This proves the connection to the earlier recovery problem in both directions.
* [On compact columns](ParticlePartnerSpan.lean), reversing the label gives the required partner. The adjoint on scalar multipliers and preservation of sums extend the construction to the whole compact span.
* [For uniqueness](ParticlePartnerTransport.lean), the second reversal at $-x$ reaches $x$ up to row equality. Hence the comparison fixes the entire graph of $G$ for each $J$. Scaling the input and using the adjoint twice shows that the partner of a homogeneous section has the same order. A live value stays live at its partner point.

## Two measurements of the same sign

Write $P_J F$ for this unique partner graph. Applying the comparison twice gives $(P_J^2 F)(-x)=F(x)$. The previously derived scaling law gives [the return factor](ParticlePartnerDouble.lean)

$$
P_J^2 F=(-1)^jF
$$

on a section of order $j$. The [order calculation](ParticlePartnerSign.lean) computes the two possible values from the attained orders. Separately, the [quarter-turn comparison](../grading/ParticleGradeParity.lean) checks the adjoint of the response to a recovered turn $i$. Both tests give exactly the same division.

| Order $j$ | Free coefficients | Gain $b$ | Turn response | Double reversal | Nonblank fixed section |
| ---: | ---: | ---: | ---: | ---: | --- |
| 0 | 1 | $1$ | $1$ | $+1$ | Exists |
| 1 | 2 | $1/2$ | $i$ | $-1$ | Impossible even up to a scalar |
| 2 | 3 | $0$ | $-1$ | $+1$ | Exists |
| 3 | 4 | $-1/2$ | $-i$ | $-1$ | Impossible even up to a scalar |

The coefficient counts are the [rank results](../rank/README.md). The [order and projection tests](../contrast/README.md) select a shared operator with zero projection trace and agreement of observation order. Its gains satisfy $2b+j=2$. The public result supplies the operator and the entire gain classification. Reversing the choice of quarter turn conjugates the turn column. The two sign classes stay the same.

For an odd order, if $P_J F=aF$ on a nonblank section, [two applications](ParticlePartnerLine.lean) force the norm $aa^*$ to equal $-1$. The positivity of the recovered pairing rules this out. For an even order, write $G=P_J F$. Both $F+G$ and $iF+i^*G$ are fixed. If the first is blank at a live point of $F$, the [second is live there](ParticlePartnerEven.lean). [The classification](ParticlePartnerParity.lean) proves the two equivalences. Even order permits fixed sections without implying every section is fixed.

## What is still free?

For two allowed reversals $J$ and $S$ there is a single norm-one scalar $a$ with $Sx=aJx$. Every such scalar occurs. The [phase calculation](ParticlePartnerPhase.lean) gives

$$
P_J F = a^j P_S F .
$$

The multiplier has unit norm and is unique for nonblank $F$. The partner direction therefore survives the change of reversal. A particular representative can change. A fixed section for one reversal need not remain fixed for another.

The [prior paper](../../../papers/particles-compact-dual/tex/main.tex) raises the question of signs under the frame action. Here the sign follows from repeated reversal on actual sections. The proofs classify the behavior of sections under this comparison. They do not select four individual particles. No physical interpretation of reversal as charge conjugation or spacetime rotation, identification of spin, or list of masses or charges follows here. The unresolved selection question is which distinctions among sections survive as separately observable particle states under the returned relationships.

## Verification

The sole upstream import is `ParticlePrimitiveReturn`. The general proof uses recovered counts and powers. Only the closed example reaches the field construction and host natural numbers through `polar_closed`. Lean's type theory, proposition rules, quantification over graphs and kernel remain in use. See the [contributor guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) and the [base proof data requirements](../README.md#verification-of-the-scaling-and-shell-results).

From the separate compact-dual copy, run the [previous package checks](../primitive/README.md) and then

```sh
python3 -B particles/partners/check_partners.py
python3 -B particles/partners/test_partners.py
```

The first command validates the saved inventory and compares all upstream declarations and theorem statements with the preceding inventory. The tests include independent exact examples and dependency mutations. They supply no proof data. Use `--prepared` with the checker to rebuild this package and replay both proof closures with matching upstream modules. Use `--replay` to rebuild the earlier particle modules too. Both use one guarded Lean process at a time.

### Checked results

The [replay log](../../verification/particle-partners/replay.txt) records a fresh build of all 11 modules with 351 matching prepared dependencies. The 24 new theorems and two definitions have empty axiom lists. The three input domains matched `polar_select`, the example has no open binders and a deliberately damaged existence proof was rejected. All nine package tests passed.

| Scope | Declarations | Theorems |
| --- | ---: | ---: |
| Public partner theorem | 3,783 | 3,139 |
| Closed partner example | 7,037 | 5,582 |
| Combined general replay without host natural numbers or the field model | 3,936 | 3,271 |
| Combined empty-kernel replay including examples | 7,200 | 5,724 |

The final replay used one guarded process at a time and peaked at a sampled 1,031,936 KiB resident memory. One sample was unavailable during preliminary compilation. The independent replay reported no missing samples. All 3,278 files from thermodynamics checkpoint `64f7a1f6` and the four checked input and critical-line sources at `4fe8bb34` were unchanged.
