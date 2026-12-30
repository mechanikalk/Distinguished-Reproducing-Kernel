# Can the next state tell us the rule again?

The [original question](../../STEP.md#L3) starts with relationships. From them we recover a comparison rule K with a unit. We apply it. Can someone given only the resulting relationships recover the same rule and unit?

$$
K_0=K(Σ_0), \qquad Σ_1=\operatorname{Eval}(K_0,Σ_0), \qquad K(Σ_1)=K_0.
$$

The last equality has content because the new state has to determine its rule independently. A program could simply keep using its original instructions. That alone would tell us nothing about what can be recovered from the output. If the two states use different names, we also need to specify how the comparisons and the unit are identified between them.

## One part we can test

Let R be the [point recognition operation](../../RHStepPoint.lean#L11). At row x and column k, ask whether x belongs to k's direction and agrees with k on every question there. The answers make a new table R(Q).

Start with one yes and a blank. Compare their rows. They differ, and each agrees with itself. Here are the successive tables, in order E, O.

$$
\underbrace{\begin{pmatrix}1&0\\0&0\end{pmatrix}}_{Q}
\ \longrightarrow\
\underbrace{\begin{pmatrix}1&0\\0&1\end{pmatrix}}_{R(Q)}
\ \longrightarrow\
\underbrace{\begin{pmatrix}1&0\\0&1\end{pmatrix}}_{R(R(Q))}.
$$

The entry at O,O has changed meaning. Initially we asked whether O contacts itself. Now we ask whether it is recognized as the same point as itself. The second application reconstructs the recognition relation. This example handles only point recognition. It does not recover the full comparison rule or select a unit. Even the one-cell yes already passes this limited test.

## Why a fifth name appears

The [first return implies](../../overlap/RHProjectionPoint.lean#L17) that a row silent throughout its own direction is blank. It also implies that R(R(Q)) equals R(Q). [With a blank](../../RHStepPoint.lean#L53), this equality is equivalent to R(Q) identifying exactly the equal rows.

Take our earlier square.

| Q | E | O | F | J |
|---|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ● |
| O | ○ | ○ | ○ | ○ |
| F | ○ | ○ | ● | ● |
| J | ● | ○ | ● | ○ |

J answers yes to E and F, so it is different from O. Yet J's direction contains just J and O. Both rows say no to both those questions. We get R(Q)(O,J) = yes. The next application says no because the resulting O and J rows differ. Recognition has changed.

Keep the displayed answers, symmetry and the blank. What is the smallest repair for this specific failure?

1. J must say yes to a question P in its own direction. Neither O nor J works. E and F each share a yes with J and differ from J, so neither is in that direction.
2. P says yes to J by symmetry. This separates P from J, since J says no to itself.
3. The [definition of direction](../../Directions.lean#L11) now requires that P and J have no common yes. J answers yes to E, F and P, so P must say no to all three. It must also say no to O.

The only possible new row is therefore **0 0 0 1 0** in order E, O, F, J, P. It works. J sees P and P sees J in their common direction. E and F already see themselves. R(Q) is now the identity table on five names, and repeating R gives that same identity table.

The [finite check](source/point_return.py) tests all sixteen symmetric additions keeping O blank. Only this addition passes point recognition. It also passes the second return. The [false yes in the first return](return-persistence.md) remains. Both findings hold for the very same five-name table.

Adding P changes the recognition of O against J. The four- and five-name squares are two candidates we are testing. We have not shown that applying the full rule to the first produces the second.

## Is P unique beyond the five displayed cells?

There is a conditional deduction from the Lean results. In any solution to the [full datum](../../polarization/RHPolarSelection.lean#L46) containing the displayed four-name square and retaining O as blank, the role of P is unique up to equality of complete rows. No outside coordinate model is required.

- [polar_local](../../polarization/RHPolarLocal.lean#L19), [symmetry](../../directional/RHBareProjection.lean#L17) and [overlap_uniform_of_entry](../../overlap/RHOverlapEntry.lean#L86) give the entry and live-row conditions used below.
- Since J sees E, [pencil_cover](../../pencil/RHPencilCommon.lean#L24) gives a self-contacting g with exactly J's direction. Apply [pencil_move_hit](../../pencil/RHPencilInterpolate.lean#L28) with reference g, row J, its contact E, and target direction and test both g. This supplies a P in that direction seen by J.
- If two candidates work, each sees J by symmetry. Both are on g's direction. Take a perpendicular self-contacting row from [overlap_perpendicular](../../overlap/RHOverlapPolar.lean#L56). Then [bare_meet](../../directional/RHBareProjection.lean#L78) makes their complete rows equal.

This is an argument from existing statements, not a new Lean verification. Existence and uniqueness of that role within a solution leave the order of construction open. No claim is made that the full state can be generated from these five cells or names.
