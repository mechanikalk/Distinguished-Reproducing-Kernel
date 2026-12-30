# What the full incidence column recovers

[The datum theorem](RHProjectiveLaws.lean#L95) gives the projection and projective laws on the same frame and records their conjunction on the returned tables. [A closed existence proof](RHProjectiveLaws.lean#L105) instantiates them together. All statements below concern the recovered coordinates. The symbols \(0,1,+,\times,{}^*\) abbreviate their intrinsic relations.

## The point

Fix either sign in the pairing \(h\) and keep each probe \(C\) fixed. The incidence column of \(X\) records one answer per probe, namely whether \(h(C,X)=0\). The [column theorem](RHPolarRows.lean#L85) is
\[
 \boxed{
 \bigl[\forall C,\ h(C,X)=0\ \Longleftrightarrow\ h(C,Y)=0\bigr]
 \quad\Longleftrightarrow\quad
 \exists l\ne0,\ Y=lX .}
\]
Equality of vectors here uses the recovered actions on comparison rows. For nonzero vectors this recovers the projective point. The theorem includes the zero vector and nonzero vectors of zero signed norm.

For a nonzero \(X\), [one of the three frame probes](RHPolarRows.lean#L27) has a nonzero reading \(r=h(C,X)\). Write \(s=h(C,Y)\). Equal incidence columns imply \(s\ne0\). For any \(U\), subtract \(h(U,X)C/r\). The remainder is perpendicular to \(X\), hence to \(Y\). The [resulting equality](RHPolarRows.lean#L46) is
\[
 h(U,Y)=(s/r)\,h(U,X)=h\bigl(U,(s/r)^*X\bigr).
\]
Separation by all probes finishes the proof. Only a single nonzero evaluation was divided out. Division by \(h(X,X)\) would lose null points.

Two such columns [determine the whole normalized reading graph](RHPolarRows.lean#L119). The domain matters. If a signed norm vanishes the graph is empty. A column alone cannot distinguish \(X\) from \(lX\) for \(l\ne0\). The argument does not identify a relabeling of all probes with a symmetry of the original kernel, or turn common zero entries of \(K\) and \(cK\) into exact equality of labels.

## The line

Test a join by asking which third columns \(C\) have \(\det(A,B,C)=0\). [Equality of the generated spans](RHJoins.lean#L80) suffices for equality of these tests. The proof permits unrelated choices of coefficients for the two inclusions, and uses no inverse change of basis.

[Evaluation against the pole](RHJoins.lean#L26) is exactly this determinant. Thus two equivalent join tests are [equivalent to proportional poles](RHJoins.lean#L54), with a nonzero multiplier. The [spread graph](RHJoins.lean#L97) is unchanged when both sides are replaced. For an independent pair the [whole common perpendicular](RHJoinGeometry.lean#L44) consists of multiples of its pole. This geometric statement remains valid for a null pole. A normalized spread additionally needs two nonzero self-determinants.

For two represented sides the [mixed exterior reading](RHSidePacket.lean#L22) is
\[
 D_{ab,cd}=h(a,c)h(b,d)-h(a,d)h(b,c).
\]
Write \(\Delta_{ab}=D_{ab,ab}\). [The complementary modulus](RHSidePacket.lean#L49) satisfies \(t\Delta_{ab}\Delta_{cd}=D_{ab,cd}D_{ab,cd}^*\) on its exact domain. Spread is \(1-t\). At a [shared vertex](RHSidePacket.lean#L89) the mixed numerator before taking its squared norm is \(h_{12}h_{23}-h_{13}h_{22}\). A relation preserving the four pairings [preserves the exterior reading](RHSidePacket.lean#L104) and [the normalized graph](RHSidePacket.lean#L116) for related representatives.

## Which unit fixes the volume?

[The definition](RHAlternating.lean#L25) requires a single-valued scalar reading on every aligned triple, cyclic symmetry, vanishing on repeated columns and linearity in the last column. Cyclic symmetry transports linearity to the other columns. Zero volume is allowed in the classification. The [determinant itself satisfies these laws](RHAlternating.lean#L43).

The [classification theorem](RHVolumeClass.lean#L103) gives the exact graph equality on these triples
\[
 \nu(A,B,C)=\lambda\det(A,B,C),\qquad
 \lambda=\nu(e_0,e_1,e_2).
\]
[Exchange of columns](RHAlternating.lean#L66) follows by expanding the repeated-column equation at \(A+C\). This determines all basis triples from the one unit reading. The [extension proof](RHVolumeClass.lean#L61) then expands successively along the three coordinates. No proportionality to a determinant occurs in the input laws.

The [oriented unit test](RHProjectiveLaws.lean#L25) says \(\nu(e_0,e_1,e_2)=1\) exactly when the entire volume graph agrees with the determinant on the carrier. The weaker convention \(|\nu(e_0,e_1,e_2)|=1\) still permits a phase, for example \(i\det\). This is a distinction between specifying an oriented reading and specifying a magnitude. The internal unit test is an equivalence. It does not say that an arbitrary volume must have the canonical orientation.

[The Gram identity](RHJoinGeometry.lean#L26) gives
\[
 |\nu(A,B,C)|^2=|\lambda|^2\,\det\bigl(h(A_i,A_j)\bigr)_{i,j=1}^3,
 \qquad (A_1,A_2,A_3)=(A,B,C).
\]
Both signs work because the sign enters twice in the determinant. The [mixed version](RHGramVolume.lean#L91) also works for different triples. Neither triple has to be independent.

## Orientation correction for items 135, 137 and 139

The pairing is linear in the first slot. For a volume functional linear in \(X\), the [defining pole equation](RHVolumeSpread.lean#L27) must be
\[
 h(X,P_{ab})=\nu(a,b,X),\qquad h(P_{ab},X)=\nu(a,b,X)^* .
\]
The [quarter-turn obstruction](RHVolumeAction.lean#L47) refutes the opposite slot for the standard volume. Test the frame on \(e_2\) and \(i e_2\). The linear answer changes from \(1\) to \(i\). The opposite slot would change from \(1\) to \(-i\).

| Operation | Recovered formula |
|---|---|
| [Volume coefficient](RHVolumeSpread.lean#L48) | The pole is multiplied by \(\lambda^*\). |
| [Mixed pole pairing](RHVolumePole.lean#L94) | \(h(P_{ab},P_{cd})=|\lambda|^2D_{ab,cd}^*\). Reversing the poles removes the adjoint. |
| [Change of the two spanning columns](RHLineBasis.lean#L116) | \(P_{(a,b)M}=\det(M)^*P_{ab}\), including singular changes. |
| [Signed isometry](RHJoinGeometry.lean#L67) | \(P_{ga,gb}=\det(g)^*gP_{ab}\). The matrix and its unit determinant norm are derived from a total preserving relation. |

[Two independent nonzero volume choices](RHVolumeSpread.lean#L105) give exactly the same normalized side readings. The conjugation correction matters before forming the squared modulus. [Exact preservation of oriented volumes](RHVolumeAction.lean#L170) requires determinant one. Pairing preservation gives unit determinant norm.

## Verification scope

[The proof register](verification/native/applications.tsv) separates the common frame from the hypotheses of each universal comparison. In particular an alternating volume and a motion are arguments in theorems quantifying over all such objects. [The determinant](RHAlternating.lean#L36) and the recovered geometry exist in the closed model. The two transport lemmas also apply locally to any four related representatives.

This is a coordinate proof on the recovered carrier. It does not construct an identification with external complex vector spaces, an arbitrary abstract exterior-algebra carrier, or a trigonometric distance. The earlier signed search supplied the scaling, basis change, cofactor, pole representation and matrix calculations. The adapted modules cite their source ranges. The incidence-column converse, join descent, volume classification, general volume comparison, Gram and side formulas, and the joint recording are checked with those calculations in the same replay.
