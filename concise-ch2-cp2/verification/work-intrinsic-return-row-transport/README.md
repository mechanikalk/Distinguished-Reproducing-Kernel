# Contact transport and the internal scalar fields

[Start with the scalar question](ScalarNames.md). The new development keeps the [row condition](prior/ReturnRowInput.lean) unchanged. Its [eight standalone definitions](TransportInput.lean) specify the scalar names, a projective change of chart and the two readings using relations and logic alone. This directory is an independent extension of the earlier row-area work.

## The principal results

* [tn_from_rows](TransportNames.lean) supplies the marked complex and real scalar rows. A scalar is real exactly when it passes the exchange test at the unit. Either evaluated table recovers the same unit row. The derived quarter turn gives a unique expression $a+ib$ for each scalar, up to agreement of contact rows.
* [tn_coexist and tn_obstruction](TransportBoundary.lean) give two solutions with this decomposition. One has a cube root of the doubled unit. The other lacks one. The difference can be detected in the unit column of the cubic table. Consequently no single reference type with specified unit, addition and multiplication admits the stated correspondences to **every** such scalar line. The theorem assumes no reference field laws.
* [tl_repeat](TransportRepeat.lean) recovers the entire original contact relation from the missing outputs of the projective translations. This works before any numerical reading. Repeating the construction reproduces the translations, matched cells and variations.
* [tg_exact](TransportExtension.lean) shows how to transport two linked comparisons by preserving **one enlarged relation**. [tg_grow](TransportGrowth.lean) embeds each indexed family of comparisons in a strictly larger one while preserving every previous answer.
* [tl_compute](TransportFaces.lean) evaluates the two stationary readings of the transported variations. [tl_return](TransportResults.lean) proves agreement with the earlier procedure, identifies the two independently variable exponents and records the reconstruction statements in the solution.

## Why transport matters

Translate every opposite label by $b$. A point $x$ can return as $u$ precisely when

$$
Q(x,k)\quad\longleftrightarrow\quad Q(u,k+b)\qquad\text{for every }k.
$$

Write $T_b(x,u)$ for this condition. The [decoder](TransportDual.lean) satisfies

$$
Q(x,b)\quad\longleftrightarrow\quad\neg\exists u\, T_b(u,x).
$$

The right side only asks whether $x$ is missing from the range at label $b$. Thus one can discard the original table, recover it and run the construction again. The [chart proof](TransportAffine.lean) shows that in the recovered coordinates the map is $x\mapsto x/(1+h(x,y))$, where $b$ is $y$ or its negative according to the contact level. The missing domain corresponds precisely to a zero denominator. The opposite translation undoes the map on its domain.

**A useful control.** [Composition and the exact chart domain](TransportCompose.lean) still permit every pair of positive counting exponents. This includes the linear tables, even though the inverse factors at reversed charts are genuine multiplicative inverses. The exponent question depends on what else is preserved.

## Moving the comparisons together

Attach a displacement $d$ to $x$ and a comparison label $l$ to $k$. Declare $(x,d)$ incident to $(k,l)$ if $Q(x,k)$ and the cells $(d,k)$ and $(x,l)$ match under all common paired motions. In recovered coordinates the second test says $h(d,k)=h(x,l)$. The [enlarged relation](TransportExtension.lean) is symmetric, and placing blank labels in both extra slots recovers every original contact.

Translate the second point to $(k+b,l)$. At a live base row, exact preservation of all these incidents determines the returned displacement. For a prescribed variation $v$ at the image $u$, the [answer at the original point](TransportLift.lean) is

$$
d=q\big(v+h(v,y)x\big),\qquad q=1+h(x,y).
$$

The [composition and inverse theorems](TransportChain.lean) use matching to transport the comparisons. At a blank base there are no incident tests. The [blank-row theorem](TransportClosure.lean) splits a translation into two equal steps. Reflection turns the second step into the reverse of the first. Exact round-trip recovery therefore forces the identity at that base. Missing finite images are separately encoded by a blank displacement. This is a convention in the definition.

The [growth theorem](TransportGrowth.lean) works for any index type of simultaneous comparison slots. It adds one new slot, embeds the existing slots with a blank there, and exhibits a new contact whose row differs from every embedded old row. The enlarged states retain the original base $Q$. The theorem does not assert that each enlarged state independently satisfies the entire row condition, or that time evolution must take this step.

## One simultaneous reading

The readout compares two transported variations using all tests invariant under the specified elementary changes of either label and constant on diagonal pairs. The earlier shear proofs identify these comparisons with oriented area. The [volume proof](TransportVolume.lean) now needs one such readout. Two columns give $q^2$ and the rank-one change contributes another factor of $q$. The two results are

$$
K(x,y)=(1+h(x,y))^3,\qquad L(x,y)=\operatorname{inv}_0\big((1-h(x,y))^3\big).
$$

The second reads the change at the opposite point backwards. At zero the extended reciprocal is blank. Neither a numerical exponent nor a measured unit entry is a premise. The [calculation archive](Transport.zip) omits the older observation and displacement calibration, the counting powers, the solution predicates and the models.

## Scope

The row condition remains a substantive geometric hypothesis. The two concrete examples show that the conditions verified here leave a choice of scalar field even with the quarter turn and the cubic response. Deriving the row condition, the full comparison rule and a criterion for completion from the general principle of exact return remains open. No classification by four families enters the new calculation.

The examples in [TransportModels](TransportModels.lean) carry opposite conclusions about the cube-root equation in their respective solutions. Registering a proved implication preserves its premises. A proof of membership supplies no additional rule of inference. The proof terms are checked with Lean's type theory, without adding axioms or importing an external construction of the real or complex field.

## Evidence

There are 139 new theorems and 31 definitions in 23 Lean modules. The [inventory](Inventory.md), [proof index](proof-index.tsv) and [premise table](premises.tsv) track declarations, statements and hypotheses. The premise check finds 9,521 theorem statements with at least one proposition-valued outer argument and 129 with no outer arguments. The remaining statements quantify over data or types. These counts alone do not measure mathematical strength.

| Replay | Declarations | Theorems | Extra kernel recursors |
|---|---:|---:|---:|
| [Transport calculation](Transport.zip) | 699 | 530 | 9 |
| [Direct recovery with both registration checks](Recovery.zip) | 1,008 | 773 | 10 |
| [Cumulative terms](audit.json.gz) | 13,720 | 10,791 | 107 |

The reduced scopes overlap. The direct proof graph itself has 1,007 declarations with 772 theorems. The recovery archive adds the earlier registration theorem for its second recording check.

The [independent replay](independent.log) compares thirteen standalone statements with the stored terms and checks the graph in an initially empty kernel at trust level zero. The graphs contain no axioms, unsafe or partial constants, quotient primitives, Mathlib, propext, Quot.sound, Classical.choice or sorryAx. The two reduced graphs exclude Nat, Bool and the concrete models. The checker imports Lean to implement the replay. Each scope rejects a corrupted proof. The [mutation tests](mutation.log) separately change the period clause, the matching requirement and the exchange test defining real scalars.

The [historical ledger](historical.tsv) retains all 7,343 earlier statements. The [2,435 open comparisons](signature-check.tsv) include 2,280 with historical axiom dependencies in the types, 153 generated equalities of propositions and two arithmetic proof-search statements. These historical files are outside the current proof graph.

## Verification

After extraction, use Python 3 and the exact Lean build in [compiler.txt](compiler.txt). The following checks use the stored terms without any upstream project modules.

~~~sh
python3 -B check.py
python3 -B isolated.py --lean /absolute/path/to/lean
python3 -B premises.py --lean /absolute/path/to/lean
python3 -B test_archives.py /absolute/path/to/lean
python3 -B mutation.py /absolute/path/to/lean
~~~

On the build machine, **python3 -B replay.py** recompiles the 23 new modules using the earlier objects listed in [lean_path.txt](lean_path.txt), then compares the graph, checker program and results with the stored audit. See the [fresh build log](fresh-build.log). The historical source audit uses a separate historical build.
