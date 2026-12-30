# A paired comparison from the two return operations

[Public theorem](RHPairedComparison.lean#L231) · [Closed witness](RHPairedComparison.lean#L296) · [Replay summary](replay.json)

What does the return of the difference of two complementary position actions add to a direct reading? The question specifies two cells. No algebraic coefficient, choice of an adjoint, path or trace enters [the cell test](RHPairedComparison.lean#L23).

## What is determined

Begin with the same type, relation, positive entry and two return equalities as [polar_select](../polarization/RHPolarSelection.lean#L46). The proof supplies a unit and works at every recovered unit. Equalities of points mean agreement of entire rows. Tables are compared entry by entry.

* At a position $s$, solve $s+a=e$ and $a+d=s$ using the original pair relation. The views for $s$ and $a$ act on all rows. [pc_difference](RHPairedComparison.lean#L163) proves that their pointwise difference is precisely the unique admissible or empty table $T$ with $T_e=Q_d$. The blank difference gives the empty table.
* In the second return law use this same $T$ twice. The scalar columns alone determine the target $d^2$ by [pc_target](RHPairedComparison.lean#L101). The same composition transports every test $S$ at every cell by [pc_twice](RHPairedComparison.lean#L79) and [pc_cross](RHPairedComparison.lean#L58). Its value at $(x,y)$ is both $S(d^2x,y)$ and $S(dx,d^*y)$. The two computations use commutation of views and whole-column transport respectively. See also the earlier live-view results [rr_sign_square](../reciprocal-return/RRView.lean#L108) and [rr_transport](../reciprocal-return/RRAction.lean#L30).
* Read $A$ from a direct cell $(a,b)$ by testing $S(a,b)$ against $S(A,e)$ over all views. Read $B$ from the returned cell $(x,y)$ in the same way. Test the change of reading by the original link $(o,A)\simeq(B,t)$. [pc_select](RHPairedComparison.lean#L140) proves existence and uniqueness by rows independently of the old comparison. [pc_graph](RHPairedComparison.lean#L189) then identifies all its outputs with the earlier [GraphPair](../incidence-line/RHGraphPair.lean#L28). Consequently the only output row is

$$
 t=\langle a,b\rangle+d^2\langle x,y\rangle .
$$

With direct input blank and second input $(e,e)$ the output at $d=1$ is the unit. This detects a constant reweighting. At $d=i$ it is the negative unit. This detects substitution of the norm for the square.

[pc_null](RHPairedComparison.lean#L217) transports the entire comparison for each finite relation in both directions. The test index set, enumeration, relation and witness are held fixed. The public theorem gives a null trial for some relation exactly on the line $s+s^*=1$. The converse can vary the relation with $s$. [paired_comparison_model](RHPairedComparison.lean#L296) exhibits a live raw trial in the constructed example.

## Scope

The difference of the two position actions and the change of a direct reading by the returned one specify the question. The theorem proves the answer for all inputs. The return laws alone contain no quantifier over preferred experiments. In particular [rr_free_view](../reciprocal-return/RRView.lean#L151) allows every scalar target in the original existential law if the first image is left free. No selection of a preferred graph, path, boundary experiment or external function follows here.

## Checking

Run from the root of this separate research copy with the [prepared base](../polarization/README.md#verification).

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B paired-comparison/check_paired.py
```

The last command uses the repository guard with one Lean process and both memory limits at 9,536 MiB. Its Python driver reuses the build machinery of reciprocal-return. The mathematical source imports only RHIncidenceColumns and RHIncidenceLine. The build directory is .build/paired-comparison. Pass --check to stop after elaboration, or --fresh to recompile the local dependency stages before replay while retaining the prepared base.

The replay checks the actual public binder domains, all 3,266 original selection declarations, the absence of new foundational dependencies for the general proof, and the closed example separately. It rejects a corrupted proof. The cell test and its selection proof have no path to GraphPair, GraphNull, Critical, WeakEdge or PathTrace. The generated ledger stays in the isolated build directory. The general theorem uses the inherited prelude and Lean's kernel, and the closed model also uses the host natural numbers.
