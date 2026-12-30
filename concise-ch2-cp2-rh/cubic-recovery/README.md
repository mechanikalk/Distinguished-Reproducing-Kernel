# What can the cubic recover?

The question is whether the relation $S(z,b,a)$ expressing $a=b(1+z)^3$
determines the contact table on the original names. Even specifying which
name is the unit leaves a choice. For **every** valid table $Q$ and every
mark $e$ with $Q(e,e)$, there is another valid table $R$ on the same names
with the same mark. Their addition, scalar multiplication and cubic relations
agree on every triple. At a particular row $f$ they give opposite answers

$$
\neg Q(f,e), \qquad R(f,e).
$$

See [the general theorem and its closed instance](FplCubicRecovery.lean#L56)
and [the exact conclusion for the two tables](FplCubicComparison.lean#L68).

## What is given

The arithmetic notation is shorthand. To avoid supplying arithmetic, take a
ternary relation as the observation. [The three definitions](FplCubicNotation.lean#L16)
repeat the local addition, multiplication and $S$ of
[polar_select](../polarization/RHPolarSelection.lean#L46). The graph permits
arbitrary $b$ and $a$. Only the parameter $z$ must be axial, a consequence
proved in [cr_read_axis](FplCubicRead.lean#L45). All comparisons are pointwise
logical equivalences. Equality of names is never inferred from equality of rows.

[cr_obstruction](FplCubicRecovery.lean#L28) takes an arbitrary type, graph
and candidate mark. It requires no law on that graph. A compatible presentation
means that a contact table satisfies the original three clauses, has that
mark and produces exactly the graph. The theorem proves three facts.

1. A graph with every name occurring as a parameter has no compatible
   presentation on that same carrier. In particular a single-sorted expression
   using total operations has this problem. A scalar domain inside a larger
   carrier is a different setting.
2. No graph has exactly one compatible contact table, even counting two
   tables as equal whenever they agree at every entry.
3. No compatible table is preserved by every mark-fixing symmetry of the
   graph. Here a symmetry is a relation covering the names in both directions
   that preserves and reflects every triple. This formulation allows repeated
   names for a row. It does not impose a new condition on the datum.

The last two statements also apply when a valid presentation is known to
exist. [cubic_recovery_model](FplCubicRecovery.lean#L71) realizes that case.

## What survives

For a graph arising from the datum define

$$
A(z) \iff \exists b,a\ S(z,b,a), \qquad
O(t) \iff \forall z\ (A(z)\Rightarrow S(z,t,t)).
$$

[cr_read](FplCubicRead.lean#L74) proves that $A$ detects the marked scalar
axis and $O$ detects precisely the blank rows. The parameter opposite the
unit sends every row to zero, so a common fixed point must be blank.
For any such $t$, $S(t,x,y)$ tests whether $x$ and $y$ have the same row.
With $e$ specified, $S(n,e,t)$ tests whether $e+n$ is blank.
These formulas describe all four tests directly in the graph. The proofs
identify their meaning using the arithmetic derived from the datum.

## Why contact is lost

Start with the unchanged input. Selection gives a marked solution, from which
the existing equivalences `rax_solution_iff` and `au_criterion` supply a
blank $o$, a transverse unit $f$ and the marked frame. No frame is supplied
to the public theorem. For a point $x$, let $b$ be its reading against $f$,
represented on the $e$ axis. [The shear](FplCubicShear.lean#L15) relates $x$
to the sum $b+x$. In these derived coordinates it sends

$$
(u,v)\longmapsto(u+v,v).
$$

It fixes the entire scalar axis and takes $f$ to $e+f$. The transverse
reading is unchanged, so subtracting that reading gives a preimage.
The proofs give totality, surjectivity and uniqueness in both directions
up to row equality, without choosing representatives.

Pull $Q$ back along this shear to define $R$. The resulting contact
correspondence transports the frame by `rw_across`.
[cr_compare](FplCubicComparison.lean#L73) obtains a selected solution for
$R$ and applies `polar_recover` to prove all three original clauses for $R$.
The sum and scalar action commute with the shear by
[additivity and linearity of the transverse reading](FplCubicAction.lean#L16).
Consequently the graphs for $Q$ and $R$ already agree on the same names
before any relabelling. Transport of the cubic also shows that the shear
is a symmetry of this common graph. Yet $Q(f,e)$ fails and $Q(e+f,e)$ holds.

The two presentations are related by a contact correspondence. The proof
leaves open whether the graph determines a presentation up to such a
correspondence. It also leaves open constructions using a different carrier.
Neither issue changes the disagreement on the original names.

[Full face readback](../observability/SightReturn.lean#L22) is consistent
with this result. A face records the application of the cubic to the
reading of a **pair** of points. The graph only records what happens once
a parameter has been supplied. Recovering the pairing from the latter
would have to distinguish the two tables above.

## Verification

Run these commands from the root of the concise RH development.

```sh
python3 -B audit/datum_lock.py
python3 -B audit/test_datum_lock.py
python3 -B cubic-recovery/check_cubic.py
python3 -B cubic-recovery/test_cubic.py
python3 -B cubic-recovery/check_cubic.py --replay --selection-cache .build/thermal-stage
```

The first four commands check saved inventories and negative controls.
The last command recompiles the six local modules and replays the proof
closures in an empty Lean kernel, reusing the matching prepared selection
modules. Omit the cache option to rebuild the selection modules too.
Replay requires the prepared base proof archive and compiler checked by
[the driver](check_cubic.py), the upstream direct-cycle patch applied in a
temporary directory, and process-list access for the shared 9,536 MiB guard.
The saved inventory and source digests are in
[verification/cubic-recovery](../verification/cubic-recovery/).

The general replay checked 3,302 declarations. The only additions to the
3,266 declarations of the locked selection were the 36 definitions and
theorems of this argument. There are no new host declarations, arithmetic
libraries or axioms. The general proof uses the existing Lean logic and
kernel. The separate witness uses the pre-existing closed model, including
its natural-number implementation. It is absent from the general proof.
The combined replay checked 6,562 declarations and 5,180 theorem statements.
The checker also tests a corrupted proof. Local negative controls perturb
the graph, the competing datum, the input of the obstruction theorem, the
arithmetic dependencies and the shear argument.
