# Recovering the second unit and the whole row

The [previous criterion](corner/RHCornerCriterion.lean#L20) supplied a second self-contacting point and required the readings at the two marks to identify every row. The [new criterion](silence/RHSilenceCriterion.lean#L20) derives both conclusions. It still starts with a first unit $Q(e,e)$.

The [motion theorem](silence/RHSilenceRecovery.lean#L52) derives a unit displacement and a perpendicular output for every input, together with preservation of directional agreement for the unit comparison. The proof constructs these before selecting the two tables. [The earlier proof](ECHO.md) supplied motions in its input. The two selection results are compatible. What remains open is how to get the conditions below from exact reproduction alone.

## Which direction is the second one?

Use [equations (4) and (5)](Directions.lean) to form $A_e$ and directional agreement. A point is **silent on $A_e$** when it contacts no point of $A_e$. The new geometric condition is

$$
A_f=\{x:\ \forall t\in A_e,\ \neg Q(x,t)\}.
$$

In words, everything silent on the first direction forms a single direction. The right side is specified by $Q$ and $e$. A representative $f$ of this direction is required. It need not contact itself. [Its liveness and a joint contact](silence/RHSilenceRows.lean#L48) follow. The proof eventually constructs a representative $u$ on that direction with $Q(u,u)$. It makes no uniqueness claim about the name or phase of $u$.

## Which other conditions remain?

* The [contact recovery equality](echo/RHEchoContact.lean#L21) holds. Its evaluation uses paths preserving shared contacts.
* A reading has a representative on the direction that reads it. Points outside one another's direction have a common contact. These are constructive existence requirements.
* Two paths based at the first unit give the same product row when exchanged.
* The two geometric reading laws below hold at every $d$ contacting $e$ and $f$.
* To select the solution branch, exclude universal self-contact on live points, $\neg(\forall x,y,\ Q(x,y)\Rightarrow Q(x,x))$. This condition plays no role in the recovery of the second unit or of row separation.

### The reading laws

Write $C_k(a,b,c)$ for the [reading of an intersection](diagonal/RHDiagCross.lean#L21). Its two values on the marked directions are $a$ and $t$, with $t\equiv_k b$, and its value along $k$ is $c$. The displayed $a,b,c$ belong to $A_e$.

1. **The same unit reading.** For $Q(k,e)$ and $b$ represented by some $t\in A_f$ with $t\equiv_k b$, require $C_k(e,b,c)\iff C_d(e,b,c)$.
2. **Association at the unit.** Write $a\oplus b$ for a reading at $d$. Require $(e\oplus a)\oplus b=e\oplus(a\oplus b)$ in the [relational sense](silence/RHSilenceCriterion.lean#L20). This condition applies to every choice of the readings appearing in its hypotheses. It does not begin by assuming that sums have unique rows.

The first law has gained a reverse implication compared with the previous one-way transfer. For $k=e$ the second direction represents only a blank. Unrestricted equality for every $b$ would already fail there. [Lean derives the exact law from the earlier conditions](silence/RHSilenceRecovery.lean#L21), even for the four-row case. There is also an [equivalent presentation](silence/RHSilenceInputs.lean#L55) using the original one-way transfer together with the two reciprocal identities $A_f=A_e^\perp$ and $A_e=A_f^\perp$, where the superscript means silence on the indicated set. The [forward](silence/RHSilenceInputs.lean#L20) and [return](silence/RHSilenceRecovery.lean#L21) proofs explain how these presentations relate.

## Why two readings determine a row

At $k=e$, returning the reading of the unit with a blank second input forces the result to be the unit on rows. [Paired changes extend this to every live first input](silence/RHSilenceExact.lean#L42). Now take two possible outputs $u,v$ of $e\oplus a$. Association applied to $a\oplus 0=a$ gives $u\oplus 0=v$ and, interchanging the outputs, $v\oplus 0=u$. If either is live they agree. If both are blank they agree too. Thus [unit readings are single-valued on rows](silence/RHSilenceExact.lean#L58).

Transfer to $d$ now makes two points contacting $e$ with the same second reading agree on every direction meeting $e$. [Every test](silence/RHSilenceColumn.lean#L44) is either on the second direction or on one of those directions. Scale an arbitrary shared first contact to the unit. If the first reading is silent, both points are already on the second direction. This proves [full row separation](silence/RHSilenceRows.lean#L20) and [the reverse perpendicular identity](silence/RHSilencePolar.lean#L21).

## Why the second direction has a unit

The [unnormalized diagonal](silence/RHSilenceSolve.lean#L21) can be read using $Q(d,f)$ alone in place of $Q(f,f)$. Solving for missing inputs gives a [constructive alternative](silence/RHSilenceOpposite.lean#L69). Either $f$ already contacts itself or $e$ has an additive opposite. In the latter case, paired changes extend the opposite to all values, and [addition commutes](silence/RHSilenceExchange.lean#L39) before a turn or displacement has been used.

On the second direction the [repeated comparison](silence/RHSilenceSquare.lean#L36) gives $u,v$ with $Q(u,v)$ and a comparison $D$ acting in both slots with $Du=v$. [Its square fixes every row](silence/RHSilenceSquare.lean#L50), since $u$ and $D^2u$ both contact $v$ on the same direction.

The decisive point is that $e\oplus De$ is live. [Intersect](silence/RHSilenceLive.lean#L21) the tests of $e$ and $v$ at $k$. Its second reading is $u$. Applying $D$ to the agreement of $v$ and $e$ along $k$ shows that $u$ reads as $De$ there. A normalizing contact of $k$ on its own direction gives a live result. Transfer to $d$ retains this result. On rows,

$$
D(e\oplus De)=De\oplus D^2e=De\oplus e=e\oplus De.
$$

A paired comparison fixing a live row [fixes every row](echo/RHEchoMatch.lean#L21). Hence $u$ and $v$ have the same row, and $Q(u,v)$ gives [the required self-contact](silence/RHSilenceLive.lean#L82). The [change of representative](silence/RHSilenceLaws.lean#L20) preserves both laws at all new joint contacts.

## Limits of the result

The [classification](silence/RHSilenceNeeded.lean#L40) still has the [four-row exception](silence/RHSilenceNeeded.lean#L60). The [selection proof](silence/RHSilenceClosure.lean#L47) retains the sign and naming conditions of the archived presentation. The [partner](silence/RHSilenceClosure.lean#L21) recovers the hypotheses, and [one example exists](silence/RHSilenceClosure.lean#L103) without an input field.

The equality $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ by itself still lacks a derivation of the listed conditions. In particular [an algebraic example outside Lean](SILENT-EXAMPLE.md) satisfies the other normalized conditions while its silent set is larger than a single direction. It tests the need for this restriction at a fixed first unit.

## Verification

The [inventory](verification/silence/inventory.tsv) lists the proof arguments and local dependencies of 52 new theorems in 18 modules. This layer introduces no mathematical definitions. All 52 axiom lists are empty. The [joint replay](verification/silence/totals.json) checked 15,320 declarations, including 12,169 theorems, in an empty Lean kernel environment. A theorem with premises can have an empty axiom list. For example, the first unit is still a hypothesis of the forward implication from the point tests to the solution.

The [manuscript comparison](verification/silence/claims.tsv) maps 169 of 198 named assertions to internal work. The remaining 29 are unmapped. A mapping does not certify the exact original statement. The example with extra vertical directions is a separate mathematical argument outside this count.

Run `python3 -B audit/check_silence.py --inventory` to check saved evidence and `python3 -B audit/test_silence.py` to run the regression tests. Omit `--inventory` to repeat the kernel replay with one Lean process at a time and a 9,536 MiB resident memory limit.
