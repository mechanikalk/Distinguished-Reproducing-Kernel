# Which conditions does the proof actually derive?

## Why the earlier proof still works

The [unique-closure input](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/b67a28a699def7b90fc5af28f4a0b5c19d781e89/concise-ch2-cp2/verification/work-intrinsic-return-row-search/prior/ReturnSingleInput.lean#L8-L37) requires a shift and a turn. Its shift reaches every output and is defined at every point. It takes the origin to the unit and preserves agreement on every live direction. The turn reaches every output, acts on every input, preserves and reflects contact, and takes the second mark to the first. The later identification with a *perpendicular* motion takes a proof.

I compared the body of that definition at commit `b67a28a69` with `Datum.lean` at `77923b8e5` and the copies inside the prime-packets, contact and normalization packages. All five agree. The SHA-256 of the text between `def datum ` and `#print axioms datum` with outer whitespace stripped is `44de2eca1685589c737c550f35294e8748e601e307b279b6ec7808c21ba99d60`.

The original proof selects the kernel from that input. It also recovers the input from a solution. Neither implication starts from the shorter principle $\mathcal K(\Sigma')=\mathcal K(\Sigma)$ with no further specification of evaluation.

## Progress on the three local tests

These are consequences to seek. The [new equivalent criterion](echo/RHEchoCriterion.lean#L20) is a way to track the proof obligations. It leaves the archived definition untouched.

| Question | What Lean now constructs | What it uses |
|---|---|---|
| Does every point have a displacement? | [A step at every point](echo/RHEchoStep.lean#L20) | Contact recovery as described below, a blank, two live orthogonal marks, and answers to two incidence questions. It uses neither self-contact, perpendicular outputs nor preservation by the step. |
| Does every point have a perpendicular output? | [An output on the first direction for every input on the second](echo/RHEchoTurn.lean#L28), including the blank and [the image of the second mark](echo/RHEchoTurn.lean#L20) | Contact recovery, self-contact of the first mark and orthogonality of the two marks. No displacement. |
| Does displacement preserve directional agreement? | [Preservation at the first mark and equivalence at the second](echo/RHEchoAgreement.lean#L20) for any two step outputs | Contact recovery and separation by the second reading of rows contacting the first mark. If both readings together determine the row, [every output row is unique](echo/RHEchoAgreement.lean#L35). |

## The contact test

Use the [original definitions](Directions.lean) $A_k$ and $\equiv_k$. A point is live if its row has a contact. In the [proposed evaluation](echo/RHEchoContact.lean#L21), return the contact $Q(k,x)$ through a representative $v$ that contacts $k$ and satisfies $x\equiv_k v$. Every live $y\in A_k$ must admit the [same kind of comparison](NORMALIZATION.md) with target $v$. Its intermediate point may depend on $y$. This gives a relation on the original points before choosing either mark.

The [contact equality](echo/RHEchoContact.lean#L61) has exactly the strength of symmetry together with the preceding normalization rule. Requiring all the original contacts to be recovered already gives symmetry by testing $x\equiv_k v$ at $k$. Conversely a single representative [works for the entire row](echo/RHEchoContact.lean#L42). This equivalence measures the strength of the evaluation. It does not justify choosing it as the primitive datum.

The [two-step comparison](echo/RHEchoPath.lean#L33) and the [inverse argument](echo/RHEchoPair.lean#L20) now work at **every live point**, including one with no self-contact. The composite fixes the initial reference. Reversing the order fixes its image. Each has an actual contact, which suffices for the [two slots](echo/RHEchoLive.lean#L37) to be fixed on all rows. The [orbit theorem](echo/RHEchoPair.lean#L57) recovers the direction from blanks and repeated comparisons.

## Where displacement comes from

For any point and direction, a successful probe means a member of that direction contacting the point. The construction uses two searches.

1. Produce a successful probe or prove that there is none.
2. When $b\notin A_a$, exhibit a common contact of $a,b$.

These concern the original relation. Neither mentions a displacement. Taking a positive witness from a double negation requires justification in constructive Lean. The [weaker theorem](echo/RHEchoStep.lean#L31) proves $\neg\neg\exists u\, S(x,u)$ for each input without either search assumption. The [solution supplies both searches](echo/RHEchoTests.lean#L21) in the converse direction.

For the construction, [project](echo/RHEchoRead.lean#L28) one reading onto a direction meeting its reference. An empty reading uses the blank. For a positive one, move the reference to its successful probe and read the other slot of the recovered comparison. To [realize two readings together](echo/RHEchoCross.lean#L20), take a common contact of the two successful probes. Orthogonality puts these probes in different directions. If one reading is empty, project onto the other direction. Apply this construction to the [vertices of the displacement diagram](echo/RHEchoCross.lean#L44).

## Remaining obligations

For selection, the criterion still takes the contact equality, both search answers, two self-contacting orthogonal marks, a blank and separation by the two marked readings. Two local tests also remain.

* [Perpendicular output](echo/RHEchoOff.lean#L35) is needed when the input has a positive reading on the first direction. This includes the first mark. The proof handles all inputs silent there.
* [Agreement after displacement](echo/RHEchoOff.lean#L48) is needed for tests that contact the first mark and also have a positive reading on the second direction. When the second reading is silent the test already has the first mark's row.

The [forward theorem](echo/RHEchoInputs.lean#L20) constructs the previous conditions before kernel selection. The [converse](echo/RHEchoTests.lean#L37) obtains the new conditions from the solution. The [joint theorem](echo/RHEchoClosure.lean#L43) includes the sign and naming conventions for the archived presentation. It recovers arithmetic and both accepted graphs. [Reading the partner](echo/RHEchoClosure.lean#L21) recovers the premises by membership. The [existence theorem](echo/RHEchoClosure.lean#L91) gives one instance with no supplied relation or field. These results leave the implication from the short principle open.

## Verification

The 17 modules add 46 theorems, the definition `EchoContact` and four Lean-generated pattern matches. The [joint replay](verification/echo/totals.json) covers 15,168 declarations and 12,027 theorem statements in an initially empty kernel. No axiom declarations or Mathlib dependencies occur in the replay. The [inventory](verification/echo/inventory.tsv) lists the proposition arguments, including the search hypotheses and the restricted tests. These are distinct from Lean axioms.

Run `python3 -B audit/check_echo.py --inventory` to check the saved results. Omit `--inventory` to repeat the single-worker kernel replay. Run `python3 -B audit/test_echo.py` for dependency checks, a regression check of the archived definition, and independent evaluation on 512 directed three-point relations and 1,024 symmetric relations on five points with a designated blank.
