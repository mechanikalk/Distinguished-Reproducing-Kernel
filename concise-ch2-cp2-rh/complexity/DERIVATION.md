# Premises and the path from the datum

## Why these questions arise

The [complexity paper](../../papers/determining-algorithmic-complexity/tex/main.tex#L291)
distinguishes checking a supplied witness from producing it. The precise
internal questions here come from three different witnesses already
present in the [datum](../polarization/RHPolarSelection.lean#L46).

* [Direction](../Directions.lean#L8) tests whether two rows share a
  contact. When the two rows give the same value on a test, can one
  row reproduce all such values? Can that row supply a common contact?
* [Composition](../profiles/RHViews.lean#L31) uses a name matching an
  **entire** row. How much of the row fixes this name up to agreement?
  Does it matter which representative is used later?
* [Local return](../polarization/RHPolarSelection.lean#L49) uses one
  table on both sides of every intervening comparison. Which tables
  actually work? Do alternatives agree only on the axis being tested?

The answer to each question uses the same selected solution at the same
unit. In particular a choice allowed by a single comparison may cease
to work under the other comparisons. No family of programs, transition
graph, external logic of search, time unit or input-size law is supplied.

## Ledger of discharges

The [machine-generated inventory](../verification/complexity/premises.md)
gives the complete statement of every new theorem, including proposition
arguments and intermediate implications. Each path leads back to the
public theorem or its closed instance. The following table explains
where the mathematical inputs enter.

| Step | Supplier and use |
| --- | --- |
| [Datum entry](BranchReturn.lean#L19) | The parameters are the carrier and relation. The only proposition input is the original conjunction of a positive entry and the two return requirements. Its three binder domains are compared with the original kernel expression. |
| Unit and common frame | `polar_select given` supplies a unit and the two faces at every unit. `au_criterion.mp (rax_solution_iff.mp sol)` supplies the origin, companion, marked frame and both face identifications together. The premise `ee` inside the proof is the defining property of a unit, whose existence was just obtained. |
| [Contact](BranchContact.lean) | `ap_total` gives a pairing value. A contact pins this value to the unit row through the original direction test. `hs_row_cases` gives the comparison used in `branch_cases`. No decision rule on names is assumed. `rd_common` rules out two distinct common contacts unless the original rows agree. |
| [Common reading](BranchPin.lean) | Addition and inverse come from `an_group w`. Splitting off the difference with `hs_ray_split` supplies a point where both inputs agree. `branch_difference` proves it reproduces every shared reading. Testing two candidate points against one another supplies all four readings for `hs_probe_identify`. |
| [Normalization](BranchNormal.lean) | `ro_cases` and `ah_anisotropic` detect the blank case via the self-reading. Only after obtaining a nonzero reading does `ap_divide` supply an inverse. Multiplication constructs an actual witness. Cancellation proves uniqueness for the normalization equation. |
| [Transfer](BranchFaces.lean) | `hs_face_order sol` resolves the order in `au_pair`. The group inverse supplies an opposite column for every column. Conversely all comparisons determine this opposite by cancellation and equality of rows. |
| [Further tests](BranchCommon.lean) | The common reading and normalization supply both witnesses or eliminate both. In the distinct-row case `branch_unique` allows every further collection of required rows to be checked on those same witnesses. No such uniqueness for unrestricted contacts is used on the diagonal. |
| [Realizations](BranchCoordinates.lean) | The two readings come from `ah_coordinates`. Multiplication and addition realize any transverse value at a unit contact. Opposite live rows, a transverse pair and a repeated row demonstrate zero, one and several witness rows in each realization. |
| [Whole-row matching](BranchThrough.lean) | `views_row` supplies the matching row. `views_through` gives independence of names. `views_inverse` and `views_product` supply a single inverse and closure of composition, respectively. Both directions use the same two tables. |
| [Positive entries](BranchMatch.lean) | The nonzero self-reading needed by `frame_complete` follows from the contact itself. Its perpendicular companion yields a second contact and a competing row for a one-entry comparison. For any two distinct contacts the matching row already witnesses consistency. The normalized point reconstructed from those two contacts supplies that same match and all its later readings. |
| [Global action](BranchScale.lean) | `views_paired` uses both view conditions. `am_of` turns the paired action into multiplication by the row at the unit. Transposed row coverage supplies a positive entry at the unit. At any positive entry the pairing determines the inverse action. No prescribed scale or nonzero denominator is assumed. |
| [Double use](BranchSquare.lean) | The actions on the three intermediate rows come from the same table on the outside and the given intervening table. `raq_cross` and `am_compose` yield the square. `views_self Q` permits testing the required local comparison at the original table. Axis separation forces the square to equal the input. `ra_axis` and `views_table` realize the opposite sign. |
| [Alternatives](BranchAlternatives.lean) | For every axis input the literal final clause of `given` supplies exactly the existence argument to `branch_alternatives`. The empty case is equivalent to a blank input. For a live input `rr_square_split` exhausts the possibilities. Distinct signs cannot agree at the unit row. The output row for an arbitrary input precedes the quantifiers over all eligible tables. |
| [Unit identification](BranchUnit.lean) | A negative unit action constructed by `branch_other` realizes the compact contact relation by `branch_faces`. The two actual faces pass the original return test. The square restriction excludes every other table up to entrywise equivalence. |
| Recording and model | The proof of the full conjunction precedes the application of `hs_member_rule sol`. The argument-free [closed example](BranchReturn.lean#L130) uses `polar_closed`, recovers the original input with `polar_recover` and enters the same general theorem. |

## Logical boundary

The files import only the local selection and earlier files of this
package. No new mathematical definitions or axioms are introduced. The
local abbreviation `returns` expands to the last test in the original
input. The local expression `shared` contains agreement at the proposed
point and reproduction at every equal reading. Its existence, uniqueness
and normalization are separate proofs.

The [checker](check_complexity.py) uses the shared [lock](../audit/datum_lock.py).
It requires exact agreement with all 3,266 declarations of the selection
closure, including the definitions of directions and views. Outside this
closure it allows only the new named general theorems. It checks both
complete root statements and rejects hidden changes to the conclusion.
The model cannot introduce a path into the general proof.

[The inventory](../verification/complexity/summary.json) names inherited
host declarations and lists their direct local consumers under
`inherited_host`. The underlying input uses Lean types, propositions,
quantification, application and binding. The local proofs use inherited
rules for conjunction, disjunction, existence, equivalence, negation and
contradiction. The original [Directions](../Directions.lean) imports
`Init`. The sole path to built-in natural numbers in the closed example
goes through the existing field model in `polar_closed`. The general
theorem replays separately without that model or built-in naturals.

The new proof terms directly reference 26 of the 82 inherited host
declarations. The following are the roles that would need replacing.
The inventory lists the individual names and every direct consumer.

| Inherited rules | Role | What needs independent recovery |
| --- | --- | --- |
| `And` and its constructors, projections and case rule | Use the same frame and the same witness for all comparisons | Forming and reading a joint requirement without assuming its projections |
| `Exists` and its introduction and elimination rules | Extract the solution, representatives and intermediate actions | Constructing and using representatives with proofs that their names do not affect the result |
| `Or` and its introductions, elimination and resolution rules | Distinguish blank and live rows and resolve the two signs | A recovered alternative operation with justified case elimination |
| `Iff` and its introduction, directions, reflexivity, symmetry and transitivity | Transport comparisons, including row equality | Composition and reversal of judgments inside the recovered system |
| `Not`, `False` and elimination of contradiction | Exclude a contact at the origin and rule out a third distinct table | Justification of rejection and of the consequences drawn from an impossible case |

No replacement of those inherited logical rules is claimed. Deriving
their introduction and elimination operations internally, disabling the
old suppliers and checking the resulting proofs independently of Lean
remain open. The proof loader and packed predecessor terms remain part
of the audited build inputs. The empty-kernel check verifies proof
terms and does not count as the independent replacement.

## Boundary of the complexity result

There are two distinct table witnesses for every nonblank local return
and a single induced action. Thus counting the two signs independently
at successive uses would count distinctions that disappear in the
returned readings. The theorem says nothing about the work required to
obtain a scale, execute the action or find a positive entry. To decide
the paper's full question one must derive a growth comparison for the
supports that actually occur, including their interfaces, and show
whether the witness constructions preserve it. These are open questions,
absent from both the hypothesis list and the asserted conclusion.
