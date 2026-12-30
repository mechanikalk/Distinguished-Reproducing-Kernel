# Can a new question change an old answer?

Start from the four names in [How much does a single yes force?](one-yes.md). Every time we uncover a name, we add both its row and its column. Every old cell stays fixed. We recompute the [directions](../../Directions.lean#L11), [links](../../profiles/RHViews.lean#L21) and [two returns](../../polarization/RHPolarSelection.lean#L46) from the names on the page.

The following experiment has three sizes. Cover the last two rows and columns. Then uncover P, then T.

| Q | E | O | F | J | P | T |
|---|:-:|:-:|:-:|:-:|:-:|:-:|
| E | ● | ○ | ○ | ● | ○ | ○ |
| O | ○ | ○ | ○ | ○ | ○ | ○ |
| F | ○ | ○ | ● | ● | ○ | ○ |
| J | ● | ○ | ● | ○ | ● | ○ |
| P | ○ | ○ | ○ | ● | ○ | ● |
| T | ○ | ○ | ○ | ○ | ● | ○ |

Track one cell. **Does O say yes to E?** The stored answer stays no. Ask the first return to recover that answer, starting at O.

## Four names

To get a yes we would need to start at the pair (O,O), go through a pair ending in a blank, then reach (O,z) where E says yes to z. We can use (O,O) itself as the blank pair.

In the four-name table, (O,O) links only to diagonal pairs. The only one starting at O is (O,O). E says no to O. The returned answer is **no**, as required.

## Five names

Give P a single yes, at J, and put the matching yes in row J. Try telling P and O apart.

| Questions used | Answers of O | Answers of P | Answers of E |
|---|:---:|:---:|:---:|
| F’s direction, O and F | 00 | 00 | 00 |
| E’s direction, O and E | 00 | 00 | 01 |
| J’s direction, O, J and P | 000 | 010 | 010 |

F has a yes somewhere, stays silent in E’s direction and cannot distinguish O from P. This lets us project (O,P) onto E’s direction. Both E and J are active readers there since both answer yes at E.

- Read by E. O and P both look like O. The projected pair is (O,O).
- Read by J. O looks like O and P looks like E. The projected pair is (O,E).

An allowed projection preserves every predicate in the definition of ActiveLink. Following one backwards and the other forwards gives

$$
(O,O)\ \longleftarrow\ (O,P)\ \longrightarrow\ (O,E).
$$

Now use (O,O) for the blank pair and E for z. The final lookup is **Q(E,E)**, which says yes. The return has produced a false yes at **Q(O,E)**. The new name passed the second return throughout the table, yet broke a previously correct first return.

## Six names

Give T a single yes, at P. Put its partner in the P row.

F and T share no yes, so T belongs to F's direction. Now O says no to T and P says yes. F's direction distinguishes O from P. The two projections above lose the agreement they require.

Could there be a different route? The complete component of (O,O) now consists of the six diagonal pairs together with (O,T) and (T,O). The only reachable pairs starting at O end at O or T. E says no to both. The returned answer is **no** again.

| Names visible | Stored Q(O,E) | Returned from O | First return on E,O | First return on E,O,F,J | Second return everywhere |
|---|:-:|:-:|:-:|:-:|:-:|
| 4 | No | No | 8 of 8 | 58 of 64 | Pass |
| 5 | No | Yes | 6 of 8 | 42 of 64 | Pass |
| 6 | No | No | 8 of 8 | 58 of 64 | Pass |

Each first-return test specifies a start, a row and a column. Two names give eight tests and four give 64. The same six failures remain at sizes four and six. For instance, starting at F still fails to reproduce Q(E,E).

The intermediate square at size five is a deliberate experiment in uncovering cells. It is disallowed by any policy requiring the eight earlier tests to stay correct after every single addition.

## Does minimality select the order?

Here are three different questions. All candidates are symmetric, preserve old cells and retain O as a blank once introduced. We fix old names and allow new names to be renamed together on both sides. The results are finite calculations, separate from the Lean proofs.

1. **If we start with E alone, what is the smallest square that reproduces its yes from E and satisfies the second return everywhere?** It has four names and there are six different patterns. A blank is required for the yes, so designating a blank in the search loses no candidate. The two-name square from the earlier lesson supplies a blank, but it cannot yet reproduce that first yes. Treating it as a separate stage is a choice.
2. **If we start with E and O, what is the smallest square that recovers all eight tests and satisfies the second return everywhere?** It is the unique four-name pattern above. Starting the test with two names obliges the candidate to recover three no entries as well as the yes from each of two starts.
3. **If we keep the four-name square, can we add genuinely different rows while keeping the eight tests and the second return?** None of the 16 possible additions of one name works unless a row is repeated. Four pass with a repeated row. With two new names there are 272 patterns up to renaming. Seven have distinct rows and preserve the eight tests. Exactly one of those seven passes the second return everywhere, the six-name square above. This counts rows as distinct if their patterns differ on the current square. Requiring distinct visible rows is an extra condition for this experiment.

The last question is weaker than asking for all **64** tests. For that stronger demand, the [search and finite constructions](return-bounds.md) give a lower bound of 10 and an upper bound of 256 names in total, including the four we started with. The minimum and its uniqueness are open here.

## Which relationships can survive?

An extension that successfully reproduces every old triple necessarily retains the earlier correct answers on those triples. The witnesses can change. There is a particularly revealing instance in the original four names.

Project (F,J) onto E’s direction. F is silent there, and F and J agree in F's direction. Reading by E gives (O,E). Reading by J gives (E,O). Thus

$$
(O,E)\ \sim\ (F,J)\ \sim\ (E,O).
$$

This allows the four-name square to return E's self-yes starting at O. In any solution of both return laws retaining O as blank, **the link between (O,E) and (E,O) is impossible**. In the arithmetic recovered from the table, that link would say that E is its own opposite.

Here is the precise deduction from the existing Lean statements. No new Lean theorem or kernel replay is claimed.

- [polar_local](../../polarization/RHPolarLocal.lean#L19) supplies the entry equations and the row-status disjunction. This gives the totality premise by swapping cases and rewriting “no yes anywhere” as a blank. [Symmetry](../../directional/RHBareProjection.lean#L17) and [overlap_uniform_of_entry](../../overlap/RHOverlapEntry.lean#L86) supply the live-row hypothesis. [overlap_perpendicular](../../overlap/RHOverlapPolar.lean#L56) then supplies a perpendicular self-yes to E. We do not assume the displayed F remains perpendicular in every larger table.
- Assume (O,E) is linked to (E,O). Apply [polar_nonnull](../../polarization/RHPolarCross.lean#L66) with both x and n equal to E. Its conclusion rules out the value E for the pair (E,E). That value holds by definition. E lies in its own direction and every admissible table has exactly the same answer at (E,E) as at (E,E). This is a contradiction.
- [projection_opposite](../../overlap/RHProjectionDifference.lean#L120) requires a nonblank N with (O,E) linked to (N,O). [projection_unique and projection_compare](../../overlap/RHProjectionDifference.lean#L73) give uniqueness up to complete row and exclude the row E by the contradiction above. [polar_axis_link](../../polarization/RHPolarAxis.lean#L37), applied to the reversed slots (E,O) and (O,N), puts N in E’s direction. Since their rows differ, N and E share no yes. E sees E and J, so N sees neither. This excludes F, which sees J, and J, which sees E. O is blank. **N needs a fifth row type.**
- Applying the same argument to F gives its opposite M. If M and N had the same row, [projection_compare](../../overlap/RHProjectionDifference.lean#L79) would link (O,E) to (O,F). [Cancellation](../../directional/RHBareProjection.lean#L27) would make E and F the same row, contradicted at column E. Thus **M needs a sixth row type**. These forced roles are different from the local experiment with P and T. In a completion P still sees J, so P cannot be either opposite.

The important distinction is between what was written in the cells, what a return currently reports and which comparisons justify that report. A construction that permanently freezes every link of the four-name square cannot reach the full datum.

## Reproduce the small examples

Run Python 3 from the tutorial directory.

```sh
python3 -B source/seed_return.py
python3 -B source/return_persistence.py
```

[Return checker](source/seed_return.py) · [Extension enumeration and three stages](source/return_persistence.py)
