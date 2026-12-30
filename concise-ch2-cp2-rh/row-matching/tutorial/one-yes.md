# How much does a single yes force?

Keep only the names on the page. A cell is 1 for yes and 0 for no. We will preserve old cells when we add names and recompute every direction, link and reading on the new square. We count two squares as the same if a simultaneous renaming of new rows and columns identifies them while fixing the old names.

These conventions define a finite experiment. The [datum](../../polarization/RHPolarSelection.lean#L46) is a condition on one relation. It gives no instructions for scheduling partial tests, adding names, or minimizing the number added.

## 1. Start with E

The input here is a one-name square with $Q(E,E)=1$. The positive entry in the general datum can have different row and column names. Taking one name is the starting experiment.

Reading Q through itself recovers its one yes. The [first return](../../polarization/RHPolarSelection.lean#L47) asks for more. For each starting name $x$ it requires

$$
Q(k,t)\iff \exists o,d,z,\quad
\operatorname{Blank}(o)\ \land\
(x,k)\sim(d,o)\ \land\ (d,o)\sim(x,z)\ \land\ Q(t,z).
$$

Here $\sim$ is [ActiveLink](../../profiles/RHViews.lean#L21). At $x=k=t=E$, the left side is yes. The right side is no because no blank exists. This conclusion uses every name available on the page, namely E.

## 2. Supply only the missing blank

The quantified blank must answer no to every question, including future questions if we are to keep it as our blank. It cannot be E. [Symmetry is a consequence of the first return](../../directional/RHBareProjection.lean#L17), so we impose symmetry on candidate squares from the start. This leaves one smallest square containing E and a designated blank O.

| Q | E | O |
|---|:-:|:-:|
| E | 1 | 0 |
| O | 0 | 0 |

Every blank has the same row. Nothing here says the blank must have only one name.

## 3. Try just one more name

A projection needs a self-yes reference and a different row that says yes somewhere while remaining silent throughout the reference's direction.

There is no such pair with only E and O. With three names, call the two nonblank candidates U and V, choosing U as the reference. V cannot say yes to O or U. It must say yes to V. Symmetry gives U a no at V, so U and V share no yes at all. By the [direction rule](../../Directions.lean#L11), this puts V in U's direction. V would have to say no to V.

So no projection is available in any three-name candidate. Without a projection, every predicate on pairs is invariant. The predicate “the second name is blank” already separates $(E,E)$ from any $(d,O)$.

## 4. Test the first four-name candidates

With E and O fixed and F and J new, symmetry leaves five bits to choose. They are EF, EJ, FF, FJ and JJ. That gives 32 labelled squares, or 20 after allowing the exchange of F and J. We keep repeated rows in the search.

Two examples differ in just one bit, labelled $b$.

| Q | E | O | F | J |
|---|:-:|:-:|:-:|:-:|
| E | 1 | 0 | 0 | 1 |
| O | 0 | 0 | 0 | 0 |
| F | 0 | 0 | **b** | 1 |
| J | 1 | 0 | 1 | 0 |

For either value E and F share a yes at J. The direction of E is exactly E and O. F is silent there and has a yes at J. Both squares can return the original yes at $x=E$. They differ in the number of diagonal yeses, so no renaming identifies them.

### Why a no makes a difference

Take $b=0$. E and F agree on F's direction, which consists of O, F and J. Project the pair $(E,F)$ onto E's direction. Reading by E gives $(E,O)$. Reading by J gives $(E,E)$. Both are allowed since E and J each have a yes in E's direction. Hence $(E,O)\sim(E,E)$.

Now test $Q(O,E)$ starting at E. Take $d=E$, $o=O$, $z=E$. The first link is reflexive, the second is the link we just found, and $Q(E,E)=1$. The return gives yes where the table says no. This rules out $b=0$ for a test that includes this old no.

Take $b=1$. The directions of E, F and J each consist of that name and O. Projecting $(E,E)$ onto F's direction with F as reader and E as the silent row gives $(O,O)$. That link returns the original yes from E. The pair $(F,J)$ projects onto E's direction with F silent. Readers E and J yield $(O,E)$ and $(E,O)$ respectively. Their link gives a way back to the same yes starting at O. The finite check also verifies all the old no entries from both starts.

### What fails next

Still with $b=1$, try the very same $Q(E,E)$ starting at F. We need $(F,E)\sim(d,O)$. The pair $(F,E)$ is isolated.

- As an input pair it would have to agree in some silent row's direction. The only possible silent rows are E and F. Both distinguish F from E.
- As an output pair F and E would both have to lie on a single projecting direction. Neither self-yes reference has both in its direction.

So this time a genuine yes is lost. No assumption about an outside point was used.

## 5. Which minimum did we compute?

The [finite checker](source/seed_return.py) compares the following tests on the same candidates. In the first return, the witnesses, directions and links always range over the entire current square. The restriction concerns only the starting name $x$ and the entry $(k,t)$ being tested.

| Required test | 2 names | 3 names | 4 names |
|---|---:|---:|---:|
| Return the original yes starting at E | 0 | 0 | 6 |
| Return every old entry from both old starts, so $x,k,t\in\{E,O\}$ | 0 | 0 | 1 |
| Also impose the second return on the entire square | 0 | 0 | 1 |
| Both returns everywhere on the entire square | 0 | 0 | 0 |

Counts are up to renaming the new names. In the last line the [general result on finite collections of complete rows](../../thermodynamics/ThermalReturn.lean#L20) applies at every finite size. Any nonempty finite collection of row types in a solution omits another required row type. A finite solution could take the collection of all its rows and get a contradiction.

The unique four-name result is conditional on our choice of which obligations to settle now. A larger square can change a direction and remove an old projection even while preserving every old cell. A proof of unique generation would have to justify a rule for extending partial information and show that the required returns survive the process.

### Reproduce the enumeration

Run `python3 -B source/seed_return.py` from this tutorial directory. It uses only the Python standard library. The calculation is separate from the Lean proofs. For [ActiveLink](../../profiles/RHViews.lean#L21), draw an undirected edge for every allowed simultaneous projection on pairs. A predicate invariant under every edge is constant along a path. Conversely membership in any connected component is invariant, so pairs in different components are distinguished. This computes the exact predicate-based link on a finite table.

For the [second return](../../polarization/RHPolarSelection.lean#L49), every row of an admissible table must equal some row of Q since each row is visible in its own direction. The checker tries all such assignments and filters by the complete row and column conditions. It tries each admissible T and the all-no T against every admissible S, using all row matches.
