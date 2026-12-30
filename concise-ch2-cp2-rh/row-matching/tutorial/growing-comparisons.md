# Which patterns can keep growing?

Two tests can sound alike in words but let quite different patterns continue. In the first experiment we use the earlier inclusion example. In the second we isolate a constraint on motions from the Lean development. The two starting pairs have different jobs.

## 1. Grow the comparison table

Ask whether x answers yes wherever y does. Write K(Q) for the table of these answers. The input Q can change. We track the induced comparisons and require the old comparisons to agree when another name is added. Each new name must have a distinguishable row. These are the conventions for this experiment.

Every row includes its own yeses. If A includes B's yeses and B includes C's, then A includes C's. Thus K(Q) is reflexive and transitive. Conversely every reflexive, transitive table R gives K(R) = R. One direction uses transitivity. For the other, if A includes B's row, the yes at (B,B) forces a yes at (A,B). Thus the table of comparisons reconstructs itself even when the original state differed from it.

With distinct rows this gives exactly the partial orders. Mutual inclusion would make two rows identical. We can enumerate the possible comparison tables directly, without assuming anything about reflection or the interchangeability of names.

Start at 11 / 01 in order A,B. Choose the extension 111 / 011 / 001 in order A,B,C. The next name D adds seven binary entries. Here are two of the ten surviving four-name patterns.

| Row | First continuation | Second continuation |
|---|---|---|
| A | 1111 | 1111 |
| B | 0110 | 0110 |
| C | 0010 | 0010 |
| D | 0011 | 0001 |

The single change is D's answer to C. In the first continuation B and D exchange roles while preserving the whole table. The two rows are distinct. To see the symmetry, exchange their names in both the rows and the columns. In the second continuation every name has a different role.

### Which extensions survive?

These counts are for labelled tables. At each step we test every choice for the new row and column, including the diagonal, and check all possible simultaneous renamings only after accepting the table.

| Starting comparisons | New size | Possibilities | Pass | Pass and have a nonidentity simultaneous renaming |
|---|---:|---:|---:|---:|
| A above B | 3 | 32 | 6 | 2 |
| A above B above C | 4 | 128 | 10 | 3 |
| All six three-name outcomes | 4 | 768 | 66 | 26 |
| All 66 four-name outcomes | 5 | 33,792 | 1,224 | 528 |

From the first four-name continuation above, 18 additions of a fifth name work. Ten preserve the particular B and D interchange with the new name fixed. Eight break that interchange. The second four-name continuation has 19 possible additions.

### Can the asymmetric branch survive indefinitely?

Yes. Starting with the second continuation, keep adding a name below C and then below the last name added. Leave that chain incomparable with D. A remains the unique top. D is the only immediate successor below A that has nothing below it. Every position on the other branch is distinguished by its distance from A. This gives arbitrarily large tables in which no nonidentity simultaneous renaming works.

Even allowing separate row and column permutations gives no extra symmetry for these finite partial orders. If permutations p and r preserve all entries, the diagonal implies that p(x) is at least r(x) for every x. Thus every u is at least its image under the permutation taking p(x) to r(x). Following a finite cycle back to u forces equality all the way around. So p and r coincide. Reversing the order cannot work on the asymmetric branch either, since it has one top and two minimal elements.

Every finite partial order can also grow by adjoining a new minimum. The inclusion rule selects which comparisons fit together, but further growth alone never eliminates a partial order that already passed.

## 2. A motion whose symmetry is forced by repetition

Now A and B stand for two row types exchanged by a motion. They are not the ordered pair in the inclusion example. Ask whether **one and the same move H**, performed twice, can implement that exchange.

- Two steps from A must land at B.
- Two steps from B must land at A.

Four steps from A return to A. Its period divides four. The period cannot be one or two because after two steps it is at the other row. Hence four distinct row types must occur. There is no assumption that H is a permutation. The cycle forces it to act as one on those four rows.

| Available row types | All functions | Functions that pass |
|---|---:|---:|
| 2 | 4 | 0 |
| 3 | 27 | 0 |
| 4 | 256 | 2 |

The two labelled answers go A → C → B → D → A and A → D → B → C → A. Exchanging the two new names identifies them. The directed table of the first motion is

| H | A | B | C | D |
|---|:-:|:-:|:-:|:-:|
| A | ○ | ○ | ● | ○ |
| B | ○ | ○ | ○ | ● |
| C | ○ | ● | ○ | ○ |
| D | ● | ○ | ○ | ○ |

Advancing both names one step preserves every answer in this motion table. Its transpose describes the reverse move. This is a symmetry of a directed pattern.

If the same demand is placed on the four-cycle, a move squaring to that cycle must have period eight on A. The argument repeats for every power of two. The extra demand matters. The existence of two distinguishable names alone does not require an exchange or a square root.

### Where this enters the Lean development

[Interchange and RootMotion](../../RHMotion.lean#L20) describe the two moves. [Root existence and period](../../RHMotion.lean#L41) are proved with the marked structure. [The iteration](../../RHRepeatTable.lean#L22) uses outputs on both faces. [The agreement theorem](../../RHRepeatAgreement.lean#L38) identifies its stages with repeated roots under the solution hypotheses. [Two child rows](../../RHRepeatBranches.lean#L71) and [the partition theorem](../../RHRepeatPartition.lean#L22) explain the doubling.

This gives forced growth of accessible row types in a solution. The [scope of the theorem](../../REPEAT.md#L62) matters. Calculating the next stage can use other names in the surrounding tables. Generating the full incidence relation from an isolated small table remains a separate question.

[Reproduce the calculations](source/growing_comparisons.py) with Python 3. The program enumerates the finite examples and uses only the standard library. These are computational checks and elementary arguments, with links to the existing Lean results.
