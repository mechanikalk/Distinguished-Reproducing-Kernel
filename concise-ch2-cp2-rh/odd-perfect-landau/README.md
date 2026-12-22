# Internal divisor and column readings

[Public theorem](Conclusion.lean#L252) · [Closed example](Conclusion.lean#L269) · [Audit](audit/README.md)

Start with a type of names, a binary relation, one positive entry and the two return equalities of `polar_select`. A unit exists. At **every** unit the proof uses the same origin and the same two selected tables throughout. It constructs the doubled unit, its next two successors and a turn. The comparisons hold for every turn. Equality of readings means equality of rows, so changing names cannot change the answer.

The [public conclusion](Conclusion.lean#L200) states the results before recording them in the selected tables. The frame used by the intermediate lemmas comes from the selected solution by `rax_solution_iff` and `au_criterion`. Recovery by `polar_recover` lets the [closed witness](Conclusion.lean#L269) instantiate that same theorem. No prime factor, perfect count, successful input, spectral assumption or auxiliary number system is supplied as a public premise.

## Which comparisons lead to the two questions?

Both questions start with the same comparison. When a motion acts on the recovered counts, which rows can it reach? Reading all the images that contain one endpoint gives its divisors. Following one paired motion instead gives a column whose returned row can be compared with those images. This is why both arguments start with [multiplication images](Images.lean#L75).

### The same endpoint read twice

[Divisibility](Images.lean#L75) asks whether a count occurs in a multiplication image. [Primality](Images.lean#L252) is equivalent, at a nonzero count, to that image being proper with no intermediate count image. [Paired motions](Images.lean#L295) realize the image comparison.

At a positive count the [divisor reading](DivisorReadings.lean#L107) counts and sums exactly the rows accepted by divisibility. The [scan exists](DivisorReadings.lean#L128) and [both readings are unique](DivisorReadings.lean#L120) before asking whether the sum equals two copies of its endpoint. The [prime diamond](PathSums.lean#L72) and [repeated prime cube](PathSums.lean#L172) also recover the sum from two orders of the same paths. The [witness construction](PathSums.lean#L202) supplies both configurations at one column above each count bound.

* **Necessity.** If a positive odd endpoint has doubled sum, [the divisor count is even and the endpoint is not prime](OddScan.lean#L51). The [full-power comparison](Complement.lean#L482) singles out one prime of odd multiplicity. Its base and exponent have remainder one modulo four. The remaining factor is a square.
* **Converse under the stated split.** Write the endpoint as $n=am$, where $a=p^k$ is a full prime power, $p$ does not divide $m$, and the reading at $a$ is $2r$. [The same multiplier](Complement.lean#L454) has to satisfy both $\sigma(m)=av$ and $m=rv$. Existence of this one $v$ is equivalent to $\sigma(n)=2n$ under these conditions. Starting with the reading at $m$, [the reduced reading](Completion.lean#L170) determines $a$ and $am$ uniquely by rows from $a\gcd(2m,\sigma(m))=\sigma(m)$. When $a=p^k$ and $p$ does not divide $2m$, [the completion test](Completion.lean#L127) states what else this candidate must satisfy.

The positive odd case is the odd perfect number question when count rows are labelled by successive ordinary integers. The conditional split supplies neither an example nor an exclusion of all candidates.

### What one paired motion returns

[Read the unit column](FirstReturns.lean#L20) by using the first motion, the partner backwards and the same first motion again. The output exists and all choices agree. The [norm comparison](OddScan.lean#L99) identifies its label as $N(x)=x^2+1$. The [divisor comparison](NormDivisors.lean#L166) uses the same column. Both selected tables [test the same mark](BothTables.lean#L213).

* **Existence.** [Past every bound](FirstReturns.lean#L176) an even input meets an immediate image for the first time. The same input and mark work for every turn.
* **Necessity.** At a fixed positive even input, [any two first marks agree by rows](FirstReturns.lean#L111), even across different turns. [Returning the whole mark](FirstReturns.lean#L132) requires the return itself to generate an immediate image. [The strict case](FirstReturns.lean#L187) also occurs above every bound.
* **Independent test.** For a positive even $y$, the [first later even input](LaterReturns.lean#L346) sharing a prime divisor of $N(y)$ exists and is unique by rows. It [exceeds $2y$ exactly when the norm is prime](LaterReturns.lean#L441).

For example, $N(8)=65=5\cdot13$. The new image has mark $13$, while the returned row has label $65$. At $10$ the mark and return both have label $101$. At $18$ there is no first mark because $325=5^2\cdot13$ has no prime divisor greater than $18$. These examples explain the distinction and supply no proof premises.

The [three equivalences](Conclusion.lean#L180) relate the unbounded prime norm question to first encounters, later contacts and a single motion on both faces. Labelling zero by $0$ and each successor by the next integer identifies the question with Landau’s fourth problem. The label comparison here is explanatory. The Lean conclusions concern the recovered rows. Producing exact returns beyond every bound remains open.

## Reconciliation scope

This is a focused projection of the verified research branch onto `main`. Each local mathematical declaration is reached from the public theorem, except the closed example itself. The [source list](support/origins.json) maps the retained helper proofs to their original modules. The new [conclusion](Conclusion.lean) bundles the comparisons on one recovered frame. The theorem names differ from the larger research package so that its broader claims cannot be mistaken for this result.

The draft branch, unrelated research, duplicate-name construction and separate programs for quantitative bounds, long scans and batch selection remain outside this commit. The tests above are ways to compare already recovered readings. They do not say that the datum uniquely chooses a search method or that every conditional comparison has a successful input.

Run these checks from this directory.

```sh
python3 -B check.py
python3 -B test_check.py
python3 -B check.py --show internal_return OPFirstRow DivisorRead
python3 -B check.py --replay
```

With both original Git commits available, `python3 -B check.py --compare` also compares the retained sources and dependency records with the earlier development.
