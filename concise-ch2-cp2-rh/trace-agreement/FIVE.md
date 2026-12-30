# Which of the five-step agreements survive?

These are all extra shifts from permutations of $(2,5,9,13,17)$. The table excludes pairs whose traces coincide for every shift. The [derivation](README.md) explains the common continuation test. The [exact check](test_agreement.py) regenerates every count.

Each trace polynomial represents ten paths, related by rotation and reversal. Every pair of different polynomials gives 100 pairs of actual paths. The columns after “polynomial pairs” count those path pairs, each exactly once.

- **None** means no Gaussian prime norm preserves the next comparison.
- **2 through 17** give the unique admissible next norm. Repeating it preserves the tie.
- **Any next** means that every single step works, but some longer sequence fails.
- **Every suffix** means that the full matrices agree. Every common sequence works.

The three positive shifts lie off the line. At $33$ every such tie breaks on the next step. At $42$ and $162$, 40 out of 200 pairs can continue, all by adding norm 9. All negative shifts in this table lie on the line.

<!-- census -->
| z | polynomial pairs | none | 2 | 5 | 9 | 13 | 17 | any next | every suffix |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| -96 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| -21 | 2 | 160 | 40 | 0 | 0 | 0 | 0 | 0 | 0 |
| -18 | 6 | 336 | 48 | 48 | 48 | 48 | 0 | 36 | 36 |
| -282/17 | 2 | 160 | 0 | 40 | 0 | 0 | 0 | 0 | 0 |
| -44/3 | 2 | 160 | 0 | 40 | 0 | 0 | 0 | 0 | 0 |
| -14 | 6 | 336 | 48 | 48 | 48 | 0 | 48 | 36 | 36 |
| -40/3 | 2 | 160 | 40 | 0 | 0 | 0 | 0 | 0 | 0 |
| -93/8 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| -144/13 | 2 | 160 | 0 | 0 | 0 | 40 | 0 | 0 | 0 |
| -32/3 | 2 | 160 | 40 | 0 | 0 | 0 | 0 | 0 | 0 |
| -51/5 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| -10 | 6 | 336 | 48 | 48 | 0 | 48 | 48 | 36 | 36 |
| -99/10 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| -48/5 | 2 | 160 | 0 | 0 | 40 | 0 | 0 | 0 | 0 |
| -342/37 | 2 | 160 | 0 | 0 | 0 | 0 | 40 | 0 | 0 |
| -82/9 | 2 | 160 | 0 | 40 | 0 | 0 | 0 | 0 | 0 |
| -144/17 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| -20/3 | 2 | 160 | 0 | 0 | 0 | 0 | 40 | 0 | 0 |
| -6 | 6 | 336 | 48 | 0 | 48 | 48 | 48 | 36 | 36 |
| -102/19 | 2 | 160 | 0 | 0 | 0 | 40 | 0 | 0 | 0 |
| -78/19 | 2 | 160 | 0 | 0 | 0 | 40 | 0 | 0 | 0 |
| -3 | 6 | 336 | 0 | 48 | 48 | 48 | 48 | 36 | 36 |
| -2/3 | 2 | 160 | 0 | 0 | 0 | 0 | 40 | 0 | 0 |
| 33 | 1 | 100 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| 42 | 2 | 160 | 0 | 0 | 40 | 0 | 0 | 0 | 0 |
| 162 | 2 | 160 | 0 | 0 | 40 | 0 | 0 | 0 | 0 |
| all | 66 | 4680 | 312 | 312 | 312 | 312 | 312 | 180 | 180 |
