# Drafts on prime lengths and late returns

These 30 Lean files are a research checkpoint. The verified package in the parent directory ends at [the existing public theorem](../OPReturn.lean#L4191). Its saved replay, dependency inventory and closed model cover that package only. **These drafts have no completed guarded replay.** Both research questions remain open.

The first draft imports [OPAheadDelay](../OPAheadDelay.lean). Each subsequent file imports the preceding draft, ending at [OPNearLandau](OPNearLandau.lean). The files remain outside the public theorem and its verification manifest. Keep the original selection at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69` fixed and use the [development guide](../../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) for the guarded build and audit.

## Diagnostic status

The combined guarded diagnostic of 27 files failed. It reported argument type mismatches in [OPTowerDouble](OPTowerDouble.lean) and [OPNearProduct](OPNearProduct.lean), an unused binder in [OPNearMargin](OPNearMargin.lean), and an existing declaration named `op_near_pair` in conflict with [OPNearPair](OPNearPair.lean). The three drafts [OPTowerPeak](OPTowerPeak.lean), [OPTowerRows](OPTowerRows.lean) and [OPTowerTotal](OPTowerTotal.lean) were outside that diagnostic. This checkpoint arranges the imports in dependency order. It has no successful package build or kernel replay.

## Questions under test

- [Separation at one length](OPTowerSeparate.lean) asks whether $\sigma(q^j)=r^x$ dividing $\sigma(z^j)$ with $q<z$ forces $r^x\le z$ under the stated prime and parity conditions. [Counting lengths](OPTowerFar.lean) aims to force many different prime divisors of $r-1$ for a sufficiently large odd perfect candidate near a prime cube. The [total exponent](OPTowerTotal.lean) also needs a divisor of the half reading. None of these statements rules out all odd perfect counts.
- [Later contact](OPNearLandau.lean) asks whether unbounded prime norms are equivalent to unbounded even inputs $y$ with $(g+9)^2\le y$ and $2y\le z+3g$, where $z$ is the first later even input whose norm shares a prime with $y^2+1$. The [extraction](OPNearExtract.lean) would recover a smaller prime input in the composite case. An equivalence alone supplies no unbounded family.

The [seven numerical checks](test_draft_examples.py) run independently with `python3 -B test_draft_examples.py` from this directory. At $y=2630$ the first hit is $5152$ and $y^2+1=1297\cdot5333$. The smaller input $36$ gives the prime $1297$. These examples supply no Lean premises.
