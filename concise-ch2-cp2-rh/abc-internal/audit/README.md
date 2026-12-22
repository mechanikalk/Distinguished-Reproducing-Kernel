# Proof boundary and replay

The general entry is [abc_return](../Conclusion.lean#L85). Its input and the underlying selection graph are fixed at [4fe8bb34e](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/commit/4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69). The historical [development guide](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/blob/71d87c13415e3021129ebd4fdc268d5a64ae904f/concise-ch2-cp2-rh/DATUM-DRIVEN-LEAN-DEVELOPMENT.md) describes the rules used for this extraction.

## What came from the earlier development

* The sources for [counts](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/71d87c13415e3021129ebd4fdc268d5a64ae904f/concise-ch2-cp2-rh/number-theory) and [abc](https://github.com/mechanikalk/Distinguished-Reproducing-Kernel/tree/71d87c13415e3021129ebd4fdc268d5a64ae904f/concise-ch2-cp2-rh/abc) were selected by following both type and proof dependencies. Only the portions supporting the public statement and example are compiled here. The direct height test uses the joint unit-gap reading instead of a residue search. Coprimality is proved from this reading. The column test reads membership of the gap in each moved image. No supplementary coprimality, residue, stabilization or growth bound is added to the input.
* The frozen [predecessor terms](../support/terms.gz) were extracted from the already prepared direct-cycle selection environment at that revision. Start with the names reached by the public result and the closed example, excluding the declarations rebuilt locally. Keep the full constants, sorted by Lean name. Check the dependencies of each constant. Save just those constants as Lean ModuleData with empty imports and extension entries. The result contains 6,552 predecessor declarations, including the separate closed model's suppliers. Their names are exactly the nonlocal names in the [ledger](../support/ledger.json.gz). No count or abc theorem from the old packages is needed as an imported assumption.
* The loader, replay and process monitor use the project's selection audit at local revision `8d9db03fd2be3b53b1510030eca0f7c840cd4211` as a starting point. The two files here with Lean compiler imports are verification programs. The eight mathematical modules use only the preceding local module, starting with the checked predecessor names in Basis. No package manager, external mathematics, network, precompiled sibling checkout or previous Lean search path is required for replay.

## Reading the dependency counts

For the general theorem the 3,454 reachable declarations split as follows. A dependency includes references in types as well as proof terms.

| Source | Declarations | Role |
| --- | ---: | --- |
| `polar_select` and its dependencies | 3,266 | The fixed selection theorem, its input definitions and the proofs and logical rules it already uses. |
| Other inherited results and definitions | 29 | 21 theorems and eight definitions from the same development, including `count_remainder`, `factor_one`, `turn_exists` and `norm_squares`. Their proof terms go through the kernel too. |
| This package | 159 | 125 theorems and 34 definitions used by `abc_return`. The 160th local declaration, `abc_model`, instantiates the result separately. |

For instance, run `python3 -B check.py --show count_remainder factor_one turn_exists norm_squares hs_member_rule` from the package root. The last rule gives an equivalence between any proposition and its recording in the selected tables, given the solution. The proof already has the proposition in hand when applying the rule.

## What is checked

[Load.lean](Load.lean) checks the shape and names of the archive and replays its proof terms for elaboration. [Replay.lean](Replay.lean) recomputes the closure from the resulting terms. It requires every local declaration and every supplied predecessor to be used. It rejects axioms, quotient primitives, unsafe declarations, partial declarations and unexpected kernel additions. It compares each supplied type and available term body to the declaration used for replay. The independent check starts at trust level zero without imports. It replays the full example and the general result separately. It checks that the kernel rejects an intentionally corrupted proof of abc_return. The binder probe compares the actual three binder domains to polar_select and rejects an additional argument. The check of the recording rule retains every quantifier.

[check.py](../check.py) checks the mathematical modules and replay tools against [the bundled source inventory](../support/files.json). It pins the compiler, predecessor archive and ledger digests. Its selection digest uses all 3,266 reachable declaration rows from the original direct kernel. The optional reference comparison also runs the project's original source lock, import checks, binder and dependency checks. It compares the inherited declarations' names, kinds, dependency sets, theorem binder records and result dependencies against the published abc ledger. Every inherited type displayed in the general proof matches too. The closed model's field notation can print differently without the original syntax extensions. The historical comparison covers statements and dependency records. It does not compare historical definition bodies byte for byte. The kernel checks the shipped terms. The [replay driver](Replay.lean#L192) then compares the actual binder domains of the two bundled theorems.

The optional comparison with main checks the named selection graph and all shared general declarations, including their types and theorem binders. It expands references to compiler-generated pattern matchers because Lean can share them differently across module boundaries. The original unexpanded graph remains pinned for replay. At `cee00aacc`, the comparison matched 2,714 shared theorems with reciprocal return, 2,729 with adjoint return and 2,722 with particle return.

To inspect dependencies, use the show option in the [instructions](../README.md#verification). The ledger contains the displayed types, definition bodies, direct dependencies, type dependencies, theorem binders, result dependencies, local names and replay counts. Following an edge shows what a particular proof uses. It cannot establish that all possible proofs need that edge.

## Remaining trust

Lean's implicit prelude and command elaborator are available while the sources compile. The empty-kernel replay checks the smaller set of declarations that the proofs actually use. The inherited selection closure already uses Lean's type and proposition formation, binding, quantification over predicates, recursion rules, kernel reduction and checking. It has 82 host declarations, 14 project primitives and 13 additional generated recursors. Of the 98 names outside the public `Concise.` and `Contact.` prefixes, 16 are private project names. The other 82 include conjunction, equality, existential elimination, products, `Bool` and function composition. No new host rule or primitive enters the general result. The example uses the original field construction, including Nat, through polar_closed. The general proof excludes that construction and native arithmetic.

The compiler and its binary format, the kernel, the audit driver and the process monitor are trusted for their respective roles. The remaining goal of replacing the logical suppliers requires deriving their rules and rerunning the consumers with the earlier suppliers removed. The checks here establish no such replacement.

## Source regression checks

At integration the original datum lock, count and thermodynamics inventories passed, along with 7 datum tests, 22 count tests and 134 thermodynamics tests. The memory guard stopped the first thermodynamics replay. A fresh run held the same guard across all 682 files and used the original compiler flags, patch and kernel driver. Its 6,352 theorem statements reproduced the saved inventory byte for byte. These checks run in the original research tree. No thermodynamics result enters this proof.
