# Proof boundary and replay

## Public input

The reference is `polar_select` at `4fe8bb34e237fd70fa1e1bedb40c763a40bf5e69`, with its original definitions of directions, views and return. The [new public statement](../Conclusion.lean#L252) writes out the same input. The checker compares the first three binder domains and their binder information as Lean expressions. It rejects an extra parameter. A separate digest fixes all 3,266 rows reached by the original selection in the reference direct-cycle ledger.

The body applies selection to this input. For each unit, the solution supplies the frame, compact table and partner table. The proof derives [the combined readings](../Conclusion.lean#L208) and only then applies the recording rule. [Recovery](../Conclusion.lean#L269) runs from the existing closed selection witness back to the public input. A model is never an assumption of the general argument.

## Source selection

The source revision is `fe8b724b12f5a8f1963a34989a81b03f012052b8`. The [origin map](../support/origins.json) names the original file for each of 179 count declarations and 188 divisor and column declarations. These are the dependencies of the retained comparisons, following references in types and proof bodies. Of these 367 declarations, 361 retain the original proof text. The six others use the [divisor reading at the unit](../DivisorReadings.lean#L331) directly. Previously they projected it from a pair that also calculated an unused residue count. The source check reverses exactly these six substitutions and checks the corresponding dependency changes. The files regroup declarations into sections, reduce imports and add a new public conclusion. No code from the draft checkpoint is needed.

The [optional source check](provenance.py) reads the two pinned commits directly from local Git. It compares the original selection rows, verifies the source ledger and its file digests, checks the original text of each retained declaration and compares dependency and binder records. The normal build and replay need neither historical checkout nor network access.

The package uses the proof export and audit format of the project's selection work at `8d9db03fd2be3b53b1510030eca0f7c840cd4211`. The files have distinct roles.

* [terms.gz](../support/terms.gz) contains 6,653 predecessor declarations with their proof terms. They were extracted by name from the elaborated development, taking the dependency closure and excluding declarations provided here in source. The archive is Lean module data with an empty import list and no extension entries. It contains no new argument or result from the current package.
* [Load.lean](Load.lean) is staged as `Basis` for elaboration. It rejects axioms, unsafe terms, duplicates and unsupported primitives. [Replay.lean](Replay.lean) checks that exactly the reachable predecessor names and their actual terms occur in the archive. A loader command is never a proof premise.
* The 22 mathematical modules import only this predecessor and one another. The two audit modules use the pinned compiler's own libraries to read declarations, pretty-print them and invoke the kernel. No external mathematical library, Lake dependency or package installation is required.
* [ledger.json.gz](../support/ledger.json.gz) records declaration kinds, printed types, direct dependencies, type dependencies, theorem binders, definition bodies and local names. [files.json](../support/files.json) pins the source and audit files. The checker pins the archive, ledger and file manifest separately.

## What the checks establish

The [checker](../check.py) verifies the inventory, the selection digest and the reachability of every mathematical declaration. [Dependency checks](boundary.py) keep the divisor scan independent of perfection, column construction independent of primality and first-contact existence independent of the later decision. [Negative controls](../test_check.py) alter copies of the inputs, source headers or dependency graph and require rejection.

Fresh replay starts with no inherited search path or compiled module cache. It uses one guarded Lean worker with a 9,536 MiB limit for both allocation and resident memory. In two separate empty environments at trust level zero it checks the general result alone and the full closure with the example. It also checks complete theorem recordings and rejects a deliberately corrupted proof.

Lean's implicit prelude is available during elaboration. Replay checks the declarations actually used by types and proof bodies. The general argument reaches 98 declarations outside the project namespaces, all already used by the locked selection. These include conjunction, disjunction, quantification, equality, elimination and congruence rules, as well as `Bool`, products, unit types and function composition. The general proof introduces no new host declarations or project primitives beyond that input's checked selection closure. It does not use native natural numbers or the field model. The closed witness inherits the field construction indexed by Lean naturals through `polar_closed`. This is a limit on foundational independence. These results do not establish that the host logic itself has been reconstructed.

## Recorded verification

The clean guarded replay matched the saved inventory. The kernel checked each of these two sets of declarations independently.

| Scope | Declarations | Theorems included | Additional generated recursors |
| --- | ---: | ---: | ---: |
| General argument | 3,774 | 3,148 | 13 |
| Argument with closed example and recovery | 7,032 | 5,593 | 58 |

Lean reported no axiom dependencies for any of the 335 local theorems or 44 local definitions. The general theorem reaches 378 of these declarations. The remaining declaration is the closed example. Conditions such as a doubled divisor sum occur inside the conclusions of the comparisons. Neither the input nor the model asserts that such a count exists.

Comparison with the source commits matched the 3,266 selection records, the 367 retained source declarations and the 7,020 earlier dependency records with the six substitutions described above. All 21 negative controls passed, including rejection of an inverse test inserted into the unit divisor scan. In a separate check the kernel rejected a corrupted proof of the public theorem.

## Reproduction

Use the [pinned compiler](../lean-toolchain) and Python 3.11 or newer. The runner uses the project's local macOS toolchain path, or `MODULAR_LEAN` pointing to the same executable. Its fingerprint and the native proof data limit portability. The monitor requires access to the process table. The commands in the [package README](../README.md) separate the offline inventory check from a real kernel replay.
