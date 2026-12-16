# A whole truth record cannot bound proof codes

The [obstruction](Record.lean#L76) separates semantic recording from proof search for the original checker. It applies to every fixed comparison table, even when the observer can inspect records at every depth and for every register assignment. It requires no continuity and no decision at any false input.

Consider the formulas \(\varphi_k=\exists x_k,\;0=0\). Vary only the bound register name. The literal values and the formula shape stay fixed.

* Every formula is [closed, supported and true](Record.lean#L16) in every register assignment. Each has an actual trace and an accepted code.
* For any fixed table \(K\), the functions \((\rho,n)\mapsto\mathrm{fold\_record}\ K\ n\ (\mathrm{numberFormula}\ \rho\ \varphi_k)\) are [equal by reflexivity](Record.lean#L29). The unused register disappears in the semantics. For every whole comparison table, [each record holds](Record.lean#L32).
* In contrast, each accepted code decodes to one inferred formula with a specific bound register. For any proposed bound \(N\), [all sufficiently large register names](Record.lean#L37) yield formulas with no accepted code through \(N\).

Let an arbitrary relation assign possible bounds to these entire record functions. Require it to assign at least one bound to the record for \(k=0\). Each bound it assigns there must also be assigned to all the other formulas in the family. Taking the register name sufficiently large defeats that bound. Consequently no such relation can guarantee that **every** proposed bound contains an accepted code for its input, even when the guarantee is restricted to true supported closed inputs already known to have proofs.

The earlier obstruction assumed finite observation at a false input. This result permits unlimited access to the semantic records and assumes only that the observer reports a bound on one successful example. A fixed geometry or operator may enter the observer arbitrarily. A representation that separately encodes syntax, a syntax-sensitive search or a method that reconstructs the register name afterward is outside this argument. The historical completeness and derivation statements remain open. Their original types are checked during elaboration. This supplement claims zero new historical proofs.

## Verification

The [historical replay](legacy-replay.log) checks seven roots with empty axiom lists. It starts an empty kernel at trust level zero, checks 5,665 submitted declarations including 3,882 proofs, generates 110 further recursors and rejects a corrupted proof. The [dependency inventory](legacy-audit.json) includes 200 Drk, five Mathlib and four Batteries declarations from the original checker and its support. This is separate from the intrinsic geometry proof.

Use the first command with the packaged archive one directory above. The second also needs the compiled historical libraries and the pinned predecessor files on the original installation.

```sh
python3 -B check_legacy.py
ulimit -s 65520
python3 -B replay_legacy.py
```
