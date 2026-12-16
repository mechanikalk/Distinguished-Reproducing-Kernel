# Separate energy audit

The 36 historical statements in [the inventory](energy-history.json) match their earlier printed types. They consist of 14 statements from report 2 and 22 from report 33. The main audit retains its exclusions. This supplement permits the six designated energy and thermal modules and also checks four statements from the threshold module.

The [kernel log](energy-replay.log) reports 13,434 submitted declarations, including 9,824 proofs, and 249 additional recursors. All 36 statements and their dependencies were checked in an empty environment at trust level zero. The kernel rejected the corrupted proof. Every theorem in this replay was recorded under the existing verified-bit, radial state and finite-depth rules. These proof counts overlap the primary audit. They cannot be added.

The thermal cell equation uses density, length and cell energy. At fixed density and nonzero invariant, the positive length is unique if the cell exists. The free-density result allows any represented positive length when density varies. The constructed example admits continued division of the reserve and rules out indefinite funding at a fixed density under the stated conditions. The accounting conventions remain hypotheses of these results. The replay gives no absolute physical scale.

Use `python3 -B check_energy.py` here for a standalone offline integrity check. When the parent archives and inventory are present, the check also compares their statements and reconstructs the Lean input. To repeat the proof check on the original machine with the pinned verification layout, run

```sh
ulimit -s 65520
python3 -B replay_energy.py
```

The runner reconstructs [the exact input](energy-input.txt) and sends it through standard input. Compiled sibling modules support elaboration before the kernel replay. No project source files are generated.
