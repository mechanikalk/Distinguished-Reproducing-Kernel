"""List the remaining logical suppliers of the general count proof.

This uses the saved kernel data. It does not run Lean or check proof terms.
Run with --write to refresh the report after a successful proof replay.
"""

import argparse
import gzip
import json
from pathlib import Path
import re

import check_counts as check


def role(name):
    if name.startswith("Concise."):
        record = name.removesuffix(".mk").split(".")[-1]
        capability = {
            "Bridge": "Two-sided correspondence preserving contact",
            "ProbeSum": "Total sum with the origin and direction laws",
            "Reversible": "Solvability of the sum for a missing addend",
            "TableAction": "Two-sided action respecting table rows",
            "Parallel": "Two-sided motion preserving direction comparisons",
            "Slide": "Parallel motion along one direction",
            "ag_laws": "Recovered origin, slides and additive group laws",
        }[record]
        return "Constructor for " + record if name.endswith(".mk") else capability
    if name.startswith("_private.Init."):
        return "Elaborated logical case split"
    head = name.split(".")[0]
    basic = {
        "And": "Conjunction",
        "Or": "Disjunction and cases",
        "Not": "Negation",
        "False": "Contradiction",
        "True": "Truth",
        "Iff": "Equivalence",
        "Exists": "Existential witness",
        "Eq": "Equality and transport",
        "HEq": "Heterogeneous equality",
        "Bool": "Two-way branch",
        "Prod": "Pair",
        "Unit": "Unit type",
        "PUnit": "Unit type",
        "Trans": "Transitivity",
        "Function": "Function composition",
        "instTransIff": "Equivalence transitivity",
        "id": "Identity",
        "mt": "Contraposition",
        "rfl": "Reflexivity",
        "outParam": "Output parameter",
        "absurd": "Contradiction",
    }
    if "congr" in head:
        return "Logical congruence"
    return basic[head]


def sources():
    links = {}
    for path in check.files():
        if path.parent != check.HERE:
            continue
        for i, line in enumerate(path.read_text().splitlines(), 1):
            match = re.match(r"^(?:theorem|def) (\w+)", line)
            if match:
                name = match.group(1)
                links[check.NS + name] = f"[{name}]({path.name}#L{i})"
    return links


def render():
    raw = gzip.decompress((check.SAVED / "kernel.json.gz").read_bytes())
    audit = check.inventory(raw)
    if audit != json.loads((check.SAVED / "summary.json").read_text()):
        raise ValueError("Run the replay before updating the dependency report")
    rows, *_ = json.loads(raw)
    data = {row[0]: row for row in rows}
    foundation = audit["foundation"]
    links = sources()
    names = [n for n in links if n != check.MODEL]
    scopes = {name: check.lock.closure(data, name) for name in names}
    lines = [
        "# Inherited rules in the count proof",
        "",
        "The [kernel ledger](../verification/number-theory/kernel.json.gz) lists every direct "
        "edge, including constants introduced by elaboration. This table uses the first general "
        "package consumer in module dependency order, then source order. A direct use is an "
        "occurrence in the elaborated declaration. A transitive use passes through a supplier. "
        "Group numbers index the complete lists in `foundation.downstream_groups` in the "
        "[inventory](../verification/number-theory/summary.json), starting at zero.",
        "",
        "Every row remains inherited from the locked selection. No independent replacement is "
        "claimed for any of these rules. The checks with native arithmetic and the field model "
        "absent apply to the general result. None of the rules below was disabled in that check. "
        "In particular, [row descent](CountGaussian.lean#L19) and "
        "[factor records](CountFactors.lean#L49) still use predicate quantification. "
        "They do not remove the underlying logical rules.",
        "",
        "The declaration names in the ledger cannot enumerate the checker's built-in operations. "
        "Lean still supplies universes, types, propositions, variables, binding, application, "
        "substitution, definitional equality, reduction, inductive checking and the kernel. "
        "The proof replay also relies on the prepared compiler and proof archive. "
        "[The development standard](../DATUM-DRIVEN-LEAN-DEVELOPMENT.md) gives the independent "
        "replacement and replay criteria.",
        "",
        "| Supplier | Capability | First reachable from | First direct use in package | Group |",
        "| --- | --- | --- | --- | --- |",
    ]
    for rule, item in foundation["inherited"].items():
        users = [n for n in names if rule in scopes[n]]
        direct = next((links[n] for n in users if rule in data[n][3]), "Upstream only")
        group = item["downstream_group"]
        consumers = foundation["downstream_groups"][group]
        if set(consumers) != {n[len(check.NS):] for n in users}:
            raise ValueError("Consumer mismatch for " + rule)
        short = rule.split(".")[-1] if rule.startswith("Concise.") else rule
        if short == "mk":
            short = ".".join(rule.split(".")[-2:])
        first = links[users[0]] if users else "Recording rule only"
        lines.append(f"| `{short}` | {role(rule)} | {first} | {direct} | {group} |")

    lines.extend([
        "",
        "## Generated recursors",
        "",
        "The kernel creates each of the following when adding the corresponding inductive "
        "declaration. These names are absent from the direct dependency lists in the replay "
        "input. Their presence in the environment follows from adding the type. "
        "The checker compares this set with the selection baseline.",
        "",
    ])
    lines.extend(f"- `{name}`" for name in foundation["generated_recursors"])
    paths = check.files()
    suppliers = {p.stem: p for p in paths} | check.external(paths)
    lines.extend([
        "",
        "## Direct source imports",
        "",
        "Each module links to its declared suppliers. Following these links gives the source "
        "import graph. The kernel ledger tracks actual dependencies of individual statements "
        "and proofs. Imported declarations can remain unused. The dependency table above covers the general "
        "proof. This source table also includes the separate closed example.",
        "",
        "| Module | Imports |",
        "| --- | --- |",
    ])
    for path in paths:
        if path.parent != check.HERE:
            continue
        imported = []
        for module in check.imports(path):
            dep = suppliers[module]
            target = dep.name if dep.parent == check.HERE else "../" + str(dep.relative_to(check.ROOT))
            imported.append(f"[{module}]({target})")
        lines.append(f"| [{path.stem}]({path.name}) | {', '.join(imported)} |")
    return "\n".join(lines) + "\n"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--write", action="store_true", help="regenerate the report")
    args = parser.parse_args()
    path = Path(__file__).with_name("FOUNDATIONS.md")
    report = render()
    if args.write:
        path.write_text(report)
    if path.read_text() != report:
        raise ValueError("Update FOUNDATIONS.md after verifying the ledger")
    print("Checked the inherited rules, their package consumers and generated recursors")


if __name__ == "__main__":
    main()
