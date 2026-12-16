"""Match explicit source theorems to their elaborated types and axiom dependencies."""
from collections import Counter
import json
import re
import sys

from check_entrypoint import W, read, require, sources


def inventory():
    owners = read(W / "core-owners.json")
    items = []
    for p in sources():
        rows = [r for r in owners["rows"] if r["module"] == p.stem and r["is_theorem"]]
        scopes = []
        for i, line in enumerate(p.read_text().splitlines(), 1):
            if line.startswith("namespace "):
                scopes.extend(line.split()[1].split("."))
            elif line == "section" or line.startswith("section "):
                scopes.append(None)
            elif line == "end" or line.startswith("end "):
                del scopes[-(1 if line=="end" else len(line.split()[1].split("."))):]
            match = re.match(r"^(private )?theorem (\S+)", line)
            if not match:
                continue
            name = ".".join([s for s in scopes if s] + [match[2]])
            if match[1]:
                qualified = [r for r in rows if r["name"].startswith("_private." + p.stem + ".")
                             and r["name"].endswith("." + name)]
            else:
                qualified = [r for r in rows if r["name"] == name]
            require(len(qualified) == 1, (p.name, i, match[2]))
            r = qualified[0]
            require(r["type"] and ("sorryAx" not in r["axioms"]), (p.name, i))
            items.append(dict(file=p.name, line=i, private=bool(match[1]), name=r["name"],
                              statement=r["type"], axioms=r["axioms"]))
        require(not scopes, p.name)
    explicit = {r["name"] for r in items}
    require(items and len(items) == len(explicit) and
            explicit == set(owners["constructive"]), "Theorem coverage")
    require(not any(r["private"] or r["axioms"] for r in items), "Private theorem or axiom")
    progress = W / "foundation-progress.json"
    if progress.exists():
        scope = read(progress)
        require(len(items) == scope["explicit_theorems"] == scope["public_theorems"] and
                scope["private_theorems"] == 0, "Theorem scope")
    counts = Counter(", ".join(r["axioms"]) or "none" for r in items)
    return dict(scope=f"Explicit theorem declarations in the {len(sources())} native mathematical sources. "
                      "Statements use Lean's pretty printer. The core inventory includes generated declarations.",
                source_theorems=len(items), private=sum(r["private"] for r in items),
                axiom_distribution=dict(counts), theorems=items)


if __name__ == "__main__":
    data = inventory()
    index = W / "theorems.json"
    if sys.argv[1:] == ["--create"]:
        with index.open("x") as out:
            json.dump(data, out, ensure_ascii=False, indent=2)
            out.write("\n")
    require(read(index) == data, "Theorem index is out of date")
    print(f"PASS  {data['source_theorems']} named theorems including {data['private']} private, "
          f"{data['axiom_distribution']['none']} with no axiom dependencies")
