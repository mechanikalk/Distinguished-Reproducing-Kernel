"""Render the local theorem inventory from the empty-kernel replay."""
from collections import deque


def _paths(data, roots):
    """Multi-source BFS, preferring the general entry on equal lengths."""
    paths = {n: (n,) for n in roots}
    queue = deque(roots)
    while queue:
        name = queue.popleft()
        if name not in data:
            raise ValueError("Missing replay declaration " + name)
        for dep in sorted(data[name][3]):
            if dep not in paths:
                paths[dep] = paths[name] + (dep,)
                queue.append(dep)
    return paths


def render(data, binders, ns, entry, model, names):
    """Return Markdown. Each binders[n] is the second field of a replay record."""
    roots = (entry, model)
    local = [ns + name for name in names]
    paths = _paths(data, roots)
    missing = [name for name in local if name not in paths]
    if missing:
        raise ValueError("Unreachable declarations " + ", ".join(missing))
    if any(data[n][1] != "theorem" for n in roots):
        raise ValueError("Both roots must be theorems")
    if binders[model]:
        raise ValueError("The closed model has outer binders")

    # Keep the nearest enclosing namespace for declarations above this module.
    parts = ns.rstrip(".").split(".")
    parents = [(".".join(parts[:i]) + ".", parts[i-1] + ".")
               for i in range(len(parts)-1, 1, -1)]

    def short(text):
        text = text.replace(ns, "")
        for prefix, label in parents:
            text = text.replace(prefix, label)
        return text

    def listing(items):
        return ", ".join(f"`{short(n)}`" for n in sorted(items)) or "none"

    def route(name):
        return " → ".join(f"`{short(n)}`" for n in paths[name])

    helpers = [n for n in local if n not in roots and data[n][1] == "theorem"]
    definitions = [n for n in local if data[n][1] != "theorem"]
    lines = [
        "# Complexity proof inventory", "",
        f"The replay covers {len(helpers) + 2} local theorems and "
        f"{len(definitions)} other local declarations. "
        f"Local names omit `{ns}`. Ancestor namespaces use their last component.", "",
        "Each path follows direct references in types and proof terms from the nearest root. "
        "A path establishes reachability. To see which premises remain, read the complete "
        "root statements, including implications inside the conclusions. "
        "Lean checks the arguments supplied at each application during replay.", "",
        "Binder numbers follow the outer quantifiers and arrows in order. "
        "Bold names mark proposition premises. The audit lists references present only "
        "in the proof separately from statement references, which may also occur in the proof.", "",
    ]

    def theorem(name, heading):
        _, _, statement, used, in_type = data[name]
        args = []
        for i, (arg, prop, head, _) in enumerate(binders[name], 1):
            item = f"`{arg}`"
            if prop:
                item = f"**{item}** (`{short(head)}`)"
            args.append(f"{i}. {item}")
        lines.extend([
            f"{heading} `{short(name)}`", "",
            f"- **Outer binders**  {', '.join(args) or 'none'}",
            f"- **Proof dependencies beyond the statement**  {listing(set(used) - set(in_type))}",
            f"- **Statement dependencies**  {listing(in_type)}",
        ])
        if name not in roots:
            lines.append(f"- **Shortest path**  {route(name)}")
        lines.extend(["", "```lean", short(statement), "```", ""])

    theorem(entry, "## Datum entry")
    theorem(model, "## Closed model")
    lines.extend(["## Local helpers", ""])
    for name in helpers:
        theorem(name, "###")
    if definitions:
        lines.extend(["## Other local declarations", "",
                      "| Declaration | Kind | Shortest path |", "| --- | --- | --- |"])
        for n in definitions:
            lines.append(f"| `{short(n)}` | {data[n][1]} | {route(n)} |")
        lines.append("")
    return "\n".join(lines)
